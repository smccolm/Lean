-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.CellsAndCentres
import GaussianModel.Foundations.CodesAndCurves.PrimeEquidistribution
import GaussianModel.Foundations.Classes.Metric

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub Probe
variable {Z : Flow} {L : Lin} [World L] {π : Primes Z} {ι α : Type} [Finite ι] [Finite α]

namespace Probe

theorem posDiv_prime {P : Type} (D : PrimeDivisors L P) (p) : PosDiv (D.div p) := ⟨D.div_nonneg p, by simp [D.divisorDegree_div]⟩
theorem separate_primes {P : Type} (D : PrimeDivisors L P) : Separate D.div := ⟨D.div_nonneg, fun p q h => by simp [D.div_inf h]⟩

theorem tendsto_mul_right (z : Z) : Tendsto (· * z) (comap Z.pos atTop) (comap Z.pos atTop) := by
  simpa [Function.comp_def] using tendsto_atTop_add_const_right _ (Z.pos z) (tendsto_comap (f := Z.pos))

theorem tendsto_real : Tendsto Z.real atTop (comap Z.pos atTop) := tendsto_comap_iff.2 (tendsto_id.congr (by simp))

instance : (comap Z.pos atTop).NeBot := tendsto_real.neBot

theorem pos_eq_of_eq {A : Z → L.Sub Unit} (mul : ∀ z z' u, dist (A (z * u)) (A (z' * u)) = dist (A z) (A z')) {C : ℝ}
    (hC : ∀ z, ht (A z) ≤ C * Z.exp z) {u z z' : Z} (pos : 0 < ht (A u)) (h : A z = A z') : Z.pos z = Z.pos z' := by
  wlog l : Z.pos z ≤ Z.pos z' generalizing z z'
  · exact (this h.symm (le_of_not_ge l)).symm
  refine l.eq_of_not_lt fun l => pos.not_ge ?_
  have e (n : ℕ) : A ((z / z') ^ n * u) = A u := by
    induction n with
    | zero => simp
    | succ n ih => rw [← ih]; simpa [pow_succ', div_eq_mul_inv, mul_assoc, h] using mul z z' (z'⁻¹ * (z / z') ^ n * u)
  simpa using ge_of_tendsto' (b := ht (A u))
    (((tendsto_pow_atTop_nhds_zero_of_lt_one (Z.exp_pos (z / z')).le (by simpa [Flow.exp])).mul_const (Z.exp u)).const_mul C)
    fun n => by simpa [e, Flow.exp, Real.exp_nat_mul, Real.exp_add] using hC ((z / z') ^ n * u)

/-- Conditions for translation with fields `bdl`, `uniformContinuous`, `ht_le`, `congruent`. See `Probe.Periodic.rk_eq`. -/
structure Periodic (D : PrimeDivisors L π.P) (B : Z → L.Sub ι) : Prop where
  bdl (z) : Bdl (B z)
  uniformContinuous : UniformContinuous B
  ht_le : ∃ C, ∀ z, ht (B z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∀ᶠ h in 𝓝[>] 0, ∀ᶠ p in cofinite, ∀ z, distAt ((h * Z.exp z * π.weight p) • D.div p) (B z) (B (z / π.cls p)) ≤ ε

variable {D : PrimeDivisors L π.P} {B : Z → L.Sub ι}

theorem Periodic.resembles (H : Periodic D B) {ε : ℝ} (e : 0 < ε) : ∃ c > 0, ∀ z X, Bdl X →
    ∀ᶠ u in comap Z.pos atTop, |dist (B z) X - dist (B u⁻¹) X| ≤ ε + ht X / (c * Z.exp z) := by
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨h, hh, (h0 : 0 < h)⟩ := ((H.congruent _ e4).and self_mem_nhdsWithin).exists
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuous_iff.1 H.uniformContinuous _ e4
  obtain ⟨c, c0, hc⟩ := π.exists_window (half_pos δ0)
  obtain ⟨C, hC⟩ := H.ht_le
  refine ⟨h * c / 2, by positivity, fun z X hX => ?_⟩
  have z0 := Z.exp_pos z
  have t0 : 0 < ε / 4 * (h * Z.exp z * c) := by positivity
  let V p := (h * Z.exp z * π.weight p) • D.div p
  have w p : 0 < h * Z.exp z * π.weight p := mul_pos (by positivity) (π.weight_pos p)
  have hV : Separate V := (separate_primes D).smul fun p => (w p).le
  obtain ⟨s₀, hs₀⟩ := (hV.summable (H.bdl z) hX).vanishing (Iic_mem_nhds t0)
  have low : Tendsto (fun u : Z => 2 * (C * Z.exp u⁻¹)) (comap Z.pos atTop) (𝓝 0) := by
    simpa [Flow.exp] using ((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_comap (f := Z.pos))).const_mul C).const_mul 2
  filter_upwards [(tendsto_mul_right z).eventually (hc.and (π.eventually_large (hh.and s₀.eventually_cofinite_notMem) (δ / 2))),
    low.eventually_le_const t0] with u ⟨⟨s, near, heavy⟩, large⟩ hu
  have one p (hp : p ∈ s) : ddeg (V p) * (|dist (B z) X - dist (B u⁻¹) X| - ε / 2) ≤ loss (V p) (B z) X + loss (V p) (B u⁻¹) X := by
    have d : dist (z / π.cls p) u⁻¹ < δ := by
      rw [← dist_inv_inv, ← dist_mul_right _ _ z]; simpa using (near p hp).trans_lt (half_lt_self δ0)
    have n := divisor_degree_nonneg (hV.nonneg p)
    have : lenDist (V p) _ _ ≤ _ := mul_le_mul_of_nonneg_left ((large p (near p hp)).1 z) n
    linarith [abs_dist_sub_le_loss (hV.nonneg p) (B z) (B u⁻¹) X, lenDist_le_add (hV.nonneg p) (B z) (B (z / π.cls p)) (B u⁻¹),
      mul_le_mul_of_nonneg_left (hδ d).le n]
  have sum := Finset.sum_le_sum one
  rw [← Finset.sum_mul, Finset.sum_add_distrib] at sum
  have T : h * Z.exp z * c ≤ ∑ p ∈ s, ddeg (V p) := by simp only [V, map_smul, D.divisorDegree_div, smul_eq_mul, mul_one, ← Finset.mul_sum]; gcongr
  have l₁ := Set.mem_Iic.1 <| hs₀ s (Finset.disjoint_left.2 fun p hp => (large p (near p hp)).2)
  have l₂ := hV.sum_loss_le (H.bdl u⁻¹) hX s
  have x0 : 0 ≤ ht X / (h * c / 2 * Z.exp z) := div_nonneg (ht_nonneg hX) (by positivity)
  have x : h * Z.exp z * c * (ht X / (h * c / 2 * Z.exp z)) = 2 * ht X := by field_simp
  by_contra! n
  have := mul_lt_mul' T (show ε / 2 + ht X / (h * c / 2 * Z.exp z) < |dist (B z) X - dist (B u⁻¹) X| - ε / 2 by linarith)
    (by positivity) (lt_of_lt_of_le (by positivity) T)
  linarith [hC u⁻¹]

theorem Periodic.dist_eq (H : Periodic D B) {K : L.Sub ι} (hK : Neutral K) (z z') : dist (B z) K = dist (B z') K := by
  refine eq_of_forall_dist_le fun ε e => ?_
  obtain ⟨c, -, h⟩ := H.resembles (half_pos e)
  obtain ⟨u, a, b⟩ := ((h z K hK.1).and (h z' K hK.1)).exists
  rw [hK.2, zero_div, abs_le] at a b
  rw [Real.dist_eq, abs_le]; constructor <;> linarith

theorem Periodic.rk_eq (H : Periodic D B) (z z') : rk (B z) = rk (B z') := by
  simpa [dist_eq_rk] using H.dist_eq (Class.bot _) z z'

theorem Periodic.rk_inf (H : Periodic D B) {K : L.Sub ι} (hK : Neutral K) (z z') : rk (B z ⊓ K) = rk (B z' ⊓ K) := by
  have := H.dist_eq hK z z'
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂] at this; linarith [H.rk_eq z z']

theorem distAt_div (D : PrimeDivisors L π.P) (B : Z → L.Sub ι) (h : ℝ) (p z) :
    distAt ((h * Z.exp z * π.weight p) • D.div p) (B z) (B (z / π.cls p)) =
      distAt ((h * Z.exp (z / π.cls p) * Z.pos (π.cls p)) • D.div p) (B (z / π.cls p * π.cls p)) (B (z / π.cls p)) := by
  rw [div_mul_cancel]; congr 2; simp [Primes.weight, div_eq_mul_inv]; ring

end Probe

namespace Code
variable (c : Code L π)

theorem periodic (g : α → Equiv.Perm Site) (z : α → Z) : Periodic c.toPrimeDivisors fun u => pi fun a => perm (g a) (c.A (z a * u)) := by
  have := Fintype.ofFinite α
  have small {ε : ℝ} (e : 0 < ε) := exists_pos_mul_lt e (Fintype.card α)
  refine ⟨fun u => Bdl.pi fun a => by simpa using c.bdl _, Metric.uniformContinuous_iff.2 fun ε e => ?_, ?_, fun ε e => ?_⟩
  · obtain ⟨η, η0, hη⟩ := small e
    obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous η η0
    refine ⟨δ, d, fun u v l => ?_⟩
    simp only [dist_pi, Emb.dist_eq]
    exact (Finset.sum_le_sum fun a _ => (H (by simpa)).le).trans_lt (by simpa)
  · obtain ⟨C, hC⟩ := c.ht_le
    refine ⟨∑ a, C * Z.exp (z a), fun u => ?_⟩
    rw [ht_pi fun a => by simpa using c.bdl _, Finset.sum_mul]
    exact Finset.sum_le_sum fun a _ => by simpa [ht_perm _ (c.bdl _), mul_assoc] using hC (z a * u)
  · obtain ⟨η, η0, hη⟩ := small e
    obtain ⟨h, h0, H⟩ := c.congruent η η0
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun a => eventually_le_nhds (mul_pos h0 (Z.exp_pos (z a))))]
      with t (t0 : 0 < t) l
    filter_upwards [H] with p hp u
    have := π.weight_pos p
    have := Z.exp_pos u
    rw [distAt_pi_perm ((posDiv_prime ..).smul (by positivity))]
    refine (Finset.sum_le_sum (g := fun _ => η) fun a _ => ?_).trans (by simpa using hη.le)
    rw [← mul_div_assoc]
    refine (distAt_smul_mono _ _ (c.div_nonneg p) (by positivity) ?_).trans ((distAt_div _ c.A h p _).trans_le (hp _))
    rw [Z.exp_mul, ← mul_assoc]; gcongr; exact l a

theorem rk_translate (g : α → Equiv.Perm Site) (z : α → Z) {K : L.Sub (α × Unit)} (hK : Neutral K) (u : Z) :
    rk ((pi fun a => perm (g a) (c.A (z a * u))) ⊓ K) = rk ((pi fun a => perm (g a) (c.A (z a))) ⊓ K) := by
  simpa using (c.periodic g z).rk_inf hK u 1

theorem rk_eq (z z' : Z) : rk (c.A z) = rk (c.A z') := by simpa using (c.periodic (α := Unit) 1 1).rk_eq z z'

theorem dist_mul (z z' u : Z) : dist (c.A (z * u)) (c.A (z' * u)) = dist (c.A z) (c.A z') := by
  let f : Mat (Bool × Unit) Unit := .pull (true, ·) + .pull (false, ·)
  have e (X : Bool → L.Sub Unit) : rk (pi X ⊓ ker f) = rk (X true ⊓ X false) := by
    have : (pi X).map f = X true ⊔ X false := by
      ext x; rw [Lin.Sub.mem_sup, Lin.Sub.mem_map]
      exact ⟨fun ⟨y, h, e⟩ => ⟨_, Lin.Sub.mem_pi.1 h true, _, Lin.Sub.mem_pi.1 h false, by simpa [f] using e⟩,
        fun ⟨a, ha, b, hb, e⟩ => ⟨fun p => (cond p.1 a b) p.2, by simp [*], by simpa [f] using e⟩⟩
    have h := rk_exact f (pi X)
    rw [this, rk_pi, Fintype.sum_bool] at h; linarith [rk_sup_add_inf (X true) (X false)]
  have := c.rk_translate 1 (cond · z z') (K := ker f) (by in_class) u
  simp only [e, Pi.one_apply, perm_one, cond] at this
  simp only [dist_eq_two_mul_excess, excess_eq_rank_sub_rank_inf₂, this, c.rk_eq (z * u) z, c.rk_eq (z' * u) z']

theorem le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (c.A z) < a → a * Z.exp z ≤ ht X := by
  obtain ⟨y, y', ne⟩ := c.exists_ne
  have e := dist_pos.2 ne
  have P : Periodic c.toPrimeDivisors c.A := ⟨c.bdl, c.uniformContinuous, c.ht_le, fun ε e =>
    (((c.periodic (α := Unit) 1 1).congruent ε e).and self_mem_nhdsWithin).mono fun h ⟨H, (h0 : 0 < h)⟩ => H.mono fun p hp z => by
      have := hp z
      rw [distAt_pi_perm ((posDiv_prime ..).smul (mul_pos (mul_pos h0 (Z.exp_pos z)) (π.weight_pos p)))] at this
      simpa using this⟩
  obtain ⟨k, k0, H⟩ := P.resembles (ε := dist (c.A y) (c.A y') / 8) (by positivity)
  refine ⟨min 1 k * (dist (c.A y) (c.A y') / 8), by positivity, fun z X hX l => ?_⟩
  by_contra! n
  have n : ht X / (k * Z.exp z) ≤ dist (c.A y) (c.A y') / 8 := by
    have := Z.exp_pos z
    rw [div_le_iff₀ (by positivity), ← mul_assoc, mul_comm _ k]; exact n.le.trans (by gcongr; simp)
  have l := l.trans_le (mul_le_of_le_one_left (by positivity) (min_le_left 1 k))
  obtain ⟨u, a, b⟩ := (((tendsto_mul_right y⁻¹).eventually (H z X hX)).and ((tendsto_mul_right y'⁻¹).eventually (H z X hX))).exists
  simp only [mul_inv_rev, inv_inv, abs_le, dist_comm (c.A z)] at a b
  linarith [dist_triangle_right (c.A (y * u⁻¹)) (c.A (y' * u⁻¹)) X, c.dist_mul y y' u⁻¹]

theorem ht_pos (z : Z) : 0 < ht (c.A z) :=
  have ⟨_, a, h⟩ := c.le_ht
  (mul_pos a (Z.exp_pos z)).trans_le (h z _ (c.bdl z) (by simpa))

theorem eq_mul {z z' : Z} (h : c.A z = c.A z') (u : Z) : c.A (z * u) = c.A (z' * u) := by rwa [← dist_eq_zero, c.dist_mul, dist_eq_zero]

theorem pos_eq {z z' : Z} (h : c.A z = c.A z') : Z.pos z = Z.pos z' := pos_eq_of_eq c.dist_mul c.ht_le.choose_spec (c.ht_pos 1) h

theorem Faithful.injective [IsMulCommutative Z] {c : Code L π} (f : c.Faithful) : Function.Injective c.A := fun z z' h =>
  div_eq_one.1 <| f _ (by simp [c.pos_eq h]) fun u => by
    rw [mul_comm' u]; simpa [div_eq_mul_inv, mul_assoc] using c.eq_mul h (z'⁻¹ * u)

end Code
end GaussianFoundations

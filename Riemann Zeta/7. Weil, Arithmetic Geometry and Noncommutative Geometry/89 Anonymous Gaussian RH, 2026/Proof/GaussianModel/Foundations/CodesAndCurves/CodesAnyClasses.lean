-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.GeneralCode
import GaussianModel.Foundations.CodesAndCurves.Main

noncomputable section
namespace GaussianFoundations
open Filter Topology Probe RiemannRochFamily
variable {Z : Flow} {L L' : Lin} [World L] [World L']

/-- Construction for codes any classes used in `Cat.Family.isAnyCode`, `Code.toAny`. -/
def Primes.toAny (π : Primes Z) : AnyPrimes Z := ⟨π.P, π.cls, π.pos_pos, (π.exists_window one_pos).imp fun _ h =>
  ⟨h.1, (tendsto_real.eventually h.2).frequently.mono fun t ⟨s, near, l⟩ => ⟨s, fun p m => by simpa using (Z.abs_pos_sub_le ..).trans (near p m), l⟩⟩⟩

/-- In the treatment of codes any classes, `toAny` denotes `{ c with rk_eq := (c.rk_eq · 1), le_ht := c.le_ht }`. -/
def Code.toAny {π : Primes Z} (c : Code L π) : AnyCode L π.toAny := { c with rk_eq := (c.rk_eq · 1), le_ht := c.le_ht }

variable {π : AnyPrimes Z}

theorem AnyPrimes.exists_cell (π : AnyPrimes Z) {δ : ℝ} (d : 0 < δ) : ∃ c > 0, ∀ T, ∃ (u : Z) (s : Finset π.P), T ≤ Z.pos u ∧
    (∀ p ∈ s, T < Z.pos (π.cls p) ∧ dist (π.cls p) u < δ) ∧ c ≤ ∑ p ∈ s, Z.pos (π.cls p) / Z.exp (π.cls p) := by
  classical
  obtain ⟨c, c0, h⟩ := π.mertens
  obtain ⟨q, N, cell⟩ := exists_cells (Z.isCompact_setOf_pos_mem_Icc (-1) 1) d
  have ne : N.Nonempty := ⟨_, (cell 1 (by simp)).1⟩
  refine ⟨c / N.card, by positivity, fun T => ?_⟩
  obtain ⟨t, ⟨s, near, l⟩, far⟩ := (h.and_eventually (eventually_gt_atTop (T + 1))).exists
  have cell p (m : p ∈ s) := cell (π.cls p / Z.real t) (by simpa using abs_le.1 (near p m))
  obtain ⟨u, -, l⟩ := Finset.exists_le_sum_fiber_of_maps_to_of_nsmul_le_sum (fun p m => (cell p m).1) ne (b := c / N.card)
    (le_trans (by rw [nsmul_eq_mul, mul_div_cancel₀ _ (by positivity)]) l)
  obtain ⟨p, m⟩ := Finset.nonempty_of_sum_ne_zero (lt_of_lt_of_le (by positivity) l).ne'
  obtain ⟨m, e⟩ := Finset.mem_filter.1 m
  refine ⟨u * Z.real t, _, by rw [Z.pos_mul, Z.pos_real, ← e]; linarith [(cell p m).2.1.1], fun p m => ?_, l⟩
  obtain ⟨m, e⟩ := Finset.mem_filter.1 m
  exact ⟨by linarith [(abs_le.1 (near p m)).1], by simpa [← dist_div_right (π.cls p) _ (Z.real t), e] using (cell p m).2.2⟩

namespace AnyCode
variable (c : AnyCode L π)

theorem exists_divisors {ε : ℝ} (e : 0 < ε) : ∃ a > 0, ∃ (V : ℕ → L.Div) (u : ℕ → Z), Pairwise (fun m n => V m ⊓ V n = 0) ∧
    ∀ n, 0 ≤ V n ∧ ddeg (V n) = a ∧ n ≤ Z.pos (u n) ∧ ∀ z, distAt (Z.exp z • V n) (c.A z) (c.A (z / u n)) ≤ ε := by
  obtain ⟨δ, d, close⟩ := Metric.uniformContinuous_iff.1 c.uniformContinuous _ (half_pos e)
  obtain ⟨h, h0, con⟩ := c.congruent _ (half_pos e)
  obtain ⟨a, a0, H⟩ := π.exists_cell d
  choose u s far near heavy using H
  obtain ⟨T₀, bad⟩ := ((eventually_cofinite.1 con).image fun p => Z.pos (π.cls p)).bddAbove
  obtain ⟨T, T0, apart⟩ := exists_seq_of_forall_finset_exists (fun T : ℕ => T₀ ≤ T) (fun T T' => T < T' ∧ ∀ p ∈ s T, Z.pos (π.cls p) ≤ T') fun t _ =>
    have far := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    ((far T₀).and (t.eventually_all.2 fun T _ => (eventually_gt_atTop T).and ((s T).eventually_all.2 fun p _ => far _))).exists
  let w p := Z.pos (π.cls p) / Z.exp (π.cls p)
  have w0 p : 0 < w p := div_pos (π.pos_pos p) (Z.exp_pos _)
  have : ∀ T, ∃ k > 0, k ≤ h ∧ k * ∑ p ∈ s T, w p = h * a := fun T =>
    have p := a0.trans_le (heavy T)
    ⟨h * a / _, by positivity, (div_le_iff₀ p).2 (by grw [← heavy T]), div_mul_cancel₀ _ p.ne'⟩
  choose k k0 kh total using this
  have pos T p := mul_pos (k0 T) (w0 p)
  have pos' T p := smul_nonneg (pos T p).le (c.div_nonneg p)
  have deg T : ddeg (∑ p ∈ s T, (k T * w p) • c.div p) = h * a := by simpa [c.divisorDegree_div, Finset.mul_sum] using total T
  refine ⟨h * a, by positivity, fun n => ∑ p ∈ s (T n), (k (T n) * w p) • c.div p, fun n => u (T n), fun m n ne => ?_,
    fun n => ⟨Finset.sum_nonneg fun p _ => pos' _ p, deg _, le_trans (mod_cast StrictMono.le_apply fun m n l => (apart m n l).1) (far _), fun z => ?_⟩⟩
  · refine sum_inf_sum (pos' _) (pos' _) fun p hp q hq => smul_inf_smul (pos ..).le (pos ..).le (c.div_inf ?_)
    rintro rfl
    rcases ne.lt_or_gt with l | l
    exacts [((apart _ _ l).2 p hp).not_gt (near _ p hq).1, ((apart _ _ l).2 p hq).not_gt (near _ p hp).1]
  have z0 := Z.exp_pos z
  refine le_of_mul_le_mul_left (a := ddeg (Z.exp z • ∑ p ∈ s (T n), (k (T n) * w p) • c.div p)) ?_ (by rw [map_smul, deg]; positivity)
  rw [Finset.smul_sum, mul_distAt_sum _ _ (fun p _ => smul_nonneg z0.le (pos' _ p))
    fun p _ q _ ne => smul_inf_smul z0.le z0.le (smul_inf_smul (pos ..).le (pos ..).le (c.div_inf ne)), map_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun p m => (lenDist_le_add (smul_nonneg z0.le (pos' _ p)) _ (c.A (z / π.cls p)) _).trans ?_
  rw [lenDist, ← mul_add, ← add_halves ε]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ (close (by simpa using (near _ p m).2)).le) (divisor_degree_nonneg (smul_nonneg z0.le (pos' _ p)))
  have con := not_not.1 (fun no => (bad ⟨p, no, rfl⟩).not_gt ((T0 n).trans_lt (near _ p m).1)) (z / π.cls p)
  rw [div_mul_cancel] at con
  rw [smul_smul]
  refine (distAt_smul_mono _ _ (c.div_nonneg p) (mul_pos z0 (pos ..)) ?_).trans con
  have := w0 p
  grw [kh]; exact le_of_eq (by simp [w, div_eq_mul_inv]; ring)

end AnyCode

/-- Conditions for codes any classes with fields `ht_le`, `rk_eq`, `dist_le`, `le_ht`. See `Probe.Like.derived`. -/
structure Probe.Like (A₀ : Z → L.Sub Unit) (C a : ℝ) (A : Z → L'.Sub Unit) : Prop where
  ht_le (z) : Bdl (A z) ∧ ht (A z) ≤ C * Z.exp z
  rk_eq (z) : rk (A z) = rk (A₀ 1)
  dist_le {z z' ε} : (∀ u, dist (A₀ (z * u)) (A₀ (z' * u)) ≤ ε) → dist (A z) (A z') ≤ ε
  le_ht (z X) : Bdl X → (a - dist X (A z)) * Z.exp z ≤ ht X

namespace Probe.Like
variable {A₀ : Z → L.Sub Unit} {A : Z → L'.Sub Unit} {C a : ℝ} {F G : Family Z}

theorem derived (h : Like A₀ C a F.A) (d : F.Derived G) : Like A₀ C a G.A := by
  induction d with
  | refl => exact h
  | limit G H ξ Λ _ t ih =>
    refine ⟨fun z => (t z).ht_le (.of_forall fun n => ((ih n).ht_le _).imp_right fun l => ?_),
      fun z => tendsto_nhds_unique (t z).tendsto_rk (by simp [(ih _).rk_eq]),
      fun l => le_of_tendsto' ((t _).tendsto_dist (t _)) fun n => (ih n).dist_le (by simp [mul_assoc, l]), fun z Y b => ?_⟩
    · simpa [div_le_iff₀ (Λ.pos n), mul_assoc] using l
    obtain ⟨X, x⟩ := Λ.exists_best b
    exact le_of_tendsto_of_tendsto' (((x.lim.tendsto_dist (t z)).const_sub a).mul_const _) x.tendsto_ht fun n => by
      simpa [le_div_iff₀ (Λ.pos n), mul_assoc] using (ih n).le_ht (z * Z.real (ξ n)) _ (x.bdl n)
  | extension G H φ _ k e ih =>
    rw [← funext e]
    refine ⟨fun z => by simpa only [φ.bdl_iff, φ.ht_eq (ih.ht_le z).1] using ih.ht_le z, by simpa using ih.rk_eq, fun l => by simpa using ih.dist_le l,
      fun z X b => ?_⟩
    have bound {K : Lin} [World K] (Y : K.Sub Unit) : Limit.Bound (fun _ => 0) 0 (Z.exp z) Y Y (-a * Z.exp z) ↔
        ∀ X, Bdl X → (a - dist X Y) * Z.exp z ≤ ht X := forall₂_congr fun X _ => by
      rw [deg, Degrees.vol_zero, ← dist_eq_excess_add_excess]; constructor <;> intro <;> linarith
    exact (bound _).1 (by simpa only [map_zero] using k.keeps (Z.exp_pos z).le ((bound _).2 (ih.le_ht z))) X b

theorem uniformContinuous (h : Like A₀ C a A) (u : UniformContinuous A₀) : UniformContinuous A :=
  Metric.uniformContinuous_iff.2 fun ε e => (Metric.uniformContinuous_iff.1 u _ (half_pos e)).imp fun δ d =>
    ⟨d.1, fun z z' l => (h.dist_le fun u => (d.2 (by simpa)).le).trans_lt (half_lt_self e)⟩

theorem exists_le_ht (h : Like A₀ C a A) (p : 0 < a) : ∃ a > 0, ∀ z X, Bdl X → dist X (A z) < a → a * Z.exp z ≤ ht X :=
  ⟨a / 2, half_pos p, fun z X b l => le_trans (mul_le_mul_of_nonneg_right (by linarith) (Z.exp_pos z).le) (h.le_ht z X b)⟩

end Probe.Like

theorem RiemannRochFamily.Family.Derived.copies {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L.Sub Unit} {A'}
    (t : ∀ z, Λ.To (fun _ => A z) (A' z)) : Family.Derived ⟨L, A⟩ ⟨L', A'⟩ := by
  revert Λ
  rw [← Real.exp_zero]
  exact fun Λ t => .limit (fun _ => ⟨L, A⟩) _ 0 Λ (fun _ => .refl) (by simpa)

namespace AnyCode
variable (c : AnyCode L π)

theorem exists_like : ∃ C, ∃ a > 0, Like c.A C a c.A := by
  obtain ⟨C, hC⟩ := c.ht_le
  obtain ⟨a, a0, ha⟩ := c.le_ht
  refine ⟨C, a, a0, fun z => ⟨c.bdl z, hC z⟩, c.rk_eq, fun h => by simpa using h 1, fun z X b => ?_⟩
  have := Z.exp_pos z
  rcases lt_or_ge (dist X (c.A z)) a with l | l
  · nlinarith [ha z X b l, dist_nonneg (x := X) (y := c.A z)]
  · nlinarith [ht_nonneg b]

theorem derived {G : Family Z} (d : Family.Derived ⟨L, c.A⟩ G) : ∃ c' : AnyCode G.L π, c'.A = G.A := by
  obtain ⟨C, a, a0, h⟩ := c.exists_like
  have h := Like.derived (F := ⟨L, c.A⟩) h d
  obtain ⟨D, key⟩ := (PrimeDivisors.InheritsDistanceBounds.derived (D := c.toPrimeDivisors) (F := ⟨L, c.A⟩) .self d).congruent π.pos_pos
  exact ⟨⟨D, G.A, (h.ht_le · |>.1), by simp [h.rk_eq], h.uniformContinuous c.uniformContinuous, ⟨C, (h.ht_le · |>.2)⟩,
    fun ε e => (c.congruent ε e).imp fun h H => ⟨H.1, H.2.mono fun p => key H.1⟩, h.exists_le_ht a0⟩, rfl⟩

variable {𝒰 : Ultrafilter ℕ} (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A : Z → L'.Sub Unit} (t : ∀ z, Λ.To (fun _ => c.A z) (A z))

theorem on_limit {S : Set Site} (s : S.Countable) {X : ℕ → L.Sub Unit} {Y} (t : Λ.To X Y) (o : ∀ n, On S (X n)) : On S Y :=
  (on_iff s).2 fun g hg => ((Λ.to_perm g t).congr (.of_forall fun n => On.fixed (o n) hg)).unique t

include t

theorem congruences {S : Set Site} (s : S.Countable) (o : ∀ z, On S (c.A z)) : Congruences S A := fun ε e => by
  obtain ⟨a, a0, V, u, apart, H⟩ := c.exists_divisors e
  choose V0 deg far con using H
  obtain ⟨C, hC⟩ := c.ht_le
  choose V' term pos deg' using fun i => Λ.exists_div_of_tendsto (V := fun n => V (Nat.pair i n)) (C := a) (fun _ => V0 _) (by simp [deg])
  have low i z : Tendsto (fun n => C * Z.exp (z / u (Nat.pair i n))) 𝒰 (𝓝 0) := by
    have : Tendsto (fun n => Z.pos (u (Nat.pair i n))) 𝒰 atTop :=
      tendsto_atTop_mono (fun n => le_trans (mod_cast Nat.right_le_pair i n) (far _)) (tendsto_natCast_atTop_atTop.mono_left Λ.le_atTop)
    simpa [div_eq_mul_inv] using! ((Real.tendsto_exp_atTop.comp this).inv_tendsto_atTop.const_mul (Z.exp z)).const_mul C
  choose Y y using fun i z => Λ.exists_lim (X := fun n => c.A (z / u (Nat.pair i n))) <| .of_ht_le (C := 1) <|
    ((low i z).eventually_le_const one_pos).mono fun n l => ⟨c.bdl _, by simpa using (hC _).trans l⟩
  refine ⟨a, a0, fun n => ⟨(V' ·), (Y ·), fun i j ne => Λ.div_ext fun n => ?_, fun i => ⟨pos _, (deg' _).ge, fun z => ⟨?_, ?_, ?_, ?_⟩⟩⟩⟩
  · simpa [term] using apart (by simpa [Fin.val_inj])
  · exact neutral_iff_le.2 ((y i z).ht_le_of_tendsto (.of_forall fun n => ⟨c.bdl _, by simpa using hC _⟩) (low i z))
  · exact on_limit Λ s (y i z) fun _ => o _
  · exact tendsto_nhds_unique (y i z).tendsto_rk ((t z).tendsto_rk.congr fun n => (c.rk_eq _).trans (c.rk_eq _).symm)
  · exact le_of_tendsto' ((t z).tendsto_distAt (y i z) (by simp [deg', a0.ne', (Z.exp_pos z).ne'])) fun n => by simpa [term] using con _ z

theorem linear : Family.Linear ⟨L', A⟩ := by
  obtain ⟨c', rfl⟩ : ∃ c' : AnyCode L' π, c'.A = A := c.derived (.copies Λ t)
  obtain ⟨S, s, o⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  have o' z := on_limit Λ s (t z) fun _ => o z
  have r1 : rk (c'.A 1) < 1 := not_le.1 fun l => by
    obtain ⟨a, p, H⟩ := c'.le_ht
    exact p.not_ge (by simpa using H 1 ⊤ Bdl.top (by rwa [eq_of_le_of_rk_le (a := c'.A 1) le_top (by simpa), dist_self]))
  refine ⟨c'.bdl, c'.rk_eq, c'.uniformContinuous, c'.ht_le, c'.le_ht, S, s, o', fun δ d => ?_⟩
  obtain ⟨C, -, H⟩ := (c.congruences Λ t s o).exists_neutral o' c'.bdl c'.ht_le.choose_spec c'.rk_eq r1 d
  exact ⟨C, fun s g z ξ R hg hξ hR hz => (H s g z ξ R hg hξ hR hz).imp fun _ h => ⟨h.1, h.2.2⟩⟩

end AnyCode
end GaussianFoundations

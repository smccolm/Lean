-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.RichnessLimit
import GaussianModel.Foundations.CodesAndCurves.Translation

noncomputable section
namespace GaussianFoundations
open Filter Topology Set Probe
variable {Z : Flow} {L L' : Lin} [World L] [World L'] {K : Set Z} {α : Type} {π : Primes Z}

namespace Probe
section
open scoped Classical
variable (s : Finset α) {V : α → L.Div} {σ : α → Z} (p : ∀ a, 0 ≤ V a) (d : Pairwise fun a b => V a ⊓ V b = 0) (hσ : ∀ a ∈ s, σ a ∈ K)
  (e : ∑ a ∈ s, ddeg (V a) = 1)

/-- Construction for rich codes used in `Probe.Window.finite_univ`, `Probe.Window.finite_crosses`. -/
def Window.finite : Window L K where
  part S := ∑ a ∈ s with σ a ∈ S, V a
  nonneg _ := Finset.sum_nonneg fun a _ => p a
  union {S T} h := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by by_cases m : σ a ∈ S <;> simp [m, h.notMem_of_mem_left]
  inf h := sum_inf_sum p p fun a ha b hb => d fun e => h.notMem_of_mem_left (Finset.mem_filter.1 ha).2 (e ▸ (Finset.mem_filter.1 hb).2)
  compl := Finset.sum_eq_zero fun a h => by simp at h; grind
  divisorDegree_part_univ := by simpa

theorem Window.finite_univ : (finite s p d hσ e).part univ = ∑ a ∈ s, V a := by simp [finite]

theorem Window.finite_crosses {t ε : ℝ} (t0 : 0 ≤ t) {X : L.Sub Unit} {Y : Z → L.Sub Unit}
    (h : ∑ a ∈ s, lenDist (t • V a) X (Y (σ a)) ≤ t * ε) : (finite s p d hσ e).Crosses t X Y ε := by
  intro q u r hr
  have p' a := smul_nonneg t0 (p a)
  have one τ : lenDist (t • (finite s p d hσ e).part (q ⁻¹' {τ})) X (Y τ) ≤
      ∑ a ∈ s with q (σ a) = τ, lenDist (t • V a) X (Y (σ a)) + t * r * ddeg ((finite s p d hσ e).part (q ⁻¹' {τ})) := by
    simp only [finite, mem_preimage, mem_singleton_iff]
    rw [Finset.smul_sum, lenDist, mul_distAt_sum _ _ (fun a _ => p' a) fun a _ b _ n => smul_inf_smul t0 t0 (d n), map_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => (lenDist_le_add (p' a) X (Y (σ a)) (Y τ)).trans ?_
    obtain ⟨m, rfl⟩ := Finset.mem_filter.1 ha
    have := mul_le_mul_of_nonneg_left (hr _ (hσ a m)) (divisor_degree_nonneg (p' a))
    simp only [map_smul, smul_eq_mul] at this ⊢; linarith
  refine (Finset.sum_le_sum fun τ _ => one τ).trans ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← map_sum, sum_cells]
  have := Finset.sum_fiberwise_le_sum_of_sum_fiber_nonneg (s := s) (t := u) (g := fun a => q (σ a))
    fun _ _ => Finset.sum_nonneg fun a _ => lenDist_nonneg (p' a) X (Y (σ a))
  rw [mul_add, mul_assoc]; exact add_le_add (le_trans (by convert this) h) le_rfl

end

/-- Structure for rich codes with fields `J`, `disjoint`, `crosses`. See `Probe.Windows.rich`. -/
structure Windows (b : Bounds Z) (A : Z → L.Sub Unit) where
  /-- Field of `Windows` with values in `ℝ → Window L b.offsets`. -/
  J : ℝ → Window L b.offsets
  disjoint : ∃ R, ∀ᶠ P in atTop, ∀ P' ≥ P + R, ddeg ((J P).part univ ⊓ (J P').part univ) = 0
  crosses : ∀ ε > 0, ∀ z, ∀ η > ε, ∀ᶠ P in atTop, (J P).Crosses (b.depth ε * Z.exp z) (A z) (fun σ => A (z * σ * Z.real (-P))) η

theorem Windows.rich {b : Bounds Z} {A : Z → L.Sub Unit} (W : Windows b A) (f : b.Fits b.height A) {𝒰 : Ultrafilter ℕ}
    (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun _ => 1) L') {A' : Z → L'.Sub Unit} (H : ∀ z, Λ.To (fun _ => A z) (A' z)) : Rich b Neutral A' := by
  have far {t : ℝ} (h : 0 < t) : Tendsto (fun n : ℕ => t * n) 𝒰 atTop := (tendsto_natCast_atTop_atTop.const_mul_atTop h).mono_left Λ.le_atTop
  choose p hY hJ using fun i : ℝ => exists_limit Λ (b := b) (A := fun _ => A) H (Y := fun n z => A (z * Z.real (-(i.exp * n))))
    (C := fun n => b.height * Real.exp (-(i.exp * n))) (fun n => by simpa using f.translate (Z.real (-(i.exp * n))))
    (by simpa using (Real.tendsto_exp_neg_atTop_nhds_zero.comp (far i.exp_pos)).const_mul b.height) (fun n => W.J (i.exp * n))
    fun ε e z η l => by simpa using (far i.exp_pos).eventually (W.crosses ε e z η l)
  obtain ⟨R, hR⟩ := W.disjoint
  refine ⟨b.fits_limit Λ (A := fun _ => A) (by simpa) H, p, fun i => (p i).fits.neutral, Window.separate_limit Λ hJ fun i j e => ?_⟩
  wlog l : i < j generalizing i j
  · simpa only [inf_comm] using this j i e.symm (e.symm.lt_of_le (not_lt.1 l))
  filter_upwards [(far i.exp_pos).eventually hR, (far (sub_pos.2 (Real.exp_lt_exp.2 l))).eventually_ge_atTop R] with n h l
  exact h _ (by linarith)

end Probe

namespace Code
variable (c : Code L π)

theorem exists_shape : ∃ (b : Shape Z) (C : ℝ), b.Fits C c.A := by
  obtain ⟨S, hS, on⟩ := exists_on_of_continuous c.uniformContinuous.continuous
  obtain ⟨C, hC⟩ := c.ht_le
  exact ⟨⟨S, hS, rk (c.A 1), fun z => dist (c.A z) (c.A 1), tendsto_iff_dist_tendsto_zero.1 (c.uniformContinuous.continuous.tendsto 1)⟩, C, on,
    fun z => c.rk_eq z 1, fun z z' => by simpa using c.dist_mul (z / z') 1 z', c.bdl, hC⟩

theorem exists_depth : ∃ h : ℝ → ℝ, (c.Lipschitz → ∃ C > 0, ∀ ε, h ε = ε / C) ∧ ∀ ε > 0, 0 < h ε ∧ ∀ᶠ p in cofinite, ∀ z,
    distAt ((h ε * Z.exp z * Z.pos (π.cls p)) • c.div p) (c.A (z * π.cls p)) (c.A z) ≤ ε := by
  by_cases l : c.Lipschitz
  · obtain ⟨C, hC⟩ := l
    refine ⟨(· / max C 1), fun _ => ⟨max C 1, by positivity, fun _ => rfl⟩, fun ε e => ⟨by positivity, ?_⟩⟩
    filter_upwards [hC (ε / max C 1) (by positivity)] with p h z
    refine le_trans (by simpa using h z 1 le_rfl) (?_ : C * (ε / max C 1) ≤ ε)
    rw [mul_div, div_le_iff₀' (by positivity)]; gcongr; simp
  · choose! h H using c.congruent
    exact ⟨h, (absurd · l), H⟩

theorem exists_windows : ∃ b : Bounds Z, b.Fits b.height c.A ∧ (c.Lipschitz → b.Lipschitz) ∧ Nonempty (Windows b c.A) := by
  obtain ⟨b, C, f⟩ := c.exists_shape
  obtain ⟨h, lip, H⟩ := c.exists_depth
  obtain ⟨a, a0, ha⟩ := π.exists_window one_pos
  obtain ⟨P₀, hP⟩ := eventually_atTop.1 (tendsto_real.eventually ha)
  choose s near heavy using fun P => hP (max P P₀) (le_max_right ..)
  let T P := ∑ p ∈ s P, π.weight p
  have T0 P : 0 < T P := a0.trans_le (heavy P)
  have w P p : 0 < π.weight p / T P := div_pos (π.weight_pos p) (T0 P)
  have pos P p := smul_nonneg (w P p).le (c.div_nonneg p)
  have one P : ∑ p ∈ s P, ddeg ((π.weight p / T P) • c.div p) = 1 := by
    simp only [map_smul, c.divisorDegree_div, smul_eq_mul, mul_one, ← Finset.sum_div]; exact div_self (T0 P).ne'
  let J P : Window L (Metric.closedBall (1 : Z) 1) := .finite (s P) (σ := fun p => (π.cls p)⁻¹ * Z.real (max P P₀)) (pos P)
    (fun p q n => smul_inf_smul (w P p).le (w P q).le (c.div_inf n))
    (fun p m => by rw [Metric.mem_closedBall', ← dist_mul_left (π.cls p)]; simpa using near P p m) (one P)
  refine ⟨⟨b, C, _, isCompact_closedBall 1 1, (h · * a), fun e => mul_pos (H _ e).1 a0⟩, f, fun l => ?_, ⟨J, ⟨3, ?_⟩, fun ε e z η l => ?_⟩⟩
  · obtain ⟨C, C0, e⟩ := lip l
    exact ⟨C / a, by positivity, fun ε => by simp only [e]; field_simp⟩
  · filter_upwards [eventually_ge_atTop P₀] with P l P' l'
    have e P : (J P).part univ = ∑ p ∈ s P, (π.weight p / T P) • c.div p := Window.finite_univ ..
    rw [e, e, sum_inf_sum (pos P) (pos P'), map_zero]
    refine fun p hp q hq => smul_inf_smul (w ..).le (w ..).le (c.div_inf ?_)
    rintro rfl
    have := (dist_triangle_left _ _ _).trans (add_le_add (near P' p hq) (near P p hp))
    rw [Z.dist_real, max_eq_left l, max_eq_left (by linarith), abs_le] at this; linarith
  · have := Z.exp_pos z
    have := (H ε e).1
    filter_upwards [eventually_ge_atTop P₀, tendsto_real.eventually (π.eventually_large (H ε e).2 1)] with P hP large
    refine Window.finite_crosses _ _ _ _ _ (by positivity) ?_
    refine (Finset.sum_le_sum (g := fun p => ddeg ((h ε * a * Z.exp z) • (π.weight p / T P) • c.div p) * η) fun p hp => ?_).trans ?_
    · refine mul_le_mul_of_nonneg_left ?_ (divisor_degree_nonneg (smul_nonneg (by positivity) (pos P p)))
      have k := ((distAt_div _ c.A _ p z).trans_le (large p (by simpa [hP] using near P p hp) _)).trans l.le
      rw [smul_smul, show z * ((π.cls p)⁻¹ * Z.real (max P P₀)) * Z.real (-P) = z / π.cls p by simp [hP, Z.real_neg, mul_assoc, div_eq_mul_inv]]
      refine (distAt_smul_mono _ _ (c.div_nonneg p) (mul_pos (by positivity) (w P p)) ?_).trans k
      have := π.weight_pos p
      have := T0 P
      field_simp; exact heavy P
    · simp only [map_smul ddeg (h ε * a * Z.exp z), smul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum, one, mul_one, le_rfl]

end Code
end GaussianFoundations

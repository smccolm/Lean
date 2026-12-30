-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Real

variable {E E' : Type*} [NormedAddCommGroup E] [NormedAddCommGroup E'] {f g : E → ℂ}

/-- Conditions for rapid decay with fields `continuous`, `bound`. See `HeckeCharacters₂.Fast.mul`. -/
structure Fast (f : E → ℂ) : Prop where
  continuous : Continuous f
  bound (A : ℝ) : ∃ C, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖)

namespace Fast

theorem of_large (c : Continuous f) (A₀ : ℝ) (h : ∀ A ≥ A₀, ∃ C, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖)) : Fast f :=
  ⟨c, fun A => by
    obtain ⟨C, k⟩ := h (max A A₀) (le_max_right ..)
    exact ⟨|C|, fun x => (k x).trans (by gcongr; exacts [le_abs_self _, le_max_left ..])⟩⟩

theorem bound' (h : Fast f) (A : ℝ) : ∃ C ≥ 0, ∀ x, ‖f x‖ ≤ C * exp (-A * ‖x‖) := by
  obtain ⟨C, k⟩ := h.bound A
  exact ⟨|C|, abs_nonneg _, fun x => (k x).trans (by gcongr; exact le_abs_self _)⟩

theorem mul (h : Fast f) (c : Continuous g) {B D : ℝ} (b : ∀ x, ‖g x‖ ≤ B * exp (D * ‖x‖)) :
    Fast fun x => g x * f x :=
  ⟨c.mul h.1, fun A => by
    obtain ⟨C, k⟩ := h.bound (A + D)
    refine ⟨B * C, fun x => (norm_mul_le_of_le (b x) (k x)).trans_eq ?_⟩
    rw [mul_mul_mul_comm, ← exp_add]; ring_nf⟩

theorem const_mul (h : Fast f) (c : ℂ) : Fast fun x => c * f x := h.mul continuous_const (B := ‖c‖) (D := 0) (by simp)

theorem comp (h : Fast f) {e : E' → E} (c : Continuous e) {a b : ℝ} (le : ∀ x, ‖x‖ ≤ a * ‖e x‖ + b) :
    Fast fun x => f (e x) :=
  of_large (h.1.comp c) 0 fun A hA => by
    obtain ⟨C, hC, k⟩ := h.bound' (A * a)
    refine ⟨C * exp (A * b), fun x => (k _).trans ?_⟩
    rw [mul_assoc C, ← exp_add]; gcongr C * exp ?_
    nlinarith [le x]

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exp_mul (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) : Fast fun x => Complex.exp (ℓ x) * f x :=
  h.mul ℓ.continuous_of_finiteDimensional.cexp (B := 1) (D := ‖ℓ.toContinuousLinearMap‖) fun x => by
    rw [one_mul]; exact (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.2 (ℓ.toContinuousLinearMap.le_opNorm x))

theorem lin_mul (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) : Fast fun x => ℓ x * f x :=
  h.mul ℓ.continuous_of_finiteDimensional (B := 1) (D := ‖ℓ.toContinuousLinearMap‖) fun x =>
    (ℓ.toContinuousLinearMap.le_opNorm x).trans (by linarith [add_one_le_exp (‖ℓ.toContinuousLinearMap‖ * ‖x‖)])

theorem comp_linear (h : Fast f) {e : E →ₗ[ℝ] E} (i : Function.Injective e) : Fast fun x => f (e x) := by
  obtain ⟨K, -, k⟩ := e.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 i)
  exact h.comp e.continuous_of_finiteDimensional (a := K) (b := 0) fun x => by simpa using k.le_mul_dist x 0

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

theorem integrable (h : Fast f) : Integrable f μ := by
  obtain ⟨C, hC, k⟩ := h.bound' (Module.finrank ℝ E + 1)
  refine ((integrable_one_add_norm (μ := μ) (lt_add_one _)).const_mul C).mono' h.1.aestronglyMeasurable
    (.of_forall fun x => (k x).trans ?_)
  rw [mul_comm _ ‖x‖, Real.exp_mul]; gcongr C * ?_
  exact rpow_le_rpow_of_nonpos (by positivity) (by linarith [add_one_le_exp ‖x‖]) (neg_nonpos.2 (by positivity))

theorem hasDerivAt (h : Fast f) (ℓ : E →ₗ[ℝ] ℂ) (s : Set E) (u : ℂ) :
    HasDerivAt (fun u => ∫ x in s, Complex.exp (u * ℓ x) * f x ∂μ)
      (∫ x in s, Complex.exp (u * ℓ x) * (ℓ x * f x) ∂μ) u := by
  have b : Fast fun x => (exp ((‖u‖ + 1) * ‖ℓ.toContinuousLinearMap‖ * ‖x‖) : ℝ) * (ℓ x * f x) :=
    (h.lin_mul ℓ).mul (by fun_prop) (B := 1) (D := (‖u‖ + 1) * ‖ℓ.toContinuousLinearMap‖) fun x => by
      rw [Complex.norm_real, norm_of_nonneg (exp_pos _).le, one_mul]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun u x => Complex.exp (u * ℓ x) * (ℓ x * f x))
    (Metric.closedBall_mem_nhds u one_pos) (.of_forall fun v => (h.exp_mul (v • ℓ)).1.aestronglyMeasurable)
    (h.exp_mul (u • ℓ)).integrable.restrict ((h.lin_mul ℓ).exp_mul (u • ℓ)).1.aestronglyMeasurable
    (.of_forall fun x v hv => ?_) (b.integrable (μ := μ)).norm.restrict (.of_forall fun x v _ => ?_)).2
  · rw [norm_mul, norm_mul _ (ℓ x * f x), Complex.norm_real, norm_of_nonneg (exp_pos _).le, mul_assoc]; gcongr
    exact (Complex.norm_exp_le_exp_norm _).trans
      (exp_le_exp.2 (norm_mul_le_of_le (norm_le_of_mem_closedBall hv) (ℓ.toContinuousLinearMap.le_opNorm x)))
  · simpa [mul_assoc] using (hasDerivAt_mul_const (x := v) (ℓ x)).cexp.mul_const (f x)

end Fast

variable {Λ : Type*} [Countable Λ] [MeasurableSpace E] [BorelSpace E] {e : Λ → E} {D D' : Set E}

/-- Conditions for rapid decay with fields `measurable`, `unique`. See `HeckeCharacters₂.Tiles.hasSum`. -/
structure Tiles (e : Λ → E) (D : Set E) : Prop where
  measurable : MeasurableSet D
  unique (x) : ∃! n, x - e n ∈ D

variable {μ : Measure E} [μ.IsAddRightInvariant] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem Tiles.hasSum (h : Tiles e D) {g : E → V} (i : Integrable g μ) :
    HasSum (fun n => ∫ x in D, g (x + e n) ∂μ) (∫ x, g x ∂μ) := by
  have := hasSum_integral_iUnion (s := fun n => (· - e n) ⁻¹' D) (fun n => measurable_sub_const _ h.1)
    (fun n m k => Set.disjoint_left.2 fun x a b => k ((h.2 x).unique a b)) i.integrableOn
  rw [(Set.iUnion_eq_univ_iff (f := fun n => (· - e n) ⁻¹' D)).2 fun x => (h.2 x).exists, Measure.restrict_univ] at this
  refine this.congr_fun fun n => ?_
  rw [← (measurePreserving_add_right μ (e n)).setIntegral_preimage_emb (measurableEmbedding_addRight _) g]
  simp [Set.preimage_preimage]

theorem Tiles.integral_tsum (h : Tiles e D) (i : Integrable g μ) : ∫ x in D, ∑' n, g (x + e n) ∂μ = ∫ x, g x ∂μ :=
  (hasSum_integral_of_summable_integral_norm (fun n => (i.comp_add_right (e n)).restrict)
    (h.hasSum i.norm).summable).unique (h.hasSum i)

end GaussianFoundations.HeckeCharacters₂

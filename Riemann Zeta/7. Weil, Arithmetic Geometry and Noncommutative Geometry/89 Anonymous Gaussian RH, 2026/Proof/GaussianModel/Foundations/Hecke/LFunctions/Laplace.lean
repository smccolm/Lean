-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.RapidDecay

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Complex ComplexConjugate Set

/-- `∫ y : ℝ, exp (s * y) * f y`, as used in `HeckeCharacters₂.lap_add`, `HeckeCharacters₂.hasSum_lap`. -/
def lap (f : ℝ → ℂ) (s : ℂ) : ℂ := ∫ y : ℝ, exp (s * y) * f y

/-- Conditions for laplace with fields `continuous`, `bound`. See `HeckeCharacters₂.riemann`. -/
structure Decays (f : ℝ → ℂ) (σ : ℝ) : Prop where
  continuous : Continuous f
  bound : ∃ C, ∀ y, ‖f y‖ ≤ C * Real.exp (-σ * y)

variable {f : ℝ → ℂ} {σ : ℝ} {s : ℂ}

theorem Fast.exp_mul' (h : Fast f) (s : ℂ) : Fast fun y : ℝ => exp (s * y) * f y := h.exp_mul (s • ofRealCLM.toLinearMap)

theorem Fast.decays (h : Fast f) (σ : ℝ) : Decays f σ := by
  obtain ⟨C, _, k⟩ := h.bound' |σ|
  exact ⟨h.1, C, fun y => (k y).trans (by gcongr C * Real.exp ?_; simpa using le_abs_self (σ * y))⟩

theorem Decays.add (h : Decays f σ) (c : ℝ) : Decays (fun y => f (y + c)) σ := by
  obtain ⟨_, C, k⟩ := h
  exact ⟨by fun_prop, C * Real.exp (-σ * c), fun y => (k _).trans_eq (by rw [mul_add, Real.exp_add]; ring)⟩

theorem lap_add (c : ℝ) : lap (fun y => f (y + c)) s = exp (-s * c) * lap f s := by
  rw [lap, lap, ← integral_add_right_eq_self (fun y : ℝ => exp (s * y) * f y) c, ← integral_const_mul]
  congr; ext y; rw [← mul_assoc, ← exp_add]; push_cast; ring_nf

section
variable {ι : Type*} {a : ι → ℂ} {l : ι → ℝ} (h : Decays f σ) (sum : Summable fun i => ‖a i‖ * Real.exp (-σ * l i))
include h

theorem Decays.term_le : ∃ C, ∀ y i, ‖a i * f (y + l i)‖ ≤ C * Real.exp (-σ * y) * (‖a i‖ * Real.exp (-σ * l i)) :=
  h.2.imp fun C k y i => (norm_mul_le_of_le le_rfl (k _)).trans_eq (by rw [mul_add, Real.exp_add]; ring)

include sum

theorem Decays.summable (y) : Summable fun i => a i * f (y + l i) :=
  have ⟨_, k⟩ := h.term_le (a := a) (l := l); (sum.mul_left _).of_norm_bounded (k y)

theorem Decays.tsum : Decays (fun y => ∑' i, a i * f (y + l i)) σ := by
  obtain ⟨C, k⟩ := h.term_le (a := a) (l := l)
  have := h.1
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, C * ∑' i, ‖a i‖ * Real.exp (-σ * l i),
    fun y => (tsum_of_norm_bounded (sum.hasSum.mul_left _) (k y)).trans_eq (by ring)⟩
  have c : ContinuousAt (fun y => C * Real.exp (-σ * y)) y := by fun_prop
  refine ContinuousOn.continuousAt ?_ (c.eventually_le_const (lt_add_one _))
  exact continuousOn_tsum (fun i => by fun_prop) (sum.mul_left _) fun i z m =>
    (k z i).trans (mul_le_mul_of_nonneg_right m (by positivity))

end

theorem hasSum_lap {ι : Type*} [Countable ι] {a : ι → ℂ} {l : ι → ℝ} (h : Integrable fun y : ℝ => exp (s * y) * f y)
    (sum : Summable fun i => a i * exp (-s * l i)) :
    lap (fun y => ∑' i, a i * f (y + l i)) s = (∑' i, a i * exp (-s * l i)) * lap f s := by
  have := integral_tsum_of_summable_integral_norm (fun i => (h.comp_add_right (l i)).const_mul (a i * exp (-s * l i)))
    ((sum.norm.mul_right (∫ y : ℝ, ‖exp (s * y) * f y‖)).congr fun i => by
      rw [← integral_add_right_eq_self _ (l i), ← integral_const_mul]; simp only [norm_mul])
  simp only [integral_const_mul, integral_add_right_eq_self fun y : ℝ => exp (s * y) * f y, tsum_mul_right] at this
  refine .trans ?_ this.symm
  simp only [lap, ← tsum_mul_left]
  congr; ext y; congr; ext i
  rw [ofReal_add, mul_add, exp_add, neg_mul, exp_neg]; field_simp

theorem riemann {ε c : ℂ} (h : ∀ σ > 1, Decays f σ) (law : ∀ y : ℝ, c + f (-y) = ε * exp y * conj (c + f y)) :
    ∃ M : ℂ → ℂ, Differentiable ℂ M ∧ (∀ b, ∃ C, ∀ s, s.re ≤ b → ‖M s‖ ≤ C) ∧
      ∀ s, 1 < s.re → lap f s = M s + ε * conj (M (1 - conj s)) + ε * conj c / (s - 1) - c / s := by
  have F : Fast fun y : ℝ => f |y| := .of_large ((h 2 one_lt_two).1.comp continuous_abs) 2 fun A hA =>
    (h A (by linarith)).2.imp fun C k y => k _
  refine ⟨fun s => ∫ y in Ioi (0 : ℝ), exp (s * y) * f |y|, fun s => (F.hasDerivAt ofRealCLM.toLinearMap _ s).differentiableAt,
    fun b => ⟨_, fun s le => norm_integral_le_of_norm_le (F.exp_mul' b).integrable.norm.restrict ?_⟩, fun s hs => ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
    simp only [norm_mul, norm_exp, re_mul_ofReal, ofReal_re]; gcongr
  have i (s) : IntegrableOn (fun y : ℝ => exp (s * y) * f |y|) (Ioi 0) := (F.exp_mul' s).integrable.restrict
  have i₁ := ((conjCLE.toContinuousLinearMap.integrable_comp (i (1 - conj s))).const_mul ε)
  have i₂ := (integrableOn_exp_mul_complex_Ioi (a := 1 - s) (by simpa) 0).const_mul (ε * conj c)
  have i₃ := (integrableOn_exp_mul_complex_Ioi (a := -s) (by simp; linarith) 0).const_mul c
  have r : EqOn (fun y : ℝ => exp (s * y) * f |y|) (fun y => exp (s * y) * f y) (Ioi 0) := fun y (h : 0 < y) => by
    simp only [abs_of_pos h]
  have l : EqOn (fun y : ℝ => ε * conj (exp ((1 - conj s) * y) * f |y|) + ε * conj c * exp ((1 - s) * y) - c * exp (-s * y))
      (fun y => exp (s * (-y : ℝ)) * f (-y)) (Ioi 0) := fun y (h : 0 < y) => by
    simp [abs_of_pos h, eq_sub_of_add_eq' (law y), ← exp_conj, sub_mul, exp_sub, exp_neg]; ring
  have il : IntegrableOn (fun y : ℝ => exp (s * y) * f y) (Iic 0) := by
    have := IntegrableOn.congr_fun ((i₁.add i₂).sub i₃) l measurableSet_Ioi
    rw [integrableOn_Iic_iff_integrableOn_Iio]; simpa using this.comp_neg
  have := integral_comp_neg_Ioi 0 fun y : ℝ => exp (s * y) * f y
  rw [neg_zero, ← setIntegral_congr_fun measurableSet_Ioi l] at this
  rw [lap, ← intervalIntegral.integral_Iic_add_Ioi il ((i s).congr_fun r measurableSet_Ioi), ← this,
    ← setIntegral_congr_fun measurableSet_Ioi r, integral_sub (by exact i₁.add i₂) i₃, integral_add (by exact i₁) i₂]
  simp only [integral_const_mul, integral_conj]
  rw [integral_exp_mul_complex_Ioi (by simpa), integral_exp_mul_complex_Ioi (by simp; linarith), ← neg_sub s 1]
  simp only [ofReal_zero, mul_zero, exp_zero, neg_div_neg_eq]; ring

end GaussianFoundations.HeckeCharacters₂

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Theta
import GaussianModel.Foundations.Hecke.LFunctions.Laplace

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Units dirichletUnitTheorem Complex MeasureTheory HeckeCharacters₂
open scoped Classical Real

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ}

/-- `if e : v = w₀ then y - ∑ w, h w else h ⟨v, e⟩`, as used in `Statement.Hecke.join_val`, `Statement.Hecke.res_join`. -/
def join (y : ℝ) (h : logSpace K) (v : InfinitePlace K) : ℝ := if e : v = w₀ then y - ∑ w, h w else h ⟨v, e⟩

/-- Construction for gamma kernel used in `Statement.Hecke.res_join`, `Statement.Hecke.join_res`. -/
def res : (InfinitePlace K → ℝ) →+ logSpace K := .mk' (fun x w => x w) fun _ _ => rfl

@[simp] theorem join_zero (y) (h : logSpace K) : join y h w₀ = y - ∑ w, h w := by simp [join]
@[simp] theorem join_val (y) (h : logSpace K) (w : {w : InfinitePlace K // w ≠ w₀}) : join y h w = h w := by simp [join, w.2]
@[simp] theorem res_join (y) (h : logSpace K) : res (join y h) = h := funext (join_val y h)
@[simp] theorem sum_join (y) (h : logSpace K) : ∑ v, join y h v = y := by simp [Fintype.sum_eq_add_sum_subtype_ne _ (w₀ (K := K))]

theorem join_res (x : InfinitePlace K → ℝ) : join (∑ v, x v) (res x) = x := by
  ext v; rw [join]; split_ifs with e
  · simp [Fintype.sum_eq_add_sum_subtype_ne x w₀, res, e]
  · rfl

/-- Construction for gamma kernel used in `Statement.Hecke.bump_le`, `Statement.Hecke.integral_bump`. -/
def bump (v : InfinitePlace K) (s : ℂ) (x : ℝ) : ℂ := exp ((s + ψ.shift v) * x - (π * v.mult * Real.exp (2 / v.mult * x) : ℝ))

@[fun_prop] theorem continuous_bump (v s) : Continuous (ψ.bump v s) := by unfold bump; fun_prop

theorem bell_one (s : ℂ) (y : ℝ) (h : logSpace K) :
    exp (s * y) * ψ.bell (join y h) 1 = ψ.bump w₀ s (y - ∑ w, h w) * ∏ w : {w // w ≠ w₀}, ψ.bump w s (h w) := by
  suffices ∀ x, exp (s * (∑ v, x v : ℝ)) * ψ.bell x 1 = ∏ v, ψ.bump v s (x v) by
    simpa only [sum_join, Fintype.prod_eq_mul_prod_subtype_ne _ (w₀ (K := K)), join_zero, join_val] using this (join y h)
  intro x
  simp only [bell, Harmonic.bell, ofReal_sum, Finset.mul_sum, exp_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [map_one, mul_one, radius, bump, shift, harmonic]; push_cast
  simp only [← exp_nat_mul, ← exp_add]; push_cast; ring_nf

theorem shift_re (v) : 0 ≤ (ψ.shift v).re := by simp [shift]; positivity

/-- `∏ i ∈ .range v.mult, Gammaℝ (s + (ψ.shift v + i))`, as used in `Statement.Hecke.gammaAt_ne_zero`, `Statement.Hecke.integral_bump`. -/
def gammaAt (v : InfinitePlace K) (s : ℂ) : ℂ := ∏ i ∈ .range v.mult, Gammaℝ (s + (ψ.shift v + i))

/-- `∏ v, ψ.gammaAt v s`, as used in `Statement.Hecke.lap_kernel`, `Statement.Hecke.gamma_ne_zero`. -/
def gamma (s : ℂ) : ℂ := ∏ v, ψ.gammaAt v s

theorem gammaAt_ne_zero (v) (h : 0 < s.re) : ψ.gammaAt v s ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun i _ => Gammaℝ_ne_zero_of_re_pos (by have := ψ.shift_re v; simp; positivity)

theorem integral_bump (v) (h : 0 < s.re) : ∫ x, ψ.bump v s x = ψ.gammaAt v s / 2 := by
  have key {z : ℂ} {r : ℝ} (hz : 0 < z.re) (hr : 0 < r) : ∫ x : ℝ, exp (z * x - (r * Real.exp x : ℝ)) = r ^ (-z) * Gamma z := by
    have := integral_cpow_mul_exp_neg_mul_Ioi hz hr
    rw [one_div, inv_cpow_ofReal_nonneg hr.le, ← cpow_neg, ← Real.range_exp, ← Set.image_univ,
      integral_image_eq_integral_abs_deriv_smul .univ (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
        Real.exp_injective.injOn] at this
    rw [← this, Measure.restrict_univ]; congr 1; ext x
    rw [ofReal_cpow_eq (Real.exp_pos x)]; simp [← exp_add]; ring_nf
  have pos : 0 < (s + ψ.shift v).re := add_pos_of_pos_of_nonneg h (ψ.shift_re v)
  obtain e | e : v.mult = 1 ∨ v.mult = 2 := by unfold InfinitePlace.mult; split_ifs <;> simp
  · have := Measure.integral_comp_mul_left (fun x : ℝ => exp ((s + ψ.shift v) / 2 * x - (π * Real.exp x : ℝ))) 2
    rw [key (by simpa using pos) Real.pi_pos] at this
    convert this using 1
    · simp only [bump, e]; congr; ext; push_cast; ring_nf
    · simp [gammaAt, e, Gammaℝ_def]; ring_nf
  · convert key pos Real.two_pi_pos using 1
    · simp [bump, e, mul_comm]
    · simp [gammaAt, e, Finset.prod_range_succ, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one, Gammaℂ_def]; ring

theorem integrable_bump (v) (h : 0 < s.re) : Integrable (ψ.bump v s) :=
  .of_integral_ne_zero (by simpa [ψ.integral_bump v h] using ψ.gammaAt_ne_zero v h)

theorem bump_le (v) (h : 0 < s.re) : ∃ C, ∀ x, ‖ψ.bump v s x‖ ≤ C := by
  have pos : 0 < (s + ψ.shift v).re := add_pos_of_pos_of_nonneg h (ψ.shift_re v)
  have m : (0 : ℝ) < v.mult := mod_cast v.mult_pos
  obtain ⟨a, e⟩ : ∃ a, (s + ψ.shift v).re = 2 * π * Real.exp a :=
    ⟨_, by rw [Real.exp_log (div_pos pos Real.two_pi_pos), mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  refine ⟨Real.exp (π * v.mult * Real.exp a * (a - 1)), fun x => ?_⟩
  rw [bump, norm_exp, Real.exp_le_exp, sub_re, re_mul_ofReal, ofReal_re, e]
  have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 / v.mult * x - a)) (by positivity : 0 ≤ π * v.mult * Real.exp a)
  rw [mul_assoc _ (Real.exp a) (Real.exp _), ← Real.exp_add, add_sub_cancel] at this
  linear_combination this - π * Real.exp a * x * mul_div_cancel₀ 2 m.ne'

theorem integrable_bumps (h : 0 < s.re) : Integrable fun x : logSpace K => ∏ w : {w // w ≠ w₀}, ψ.bump w s (x w) :=
  .fintype_prod fun w => ψ.integrable_bump w.1 h

@[fun_prop] theorem continuous_bell (a : K) : Continuous fun z : ℝ × logSpace K => ψ.bell (join z.1 z.2) a := by
  have this (v) : Continuous fun z : ℝ × logSpace K => join z.1 z.2 v := by unfold join; split_ifs <;> fun_prop
  have c : Continuous (ψ.bell · a) := by unfold bell Harmonic.bell radius; fun_prop
  exact c.comp (continuous_pi this)

theorem bell_le {σ : ℝ} (h : 0 < σ) : ∃ G : logSpace K → ℝ, Integrable G ∧
    ∀ y x, ‖ψ.bell (join y x) 1‖ ≤ G x * Real.exp (-σ * y) := by
  obtain ⟨C, k⟩ := ψ.bump_le (s := σ) w₀ h
  refine ⟨_, (ψ.integrable_bumps (s := σ) h).norm.const_mul C, fun y x => ?_⟩
  rw [neg_mul, Real.exp_neg, le_mul_inv_iff₀' (Real.exp_pos _)]
  simpa [norm_exp, -norm_prod] using (congrArg (‖·‖) (ψ.bell_one σ y x)).trans_le (norm_mul_le_of_le (k _) le_rfl)

/-- `∫ x : logSpace K, ψ.bell (join y x) 1`, as used in `Statement.Hecke.lap_kernel`, `Statement.Hecke.decays_kernel`. -/
def kernel (y : ℝ) : ℂ := ∫ x : logSpace K, ψ.bell (join y x) 1

theorem decays_kernel {σ : ℝ} (h : 0 < σ) : Decays ψ.kernel σ := by
  obtain ⟨G, i, k⟩ := ψ.bell_le h
  refine ⟨continuous_iff_continuousAt.2 fun y => ?_, _, fun y =>
    (norm_integral_le_of_norm_le (i.mul_const _) (.of_forall (k y))).trans_eq (integral_mul_const ..)⟩
  have c : ContinuousAt (fun y => Real.exp (-σ * y)) y := by fun_prop
  exact continuousAt_of_dominated (.of_forall fun y => ((ψ.continuous_bell 1).comp (.prodMk_right y)).aestronglyMeasurable)
    ((c.eventually_le_const (lt_add_one _)).mono fun z m => .of_forall fun x =>
      (k z x).trans (mul_le_mul (le_abs_self _) m (by positivity) (abs_nonneg _))) (i.abs.mul_const _)
    (.of_forall fun x => ((ψ.continuous_bell 1).comp (.prodMk_left x)).continuousAt)

theorem lap_kernel (h : 0 < s.re) : lap ψ.kernel s = ψ.gamma s / 2 ^ Fintype.card (InfinitePlace K) := by
  simp only [lap, kernel, ← integral_const_mul, bell_one]
  rw [integral_integral_swap]
  · simp only [integral_mul_const, integral_sub_right_eq_self (ψ.bump w₀ s), integral_const_mul]
    rw [integral_fintype_prod_volume_eq_prod, ← Fintype.prod_eq_mul_prod_subtype_ne fun v => ∫ x, ψ.bump v s x]
    simp [ψ.integral_bump _ h, gamma]
  refine (integrable_prod_iff' (Continuous.aestronglyMeasurable (by fun_prop))).2
    ⟨.of_forall fun x => ?_, ?_⟩
  · simp only [Function.uncurry]
    exact ((ψ.integrable_bump w₀ h).comp_sub_right (∑ w, x w)).mul_const _
  simp only [Function.uncurry, norm_mul, integral_mul_const, integral_sub_right_eq_self (‖ψ.bump w₀ s ·‖)]
  exact (ψ.integrable_bumps h).norm.const_mul _

end GaussianFoundations.Statement.Hecke

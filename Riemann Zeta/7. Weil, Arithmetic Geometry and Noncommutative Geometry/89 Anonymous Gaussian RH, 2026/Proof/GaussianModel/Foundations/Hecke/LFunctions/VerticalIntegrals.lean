-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Laplace
import GaussianModel.Foundations.Hecke.LFunctions.ExponentialGrowth

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter Topology MeasureTheory
open scoped Real FourierTransform

variable {f g : ℂ → ℂ} {a b σ : ℝ}

/-- `(∫ t : ℝ, exp ((σ + t * I) * y) * f (σ + t * I)) / (2 * π)`, as used in `HeckeCharacters₂.vert_mul`, `HeckeCharacters₂.vert_add`. -/
def vert (f : ℂ → ℂ) (σ y : ℝ) : ℂ := (∫ t : ℝ, exp ((σ + t * I) * y) * f (σ + t * I)) / (2 * π)

theorem vert_congr (h : ∀ s : ℂ, s.re = σ → f s = g s) (y) : vert f σ y = vert g σ y := by simp [vert, h]

theorem vert_mul (c : ℂ) (y) : vert (fun s => c * f s) σ y = c * vert f σ y := by
  simp only [vert, mul_left_comm _ c, integral_const_mul, mul_div_assoc]

theorem integrable_vert (h : Integrable fun t : ℝ => f (σ + t * I)) (y : ℝ) :
    Integrable fun t : ℝ => exp ((σ + t * I) * y) * f (σ + t * I) :=
  h.bdd_mul (c := Real.exp (σ * y)) (by fun_prop) (by simp [norm_exp])

theorem vert_add (h : Integrable fun t : ℝ => f (σ + t * I)) (k : Integrable fun t : ℝ => g (σ + t * I)) (y) :
    vert (fun s => f s + g s) σ y = vert f σ y + vert g σ y := by
  simp only [vert, mul_add, integral_add (integrable_vert h y) (integrable_vert k y), add_div]

theorem norm_vert_le (f σ) : ∃ C, ∀ y, ‖vert f σ y‖ ≤ C * Real.exp (σ * y) := by
  refine ⟨(∫ t : ℝ, ‖f (σ + t * I)‖) / ‖(2 * π : ℂ)‖, fun y => ?_⟩
  rw [vert, norm_div, div_mul_eq_mul_div, ← integral_mul_const]; gcongr
  exact (norm_integral_le_integral_norm _).trans_eq (by simp [norm_exp, mul_comm])

theorem vert_lap {f : ℝ → ℂ} (c : Continuous f) (i : Integrable fun y : ℝ => exp (σ * y) * f y)
    (j : Integrable fun t : ℝ => lap f (σ + t * I)) (y) : vert (lap f) σ y = f (-y) := by
  have e : 𝓕 (fun y : ℝ => exp (σ * y) * f y) = fun t => lap f (σ + (-(2 * π) * t : ℝ) * I) := by
    ext t; simp only [Real.fourier_real_eq_integral_exp_smul, lap, smul_eq_mul, ← mul_assoc, ← exp_add]
    congr; ext; push_cast; ring_nf
  have := i.fourierInv_fourier_eq (e ▸ j.comp_mul_left' (by simp)) (v := -y) (by fun_prop)
  have s := Measure.integral_comp_mul_left (fun t : ℝ => exp ((σ + t * I) * y) * lap f (σ + t * I)) (-(2 * π))
  rw [abs_inv, abs_neg, abs_of_pos Real.two_pi_pos, real_smul, ofReal_inv, inv_mul_eq_div, ofReal_mul, ofReal_ofNat] at s
  apply mul_left_cancel₀ (exp_ne_zero (σ * (-y : ℝ)))
  rw [← this, e, vert, ← s, Real.fourierInv_eq', ← integral_const_mul]
  congr; ext t; simp only [smul_eq_mul, ← mul_assoc, ← exp_add]; congr 2; simp; ring

theorem hasSum_vert {c : ℕ → ℂ} (z : c 0 = 0) (s : LSeriesSummable c σ) (i : Integrable fun t : ℝ => f (σ + t * I)) (y : ℝ) :
    HasSum (fun n => c n * vert f σ (y - Real.log n)) (vert (fun s => LSeries c s * f s) σ y) := by
  have e (n : ℕ) (s : ℂ) : c n * (exp (s * (y - Real.log n : ℝ)) * f s) = LSeries.term c s n * (exp (s * y) * f s) := by
    obtain rfl | h := eq_or_ne n 0
    · simp [z]
    rw [LSeries.term_of_ne_zero h, cpow_def_of_ne_zero (by simpa), ofReal_sub, mul_sub, exp_sub]; push_cast; ring_nf
  have := hasSum_integral_of_summable_integral_norm (fun n => (integrable_vert i (y - Real.log (n : ℕ))).const_mul (c n))
    ((s.norm.mul_right (∫ t : ℝ, ‖exp ((σ + t * I) * y) * f (σ + t * I)‖)).congr fun n => by
      simp only [e, ← integral_const_mul]; simp [LSeries.norm_term_eq])
  simp only [integral_const_mul] at this
  simpa only [vert, mul_div_assoc, e, tsum_mul_right, LSeries, mul_left_comm (exp _)] using this.div_const (2 * π)

/-- Conditions for vertical integrals with fields `differentiable`, `far`. See `HeckeCharacters₂.Mild.thin`. -/
structure Thin (f : ℂ → ℂ) (a b : ℝ) : Prop where
  differentiable : DifferentiableOn ℂ f (re ⁻¹' Icc a b)
  far : ∃ C T, ∀ s : ℂ, s.re ∈ Icc a b → T ≤ |s.im| → ‖f s‖ * (1 + |s.im|) ^ (3 / 2 : ℝ) ≤ C

theorem Thin.of_sq (d : DifferentiableOn ℂ f (re ⁻¹' Icc a b)) (u v : ℂ) {C : ℝ}
    (h : ∀ s : ℂ, s.re ∈ Icc a b → ‖f s * ((s - u) * (s - v))‖ ≤ C * √(1 + |s.im|)) : Thin f a b := by
  refine ⟨d, 4 * C, 2 * ‖u‖ + 2 * ‖v‖ + 1, fun s m l => ?_⟩
  have x : 1 + |s.im| ≤ 2 * ‖s - u‖ := by linarith [abs_im_le_norm s, norm_sub_norm_le s u, norm_nonneg v]
  have y : 1 + |s.im| ≤ 2 * ‖s - v‖ := by linarith [abs_im_le_norm s, norm_sub_norm_le s v, norm_nonneg u]
  refine le_of_mul_le_mul_right ?_ (by positivity : 0 < √(1 + |s.im|))
  calc _ = ‖f s‖ * ((1 + |s.im|) * (1 + |s.im|)) := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add (by positivity)]; norm_num [sq]
    _ ≤ ‖f s‖ * (2 * ‖s - u‖ * (2 * ‖s - v‖)) := by gcongr
    _ ≤ _ := by have := h s m; simp only [norm_mul] at this; linarith

theorem Thin.bound (h : Thin f a b) : ∃ C, ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖f (σ + t * I)‖ ≤ C * (1 + ‖t‖) ^ (-(3 / 2) : ℝ) := by
  obtain ⟨C, T, k⟩ := h.2
  obtain ⟨C, k⟩ := bounded_of_far (g := fun s => ‖f s‖ * (1 + |s.im|) ^ (3 / 2 : ℝ))
    (h.1.continuousOn.norm.mul (.rpow_const (by fun_prop) (by norm_num))) k
  refine ⟨C, fun σ m t => ?_⟩
  rw [Real.rpow_neg (by positivity), le_mul_inv_iff₀ (by positivity)]
  simpa using k (σ + t * I) (by simpa)

theorem Thin.integrable (h : Thin f a b) (m : σ ∈ Icc a b) : Integrable fun t : ℝ => f (σ + t * I) :=
  have ⟨C, k⟩ := h.bound
  ((integrable_one_add_norm (by norm_num)).const_mul C).mono'
    (h.1.continuousOn.comp_continuous (f := fun t : ℝ => σ + t * I) (by fun_prop) (by simpa)).aestronglyMeasurable (.of_forall (k σ m))

theorem Thin.shift (h : Thin f a b) (le : a ≤ b) (y : ℝ) : vert f a y = vert f b y := by
  have h : Thin (fun s => exp (s * y) * f s) a b := ⟨.mul (by fun_prop) h.1, by
    obtain ⟨C, T, k⟩ := h.2
    obtain ⟨B, l⟩ := isCompact_Icc.bddAbove_image (f := fun σ => Real.exp (σ * y)) (K := Icc a b) (by fun_prop)
    refine ⟨|B| * C, T, fun s m t => ?_⟩
    rw [norm_mul, mul_assoc, norm_exp, re_mul_ofReal]
    exact mul_le_mul ((l ⟨_, m, rfl⟩).trans (le_abs_self _)) (k s m t) (by positivity) (by positivity)⟩
  obtain ⟨C, k⟩ := h.bound
  have z : Tendsto (fun T : ℝ => ∫ x in a..b, exp ((x + T * I) * y) * f (x + T * I)) (cocompact ℝ) (𝓝 0) :=
    squeeze_zero_norm (fun T => intervalIntegral.norm_integral_le_of_norm_le_const fun x m =>
      k x (Ioc_subset_Icc_self (uIoc_of_le le ▸ m)) T) <| by
      simpa using (((tendsto_rpow_neg_atTop (y := 3 / 2) (by simp)).comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_norm_cocompact_atTop (E := ℝ)))).const_mul C).mul_const |b - a|
  have v {σ} (m : σ ∈ Icc a b) := (intervalIntegral_tendsto_integral (h.integrable m) tendsto_neg_atTop_atBot tendsto_id).const_smul I
  have := tendsto_nhds_unique ((((((z.mono_left atBot_le_cocompact).comp tendsto_neg_atTop_atBot).sub
    (z.mono_left atTop_le_cocompact)).add (v ⟨le, le_rfl⟩)).sub (v ⟨le_rfl, le⟩)).congr fun T =>
      integral_boundary_rect_eq_zero_of_differentiableOn _ ⟨a, -T⟩ ⟨b, T⟩ (h.1.mono fun s m => uIcc_of_le le ▸ m.1)) tendsto_const_nhds
  rw [sub_self, zero_add, sub_eq_zero] at this
  exact congrArg (· / _) (mul_left_cancel₀ I_ne_zero this).symm

theorem thin_poles {u v : ℂ} (hu : u.re < σ) (hv : v.re < σ) : Thin (fun s => ((s - u) * (s - v))⁻¹) σ σ :=
  .of_sq (.inv (by fun_prop) fun s m => by simp [sub_eq_zero]; grind) u v (C := 1) fun s _ => by
    rw [norm_mul, norm_inv]; exact inv_mul_le_one.trans (by simp)

theorem vert_poles {u v : ℂ} (hu : u.re < σ) (hv : v.re < σ) (y : ℝ) :
    (u - v) * vert (fun s => ((s - u) * (s - v))⁻¹) σ y = exp (u * (max y 0 : ℝ)) - exp (v * (max y 0 : ℝ)) := by
  let f (y : ℝ) := exp (u * (max (-y) 0 : ℝ)) - exp (v * (max (-y) 0 : ℝ))
  have e (s : ℂ) : (fun y : ℝ => exp (s * y) * f y) = (Iic 0).indicator fun y : ℝ => exp ((s - u) * y) - exp ((s - v) * y) := by
    ext y; obtain h | h := le_or_gt y 0
    · simp [f, h, mul_sub, ← exp_add]; ring_nf
    · simp [f, h, h.le]
  have i {s u : ℂ} (h : u.re < s.re) := integrableOn_exp_mul_complex_Iic (a := s - u) (by simpa) 0
  have l (s : ℂ) (h : s.re = σ) : lap f s = (u - v) * ((s - u) * (s - v))⁻¹ := by
    subst h
    rw [lap, e, integral_indicator measurableSet_Iic, integral_sub (i hu) (i hv), integral_exp_mul_complex_Iic (by simpa),
      integral_exp_mul_complex_Iic (by simpa)]
    have : s - u ≠ 0 := ne_zero_of_re_pos (by simpa)
    have : s - v ≠ 0 := ne_zero_of_re_pos (by simpa)
    simp only [ofReal_zero, mul_zero, exp_zero]; field_simp; ring
  rw [← vert_mul, ← vert_congr l, vert_lap (by fun_prop) (e σ ▸ ((i hu).sub (i hv)).integrable_indicator measurableSet_Iic)]
  · simp [f]
  · exact (((thin_poles hu hv).integrable ⟨le_rfl, le_rfl⟩).const_mul _).congr (.of_forall fun t => (l _ (by simp)).symm)

theorem Mild.gauss_le (h : Mild f) (a b A : ℝ) : ∃ C, ∀ s : ℂ, s.re ∈ Icc a b → ‖cexp (s ^ 2) * f s‖ ≤ C * Real.exp (-A * |s.im|) := by
  obtain ⟨C, c, k⟩ := h.2 (|a| + |b|)
  refine ⟨Real.exp ((|a| + |b|) ^ 2 + C * (1 + (|a| + |b|)) + (A + C) ^ 2 / 4), fun s m => ?_⟩
  have m : |s.re| ≤ |a| + |b| := by grind
  refine (norm_mul_le_of_le (norm_exp _).le (k s m)).trans ?_
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp, sq, mul_re]
  linarith [mul_le_mul_of_nonneg_left ((norm_le_abs_re_add_abs_im s).trans (add_le_add_left m _)) c,
    sq_nonneg (|s.im| - (A + C) / 2), sq_abs s.im, sq_abs s.re, pow_le_pow_left₀ (abs_nonneg _) m 2]

theorem Mild.thin (h : Mild f) (a b : ℝ) : Thin (fun s => cexp (s ^ 2) * f s) a b := by
  obtain ⟨C, k⟩ := (h.mul (id.mul id)).gauss_le a b 0
  refine .of_sq (.mul (by fun_prop) h.1.differentiableOn) 0 0 (C := |C|) fun s m => ?_
  exact le_trans (by simpa [mul_assoc] using k s m) ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp)))

/-- Construction for vertical integrals used in `HeckeCharacters₂.Mild.verticalIntegrand_eq_vert`, `HeckeCharacters₂.Mild.fast_damp_of_mild`. -/
def verticalIntegrand (f : ℂ → ℂ) : ℝ → ℂ := vert (fun s => exp (s ^ 2) * f s) 0

theorem Mild.verticalIntegrand_eq_vert (h : Mild f) (σ y) : verticalIntegrand f y = vert (fun s => cexp (s ^ 2) * f s) σ y :=
  (le_total 0 σ).elim ((h.thin _ _).shift · y) fun l => ((h.thin _ _).shift l y).symm

theorem Mild.hasDerivAt_damp_of_mild (h : Mild f) (y : ℝ) : HasDerivAt (verticalIntegrand f) (verticalIntegrand (fun s => s * f s) y) y := by
  have := h.1.continuous
  have F : Fast fun t : ℝ => cexp ((t * I) ^ 2) * f (t * I) := ⟨by fun_prop, fun A =>
    (h.gauss_le 0 0 A).imp fun C k t => by simpa using k (t * I)⟩
  convert (F.hasDerivAt (μ := volume) (I • ofRealCLM.toLinearMap) univ y).comp_ofReal.div_const (2 * π : ℂ) using 1
  · ext y; simp [verticalIntegrand, vert]; congr; ext; ring_nf
  · simp [verticalIntegrand, vert]; congr; ext; ring_nf

theorem Mild.fast_damp_of_mild (h : Mild f) : Fast (verticalIntegrand f) := by
  refine ⟨continuous_iff_continuousAt.2 fun y => (h.hasDerivAt_damp_of_mild y).continuousAt, fun A => ?_⟩
  choose C k using norm_vert_le fun s => cexp (s ^ 2) * f s
  simp only [← h.verticalIntegrand_eq_vert] at k
  refine ⟨max (C A) (C (-A)), fun y => ?_⟩
  obtain l | l := le_total y 0
  · exact (k A y).trans (by rw [Real.norm_of_nonpos l, neg_mul_neg]; gcongr; simp)
  · exact (k (-A) y).trans (by rw [Real.norm_of_nonneg l]; gcongr; simp)

theorem Mild.residue (h : Mild f) {ρ : ℂ} (lt : ρ.re < 2) :
    ∃ C, ∀ y ≥ (0 : ℝ), ‖(ρ + 1) * (vert (fun s => cexp (s ^ 2) * f s / (s - ρ)) 2 y - cexp (ρ ^ 2) * f ρ * cexp (ρ * y))‖ ≤ C := by
  let Q (s) := cexp (s ^ 2) * (f s * (s - -1))
  obtain ⟨B, k⟩ := (h.mul (id.sub (const (-1)))).gauss_le 0 2 0
  have ne {s : ℂ} (h : 0 ≤ s.re) : s - -1 ≠ 0 := ne_zero_of_re_pos (by simp; linarith)
  have := h.1
  have T : Thin (fun s => _root_.dslope Q ρ s / (s - -1)) 0 2 :=
    .of_sq ((entire_dslope (by fun_prop) ρ).differentiableOn.div (by fun_prop) fun s m => ne m.1) ρ (-1) (C := |B + ‖Q ρ‖|) fun s m => by
      rw [mul_left_comm, div_mul_cancel₀ _ (ne m.1), ← smul_eq_mul, sub_smul_dslope]
      exact (norm_sub_le_of_le ((k s m).trans_eq (by simp)) le_rfl).trans
        ((le_abs_self (B + _)).trans (le_mul_of_one_le_right (abs_nonneg _) (by simp)))
  obtain ⟨C, l⟩ := norm_vert_le (fun s => _root_.dslope Q ρ s / (s - -1)) 0
  have m : (-1 : ℂ).re < 2 := by norm_num
  refine ⟨‖ρ + 1‖ * C + ‖Q ρ‖ * 1, fun y hy => ?_⟩
  have p := vert_poles lt m y
  rw [max_eq_left hy] at p
  rw [vert_congr (g := fun s => _root_.dslope Q ρ s / (s - -1) + Q ρ * ((s - ρ) * (s - -1))⁻¹) fun s e => ?_,
    vert_add (T.integrable (by simp)) (((thin_poles lt m).integrable (by simp)).const_mul _), vert_mul, ← T.shift zero_le_two]
  · refine .trans (le_of_eq (congrArg _ ?_)) (norm_sub_le_of_le (norm_mul_le_of_le le_rfl ((l y).trans_eq (by simp)))
      (norm_mul_le_of_le le_rfl (by simpa [norm_exp] : ‖cexp (-1 * y)‖ ≤ 1)))
    linear_combination Q ρ * p
  have n : s ≠ ρ := by grind
  have := sub_ne_zero.2 n
  have := ne (s := s) (by simp [e])
  rw [dslope_of_ne _ n, slope_def_field]; simp only [Q]; field_simp; ring

end GaussianFoundations.HeckeCharacters₂

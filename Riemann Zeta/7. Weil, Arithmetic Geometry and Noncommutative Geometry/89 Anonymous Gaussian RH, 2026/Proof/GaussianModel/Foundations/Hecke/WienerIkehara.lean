-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.Landau

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory
open scoped Real FourierTransform SchwartzMap

variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω} {X : Ω → ℝ} {F : Ω → ℂ}

theorem laplace_fourier [SFinite μ] (m : Measurable X) (ψ : 𝓢(ℝ, ℂ)) (y : ℝ) {σ : ℝ} (i : Integrable (fun z => exp (-σ * X z) * F z) μ) :
    Integrable (fun t : ℝ => exp (2 * π * t * y * I) * ψ t * laplace μ X F (σ + 2 * π * t * I)) ∧
    ∫ t : ℝ, exp (2 * π * t * y * I) * ψ t * laplace μ X F (σ + 2 * π * t * I) = laplace μ X (fun z => F z * 𝓕 ψ (X z - y)) σ := by
  have k : AEStronglyMeasurable F μ := (AEStronglyMeasurable.mul (f := fun z => (exp (-σ * X z))⁻¹) (by fun_prop) i.1).congr (.of_forall (by simp))
  have i : Integrable (Function.uncurry fun (t : ℝ) z => exp (2 * π * t * y * I) * ψ t * (exp (-(σ + 2 * π * t * I) * X z) * F z))
      (volume.prod μ) := (ψ.integrable.mul_prod i).mono
    (.mul (ψ.continuous.measurable.comp measurable_fst |> Measurable.mul (by fun_prop)).aestronglyMeasurable
      (.mul (Measurable.aestronglyMeasurable (by fun_prop)) k.comp_snd)) (.of_forall fun p => by simp [Function.uncurry, norm_exp])
  simp only [laplace, ← integral_const_mul]
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  simp only [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, smul_eq_mul]
  congr! 4 with z t
  rw [mul_mul_mul_comm, mul_left_comm (F z), ← mul_assoc (exp _) (exp _), ← exp_add, ← exp_add]; push_cast; ring_nf

variable (μ X) in
/-- Conditions for wiener ikehara with fields `sfinite`, `measurable`, `nonneg`, `window`. See `HeckeCharacters₂.Tame.bound`. -/
structure Tame : Prop where
  sfinite : SFinite μ
  measurable : Measurable X
  nonneg : ∀ᵐ z ∂μ, 0 ≤ X z
  window : ∃ C ≠ ⊤, ∀ a, μ (X ⁻¹' Icc a (a + 1)) ≤ C

namespace Tame
variable (h : Tame μ X)
include h

theorem lintegral_le : ∃ C ≠ ⊤, ∀ y, ∫⁻ z, .ofReal (1 + (X z - y) ^ 2)⁻¹ ∂μ ≤ C := by
  obtain ⟨_, m, -, C, fin, le⟩ := h
  let w (a : ℝ) := ENNReal.ofReal (3 * (1 + a ^ 2)⁻¹)
  refine ⟨(∫⁻ a, w a) * C, ENNReal.mul_ne_top (integrable_inv_one_add_sq.const_mul 3).lintegral_lt_top.ne fin, fun y => ?_⟩
  calc _ ≤ ∫⁻ z, (∫⁻ a, (Icc (X z - y - 1) (X z - y)).indicator w a) ∂μ := lintegral_mono fun z => by
        rw [lintegral_indicator measurableSet_Icc]
        refine le_trans (by simp) (setLIntegral_mono' (f := fun _ => .ofReal (1 + (X z - y) ^ 2)⁻¹) measurableSet_Icc fun a k =>
          ENNReal.ofReal_le_ofReal ?_)
        field_simp; nlinarith [k.1, k.2, sq_nonneg (2 * (X z - y) - a), sq_nonneg (X z - y)]
    _ = ∫⁻ a, ∫⁻ z, (Icc (X z - y - 1) (X z - y)).indicator w a ∂μ := lintegral_lintegral_swap <| Measurable.aemeasurable <|
        .ite (by simp only [mem_Icc]; measurability) (by fun_prop) (by fun_prop)
    _ ≤ ∫⁻ a, w a * C := lintegral_mono fun a => by
        grw [← le (a + y), ← lintegral_indicator_const (m measurableSet_Icc)]
        exact (lintegral_congr fun z => by simp only [indicator]; grind).le
    _ = _ := lintegral_mul_const' _ _ fin

theorem bound : ∃ C ≥ 0, ∀ {f : Ω → ℂ} {M} (y), Measurable f → 0 ≤ M → (∀ z, ‖f z‖ ≤ M * (1 + (X z - y) ^ 2)⁻¹) →
    Integrable f μ ∧ ‖∫ z, f z ∂μ‖ ≤ M * C := by
  obtain ⟨C, fin, le⟩ := h.lintegral_le
  have := h.measurable
  refine ⟨C.toReal, C.toReal_nonneg, fun {f M} y m p b => ?_⟩
  have pos : 0 ≤ᵐ[μ] fun z => (1 + (X z - y) ^ 2)⁻¹ := .of_forall fun z => by positivity
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) pos).1 (ne_top_of_le_ne_top fin (le y))
  refine ⟨(i.const_mul M).mono' m.aestronglyMeasurable (.of_forall b), (norm_integral_le_of_norm_le (i.const_mul M) (.of_forall b)).trans ?_⟩
  rw [integral_const_mul, integral_eq_lintegral_of_nonneg_ae pos i.1]
  gcongr; exact le y

variable (m : Measurable F) (one : ∀ z, ‖F z‖ ≤ 1)
include m one

theorem converges : Converges μ X F 0 := fun s l => by
  obtain ⟨C, fin, le⟩ := h.lintegral_le
  have := h.measurable
  have i := (lintegral_ofReal_ne_top_iff_integrable (by fun_prop) (.of_forall fun z => by positivity)).1 (ne_top_of_le_ne_top fin (le 0))
  refine (i.const_mul (1 + 2 / s.re ^ 2)).mono' (by fun_prop) (h.nonneg.mono fun z p => ?_)
  grw [norm_mul, one, norm_exp, re_mul_ofReal, neg_re, neg_mul, Real.exp_neg, ← Real.quadratic_le_exp_of_nonneg (by positivity)]
  field_simp; rw [← sub_nonneg]; ring_nf; positivity

theorem integrable (φ : 𝓢(ℝ, ℂ)) (y) : Integrable (fun z => F z * φ (X z - y)) μ := by
  obtain ⟨C, -, b⟩ := h.bound
  obtain ⟨A, _, a⟩ := φ.decay 0 0
  obtain ⟨B, _, c⟩ := φ.decay 2 0
  refine (b (M := A + B) y (m.mul (φ.continuous.measurable.comp (h.measurable.sub_const y))) (by positivity) fun z =>
    (norm_mul_le_of_le (one z) le_rfl).trans ?_).1
  rw [le_mul_inv_iff₀ (by positivity), mul_comm, add_mul]
  simpa using add_le_add (a (X z - y)) (c (X z - y))

theorem continuousOn (φ : 𝓢(ℝ, ℂ)) (y : ℝ) : ContinuousOn (fun σ : ℝ => laplace μ X (fun z => F z * φ (X z - y)) σ) (Ici 0) :=
  have i := h.integrable m one φ y
  have := h.measurable
  continuousOn_of_dominated (fun _ _ => .mul (by fun_prop) i.1) (fun σ p => h.nonneg.mono fun z q => by
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (by simpa [norm_exp] using mul_nonneg p q)) i.norm (.of_forall fun _ => by fun_prop)

theorem wiener_ikehara_of_bounded_spectrum (k : Tame ν X) {G : ℂ → ℂ} (c : ContinuousOn G {s | 0 ≤ s.re}) (e : ∀ s, 0 < s.re → G s = laplace μ X F s - laplace ν X F s)
    {ψ : 𝓢(ℝ, ℂ)} (supp : HasCompactSupport ψ) :
    Tendsto (fun y => ∫ z, F z * 𝓕 ψ (X z - y) ∂μ - ∫ z, F z * 𝓕 ψ (X z - y) ∂ν) atTop (𝓝 0) := by
  refine ((Real.zero_at_infty_fourier fun t => ψ t * G (2 * π * t * I)).comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)).congr fun y => ?_
  have a : ContinuousOn (fun σ : ℝ => ∫ t : ℝ, exp (2 * π * t * y * I) * ψ t * G (σ + 2 * π * t * I)) (Ici 0) :=
    continuousOn_integral_of_compact_support supp (.mul (by fun_prop) (c.comp (by fun_prop) fun p k => by simpa using k.1))
      fun _ t _ n => by simp [image_eq_zero_of_notMem_tsupport n]
  have := EqOn.of_subset_closure (s := Ioi 0) (fun σ (p : 0 < σ) => ?_) a ((h.continuousOn m one (𝓕 ψ) y).sub (k.continuousOn m one (𝓕 ψ) y))
    Ioi_subset_Ici_self (by simp) self_mem_Ici
  · rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul]
    simpa [laplace, mul_assoc] using this
  have := h.sfinite
  have := k.sfinite
  have a := laplace_fourier h.measurable ψ y (h.converges m one σ p)
  have b := laplace_fourier h.measurable ψ y (k.converges m one σ p)
  rw [Pi.sub_apply, ← a.2, ← b.2, ← integral_sub a.1 b.1]
  exact integral_congr_ae (.of_forall fun t => by dsimp only; rw [e _ (by simpa), mul_sub])

end Tame

theorem exists_kernel {R : ℝ} (pos : 0 < R) : ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧
    Function.support ψ ⊆ Metric.ball 0 (1 / (4 * R)) ∧ (∀ x, (𝓕 ψ x).im = 0) ∧ ∀ x, |x| ≤ R → 𝓕 ψ x ≠ 0 := by
  let b : ContDiffBump (0 : ℝ) := ⟨1 / (4 * R) / 2, 1 / (4 * R), by positivity, half_lt_self (by positivity)⟩
  have k := b.hasCompactSupport.comp_left ofReal_zero
  refine ⟨k.toSchwartzMap (ofRealCLM.contDiff.comp b.contDiff), k, fun t n => b.support_eq.le (ofReal_ne_zero.1 n),
    fun x => conj_eq_iff_im.1 ?_, fun x l => ne_zero_of_re_pos ?_⟩ <;> rw [SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  · change starRingEnd ℂ (∫ t : ℝ, exp ((-2 * π * t * x : ℝ) * I) * b t) = ∫ t : ℝ, exp ((-2 * π * t * x : ℝ) * I) * b t
    rw [← integral_conj, ← integral_neg_eq_self]; simp [← exp_conj, b.neg, map_ofNat]
  refine re_integral_pos b.continuous b.hasCompactSupport b.nonneg' (fun e => by simpa [e] using b.integral_pos (μ := volume))
    (by fun_prop) fun t n => ?_
  have : |t| < 1 / (4 * R) := mem_ball_zero_iff.1 (b.support_eq.le n)
  rw [exp_ofReal_mul_I_re]
  refine Real.cos_pos_of_mem_Ioo (abs_lt.1 ?_)
  calc _ = 2 * π * |t| * |x| := by simp
    _ ≤ 2 * π * |t| * R := by gcongr
    _ < 2 * π * (1 / (4 * R)) * R := by gcongr
    _ = _ := by field_simp; norm_num

end GaussianFoundations.HeckeCharacters₂

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Papers.arxiv_2404_19647.Defs
public import Papers.arxiv_2404_19647.ZetaKernel

import PaperLib.Analysis.MellinTransform.Inversion
import PaperLib.Analysis.MellinTransform.Strip
import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LSeries.Classical
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import TauCeti.Analysis.Contour.WorkedExamples.HalfDisc.SineIntegral
import TauCeti.Analysis.MellinInversion
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Conrey, "Character Sums and the
   Riemann Hypothesis", arXiv:2404.19647, https://arxiv.org/abs/2404.19647. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Mellin Inversion Lemmas for `arXiv:2404.19647`

Mellin transform identities and Bochner and symmetric principal-value vertical-line inversion
lemmas for Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"*
(`arXiv:2404.19647`, compiled lines 229–253):

- **Lemma 1** (`mellin_sin_two_pi_div_pi`, `lemma_one_bochner`, `lemma_one_pv`):
  $\int_0^\infty (\sin(2\pi y)/\pi) y^{s-2}\,dy = X(1-s)/(1-s)$ for $0 < \mathrm{Re}(s) < 1$,
  with absolutely convergent inversion for $0 < c < 1/2$ and symmetric principal-value inversion
  for $0 < c < 1$.
- **Lemma 2 & Erratum** (`lemma_two_bochner`, `lemma_two_pv`, `erratum_lemma_two_at_one`):
  vertical inversion of $\Gamma(s)\Gamma(a)/\Gamma(s+a)\,x^{-s}$, showing absolute convergence for
  $\mathrm{Re}(a) > 1$, symmetric principal-value convergence for $\mathrm{Re}(a) > 0, x \ne 1$,
  and the boundary counterexample at $a = 1, x = 1$ where the symmetric principal value is
  $1/2 \ne 0$.
- **Lemma 3** (`lemma_three_bochner`):
  vertical inversion of $x^s / (s(s+1))$ for $c > 0, x > 0$.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L229–232: `mellin_sin_two_pi_div_pi`, `lemma_one_bochner`, `lemma_one_pv`.
- L239–244: `lemma_two_bochner`, `lemma_two_pv`, `erratum_lemma_two_at_one`.
- L248–252: `lemma_three_bochner`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Complex Filter MeasureTheory Real Set
open scoped FourierTransform Interval LSeries.notation Topology

private lemma integrable_bound_of_rpow_tail {f : ℝ → ℂ} {M C T r : ℝ} (hr : 1 < r)
    (hT : 1 ≤ T) (hmeas : AEStronglyMeasurable f volume)
    (hloc : ∀ t : ℝ, |t| ≤ T → ‖f t‖ ≤ M) (htail : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ C * |t| ^ (-r)) :
    Integrable f volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let K : ℝ := max (max M 0 * (1 + T) ^ r) (max C 0 * (2 : ℝ) ^ r)
  have hmaj : Integrable (fun t : ℝ ↦ K * (1 + |t|) ^ (-r)) volume := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)).const_mul K
  refine hmaj.mono' hmeas (.of_forall fun t ↦ ?_)
  have h1t : 0 < 1 + |t| := by positivity
  rcases le_total |t| T with hle | hge
  · have h1 : (1 + |t|) ^ r ≤ (1 + T) ^ r := Real.rpow_le_rpow h1t.le (by linarith) hr0.le
    calc ‖f t‖ ≤ max M 0 * ((1 + |t|) ^ r * (1 + |t|) ^ (-r)) := by
          rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
          exact (hloc t hle).trans (le_max_left _ _)
      _ ≤ (max M 0 * (1 + T) ^ r) * (1 + |t|) ^ (-r) := by rw [← mul_assoc]; gcongr
      _ ≤ K * (1 + |t|) ^ (-r) := by gcongr; exact le_max_left _ _
  · have ht0 : 0 < |t| := by linarith
    have h2 : (2 * |t|) ^ (-r) ≤ (1 + |t|) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos h1t (by linarith) (neg_nonpos.mpr hr0.le)
    rw [Real.mul_rpow zero_le_two ht0.le] at h2
    have h4 : |t| ^ (-r) ≤ (2 : ℝ) ^ r * (1 + |t|) ^ (-r) := by
      calc |t| ^ (-r) = (2 : ℝ) ^ r * ((2 : ℝ) ^ (-r) * |t| ^ (-r)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ r * (1 + |t|) ^ (-r) := by gcongr
    calc ‖f t‖ ≤ max C 0 * |t| ^ (-r) :=
          (htail t hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg ht0.le _))
      _ ≤ (max C 0 * (2 : ℝ) ^ r) * (1 + |t|) ^ (-r) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
      _ ≤ K * (1 + |t|) ^ (-r) := by gcongr; exact le_max_right _ _

private lemma norm_cos_pi_div_two_le (s : ℂ) :
    ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
  rw [Complex.cos]
  have him1 : ((Real.pi : ℂ) * s / 2 * Complex.I).re = -(Real.pi * s.im / 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (-((Real.pi : ℂ) * s / 2) * Complex.I).re = Real.pi * s.im / 2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖(Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) +
        Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I)) / 2‖
      ≤ (‖Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I)‖ +
          ‖Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    _ = (Real.exp (-(Real.pi * s.im / 2)) + Real.exp (Real.pi * s.im / 2)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (Real.pi * |s.im| / 2) + Real.exp (Real.pi * |s.im| / 2)) / 2 := by
        have h1 := neg_le_abs s.im; have h2 := le_abs_self s.im
        gcongr; nlinarith [Real.pi_pos]
    _ = Real.exp (Real.pi * |s.im| / 2) := by ring

private lemma exists_norm_conreyXKern_le_strip {a₀ a₁ : ℝ} (_ha₀ : 0 < a₀) (ha₁ : a₁ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (σ - 3 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hGam⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  refine ⟨2 * (2 * Real.pi) ^ (-a₀) * c₂, by positivity, fun σ hσ t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [s] at hre; linarith [hσ.2]
  rw [conreyXKern_eq_div hs_ne, conreyX_one_sub, norm_div]
  have h2pi_pow : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ (2 * Real.pi) ^ (-a₀) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre : (-s).re = -σ := by simp [s]
    rw [hre]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (neg_le_neg hσ.1)
  have hGam_bd := (hGam σ hσ t ht).2
  have him : s.im = t := by simp [s]
  have him1 : (1 - s).im = -t := by simp [s]
  have hcos_bd : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    simpa [him] using norm_cos_pi_div_two_le s
  have hden_ge : |t| ≤ ‖1 - s‖ := by
    simpa [him1, abs_neg] using Complex.abs_im_le_norm (1 - s)
  have ht0 : 0 < |t| := by linarith
  have hnum : ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤
      2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
        ≤ 2 * (2 * Real.pi) ^ (-a₀) * (c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
            Real.exp (Real.pi * |t| / 2) := by gcongr
      _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) *
            (Real.exp (-Real.pi * |t| / 2) * Real.exp (Real.pi * |t| / 2)) := by ring
      _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) := by
          rw [← Real.exp_add, show -Real.pi * |t| / 2 + Real.pi * |t| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  calc ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2)‖ / ‖1 - s‖
      ≤ (2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2)) / |t| :=
        div_le_div₀ (by positivity) hnum ht0 hden_ge
    _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 3 / 2) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']; congr 2; ring

private lemma mellinInv_eq_verticalIntegral (φ : ℂ → ℂ) (c x : ℝ) :
    mellinInv c φ x = (2 * Real.pi * Complex.I)⁻¹ *
      ∫ t : ℝ, (φ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := by
  rw [mellinInv, one_div]
  have hcast : (((2 * Real.pi)⁻¹ : ℝ) : ℂ) = (2 * Real.pi : ℂ)⁻¹ := by push_cast; rfl
  rw [Complex.real_smul, hcast, integral_mul_const]
  have hcomm : ∫ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
      φ ((c : ℂ) + (t : ℂ) * Complex.I) =
      ∫ t : ℝ, φ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) :=
    integral_congr_ae (.of_forall fun _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm])
  rw [hcomm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  generalize ∫ t : ℝ, φ ((c : ℂ) + (t : ℂ) * Complex.I) *
    (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) = A
  field_simp [Complex.I_ne_zero, hpi]

private lemma verticalSegmentIntegral_eq_mul_mellinInv_integrand
    (φ : ℂ → ℂ) (c x R : ℝ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (φ ((c : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      (2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-R)..R, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
          φ ((c : ℂ) + (t : ℂ) * Complex.I) := by
  have hcomm := intervalIntegral.integral_congr (a := -R) (b := R) (μ := volume)
    (fun t _ ↦ mul_comm (φ ((c : ℂ) + (t : ℂ) * Complex.I))
      ((x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))))
  rw [intervalIntegral.integral_mul_const, hcomm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [Complex.I_ne_zero, hpi]

private lemma tendsto_verticalSegment_shift_of_strip
    {a b c₁ c₂ x : ℝ} {φ : ℂ → ℂ}
    (hc₁ : c₁ ∈ Ioo a b) (hc₂ : c₂ ∈ Ioo a b) (hx : 0 < x)
    (hdiff : DifferentiableOn ℂ φ {s : ℂ | a < s.re ∧ s.re < b})
    (hint₁ : Complex.VerticalIntegrable φ c₁)
    (hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc (min c₁ c₂) (max c₁ c₂), ‖φ ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (φ ((c₂ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 (mellinInv c₁ φ x)) := by
  let F : ℂ → ℂ := fun s ↦ (x : ℂ) ^ (-s) * φ s
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | a < s.re ∧ s.re < b} :=
    (differentiable_id.neg.const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).differentiableOn.mul hdiff
  have hrect_zero : ∀ R : ℝ,
      (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I)) -
        (∫ σ in c₁..c₂, F (σ + (R : ℝ) * Complex.I)) +
        Complex.I * (∫ t in (-R)..R, F (c₂ + t * Complex.I)) -
        Complex.I * (∫ t in (-R)..R, F (c₁ + t * Complex.I)) = 0 := fun R ↦ by
    let z : ℂ := (c₁ : ℂ) + (-R : ℝ) * Complex.I
    let w : ℂ := (c₂ : ℂ) + (R : ℝ) * Complex.I
    have hsub : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ {s : ℂ | a < s.re ∧ s.re < b} := by
      rintro s ⟨hsre, _⟩
      simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hsre
      exact ⟨(lt_min hc₁.1 hc₂.1).trans_le hsre.1, hsre.2.trans_lt (max_lt hc₁.2 hc₂.2)⟩
    simpa [z, w, smul_eq_mul] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hF_diff.mono hsub)
  let M : ℝ := max (x ^ (-min c₁ c₂)) (x ^ (-max c₁ c₂))
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos hx _)
  have rpow_neg_le_max : ∀ σ ∈ [[c₁, c₂]], x ^ (-σ) ≤ M := fun σ hσ ↦ by
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg hσ.1)).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le (neg_le_neg hσ.2)).trans
        (le_max_right _ _)
  have hhoriz : ∀ (s_fn : ℝ → ℝ), Tendsto (fun R : ℝ ↦ |s_fn R|) atTop atTop →
      Tendsto (fun R : ℝ ↦ ∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)) atTop (𝓝 0) := by
    intro s_fn hs_top
    rw [Metric.tendsto_atTop]
    intro ε hε
    let eta : ℝ := ε / (M * |c₂ - c₁| + 1)
    have hdenom : 0 < M * |c₂ - c₁| + 1 := by positivity
    have heta : 0 < eta := div_pos hε hdenom
    obtain ⟨T₀, hT₀⟩ := hdecay eta heta
    obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (hs_top.eventually_ge_atTop T₀)
    refine ⟨R₀, fun R hR ↦ ?_⟩
    rw [dist_zero_right]
    have hbd : ∀ σ ∈ [[c₁, c₂]], ‖F ((σ : ℂ) + (s_fn R : ℂ) * Complex.I)‖ ≤ M * eta := by
      intro σ hσ; dsimp only [F]
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx]
      have hre : (-((σ : ℂ) + (s_fn R : ℂ) * Complex.I)).re = -σ := by simp
      rw [hre]
      exact mul_le_mul (rpow_neg_le_max σ hσ) (hT₀ (s_fn R) (hR₀ R hR) σ hσ)
        (norm_nonneg _) hM_pos.le
    calc ‖∫ σ in c₁..c₂, F (σ + (s_fn R : ℂ) * Complex.I)‖
        ≤ M * eta * |c₂ - c₁| := intervalIntegral.norm_integral_le_of_norm_le_const (a := c₁)
          (b := c₂) (fun σ hσ ↦ hbd σ (Set.Ioc_subset_Icc_self hσ))
      _ < (M * |c₂ - c₁| + 1) * eta := by nlinarith
      _ = ε := mul_div_cancel₀ ε hdenom.ne'
  have hbot := hhoriz (fun R ↦ -R)
    ((tendsto_abs_atTop_atTop.comp tendsto_id).congr fun R ↦ (abs_neg R).symm)
  have htop := hhoriz (fun R ↦ R) tendsto_abs_atTop_atTop
  have hV₁ := MeasureTheory.tendsto_verticalSegmentIntegral_mellinInv (c := c₁) hx hint₁
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hdiff_eq : ∀ R : ℝ,
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (φ ((c₂ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∫ t in (-R)..R, (φ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) +
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ σ in c₁..c₂, F (σ + (R : ℂ) * Complex.I)) -
          (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I))) := fun R ↦ by
    rw [verticalSegmentIntegral_eq_mul_mellinInv_integrand φ c₂ x R,
      verticalSegmentIntegral_eq_mul_mellinInv_integrand φ c₁ x R]
    have hr : Complex.I * (∫ t in (-R)..R, F (c₂ + t * Complex.I)) =
        Complex.I * (∫ t in (-R)..R, F (c₁ + t * Complex.I)) +
          ((∫ σ in c₁..c₂, F (σ + (R : ℂ) * Complex.I)) -
            (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I))) := by
      linear_combination hrect_zero R
    have hdiv := congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·) hr
    have hF1 : ∫ t in (-R)..R, (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I)) *
        φ ((c₁ : ℂ) + (t : ℂ) * Complex.I) = ∫ t in (-R)..R, F (c₁ + t * Complex.I) := rfl
    have hF2 : ∫ t in (-R)..R, (x : ℂ) ^ (-((c₂ : ℂ) + (t : ℂ) * Complex.I)) *
        φ ((c₂ : ℂ) + (t : ℂ) * Complex.I) = ∫ t in (-R)..R, F (c₂ + t * Complex.I) := rfl
    rw [hF2, hF1]
    generalize ∫ t in (-R)..R, F (c₂ + t * Complex.I) = A2 at hdiv ⊢
    generalize ∫ t in (-R)..R, F (c₁ + t * Complex.I) = A1 at hdiv ⊢
    generalize (∫ σ in c₁..c₂, F (σ + (R : ℂ) * Complex.I)) -
      (∫ σ in c₁..c₂, F (σ + (-R : ℝ) * Complex.I)) = B at hdiv ⊢
    have hmul : (2 * Real.pi * Complex.I)⁻¹ * (Complex.I * A2) =
        (2 * Real.pi : ℂ)⁻¹ * A2 := by field_simp [Complex.I_ne_zero, hpi]
    have hmul' : (2 * Real.pi * Complex.I)⁻¹ * (Complex.I * A1 + B) =
        (2 * Real.pi : ℂ)⁻¹ * A1 + (2 * Real.pi * Complex.I)⁻¹ * B := by
      field_simp [Complex.I_ne_zero, hpi]
    simpa only [hmul, hmul'] using hdiv
  have hV₁' : Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (φ ((c₁ : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (-((c₁ : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 (mellinInv c₁ φ x)) :=
    hV₁.congr fun R ↦ congrArg ((2 * Real.pi * Complex.I)⁻¹ * ·)
      (intervalIntegral.integral_congr fun _ _ ↦ by ring)
  have hlim := hV₁'.add (((htop.sub hbot).const_mul (2 * Real.pi * Complex.I)⁻¹))
  rw [sub_self, mul_zero, add_zero] at hlim
  exact hlim.congr fun R ↦ (hdiff_eq R).symm

/-! ### 2. Lemma 1: Mellin transform and inversion of `sin (2π y) / π` (`L229–232`) -/

private lemma sin_two_pi_div_pi_mellin_bounds :
    LocallyIntegrableOn (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ))
      (Ioi 0) ∧
    (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) =O[atTop] (· ^ (-(0 : ℝ))) ∧
    (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) =O[𝓝[>] 0]
      (· ^ (-(-1 : ℝ))) := by
  refine ⟨(Complex.continuous_ofReal.comp
      ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).div_const _)).locallyIntegrable.locallyIntegrableOn _,
    Asymptotics.IsBigO.of_bound Real.pi⁻¹ ?_, Asymptotics.IsBigO.of_bound 2 ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with y _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, neg_zero,
      Real.rpow_zero, Real.norm_of_nonneg zero_le_one, mul_one, div_eq_mul_inv, mul_comm]
    exact mul_le_of_le_one_right (inv_nonneg.mpr Real.pi_pos.le) (Real.abs_sin_le_one _)
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : 0 < y := hy
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos Real.pi_pos, neg_neg,
      Real.rpow_one, Real.norm_of_nonneg hy0.le]
    calc |Real.sin (2 * Real.pi * y)| / Real.pi
        ≤ (2 * Real.pi * y) / Real.pi := by
          gcongr; exact Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
      _ = 2 * y := by field_simp [Real.pi_ne_zero]

private lemma mellinConvergent_sin_two_pi_div_pi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) (s - 1) := by
  obtain ⟨hloc, htop, hbot⟩ := sin_two_pi_div_pi_mellin_bounds
  exact mellinConvergent_of_isBigO_rpow hloc htop (by simpa using hs1) hbot
    (by simp only [sub_re, one_re]; linarith)

private lemma mellin_sin_two_pi_div_pi_ofReal {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    mellin (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) ((σ : ℂ) - 1) =
      conreyXKern (σ : ℂ) := by
  have hσ_ne_one : (σ : ℂ) ≠ 1 := fun h ↦ hσ1.ne (Complex.ofReal_inj.mp h)
  have heq : EqOn
      (fun y : ℝ ↦ (y : ℂ) ^ ((σ : ℂ) - 1 - 1) •
        ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ))
      (fun y : ℝ ↦ ((y ^ (σ - 2) * (Real.sin (2 * Real.pi * y) / Real.pi) : ℝ) : ℂ))
      (Ioi 0) := fun y hy ↦ by
    dsimp only
    rw [smul_eq_mul, show ((σ : ℂ) - 1 - 1) = ((σ - 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (hy : 0 < y).le, ← Complex.ofReal_mul]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi heq]
  have hofReal :
      (∫ y in Ioi (0 : ℝ), ((y ^ (σ - 2) * (Real.sin (2 * Real.pi * y) / Real.pi) : ℝ) : ℂ)) =
      ((∫ y in Ioi (0 : ℝ), y ^ (σ - 2) * (Real.sin (2 * Real.pi * y) / Real.pi) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hofReal]
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have h_scale :
      ∫ y in Ioi (0 : ℝ), y ^ (σ - 2) * (Real.sin (2 * Real.pi * y) / Real.pi) =
        (2 * Real.pi) ^ (1 - σ) / Real.pi *
          ∫ u in Ioi (0 : ℝ), u ^ (-((1 - σ) + 1)) • Real.sin u := by
    have hrewrite : EqOn
        (fun y : ℝ ↦ y ^ (σ - 2) * (Real.sin (2 * Real.pi * y) / Real.pi))
        (fun y : ℝ ↦ (2 * Real.pi) ^ (2 - σ) / Real.pi *
          ((2 * Real.pi * y) ^ (-((1 - σ) + 1)) • Real.sin (2 * Real.pi * y)))
        (Ioi 0) := fun y hy ↦ by
      have hpow : y ^ (σ - 2) =
          (2 * Real.pi) ^ (2 - σ) * (2 * Real.pi * y) ^ (-((1 - σ) + 1)) := by
        rw [show -((1 - σ) + 1) = σ - 2 by ring, Real.mul_rpow h2pi_pos.le (hy : 0 < y).le,
          ← mul_assoc, ← Real.rpow_add h2pi_pos, show 2 - σ + (σ - 2) = 0 by ring, Real.rpow_zero,
          one_mul]
      dsimp only; rw [hpow, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hrewrite, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi (fun u : ℝ ↦ u ^ (-((1 - σ) + 1)) • Real.sin u)
        0 h2pi_pos, mul_zero, smul_eq_mul, ← mul_assoc]
    congr 1
    rw [show (2 * Real.pi)⁻¹ = (2 * Real.pi) ^ (-1 : ℝ) from (Real.rpow_neg_one _).symm,
      div_mul_eq_mul_div, ← Real.rpow_add h2pi_pos, show 2 - σ + -1 = 1 - σ by ring]
  rw [h_scale, TauCeti.integral_Ioi_rpow_mul_sin ⟨by linarith, by linarith⟩]
  have htrig_cos : Real.cos (Real.pi * (1 - σ) / 2) = Real.sin (Real.pi * σ / 2) := by
    rw [show Real.pi * (1 - σ) / 2 = Real.pi / 2 - Real.pi * σ / 2 by ring,
      Real.cos_pi_div_two_sub]
  have hsin_double : 2 * Real.sin (Real.pi * σ / 2) * Real.cos (Real.pi * σ / 2) =
      Real.sin (Real.pi * σ) := by
    simpa [two_mul] using (Real.sin_two_mul (Real.pi * σ / 2)).symm
  have hsin_half_ne : Real.sin (Real.pi * σ / 2) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hsin_ne : Real.sin (Real.pi * σ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])).ne'
  have hGam_inv : (Real.Gamma (1 - σ))⁻¹ = Real.Gamma σ * Real.sin (Real.pi * σ) / Real.pi := by
    have hGam1_ne : Real.Gamma σ ≠ 0 := (Real.Gamma_pos_of_pos hσ0).ne'
    calc (Real.Gamma (1 - σ))⁻¹ = Real.Gamma σ / (Real.Gamma σ * Real.Gamma (1 - σ)) := by
          field_simp [hGam1_ne]
      _ = Real.Gamma σ * Real.sin (Real.pi * σ) / Real.pi := by
          rw [Real.Gamma_mul_Gamma_one_sub σ]; field_simp [Real.pi_ne_zero, hsin_ne]
  have hpow : (2 * Real.pi) ^ (1 - σ) = (2 * Real.pi) * (2 * Real.pi) ^ (-σ) := by
    rw [show (1 - σ : ℝ) = 1 + (-σ) by ring, Real.rpow_add h2pi_pos, Real.rpow_one]
  have hreal_val :
      (2 * Real.pi) ^ (1 - σ) / Real.pi *
        ((Real.Gamma (1 - σ + 1))⁻¹ * (Real.pi / (2 * Real.cos (Real.pi * (1 - σ) / 2)))) =
      2 * (2 * Real.pi) ^ (-σ) * Real.Gamma σ * Real.cos (Real.pi * σ / 2) / (1 - σ) := by
    rw [htrig_cos, Real.Gamma_add_one (by linarith), mul_inv, hGam_inv, hpow, ← hsin_double]
    have h1σ : 1 - σ ≠ 0 := by linarith
    field_simp [Real.pi_ne_zero, hsin_half_ne, h1σ]
  rw [hreal_val, conreyXKern_eq_div hσ_ne_one, conreyX_one_sub]
  push_cast
  rw [show (-(σ : ℂ)) = ((-σ : ℝ) : ℂ) by push_cast; rfl,
    show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_cpow h2pi_pos.le, Complex.Gamma_ofReal]

/-- **Lemma 1 (Mellin transform identity)**: for `0 < Re s < 1`,
`mellin (fun y ↦ sin (2π y) / π) (s - 1) = X(1 - s) / (1 - s)` (`conreyXKern s`). -/
theorem mellin_sin_two_pi_div_pi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    mellin (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) (s - 1) =
      conreyXKern s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < 1}
  have hU_conn : IsPreconnected U :=
    ((convex_halfSpace_re_gt (0 : ℝ)).inter (convex_halfSpace_re_lt (1 : ℝ))).isPreconnected
  obtain ⟨hloc, htop, hbot⟩ := sin_two_pi_div_pi_mellin_bounds
  have hm_an := analyticOnNhd_mellin_verticalStrip hloc htop hbot
  have hg_an : AnalyticOnNhd ℂ
      (fun z : ℂ ↦
        mellin (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) (z - 1)) U :=
    fun z hz ↦ AnalyticAt.comp (g := mellin _) (f := fun w : ℂ ↦ w - 1)
      (hm_an (z - 1) ⟨by simpa using hz.1, by simpa using hz.2⟩)
      (analyticAt_id.sub analyticAt_const)
  have hk_an : AnalyticOnNhd ℂ conreyXKern U := fun z hz ↦
    analyticAt_conreyXKern fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp only [neg_re, natCast_re] at hre
      linarith [hz.1, Nat.cast_nonneg (α := ℝ) n]
  have hfreq : ∃ᶠ z in 𝓝[≠] (1 / 2 : ℂ),
      mellin (fun y : ℝ ↦ ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) (z - 1) =
        conreyXKern z := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨W, hW_open, hW_mem, hWV⟩ := mem_nhdsWithin.mp hV
    obtain ⟨r, hr_pos, hrW⟩ := Metric.isOpen_iff.mp hW_open (1 / 2 : ℂ) hW_mem
    let t : ℝ := 1 / 2 + min (r / 2) (1 / 4)
    have ht_pos : 0 < t := by
      dsimp [t]; linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
    have ht_lt : t < 1 := by dsimp [t]; linarith [min_le_right (r / 2) (1 / 4)]
    refine ⟨(t : ℂ), hWV ⟨hrW ?_, ?_⟩, mellin_sin_two_pi_div_pi_ofReal ht_pos ht_lt⟩
    · rw [Metric.mem_ball, dist_eq_norm,
        show (t : ℂ) - (1 / 2 : ℂ) = ((min (r / 2) (1 / 4) : ℝ) : ℂ) by simp [t],
        Complex.norm_real, Real.norm_of_nonneg (le_min (by linarith) (by norm_num))]
      exact (min_le_left _ _).trans_lt (by linarith)
    · intro h
      have hre := congrArg Complex.re h
      simp only [ofReal_re, one_div, inv_re, re_ofNat, normSq_ofNat, t] at hre
      linarith [lt_min (half_pos hr_pos) (by norm_num : (0 : ℝ) < 1 / 4)]
  exact hg_an.eqOn_of_preconnected_of_frequently_eq hk_an hU_conn
    ⟨by norm_num, by norm_num⟩ hfreq ⟨hs0, hs1⟩

theorem verticalIntegrable_conreyXKern {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    Complex.VerticalIntegrable conreyXKern c := by
  obtain ⟨C, _, hC⟩ := exists_norm_conreyXKern_le_strip hc0 (by linarith : c < 1)
  have hcont : Continuous (fun t : ℝ ↦ conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I)) :=
    continuous_iff_continuousAt.mpr fun t ↦ ContinuousAt.comp (g := conreyXKern)
      (f := fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * Complex.I)
      (analyticAt_conreyXKern fun n hn ↦ by
        have hre := congrArg Complex.re hn; simp at hre
        linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt (by fun_prop)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Icc (-1) 1)
  refine integrable_bound_of_rpow_tail (r := 3 / 2 - c) (T := 1) (M := M) (C := C)
    (by linarith) le_rfl hcont.aestronglyMeasurable
    (fun t ht ↦ hM t (abs_le.mp ht))
    (fun t ht ↦ by simpa [neg_sub] using hC c (left_mem_Icc.mpr le_rfl) t ht)

/-- **Lemma 1 (Bochner integral version)**: for `0 < c < 1 / 2` and `y > 0`, the vertical
integrand `conreyXKern s * y ^ (1 - s)` is integrable along `Re s = c` and its Mellin
inversion equals `sin (2π y) / π`. -/
theorem lemma_one_bochner {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (hy : 0 < y) :
    Complex.VerticalIntegrable (fun s ↦ conreyXKern s * (y : ℂ) ^ (1 - s)) c ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
        ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ) := by
  have hint_kern : Complex.VerticalIntegrable conreyXKern c :=
    verticalIntegrable_conreyXKern hc0 hc1
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hint_prod : Complex.VerticalIntegrable (fun s ↦ conreyXKern s * (y : ℂ) ^ (1 - s)) c := by
    have hpow : (fun t : ℝ ↦ conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
        (y : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) =
        fun t : ℝ ↦ (y : ℂ) * ((y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) •
          conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I)) := by
      ext t; rw [smul_eq_mul, sub_eq_add_neg, Complex.cpow_add 1 _ hy_ne, Complex.cpow_one]; ring
    rw [Complex.VerticalIntegrable, hpow]
    exact (hint_kern.integrable_cpow_smul hy).const_mul (y : ℂ)
  refine ⟨hint_prod, ?_⟩
  let g₀ : ℝ → ℂ := fun t : ℝ ↦ ((Real.sin (2 * Real.pi * t) / Real.pi : ℝ) : ℂ)
  let f₁ : ℝ → ℂ := fun t : ℝ ↦ (t : ℂ) ^ (-1 : ℂ) * g₀ t
  have hf₁_conv : MellinConvergent f₁ c := by
    have heq : EqOn (fun t : ℝ ↦ (t : ℂ) ^ ((c : ℂ) - 1) • f₁ t)
        (fun t : ℝ ↦ (t : ℂ) ^ (((c : ℂ) - 1) - 1) • g₀ t) (Ioi 0) := fun t ht ↦ by
      have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt ht)
      dsimp only [f₁]
      rw [smul_eq_mul, smul_eq_mul, ← mul_assoc, ← Complex.cpow_add _ _ ht0]; congr 2
    exact (integrableOn_congr_fun heq measurableSet_Ioi).mpr
      (mellinConvergent_sin_two_pi_div_pi (by simpa using hc0)
        (by simpa using (by linarith : c < 1)))
  have hm_eq : ∀ t : ℝ, mellin f₁ ((c : ℂ) + (t : ℂ) * Complex.I) =
      conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ by
    have hsm : mellin (fun t : ℝ ↦ (t : ℂ) ^ (-1 : ℂ) • g₀ t) ((c : ℂ) + (t : ℂ) * Complex.I) =
        mellin g₀ (((c : ℂ) + (t : ℂ) * Complex.I) + (-1 : ℂ)) := mellin_cpow_smul g₀ _ (-1)
    change mellin (fun t : ℝ ↦ (t : ℂ) ^ (-1 : ℂ) • g₀ t) _ = _
    rw [hsm, show ((c : ℂ) + (t : ℂ) * Complex.I) + (-1 : ℂ) =
      ((c : ℂ) + (t : ℂ) * Complex.I) - 1 by ring]
    exact mellin_sin_two_pi_div_pi (by simp [hc0]) (by simp; linarith)
  have hint_m : Complex.VerticalIntegrable (mellin f₁) c :=
    Integrable.congr hint_kern (.of_forall fun t ↦ (hm_eq t).symm)
  have hae' : mellinInv c conreyXKern =ᵐ[volume.restrict (Ioi 0)] f₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, mellinInv_mellin_ae_eq hf₁_conv hint_m]
      with z _ hzd
    exact (show mellinInv c (mellin f₁) z = mellinInv c conreyXKern z by
      simp only [mellinInv, hm_eq]).symm.trans hzd
  have hf₁_cont : ContinuousOn f₁ (Ioi 0) :=
    (continuousOn_of_forall_continuousAt fun _ hz ↦
      Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (ne_of_gt hz))).mul
      (Complex.continuous_ofReal.comp ((Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).div_const _)).continuousOn
  have hy_val : (y : ℂ) * mellinInv c conreyXKern y =
      ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ) := by
    rw [Measure.eqOn_open_of_ae_eq hae' isOpen_Ioi (continuousOn_mellinInv hint_kern) hf₁_cont hy]
    dsimp only [f₁, g₀]; rw [← mul_assoc, Complex.cpow_neg_one, mul_inv_cancel₀ hy_ne, one_mul]
  have hscale : (y : ℂ) * ∫ t : ℝ, (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
      (y : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      ∫ t : ℝ, (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
        (y : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := by
    rw [← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [sub_eq_add_neg, Complex.cpow_add 1 _ hy_ne, Complex.cpow_one]; ring
  rw [← hy_val, mellinInv_eq_verticalIntegral, mul_left_comm, hscale]

/-- **Lemma 1 (symmetric principal value for `0 < c < 1`)**: for every `0 < c < 1` and `y > 0`,
`(2π i)⁻¹ ∫_{c - iR}^{c + iR} conreyXKern(s) y^{1-s} ds → sin (2π y) / π` as `R → +∞`. -/
theorem lemma_one_pv {c y : ℝ} (hc0 : 0 < c) (hc1 : c < 1) (hy : 0 < y) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
          (y : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ)) := by
  let a₀ : ℝ := min (1 / 4 : ℝ) c
  let a₁ : ℝ := max (1 / 4 : ℝ) c
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_conreyXKern_le_strip
    (lt_min (by norm_num) hc0 : 0 < a₀) (max_lt (by norm_num) hc1 : a₁ < 1)
  have hdiff : DifferentiableOn ℂ conreyXKern {s : ℂ | 0 < s.re ∧ s.re < 1} := fun s hs ↦
    (analyticAt_conreyXKern fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp only [neg_re, natCast_re] at hre
      linarith [hs.1, Nat.cast_nonneg (α := ℝ) n]).differentiableAt.differentiableWithinAt
  have hdecay : ∀ ε > 0, ∃ T₀ : ℝ, ∀ t : ℝ, T₀ ≤ |t| →
      ∀ σ ∈ Icc a₀ a₁, ‖conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ ε := fun ε hε ↦ by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp
      ((tendsto_rpow_neg_atTop (by dsimp [a₁]; linarith [max_lt (by norm_num : (1/4:ℝ) < 1) hc1] :
        0 < 3 / 2 - a₁)).eventually (Iio_mem_nhds (div_pos hε hC_pos)))
    refine ⟨max 1 T₁, fun t ht σ hσ ↦ ?_⟩
    have ht1 : 1 ≤ |t| := (le_max_left 1 T₁).trans ht
    have hexp : σ - 3 / 2 ≤ -(3 / 2 - a₁) := by linarith [hσ.2]
    calc ‖conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (σ - 3 / 2) := hC σ hσ t ht1
      _ ≤ C * |t| ^ (-(3 / 2 - a₁)) := by gcongr
      _ ≤ C * (ε / C) := by gcongr; exact (hT₁ |t| ((le_max_right 1 T₁).trans ht)).le
      _ = ε := mul_div_cancel₀ ε hC_pos.ne'
  have hshift := tendsto_verticalSegment_shift_of_strip
    (a := 0) (b := 1) (c₁ := 1 / 4) (c₂ := c) (x := y) (φ := conreyXKern)
    ⟨by norm_num, by norm_num⟩ ⟨hc0, hc1⟩ hy hdiff
    (verticalIntegrable_conreyXKern (by norm_num) (by norm_num)) hdecay
  have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
  have hlim_val : (y : ℂ) * mellinInv (1 / 4) conreyXKern y =
      ((Real.sin (2 * Real.pi * y) / Real.pi : ℝ) : ℂ) := by
    rw [mellinInv_eq_verticalIntegral,
      ← (lemma_one_bochner (c := 1 / 4) (by norm_num) (by norm_num) hy).2, mul_left_comm,
      ← integral_const_mul]
    congr 1
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [sub_eq_add_neg, Complex.cpow_add 1 _ hy_ne, Complex.cpow_one]; ring
  have hscaled := hshift.const_mul (y : ℂ)
  rw [hlim_val] at hscaled
  refine hscaled.congr fun R ↦ ?_
  rw [mul_left_comm, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [sub_eq_add_neg, Complex.cpow_add 1 _ hy_ne, Complex.cpow_one]; ring

/-! ### 3. Lemma 2: Mellin inversion of `Γ(s) Γ(a) / Γ(s + a)` and Erratum 1 (`L239–244`) -/

private noncomputable def truncOneSub (a : ℂ) (x : ℝ) : ℂ :=
  if x < 1 then ((1 - x : ℝ) : ℂ) ^ (a - 1) else 0

private lemma mellinConvergent_truncOneSub {a s : ℂ} (ha : 0 < a.re) (hs : 0 < s.re) :
    MellinConvergent (truncOneSub a) s := by
  have heq : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • truncOneSub a x)
      ((Ioo (0 : ℝ) 1).indicator (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (a - 1)))
      (Ioi 0) := fun x hx ↦ by
    rcases lt_or_ge x 1 with hx1 | hx1
    · have hmem : x ∈ Ioo (0 : ℝ) 1 := ⟨hx, hx1⟩
      simp [truncOneSub, hx1, hmem, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    · have hnmem : x ∉ Ioo (0 : ℝ) 1 := fun h ↦ not_lt_of_ge hx1 h.2
      simp [truncOneSub, not_lt.mpr hx1, hnmem]
  rw [MellinConvergent, integrableOn_congr_fun heq measurableSet_Ioi]
  exact ((integrable_indicator_iff measurableSet_Ioo).mpr
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
      (Complex.betaIntegral_convergent hs ha))).integrableOn

private lemma mellin_truncOneSub {a s : ℂ} (ha : 0 < a.re) (hs : 0 < s.re) :
    mellin (truncOneSub a) s = Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a) := by
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici (1 : ℝ)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
  have hunion : Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 ∪ Ici (1 : ℝ) := by
    ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
    exact ⟨fun hx ↦ (lt_or_ge x 1).imp (fun h ↦ ⟨hx, h⟩) id,
      fun h ↦ h.elim (fun h1 ↦ h1.1) (lt_of_lt_of_le zero_lt_one)⟩
  have hconv := mellinConvergent_truncOneSub ha hs
  rw [mellin, hunion, setIntegral_union hdisj measurableSet_Ici
    (hconv.mono_set Ioo_subset_Ioi_self) (hconv.mono_set (Ici_subset_Ioi.mpr zero_lt_one))]
  have hzero : ∫ x in Ici (1 : ℝ), (x : ℂ) ^ (s - 1) • truncOneSub a x = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [truncOneSub, not_lt.mpr (mem_Ici.mp hx)]
  have heq : EqOn (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) • truncOneSub a x)
      (fun x : ℝ ↦ (x : ℂ) ^ (s - 1) * (1 - (x : ℂ)) ^ (a - 1)) (Ioo 0 1) := fun x hx ↦ by
    simp [truncOneSub, hx.2, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hzero, add_zero, setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
  exact Complex.betaIntegral_eq_Gamma_mul_div s a hs ha

private lemma exists_norm_gamma_div_le {c : ℝ} {a : ℂ} (_hc : 0 < c) (_ha : 0 < a.re) :
    ∃ T C : ℝ, 1 ≤ T ∧ 0 < C ∧ ∀ t : ℝ, T ≤ |t| →
      ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) /
        Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a)‖ ≤ C * |t| ^ (-a.re) := by
  obtain ⟨_, c₂, _, hc₂, hG1⟩ := Complex.exists_vertical_Gamma_bounds c
  obtain ⟨d₁, _, hd₁, _, hG2⟩ := Complex.exists_vertical_Gamma_bounds (c + a.re)
  let T : ℝ := max 2 (2 * |a.im| + 2)
  have hT1 : 1 ≤ T := by linarith [le_max_left 2 (2 * |a.im| + 2)]
  have hT_aim : 2 * |a.im| + 2 ≤ T := le_max_right _ _
  let K2 : ℝ := max ((2 : ℝ) ^ (c + a.re - 1 / 2)) ((2 : ℝ) ^ (-(c + a.re - 1 / 2)))
  have hK2 : 0 < K2 := lt_max_of_lt_left (Real.rpow_pos_of_pos two_pos _)
  let C : ℝ := c₂ / d₁ * K2 * Real.exp (Real.pi * |a.im| / 2)
  refine ⟨T, C, hT1, by positivity, fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := hT1.trans ht; have ht0 : 0 < |t| := by linarith
  have hta_half : |t| / 2 ≤ |t + a.im| := by
    have htri := abs_add_le (t + a.im) (-a.im); simp only [add_neg_cancel_right, abs_neg] at htri
    linarith [show |a.im| ≤ |t| / 2 by linarith]
  have hta_pos : 0 < |t + a.im| := by linarith
  have hta1 : 1 ≤ |t + a.im| := by linarith [le_max_left 2 (2 * |a.im| + 2)]
  have hta_le : |t + a.im| ≤ 2 * |t| := by
    have htri := abs_add_le t a.im; linarith [show |a.im| ≤ |t| by linarith]
  have hshift : (c : ℂ) + (t : ℂ) * Complex.I + a =
      ((c + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * Complex.I := by apply Complex.ext <;> simp
  rw [hshift, norm_div]
  have hnum := (hG1 t ht1).2; have hden := (hG2 (t + a.im) hta1).1
  have hexp : Real.exp (Real.pi * |t + a.im| / 2) ≤
      Real.exp (Real.pi * |t| / 2) * Real.exp (Real.pi * |a.im| / 2) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, abs_add_le t a.im])
  have hrpow_inv : |t + a.im| ^ (-(c + a.re - 1 / 2)) ≤ K2 * |t| ^ (-(c + a.re - 1 / 2)) := by
    rcases le_or_gt 0 (c + a.re - 1 / 2) with he | he
    · have hle := Real.rpow_le_rpow_of_nonpos (by positivity) hta_half (neg_nonpos.mpr he)
      rw [Real.div_rpow ht0.le zero_le_two, Real.rpow_neg zero_le_two, div_inv_eq_mul, mul_comm]
        at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht0.le _))
    · have hle := Real.rpow_le_rpow hta_pos.le hta_le (neg_nonneg.mpr he.le)
      rw [Real.mul_rpow zero_le_two ht0.le] at hle
      exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht0.le _))
  have hrpow : |t| ^ (c - 1 / 2) / |t + a.im| ^ (c + a.re - 1 / 2) ≤ K2 * |t| ^ (-a.re) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hta_pos.le]
    calc |t| ^ (c - 1 / 2) * |t + a.im| ^ (-(c + a.re - 1 / 2))
        ≤ |t| ^ (c - 1 / 2) * (K2 * |t| ^ (-(c + a.re - 1 / 2))) := by gcongr
      _ = K2 * |t| ^ (-a.re) := by
          rw [mul_left_comm, ← Real.rpow_add ht0, show c - 1 / 2 + -(c + a.re - 1 / 2) = -a.re by
            ring]
  have hden0 : 0 < d₁ * |t + a.im| ^ (c + a.re - 1 / 2) *
      Real.exp (-Real.pi * |t + a.im| / 2) :=
    mul_pos (mul_pos hd₁ (Real.rpow_pos_of_pos hta_pos _)) (Real.exp_pos _)
  calc ‖Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I)‖ /
        ‖Complex.Gamma (((c + a.re : ℝ) : ℂ) + ((t + a.im : ℝ) : ℂ) * Complex.I)‖
      ≤ (c₂ * |t| ^ (c - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) /
          (d₁ * |t + a.im| ^ (c + a.re - 1 / 2) * Real.exp (-Real.pi * |t + a.im| / 2)) :=
        div_le_div₀ (by positivity) hnum hden0 hden
    _ = (c₂ / d₁) * (|t| ^ (c - 1 / 2) / |t + a.im| ^ (c + a.re - 1 / 2)) *
          (Real.exp (-Real.pi * |t| / 2) * Real.exp (Real.pi * |t + a.im| / 2)) := by
        rw [show -Real.pi * |t + a.im| / 2 = -(Real.pi * |t + a.im| / 2) by ring, Real.exp_neg]
        field_simp [hd₁.ne', (Real.rpow_pos_of_pos hta_pos _).ne']
    _ ≤ (c₂ / d₁) * (K2 * |t| ^ (-a.re)) *
          (Real.exp (-Real.pi * |t| / 2) *
            (Real.exp (Real.pi * |t| / 2) * Real.exp (Real.pi * |a.im| / 2))) := by gcongr
    _ = C * |t| ^ (-a.re) := by
        have h1 : Real.exp (-Real.pi * |t| / 2) * Real.exp (Real.pi * |t| / 2) = 1 := by
          rw [← Real.exp_add, show -Real.pi * |t| / 2 + Real.pi * |t| / 2 = 0 by ring,
            Real.exp_zero]
        dsimp only [C]; linear_combination
          (c₂ / d₁ * K2 * Real.exp (Real.pi * |a.im| / 2) * |t| ^ (-a.re)) * h1

private lemma verticalIntegrable_gamma_div {a : ℂ} {c : ℝ} (hc : 0 < c) (ha : 1 < a.re) :
    Complex.VerticalIntegrable (fun s ↦ Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a))
      c := by
  let φ : ℂ → ℂ := fun s ↦ Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a)
  obtain ⟨T, C, hT, hC, htail⟩ := exists_norm_gamma_div_le hc (by linarith)
  have hG_cont : ∀ w : ℂ, 0 < w.re →
      Continuous (fun u : ℝ ↦ Complex.Gamma (w + (u : ℂ) * Complex.I)) := fun w _ ↦
    continuous_iff_continuousAt.mpr fun _ ↦ ((Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt).comp (by fun_prop)
  have hcont : Continuous (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hG2 := (hG_cont ((c : ℂ) + (a.re : ℂ)) (by simp; linarith)).comp
      (continuous_id.add continuous_const : Continuous fun t : ℝ ↦ t + a.im)
    have hG2_eq : (fun t : ℝ ↦ Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a)) =
        fun t : ℝ ↦ Complex.Gamma (((c : ℂ) + (a.re : ℂ)) + ((t + a.im : ℝ) : ℂ) * Complex.I) :=
      funext fun u ↦ congrArg Complex.Gamma (by apply Complex.ext <;> simp)
    refine ((hG_cont (c : ℂ) (by simp [hc])).mul continuous_const).div (hG2_eq ▸ hG2) fun t ↦
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Icc (-T) T)
  refine integrable_bound_of_rpow_tail (r := a.re) (T := T) (M := M) (C := C * ‖Complex.Gamma a‖)
    ha hT hcont.aestronglyMeasurable (fun t ht ↦ hM t (abs_le.mp ht)) fun t ht ↦ by
    dsimp only [φ]; rw [mul_div_right_comm, norm_mul]
    exact (mul_le_mul_of_nonneg_right (htail t ht) (norm_nonneg _)).trans_eq (by ring)

/-- **Lemma 2 (Bochner integral version)**: for `c > 0`, `Re a > 1`, and `x > 0`, the vertical
integrand `Γ(s) Γ(a) / Γ(s + a) * x ^ (-s)` is integrable along `Re s = c` and its Mellin
inversion equals `(1 - x) ^ (a - 1)` for `0 < x < 1` and `0` for `x ≥ 1`. -/
theorem lemma_two_bochner {a : ℂ} {c x : ℝ} (hc : 0 < c) (ha : 1 < a.re) (hx : 0 < x) :
    Complex.VerticalIntegrable
        (fun s ↦ Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a) * (x : ℂ) ^ (-s)) c ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma a /
          Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
        if x < 1 then ((1 - x : ℝ) : ℂ) ^ (a - 1) else 0 := by
  let φ : ℂ → ℂ := fun s ↦ Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a)
  have hint_phi : Complex.VerticalIntegrable φ c := verticalIntegrable_gamma_div hc ha
  have hint_prod : Complex.VerticalIntegrable (fun s ↦ φ s * (x : ℂ) ^ (-s)) c := by
    rw [Complex.VerticalIntegrable, show (fun t : ℝ ↦ φ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) = fun t : ℝ ↦
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) • φ ((c : ℂ) + (t : ℂ) * Complex.I) from
        funext fun _ ↦ mul_comm _ _]
    exact hint_phi.integrable_cpow_smul hx
  refine ⟨hint_prod, ?_⟩
  have hm_eq : ∀ t : ℝ, mellin (truncOneSub a) ((c : ℂ) + (t : ℂ) * Complex.I) =
      φ ((c : ℂ) + (t : ℂ) * Complex.I) := fun t ↦ mellin_truncOneSub (by linarith) (by simp [hc])
  have hae' : mellinInv c φ =ᵐ[volume.restrict (Ioi 0)] truncOneSub a := by
    have hae := mellinInv_mellin_ae_eq
      (mellinConvergent_truncOneSub (by linarith) (by simpa using hc))
      (Integrable.congr hint_phi (.of_forall fun t ↦ (hm_eq t).symm))
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hae] with z _ hzd
    exact (show mellinInv c (mellin (truncOneSub a)) z = mellinInv c φ z by
      simp only [mellinInv, hm_eq]).symm.trans hzd
  have hcont_inv : ContinuousOn (mellinInv c φ) (Ioi 0) := continuousOn_mellinInv hint_phi
  have hval_ne1 : ∀ z ∈ Ioi (0 : ℝ), z ≠ 1 → mellinInv c φ z = truncOneSub a z := fun z hz hz1 ↦ by
    rcases lt_or_gt_of_ne hz1 with hz_lt | hz_gt
    · have hcont_Ioo : ContinuousOn (truncOneSub a) (Ioo 0 1) :=
        ContinuousOn.congr (continuousOn_of_forall_continuousAt fun y hy ↦
          ((Complex.continuousAt_ofReal_cpow_const (1 - y) (a - 1)
              (Or.inr (sub_pos.mpr hy.2).ne')).comp
            (continuousAt_const.sub continuousAt_id : ContinuousAt (fun t : ℝ ↦ 1 - t) y)))
          fun y hy ↦ by rw [truncOneSub, ite_eq_left hy.2]; rfl
      exact Measure.eqOn_open_of_ae_eq
        (ae_mono (Measure.restrict_mono Ioo_subset_Ioi_self le_rfl) hae')
        isOpen_Ioo (hcont_inv.mono Ioo_subset_Ioi_self) hcont_Ioo ⟨hz, hz_lt⟩
    · have hcont_Ioi : ContinuousOn (truncOneSub a) (Ioi 1) :=
        ContinuousOn.congr continuousOn_const fun y hy ↦ by
          rw [truncOneSub, ite_eq_right (fun h ↦ (not_lt.mpr (le_of_lt hy) h).elim)]
      exact Measure.eqOn_open_of_ae_eq
        (ae_mono (Measure.restrict_mono (Ioi_subset_Ioi zero_le_one) le_rfl) hae')
        isOpen_Ioi (hcont_inv.mono (Ioi_subset_Ioi zero_le_one)) hcont_Ioi hz_gt
  have hval_one : mellinInv c φ 1 = 0 := tendsto_nhds_unique
    ((hcont_inv.continuousAt (Ioi_mem_nhds zero_lt_one)).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 1)))
    (tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with z hz
      have hz1 : 1 < z := hz
      simp [hval_ne1 z (lt_trans zero_lt_one hz1) (ne_of_gt hz1), truncOneSub,
        not_lt.mpr (le_of_lt hz1)]))
  have hx_val : mellinInv c φ x = truncOneSub a x := by
    by_cases hx1 : x = 1
    · subst hx1; simpa [truncOneSub] using hval_one
    · exact hval_ne1 x hx hx1
  rw [mellinInv_eq_verticalIntegral] at hx_val
  exact hx_val

private lemma truncOneSub_exp_integrable {a : ℂ} {c : ℝ} (hc : 0 < c) (ha : 0 < a.re) :
    IntegrableOn (fun v : ℝ ↦ ((1 - Real.exp (-v) : ℝ) : ℂ) ^ (a - 1) *
      Complex.exp (-(c : ℂ) * (v : ℂ))) (Ioi 0) volume := by
  have hm := (MeasureTheory.mellinConvergent_ofReal_iff_integrable_mellinLogPullback
    (f := truncOneSub a) (σ := c)).mp (mellinConvergent_truncOneSub ha (by simpa using hc))
  refine (hm.integrableOn (s := Ioi 0)).congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
  have hlt : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hv : 0 < v))
  rw [MeasureTheory.mellinLogPullback_apply, truncOneSub, ite_eq_left hlt, Complex.real_smul,
    Complex.ofReal_exp]; push_cast; ring

private lemma beta_exp_subst {a s : ℂ} (ha : 0 < a.re) (hs : 0 < s.re) :
    Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a) =
      ∫ v in Ioi (0 : ℝ), Complex.exp (-s * (v : ℂ)) *
        ((1 - Real.exp (-v) : ℝ) : ℂ) ^ (a - 1) := by
  rw [← mellin_truncOneSub ha hs, mellin, ← MeasureTheory.integral_comp_exp,
    ← MeasureTheory.integral_neg_eq_self (fun v : ℝ ↦ Real.exp v •
      ((Real.exp v : ℂ) ^ (s - 1) • truncOneSub a (Real.exp v))) volume,
    ← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
      (fun v hv ↦ by
        have hle : 0 ≤ -v := by linarith [not_lt.mp (by simpa using hv : ¬ 0 < v)]
        simp [truncOneSub, not_lt.mpr (Real.one_le_exp hle)])]
  refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
  have hexp : Real.exp (-v) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hv : 0 < v))
  have hpow : (Real.exp (-v) : ℂ) * (Real.exp (-v) : ℂ) ^ (s - 1) =
      Complex.exp (-s * (v : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _),
      Complex.log_exp (by simp [Real.pi_pos]) (by simp [Real.pi_pos.le]), ← Complex.exp_add]
    congr 1; ring
  simp only [Real.exp_neg]
  rw [show ((Real.exp v)⁻¹ : ℝ) = Real.exp (-v) from (Real.exp_neg v).symm,
    truncOneSub, ite_eq_left hexp, Complex.real_smul, smul_eq_mul, ← mul_assoc, hpow]

private lemma exp_sub_neg_mul_I (x : ℝ) :
    Complex.exp ((x : ℂ) * Complex.I) - Complex.exp (-((x : ℂ) * Complex.I)) =
      2 * Complex.I * (Real.sin x : ℂ) := by
  rw [Complex.exp_neg, Complex.exp_mul_I]
  have hid : (Complex.cos (x : ℂ) + Complex.sin (x : ℂ) * Complex.I) *
      (Complex.cos (x : ℂ) - Complex.sin (x : ℂ) * Complex.I) = 1 := by
    calc _ = Complex.cos (x : ℂ) ^ 2 - Complex.sin (x : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = Complex.cos (x : ℂ) ^ 2 + Complex.sin (x : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
      _ = 1 := Complex.cos_sq_add_sin_sq _
  rw [inv_eq_of_mul_eq_one_right hid, ← Complex.ofReal_sin]; ring

private lemma dirichlet_kernel_eval (R u : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ t in (-R)..R, Complex.exp ((-(t : ℂ) * (u : ℂ)) * Complex.I) =
      ((R * Real.sinc (R * u) / Real.pi : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  by_cases hu : u = 0
  · subst hu; simp only [Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, Real.sinc_zero, mul_one, Complex.real_smul]
    push_cast; field_simp [hpi]; ring
  · rcases eq_or_ne R 0 with rfl | hR
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hR hu),
        show (fun t : ℝ ↦ Complex.exp ((-(t : ℂ) * (u : ℂ)) * Complex.I)) =
          fun t : ℝ ↦ Complex.exp ((-(u : ℂ) * Complex.I) * (t : ℂ)) from
          funext fun _ ↦ congrArg Complex.exp (by ring),
        integral_exp_mul_complex (mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr hu))
          Complex.I_ne_zero),
        show -(u : ℂ) * Complex.I * (R : ℂ) = -(((R * u : ℝ) : ℂ) * Complex.I) by push_cast; ring,
        show -(u : ℂ) * Complex.I * ((-R : ℝ) : ℂ) = (((R * u : ℝ) : ℂ) * Complex.I) by
          push_cast; ring,
        show Complex.exp (-(((R * u : ℝ) : ℂ) * Complex.I)) -
          Complex.exp (((R * u : ℝ) : ℂ) * Complex.I) =
          -(Complex.exp (((R * u : ℝ) : ℂ) * Complex.I) -
            Complex.exp (-(((R * u : ℝ) : ℂ) * Complex.I))) by ring,
        exp_sub_neg_mul_I]
      push_cast; field_simp [hpi, Complex.ofReal_ne_zero.mpr hu, Complex.ofReal_ne_zero.mpr hR,
        Complex.I_ne_zero]

private lemma tendsto_sinc_tail_Ioi {h : ℝ → ℂ} (hh : Integrable h volume) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun R : ℝ ↦ ∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u)
      atTop (𝓝 0) := by
  let g : ℝ → ℂ := (Ioi d).indicator fun w ↦ h w / (w : ℂ)
  have hg_div : IntegrableOn (fun w : ℝ ↦ h w / (w : ℂ)) (Ioi d) volume := by
    have hcont_inv : ContinuousOn (fun w : ℝ ↦ (w : ℂ)⁻¹) (Ioi d) :=
      Complex.continuous_ofReal.continuousOn.inv₀
        fun w hw ↦ Complex.ofReal_ne_zero.mpr (hd.trans (hw : d < w)).ne'
    have hmeas : AEStronglyMeasurable (fun w : ℝ ↦ h w * (w : ℂ)⁻¹) (volume.restrict (Ioi d)) :=
      (hh.integrableOn.mono_set (Ioi_subset_Ioi hd.le)).aestronglyMeasurable.mul
        (hcont_inv.aestronglyMeasurable measurableSet_Ioi)
    refine ((hh.integrableOn.mono_set (Ioi_subset_Ioi hd.le)).norm.const_mul d⁻¹).mono'
      (hmeas.congr (.of_forall fun w ↦ (div_eq_mul_inv (h w) (w : ℂ)).symm))
      ((ae_restrict_mem measurableSet_Ioi).mono fun w hw ↦ ?_)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hd.trans hw).le, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hd (hw : d < w).le) (norm_nonneg _)
  have hg_int : Integrable g volume := (integrable_indicator_iff measurableSet_Ioi).mpr hg_div
  have heq : ∀ R : ℝ, (∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ v : ℝ, Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • g v) -
          (∫ v : ℝ, Real.fourierChar (-(v * (R / (2 * Real.pi)))) • g v)) := fun R ↦ by
    have hint : ∀ f : ℝ, Integrable (fun v : ℝ ↦ Real.fourierChar (-(v * f)) • g v) volume :=
      fun f ↦ hg_int.norm.mono'
        (((Real.continuous_fourierChar.comp (by fun_prop)).aestronglyMeasurable).smul
          hg_int.aestronglyMeasurable)
        (.of_forall fun v ↦ by rw [Circle.smul_def, norm_smul, Circle.norm_coe, one_mul])
    rw [← integral_sub (hint _) (hint _)]
    have hsub : (∫ v : ℝ, Real.fourierChar (-(v * (-R / (2 * Real.pi)))) • g v -
        Real.fourierChar (-(v * (R / (2 * Real.pi)))) • g v) =
        ∫ v : ℝ, (Ioi d).indicator
          (fun w ↦ 2 * Complex.I * (Real.sin (R * w) : ℂ) / (w : ℂ) * h w) v := by
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Ioi d
      · simp only [g, hv, Set.indicator_of_mem, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply]
        have hv0 : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hd.trans hv).ne'
        rw [show ((2 * Real.pi * -(v * (-R / (2 * Real.pi))) : ℝ) : ℂ) = ((R * v : ℝ) : ℂ) by
              push_cast; field_simp [Real.pi_ne_zero],
            show ((2 * Real.pi * -(v * (R / (2 * Real.pi))) : ℝ) : ℂ) = -((R * v : ℝ) : ℂ) by
              push_cast; field_simp [Real.pi_ne_zero],
            show (-((R * v : ℝ) : ℂ)) * Complex.I = -(((R * v : ℝ) : ℂ) * Complex.I) by ring,
            ← sub_mul, exp_sub_neg_mul_I]; field_simp [hv0]
      · simp [g, hv]
    rw [hsub, integral_indicator measurableSet_Ioi, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv_pos : 0 < v := hd.trans hv
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [Complex.real_smul]
    rcases eq_or_ne R 0 with rfl | hR
    · simp
    · rw [Real.sinc_of_ne_zero (mul_ne_zero hR hv_pos.ne'), Complex.ofReal_sin]
      push_cast; field_simp [hpi, Complex.ofReal_ne_zero.mpr hv_pos.ne',
        Complex.ofReal_ne_zero.mpr hR, Complex.I_ne_zero]
  have hf_ten := Real.tendsto_integral_exp_smul_cocompact g
  have hneg : Tendsto (fun R : ℝ ↦ -R / (2 * Real.pi)) atTop (cocompact ℝ) :=
    atBot_le_cocompact.trans'
      ((Filter.tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const (by positivity))
  have hpos : Tendsto (fun R : ℝ ↦ R / (2 * Real.pi)) atTop (cocompact ℝ) :=
    atTop_le_cocompact.trans' (tendsto_id.atTop_div_const (by positivity))
  have hlim := ((hf_ten.comp hneg).sub (hf_ten.comp hpos)).const_mul (2 * Real.pi * Complex.I)⁻¹
  rw [sub_self, mul_zero] at hlim
  exact hlim.congr fun R ↦ (heq R).symm

private lemma tendsto_sinc_dirichlet {h : ℝ → ℂ} {Lval : ℂ} (hh_int : Integrable h volume)
    (hh0 : h 0 = Lval) {K d₁ : ℝ} (hd₁ : 0 < d₁)
    (hLip : ∀ u ∈ Ioo (-d₁) d₁, ‖h u - Lval‖ ≤ K * |u|) :
    Tendsto (fun R : ℝ ↦ ∫ u : ℝ, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u)
      atTop (𝓝 Lval) := by
  have hconst_strip : ∀ d > 0, Tendsto (fun R : ℝ ↦ ∫ v in Ioo (-d) d,
      (R * Real.sinc (R * v) / Real.pi : ℝ) • Lval) atTop (𝓝 Lval) := fun d hd ↦ by
    have heq : ∀ R > 0, (∫ v in Ioo (-d) d, (R * Real.sinc (R * v) / Real.pi : ℝ) • Lval) =
        (((2 / Real.pi : ℝ) * ∫ u in (0 : ℝ)..(R * d), Real.sin u / u : ℝ) : ℂ) * Lval := by
      intro R hR
      rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by linarith),
        show (fun v : ℝ ↦ (R * Real.sinc (R * v) / Real.pi : ℝ) • Lval) = fun v : ℝ ↦
          ((R * Real.sinc (R * v) / Real.pi : ℝ) : ℂ) * Lval from
            funext fun _ ↦ Complex.real_smul,
        intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal]
      have hneg := intervalIntegral.integral_comp_neg Real.sinc (a := 0) (b := R * d)
      simp only [Real.sinc_neg, neg_zero] at hneg
      have hnz : ∀ᵐ u ∂volume, u ≠ (0 : ℝ) := by rw [ae_iff]; simp
      have hsin_eq :
          ∫ u in (0 : ℝ)..(R * d), Real.sinc u = ∫ u in (0 : ℝ)..(R * d), Real.sin u / u :=
        intervalIntegral.integral_congr_ae (hnz.mono fun u hu _ ↦ Real.sinc_of_ne_zero hu)
      congr 2
      · rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_mul_left Real.sinc hR.ne',
          show R * (-d) = -(R * d) by ring, smul_eq_mul,
          (intervalIntegral.integral_add_adjacent_intervals
            (Real.continuous_sinc.intervalIntegrable _ _)
            (Real.continuous_sinc.intervalIntegrable _ _)).symm,
          ← hneg, ← two_mul, hsin_eq]
        field_simp [hR.ne', Real.pi_ne_zero]
    have hlim_real : Tendsto (fun R : ℝ ↦ (2 / Real.pi : ℝ) * ∫ u in (0 : ℝ)..(R * d),
        Real.sin u / u) atTop (𝓝 1) := by
      have h2 := (TauCeti.Contour.tendsto_integral_sin_div_atTop.comp
        (tendsto_id.atTop_mul_const hd)).const_mul (2 / Real.pi : ℝ)
      rwa [(show (2 / Real.pi : ℝ) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero])] at h2
    have hlim_c := (Complex.continuous_ofReal.continuousAt.tendsto.comp hlim_real).mul_const Lval
    rw [Complex.ofReal_one, one_mul] at hlim_c
    exact hlim_c.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ (heq R hR).symm)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := min d₁ (ε / (4 * (max K 0 + 1)))
  have hK0 : 0 ≤ max K 0 := le_max_right _ _
  have hd : 0 < d := lt_min hd₁ (by positivity)
  have hsub_bd : ∀ R > 0,
      ‖∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)‖ ≤ ε / 2 := by
    intro R hR
    have hbd_pt : ∀ u ∈ Ioo (-d) d,
        ‖(R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)‖ ≤ (max K 0 + 1) / Real.pi := by
      intro u hu; rw [norm_smul, Real.norm_eq_abs]
      by_cases hu0 : u = 0
      · subst hu0; rw [hh0, sub_self, norm_zero, mul_zero]; positivity
      · have hu1 : u ∈ Ioo (-d₁) d₁ :=
          ⟨(neg_le_neg (min_le_left _ _)).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩
        rw [Real.sinc_of_ne_zero (mul_ne_zero hR.ne' hu0),
          show R * (Real.sin (R * u) / (R * u)) / Real.pi =
            Real.sin (R * u) / (Real.pi * u) by field_simp [hR.ne', hu0],
          abs_div, abs_mul, abs_of_pos Real.pi_pos]
        have hpu : 0 < Real.pi * |u| := mul_pos Real.pi_pos (abs_pos.mpr hu0)
        calc |Real.sin (R * u)| / (Real.pi * |u|) * ‖h u - Lval‖
            ≤ 1 / (Real.pi * |u|) * (max K 0 * |u|) := by
              gcongr
              · exact Real.abs_sin_le_one _
              · exact (hLip u hu1).trans (by gcongr; exact le_max_left _ _)
          _ = max K 0 / Real.pi := by field_simp [Real.pi_ne_zero, (abs_pos.mpr hu0).ne']
          _ ≤ (max K 0 + 1) / Real.pi := by gcongr; linarith
    have hnorm := norm_setIntegral_le_of_norm_le_const
      (hs := measure_Ioo_lt_top (μ := (volume : Measure ℝ))) (C := (max K 0 + 1) / Real.pi) hbd_pt
    rw [Real.volume_real_Ioo_of_le (by linarith)] at hnorm
    have hd_le : d ≤ ε / (4 * (max K 0 + 1)) := min_le_right _ _
    have hpi2 : 2 ≤ Real.pi := Real.two_le_pi
    have hK1 : max K 0 + 1 ≠ 0 := by linarith
    calc ‖∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)‖
        ≤ ((max K 0 + 1) / Real.pi) * (2 * d) := by
          simpa only [sub_neg_eq_add, two_mul] using hnorm
      _ ≤ ((max K 0 + 1) / 2) * (2 * (ε / (4 * (max K 0 + 1)))) := by gcongr
      _ ≤ ε / 2 := by
          rw [(show ((max K 0 + 1) / 2) * (2 * (ε / (4 * (max K 0 + 1)))) =
            ε / 4 by field_simp [hK1])]; linarith
  have hsplit_eq : ∀ R > 0, (∫ u : ℝ, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) - Lval =
      ((∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)) +
        ((∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval) - Lval)) +
      ((∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
        ∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) := fun R hR ↦ by
    have hint_all :
        Integrable (fun u : ℝ ↦ (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) volume := by
      refine (hh_int.norm.const_mul (R / Real.pi)).mono'
        (((continuous_const.mul (Real.continuous_sinc.comp
          (continuous_const.mul continuous_id))).div_const _).aestronglyMeasurable.smul
          hh_int.aestronglyMeasurable) (.of_forall fun u ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hR, abs_of_pos Real.pi_pos]
      calc R * |Real.sinc (R * u)| / Real.pi * ‖h u‖ ≤ R * 1 / Real.pi * ‖h u‖ := by
            gcongr; exact Real.abs_sinc_le_one _
        _ = R / Real.pi * ‖h u‖ := by ring
    have h_union : (Iio (-d) ∪ Ioo (-d) d ∪ Ioi d : Set ℝ) =ᵐ[volume] (univ : Set ℝ) := by
      rw [MeasureTheory.ae_eq_set]
      refine ⟨by simp, measure_mono_null (fun u hu ↦ ?_)
        (({-d, d} : Set ℝ).toFinite.measure_zero volume)⟩
      simp only [Set.mem_sdiff, mem_univ, mem_union, mem_Iio, mem_Ioo, mem_Ioi, not_or, not_lt,
        not_and, true_and, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
      exact (eq_or_lt_of_le hu.1.1).elim (fun e ↦ Or.inl e.symm)
        (fun g ↦ Or.inr (le_antisymm hu.2 (hu.1.2 g)))
    have hdecomp : (∫ u : ℝ, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) =
        (∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
        (∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
        (∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) := by
      have hsub1 : (∫ u in (Iio (-d) ∪ Ioo (-d) d ∪ Ioi d : Set ℝ),
          (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) =
          (∫ u in (Iio (-d) ∪ Ioo (-d) d : Set ℝ),
            (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
            ∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u :=
        setIntegral_union (Set.disjoint_left.mpr fun _ hab hc ↦ hab.elim
          (fun ha ↦ by linarith [mem_Iio.mp ha, mem_Ioi.mp hc])
          fun hb ↦ not_lt_of_ge (le_of_lt hc) hb.2) measurableSet_Ioi
          (hint_all.integrableOn.union hint_all.integrableOn) hint_all.integrableOn
      have hsub2 : (∫ u in (Iio (-d) ∪ Ioo (-d) d : Set ℝ),
          (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) =
          (∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
            ∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u :=
        setIntegral_union (Set.disjoint_left.mpr fun _ ha hb ↦ not_lt_of_ge hb.1.le ha)
          measurableSet_Ioo hint_all.integrableOn hint_all.integrableOn
      rw [← MeasureTheory.setIntegral_univ, ← MeasureTheory.setIntegral_congr_set h_union,
        hsub1, hsub2]
    have hintL : IntegrableOn (fun u : ℝ ↦ (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval)
        (Ioo (-d) d) volume :=
      (((continuous_const.mul (Real.continuous_sinc.comp
        (continuous_const.mul continuous_id))).div_const _).smul
          continuous_const).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    have hIoo_sub : ∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval) =
        (∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) -
          (∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval) := by
      rw [show (fun u : ℝ ↦ (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)) = fun u ↦
          (R * Real.sinc (R * u) / Real.pi : ℝ) • h u -
            (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval from funext fun _ ↦ smul_sub _ _ _,
        integral_sub hint_all.integrableOn hintL]
    rw [hdecomp, hIoo_sub]; abel
  have hconst_zero : Tendsto (fun R : ℝ ↦
      (∫ v in Ioo (-d) d, (R * Real.sinc (R * v) / Real.pi : ℝ) • Lval) - Lval) atTop (𝓝 0) := by
    simpa only [sub_self] using (hconst_strip d hd).sub_const Lval
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp hconst_zero (ε / 6) (by positivity)
  obtain ⟨R₂, hR₂⟩ :=
    Metric.tendsto_atTop.mp (tendsto_sinc_tail_Ioi hh_int hd) (ε / 6) (by positivity)
  have hlim_neg : Tendsto
      (fun R : ℝ ↦ ∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) atTop (𝓝 0) :=
    (tendsto_sinc_tail_Ioi hh_int.comp_neg hd).congr fun R ↦ by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi d
        (fun u : ℝ ↦ (R * Real.sinc (R * u) / Real.pi : ℝ) • h u)]
      exact (setIntegral_congr_fun measurableSet_Ioi
        fun u _ ↦ by simp [mul_neg, Real.sinc_neg]).symm
  obtain ⟨R₃, hR₃⟩ := Metric.tendsto_atTop.mp hlim_neg (ε / 6) (by positivity)
  refine ⟨max 1 (max R₁ (max R₂ R₃)), fun R hR ↦ ?_⟩
  have hR0 : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hR)
  have h1 := hR₁ R ((le_max_left R₁ _).trans ((le_max_right 1 _).trans hR))
  have h2 := hR₂ R
    ((le_max_left R₂ R₃).trans ((le_max_right R₁ _).trans ((le_max_right 1 _).trans hR)))
  have h3 := hR₃ R
    ((le_max_right R₂ R₃).trans ((le_max_right R₁ _).trans ((le_max_right 1 _).trans hR)))
  simp only [dist_zero_right] at h1 h2 h3
  rw [dist_eq_norm, hsplit_eq R hR0]
  calc ‖((∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)) +
          ((∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval) - Lval)) +
        ((∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) +
          ∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u)‖
      ≤ (‖∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • (h u - Lval)‖ +
          ‖(∫ u in Ioo (-d) d, (R * Real.sinc (R * u) / Real.pi : ℝ) • Lval) - Lval‖) +
        (‖∫ u in Ioi d, (R * Real.sinc (R * u) / Real.pi : ℝ) • h u‖ +
          ‖∫ u in Iio (-d), (R * Real.sinc (R * u) / Real.pi : ℝ) • h u‖) :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ < (ε / 2 + ε / 6) + (ε / 6 + ε / 6) := by linarith [hsub_bd R hR0]
    _ = ε := by ring

/-- **Lemma 2 (symmetric principal value)**: for `c > 0`, `Re a > 0`, `x > 0`, and `x ≠ 1`,
`(2π i)⁻¹ ∫_{c - iR}^{c + iR} Γ(s) Γ(a) / Γ(s + a) x^{-s} ds` converges as `R → +∞` to
`(1 - x) ^ (a - 1)` for `0 < x < 1` and `0` for `x > 1`. -/
theorem lemma_two_pv {a : ℂ} {c x : ℝ} (hc : 0 < c) (ha : 0 < a.re) (hx : 0 < x)
    (hx1 : x ≠ 1) :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma a /
          Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 (if x < 1 then ((1 - x : ℝ) : ℂ) ^ (a - 1) else 0)) := by
  let g : ℝ → ℂ := fun v ↦ if 0 < v then
      ((1 - Real.exp (-v) : ℝ) : ℂ) ^ (a - 1) *
        Complex.exp ((-(c : ℂ)) * ((v + Real.log x : ℝ) : ℂ)) else 0
  let Lval : ℂ := if x < 1 then ((1 - x : ℝ) : ℂ) ^ (a - 1) else 0
  have hg_int : Integrable g volume := by
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr
      (truncOneSub_exp_integrable hc ha)).mul_const ((x ^ (-c) : ℝ) : ℂ)).congr
      (.of_forall fun v ↦ ?_)
    by_cases hv : 0 < v
    · have hv' : v ∈ Ioi (0 : ℝ) := hv
      simp only [hv', Set.indicator_of_mem, g, hv, ↓reduceIte]
      have hexp : Complex.exp (-(c : ℂ) * ((v + Real.log x : ℝ) : ℂ)) =
          Complex.exp (-(c : ℂ) * (v : ℂ)) * ((x ^ (-c) : ℝ) : ℂ) := by
        rw [Real.rpow_def_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hexp]; ring
    · simp [g, hv, show v ∉ Ioi (0 : ℝ) from hv]
  have hfubini : ∀ R : ℝ, 0 ≤ R →
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma a /
          Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + a) *
          (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      ∫ v : ℝ, (R * Real.sinc (R * (v + Real.log x)) / Real.pi : ℝ) • g v := fun R hR ↦ by
    let F : ℝ × ℝ → ℂ := fun p ↦
      Complex.exp ((-(p.1 : ℂ) * ((p.2 + Real.log x : ℝ) : ℂ)) * Complex.I) * g p.2
    have hF_int : Integrable F ((volume.restrict (Ioo (-R) R)).prod volume) := by
      have hg_meas : Measurable g := Measurable.ite measurableSet_Ioi
        (((Complex.continuous_ofReal.comp (continuous_const.sub
          (Real.continuous_exp.comp continuous_neg))).measurable.pow_const _).mul
          (Continuous.measurable (by fun_prop))) measurable_const
      refine ((integrableOn_const (C := (1 : ℝ)) (hs := measure_Ioo_lt_top.ne)).mul_prod
        hg_int.norm).mono'
        (((Continuous.measurable (by fun_prop)).mul
          (hg_meas.comp measurable_snd)).aestronglyMeasurable)
        (.of_forall fun p ↦ by
          dsimp only [F]; rw [norm_mul, Complex.norm_exp,
            show ((-(p.1 : ℂ) * ((p.2 + Real.log x : ℝ) : ℂ)) * Complex.I).re = 0 by
              simp [Complex.mul_re], Real.exp_zero, one_mul])
    let φ : ℂ → ℂ := fun s ↦ Complex.Gamma s * Complex.Gamma a / Complex.Gamma (s + a)
    change (2 * Real.pi * Complex.I)⁻¹ * ∫ t in (-R)..R, (φ ((c : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I = _
    rw [verticalSegmentIntegral_eq_mul_mellinInv_integrand φ c x R]
    have hinner : ∀ t : ℝ, (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) *
        φ ((c : ℂ) + (t : ℂ) * Complex.I) = ∫ v : ℝ, F (t, v) := fun t ↦ by
      dsimp only [φ]
      rw [beta_exp_subst ha (by simp [hc]),
        show (x : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) =
          Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) by
            rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
              Complex.ofReal_log hx.le]; congr 1; ring,
        ← integral_const_mul, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun v ↦ ?_)
      by_cases hv : 0 < v
      · simp only [hv, mem_Ioi, Set.indicator_of_mem, F, g, ↓reduceIte]
        have hexp : Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) *
            Complex.exp (-((c : ℂ) + (t : ℂ) * Complex.I) * (v : ℂ)) =
            Complex.exp ((-(t : ℂ) * ((v + Real.log x : ℝ) : ℂ)) * Complex.I) *
              Complex.exp ((-(c : ℂ)) * ((v + Real.log x : ℝ) : ℂ)) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        rw [← mul_assoc, hexp]; ring
      · simp [F, g, hv]
    have hneg_le : -R ≤ R := by linarith
    have hswap : (∫ t in Ioo (-R) R, ∫ v : ℝ, F (t, v)) = ∫ v : ℝ, ∫ t in Ioo (-R) R, F (t, v) := by
      have h1 := MeasureTheory.integral_prod F hF_int
      have h2 := MeasureTheory.integral_prod_symm F hF_int; rwa [h1] at h2
    rw [intervalIntegral.integral_of_le hneg_le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ hinner t, hswap, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun v ↦ ?_)
    have hmul_v : (2 * Real.pi : ℂ)⁻¹ * ∫ t in Ioo (-R) R, F (t, v) = ((2 * Real.pi : ℂ)⁻¹ *
        ∫ t in (-R)..R, Complex.exp ((-(t : ℂ) * ((v + Real.log x : ℝ) : ℂ)) * Complex.I)) *
          g v := by
      dsimp only [F]; rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le hneg_le, intervalIntegral.integral_mul_const]; ring
    dsimp only; rw [hmul_v, dirichlet_kernel_eval R (v + Real.log x), Complex.real_smul]
  let h : ℝ → ℂ := fun u ↦ g (u - Real.log x)
  have hh_int : Integrable h volume := hg_int.comp_sub_right (Real.log x)
  have hh0 : h 0 = Lval := by
    by_cases hx_lt : x < 1
    · dsimp only [h, g, Lval]
      rw [ite_eq_left (by linarith [Real.log_neg hx hx_lt]), ite_eq_left hx_lt, zero_sub,
        neg_neg, Real.exp_log hx, show (-Real.log x + Real.log x : ℝ) = 0 by ring,
        Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
    · have hnot0 : ¬ 0 < 0 - Real.log x := by
        linarith [Real.log_pos (lt_of_le_of_ne (not_lt.mp hx_lt) hx1.symm)]
      dsimp only [h, g, Lval]
      rw [ite_eq_right (fun h ↦ (hnot0 h).elim), ite_eq_right (fun h ↦ (hx_lt h).elim)]
  have hLip_ex : ∃ K : ℝ, ∃ d₁ : ℝ, 0 < d₁ ∧ ∀ u ∈ Ioo (-d₁) d₁, ‖h u - Lval‖ ≤ K * |u| := by
    by_cases hx_lt : x < 1
    · let r₁ : ℝ := (-Real.log x) / 2
      have hr₁ : 0 < r₁ := by dsimp [r₁]; linarith [Real.log_neg hx hx_lt]
      let F₀ : ℝ → ℂ := fun u ↦
        ((1 - Real.exp (-(u - Real.log x)) : ℝ) : ℂ) ^ (a - 1) * Complex.exp (-(c : ℂ) * (u : ℂ))
      have hF₀_diff : DifferentiableAt ℝ F₀ 0 := by
        have h1x : 0 < 1 - Real.exp (-(0 - Real.log x)) := by
          rw [zero_sub, neg_neg, Real.exp_log hx]; linarith
        have hinner : DifferentiableAt ℝ
            (fun u : ℝ ↦ ((1 - Real.exp (-(u - Real.log x)) : ℝ) : ℂ)) 0 :=
          Complex.ofRealCLM.differentiableAt.comp 0 ((differentiableAt_const 1).sub
            (Real.differentiableAt_exp.comp (0 : ℝ) (differentiableAt_id.sub_const _).neg))
        exact (DifferentiableAt.comp (g := fun z : ℂ ↦ z ^ (a - 1))
          (f := fun u : ℝ ↦ ((1 - Real.exp (-(u - Real.log x)) : ℝ) : ℂ)) 0
          (((Complex.hasStrictDerivAt_cpow_const
            (Or.inl h1x)).hasDerivAt.differentiableAt).restrictScalars ℝ) hinner).mul
          ((((differentiableAt_const (-(c : ℂ))).mul Complex.ofRealCLM.differentiableAt) :
            DifferentiableAt ℝ (fun u : ℝ ↦ -(c : ℂ) * (u : ℂ)) 0).cexp)
      have hF₀_val : F₀ 0 = Lval := by
        dsimp only [F₀, Lval]; rw [zero_sub, neg_neg, Real.exp_log hx, Complex.ofReal_zero,
          mul_zero, Complex.exp_zero, mul_one, ite_eq_left hx_lt]
      obtain ⟨r₂, hr₂, hr₂_bd⟩ := Metric.eventually_nhds_iff.mp
        (hF₀_diff.hasDerivAt.isLittleO.bound (c := 1) zero_lt_one)
      refine ⟨‖deriv F₀ 0‖ + 1, min r₁ r₂, lt_min hr₁ hr₂, fun u hu ↦ ?_⟩
      have hu_pos : 0 < u - Real.log x := by
        have := hu.1; have hle : min r₁ r₂ ≤ r₁ := min_le_left _ _
        dsimp [r₁] at hle; linarith [Real.log_neg hx hx_lt]
      have hdist : dist u 0 < r₂ := by
        simpa [Real.dist_eq, sub_zero, abs_lt] using
          ⟨(neg_le_neg (min_le_right r₁ r₂)).trans_lt hu.1, hu.2.trans_le (min_le_right r₁ r₂)⟩
      rw [show h u = F₀ u by simp only [h, g, ite_eq_left hu_pos, F₀, sub_add_cancel], ← hF₀_val]
      calc ‖F₀ u - F₀ 0‖ ≤ ‖F₀ u - F₀ 0 - u • deriv F₀ 0‖ + ‖u • deriv F₀ 0‖ := by
            simpa only [sub_add_cancel] using
              norm_add_le (F₀ u - F₀ 0 - u • deriv F₀ 0) (u • deriv F₀ 0)
        _ ≤ 1 * ‖u - 0‖ + ‖u • deriv F₀ 0‖ := by gcongr; simpa [sub_zero] using hr₂_bd hdist
        _ = (‖deriv F₀ 0‖ + 1) * |u| := by rw [sub_zero, norm_smul, Real.norm_eq_abs]; ring
    · have hlog_pos : 0 < Real.log x := Real.log_pos (lt_of_le_of_ne (not_lt.mp hx_lt) hx1.symm)
      refine ⟨0, Real.log x / 2, by positivity, fun u hu ↦ ?_⟩
      have hu_not : ¬ 0 < u - Real.log x := by linarith [hu.2]
      dsimp only [h, g, Lval]
      rw [ite_eq_right_iff.mpr (fun h ↦ (hu_not h).elim),
        ite_eq_right_iff.mpr (fun h ↦ (hx_lt h).elim), sub_self, norm_zero, zero_mul]
  obtain ⟨K, d₁, hd₁, hLip⟩ := hLip_ex
  refine (tendsto_sinc_dirichlet hh_int hh0 hd₁ hLip).congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  rw [hfubini R hR, ← MeasureTheory.integral_add_right_eq_self
    (fun u : ℝ ↦ (R * Real.sinc (R * u) / Real.pi : ℝ) • h u) (Real.log x)]
  exact integral_congr_ae (.of_forall fun v ↦ by simp [h, add_sub_cancel_right])

/-- **Erratum 1 (`L240–241`)**: at `a = 1`, `c = 1`, and `x = 1`, the symmetric principal value of
`(2π i)⁻¹ ∫_{1 - iR}^{1 + iR} Γ(s) Γ(1) / Γ(s + 1) 1^{-s} ds` equals `1 / 2 ≠ 0`, disproving the
blanket claim `0` for `x ≥ 1` when `Re a ≤ 1`. -/
theorem erratum_lemma_two_at_one :
    Tendsto
      (fun R : ℝ ↦ (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma 1 /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 1) *
          ((1 : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 (1 / 2 : ℂ)) := by
  have heq : ∀ R : ℝ,
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-R)..R, (Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma 1 /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 1) *
          ((1 : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      ((Real.arctan R / Real.pi : ℝ) : ℂ) := fun R ↦ by
    have hint_eq :
        ∫ t in (-R)..R, (Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma 1 /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 1) *
          ((1 : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
        Complex.I * ∫ t in (-R)..R, (((1 + t ^ 2)⁻¹ : ℝ) : ℂ) -
          Complex.I * ((t * (1 + t ^ 2)⁻¹ : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      have hs0 : (1 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre
      have h1m : (1 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; simp at hre
      have hGne := Complex.Gamma_ne_zero_of_re_pos
        (by simp : (0 : ℝ) < ((1 : ℂ) + (t : ℂ) * Complex.I).re)
      have hden : ((1 : ℂ) + (t : ℂ) * Complex.I) * ((1 : ℂ) - (t : ℂ) * Complex.I) =
          ((1 + t ^ 2 : ℝ) : ℂ) := by
        calc _ = 1 - (t : ℂ) ^ 2 * Complex.I ^ 2 := by ring
          _ = ((1 + t ^ 2 : ℝ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
      have hpos' : (1 : ℂ) + (t : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < 1 + t ^ 2).ne'
      rw [Complex.Gamma_add_one _ hs0, Complex.Gamma_one, mul_one, Complex.ofReal_one,
        Complex.one_cpow, mul_one, (show Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) /
          (((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I)) =
          ((1 : ℂ) - (t : ℂ) * Complex.I) / ((1 + t ^ 2 : ℝ) : ℂ) by
            rw [← hden]; field_simp [hGne, hs0, h1m])]
      push_cast; field_simp [hpos']
    have h1 : IntervalIntegrable (fun t : ℝ ↦ (((1 + t ^ 2)⁻¹ : ℝ) : ℂ)) volume (-R) R :=
      (Complex.continuous_ofReal.comp
        (Continuous.inv₀ (by fun_prop) fun _ ↦ by positivity)).intervalIntegrable _ _
    have h2 : IntervalIntegrable (fun t : ℝ ↦ Complex.I * ((t * (1 + t ^ 2)⁻¹ : ℝ) : ℂ))
        volume (-R) R :=
      (continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.mul (Continuous.inv₀ (by fun_prop)
          fun _ ↦ by positivity)))).intervalIntegrable _ _
    have hodd : ∫ t in (-R)..R, t * (1 + t ^ 2)⁻¹ = 0 := by
      have hneg := intervalIntegral.integral_comp_neg (fun t : ℝ ↦ t * (1 + t ^ 2)⁻¹)
        (a := -R) (b := R)
      simp only [neg_neg, neg_sq, neg_mul, intervalIntegral.integral_neg] at hneg; linarith
    have heven : ∫ t in (-R)..R, (1 + t ^ 2)⁻¹ = 2 * Real.arctan R := by
      rw [integral_inv_one_add_sq, Real.arctan_neg]; ring
    rw [hint_eq, intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hodd, heven,
      Complex.ofReal_zero, mul_zero, sub_zero]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [Complex.I_ne_zero, hpi]
  have hlim := Complex.continuous_ofReal.continuousAt.tendsto.comp
    ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const Real.pi)
  rw [(show (((Real.pi / 2 / Real.pi : ℝ) : ℂ)) = (1 / 2 : ℂ) by
    push_cast; field_simp [Real.pi_ne_zero])] at hlim
  exact hlim.congr fun R ↦ (heq R).symm

/-! ### 4. Lemma 3: Mellin inversion of `x^s / (s (s + 1))` (`L248–252`) -/

/-- **Lemma 3**: for `c > 0` and `x > 0`, the vertical integrand `x ^ s / (s * (s + 1))` is
integrable along `Re s = c` and `(2π i)⁻¹ ∫_{(c)} x ^ s / (s * (s + 1)) ds` equals
`1 - 1 / x` for `x > 1` and `0` for `0 < x ≤ 1`. -/
theorem lemma_three_bochner {c x : ℝ} (hc : 0 < c) (hx : 0 < x) :
    Complex.VerticalIntegrable (fun s ↦ (x : ℂ) ^ s / (s * (s + 1))) c ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (((x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)))) *
          Complex.I =
        if 1 < x then (1 - 1 / x : ℂ) else 0 := by
  have hxinv : 0 < x⁻¹ := inv_pos.mpr hx
  have h2 := lemma_two_bochner (a := (2 : ℂ)) (c := c) (x := x⁻¹) hc (by norm_num) hxinv
  have hcongr : ∀ t : ℝ,
      (x : ℂ) ^ ((c : ℂ) + (t : ℂ) * Complex.I) /
          (((c : ℂ) + (t : ℂ) * Complex.I) * ((c : ℂ) + (t : ℂ) * Complex.I + 1)) =
        Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma 2 /
          Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 2) *
          ((x⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I)) := fun t ↦ by
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hs : 0 < s.re := by simp [s, hc]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs
    have hs1 : s + 1 ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp at hre; linarith
    have hpow : ((x⁻¹ : ℝ) : ℂ) ^ (-s) = (x : ℂ) ^ s := by
      have hpi_ne : (x : ℂ).arg ≠ Real.pi := by
        rw [Complex.arg_ofReal_of_nonneg hx.le]; exact Real.pi_ne_zero.symm
      rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite, ite_eq_right (fun h ↦ (hpi_ne h).elim),
        Complex.cpow_neg, inv_inv]
    rw [hpow, show Complex.Gamma 2 = 1 by norm_num, show s + 2 = (s + 1) + 1 by ring,
      Complex.Gamma_add_one (s + 1) hs1, Complex.Gamma_add_one s hs0]
    field_simp [hs0, hs1, Complex.Gamma_ne_zero_of_re_pos hs]
  refine ⟨h2.1.congr (.of_forall fun t ↦ by simpa only [Complex.ofReal_inv] using (hcongr t).symm),
    ?_⟩
  have h2v := h2.2
  rw [integral_congr_ae (.of_forall fun t ↦ congrArg (· * Complex.I) (hcongr t)),
    show (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, (Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I) *
      Complex.Gamma 2 / Complex.Gamma ((c : ℂ) + (t : ℂ) * Complex.I + 2) *
      ((x⁻¹ : ℝ) : ℂ) ^ (-((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      if x⁻¹ < 1 then ((1 - x⁻¹ : ℝ) : ℂ) ^ ((2 : ℂ) - 1) else 0 by
        simpa only [Complex.ofReal_inv] using h2v]
  by_cases hxgt : 1 < x
  · rw [ite_eq_left hxgt, ite_eq_left (inv_lt_one_of_one_lt₀ hxgt), show (2 : ℂ) - 1 = 1 by ring,
      Complex.cpow_one]
    push_cast; simp [one_div]
  · have hinv_ge : ¬ x⁻¹ < 1 := not_lt.mpr ((one_le_inv₀ hx).mpr (not_lt.mp hxgt))
    rw [ite_eq_right (fun h ↦ (hxgt h).elim), ite_eq_right (fun h ↦ (hinv_ge h).elim)]

end Papers.arxiv_2404_19647

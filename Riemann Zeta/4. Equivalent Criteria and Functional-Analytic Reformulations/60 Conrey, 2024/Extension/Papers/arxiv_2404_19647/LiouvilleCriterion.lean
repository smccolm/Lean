module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_19647.Defs
public import Papers.arxiv_2404_19647.ZetaKernel

import PaperLib.Analysis.MellinTransform.Landau
import PaperLib.NumberTheory.LSeries.Classical
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Papers.arxiv_2404_19647.CharacterCriterion
import Papers.arxiv_2404_19647.MellinLemmas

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
# Liouville Nonnegativity Criterion and Theorems 1 and 3 for `arXiv:2404.19647`

Formalization of Conrey's Liouville nonnegativity criterion (Theorem 1 and its general-interval
extension), character nonnegativity criterion (Theorem 3, the `q ≡ 3 [MOD 4]` variant, and the
implication from Conjecture 1) for Brian Conrey's paper *"Character Sums and the Riemann
Hypothesis"* (`arXiv:2404.19647`, compiled lines 55–69, 120–129, 259–285):

- `conreyF_mellin_eq_conreyZetaIntegrand`: Mellin transform representation
  $\int_0^\infty f(y) y^{s-2}\,dy = \pi X(1-s)\zeta(2s+2)/((1-s)\zeta(s+1))$ on
  $0 < \mathrm{Re}(s) < 1$, with integrability on $(0, A)$ for $\mathrm{Re}(s) > 0$ and on
  $(0, \infty)$ for $0 < \mathrm{Re}(s) < 1$.
- `conreyFPrimitive`, `conreyI2`: the antiderivative $F(x) = \int_0^x f(t)\,dt$ (vanishing at
  every integer and globally bounded) and the analytically continued upper Mellin tail $I_2(s)$
  on $\mathrm{Re}(s) < 2$.
- `conrey_theorem_one_of_pos`, `conrey_theorem_one`: if $f(x) \ge 0$ on $[0, \delta]$ for some
  $\delta > 0$ (in particular $\delta = 1/4$), then the Riemann Hypothesis holds (proved under
  standard Lean axioms via
  `MeasureTheory.mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi`).
- `conrey_theorem_three`, `conrey_theorem_three_of_pos`, `conrey_theorem_three_modEq_four`,
  `conrey_rh_of_conreyConj1`: corresponding character criteria and implication from Conjecture 1.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L55–57, L62–63, L259–285: `conreyF_mellin_eq_conreyZetaIntegrand`, `conreyFPrimitive`,
  `conreyI2`, `conrey_theorem_one_of_pos`, `conrey_theorem_one`.
- L120–129, L220–222: `conrey_theorem_three`, `conrey_theorem_three_of_pos`,
  `conrey_theorem_three_modEq_four`, `conrey_rh_of_conreyConj1`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Complex Filter MeasureTheory Real Set
open scoped Interval Topology

/-! ### 1. Integrability and Mellin transform of `conreyF` -/

private lemma one_add_abs_log_le_mul_rpow {y ε : ℝ} (hy0 : 0 < y) (hy1 : y ≤ 1)
    (hε : 0 < ε) :
    1 + |Real.log y| ≤ (1 + ε⁻¹) * y ^ (-ε) := by
  have hy_inv : 1 ≤ y⁻¹ := one_le_inv₀ hy0 |>.mpr hy1
  have hrpow_inv : (y⁻¹) ^ ε = y ^ (-ε) := by
    rw [Real.inv_rpow hy0.le, Real.rpow_neg hy0.le]
  have hrpow_ge_one : 1 ≤ y ^ (-ε) := by
    rw [← hrpow_inv]
    exact Real.one_le_rpow hy_inv hε.le
  have hlog_neg : Real.log y ≤ 0 := Real.log_nonpos hy0.le hy1
  have hlog_bound : |Real.log y| ≤ ε⁻¹ * y ^ (-ε) := by
    rw [abs_of_nonpos hlog_neg, ← Real.log_inv]
    have hlog_pow : Real.log ((y⁻¹) ^ ε) = ε * Real.log (y⁻¹) :=
      Real.log_rpow (inv_pos.mpr hy0) ε
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (inv_pos.mpr hy0) ε)
    have h1 : ε * Real.log (y⁻¹) ≤ (y⁻¹) ^ ε := by linarith
    calc Real.log (y⁻¹) = ε⁻¹ * (ε * Real.log (y⁻¹)) := by field_simp [hε.ne']
      _ ≤ ε⁻¹ * (y⁻¹) ^ ε := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)
      _ = ε⁻¹ * y ^ (-ε) := by rw [hrpow_inv]
  nlinarith

private lemma continuousOn_conreyF_mul_cpow (s : ℂ) :
    ContinuousOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Ioi 0) := by
  refine (Complex.continuous_ofReal.comp continuous_conreyF).continuousOn.mul ?_
  intro y hy
  exact (Complex.continuousAt_ofReal_cpow_const y (s - 2)
    (Or.inr (ne_of_gt hy))).continuousWithinAt

private lemma integrableOn_conreyF_mul_cpow_Ioc_one {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Ioc 0 1) := by
  set ε : ℝ := s.re / 2
  have hε : 0 < ε := half_pos hs
  have hmaj : IntegrableOn (fun y : ℝ ↦ 12 * (1 + ε⁻¹) * y ^ (s.re / 2 - 1)) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < s.re / 2 - 1))).const_mul _
  refine Integrable.mono' hmaj
    (((continuousOn_conreyF_mul_cpow s).mono Set.Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rcases hy with ⟨hy0, hy1⟩
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, re_ofNat]
  have hF := abs_conreyF_le_mul_one_add_abs_log hy0
  have hlog := one_add_abs_log_le_mul_rpow hy0 hy1 hε
  have hpow_prod : y * y ^ (-ε) * y ^ (s.re - 2) = y ^ (s.re / 2 - 1) := by
    have h1 : y * y ^ (-ε) = y ^ (1 - ε) := by
      rw [mul_comm, ← Real.rpow_add_one hy0.ne']
      congr 1; ring
    rw [h1, ← Real.rpow_add hy0]
    congr 1; simp only [ε]; ring
  calc |conreyF y| * y ^ (s.re - 2)
      ≤ (12 * y * (1 + |Real.log y|)) * y ^ (s.re - 2) := by gcongr
    _ ≤ (12 * y * ((1 + ε⁻¹) * y ^ (-ε))) * y ^ (s.re - 2) := by gcongr
    _ = 12 * (1 + ε⁻¹) * (y * y ^ (-ε) * y ^ (s.re - 2)) := by ring
    _ = 12 * (1 + ε⁻¹) * y ^ (s.re / 2 - 1) := by rw [hpow_prod]

/-- Integrability of `y ↦ (conreyF y : ℂ) * y ^ (s - 2)` on `(0, A)` for every `Re(s) > 0`. -/
theorem integrableOn_conreyF_mul_cpow_Ioo {s : ℂ} (hs : 0 < s.re) (A : ℝ) :
    IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Ioo 0 A) := by
  rcases le_or_gt A 1 with hA | hA
  · exact (integrableOn_conreyF_mul_cpow_Ioc_one hs).mono_set
      (fun y hy ↦ ⟨hy.1, hy.2.le.trans hA⟩)
  · have hsub : Ioo (0 : ℝ) A ⊆ Ioc (0 : ℝ) 1 ∪ Icc (1 : ℝ) A := fun y hy ↦ by
      rcases le_or_gt y 1 with hy1 | hy1
      · exact Or.inl ⟨hy.1, hy1⟩
      · exact Or.inr ⟨hy1.le, hy.2.le⟩
    have hIcc_cont :
        ContinuousOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Icc 1 A) :=
      (continuousOn_conreyF_mul_cpow s).mono fun y hy ↦ zero_lt_one.trans_le hy.1
    have hIcc : IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Icc 1 A) :=
      hIcc_cont.integrableOn_Icc
    exact ((integrableOn_conreyF_mul_cpow_Ioc_one hs).union hIcc).mono_set hsub

/-- Integrability of `y ↦ (conreyF y : ℂ) * y ^ (s - 2)` on `(0, ∞)` for `0 < Re(s) < 1`. -/
theorem integrableOn_conreyF_mul_cpow_Ioi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Ioi 0) := by
  have htail : IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) (Ioi 1) := by
    have hmaj : IntegrableOn (fun y : ℝ ↦ (Real.pi ^ 2 / 6) * y ^ (s.re - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 2 < -1) zero_lt_one).const_mul _
    refine Integrable.mono' hmaj
      (((continuousOn_conreyF_mul_cpow s).mono
        (fun y hy ↦ zero_lt_one.trans hy)).aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (abs_conreyF_le y) (Real.rpow_nonneg hy0.le _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact (integrableOn_conreyF_mul_cpow_Ioc_one hs0).union htail

private lemma integrableOn_abs_sin_two_pi_mul_rpow_Ioi {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    IntegrableOn (fun y : ℝ ↦ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2)) (Ioi 0) := by
  have hmeas : Measurable (fun y : ℝ ↦ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).abs.measurable.mul
      (measurable_id.pow_const _)
  have hloc : IntegrableOn (fun y : ℝ ↦ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2)) (Ioc 0 1) := by
    have hmaj : IntegrableOn (fun y : ℝ ↦ 2 * Real.pi * y ^ (σ - 1)) (Ioc 0 1) :=
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < σ - 1))).const_mul _
    refine Integrable.mono' hmaj (hmeas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rcases hy with ⟨hy0, _⟩
    have hnn : 0 ≤ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hy0.le _)
    rw [Real.norm_of_nonneg hnn]
    have hsin : |Real.sin (2 * Real.pi * y)| ≤ 2 * Real.pi * y :=
      Real.abs_sin_le_abs.trans_eq (abs_of_pos (by positivity))
    calc |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2)
        ≤ (2 * Real.pi * y) * y ^ (σ - 2) := by gcongr
      _ = 2 * Real.pi * (y * y ^ (σ - 2)) := by ring
      _ = 2 * Real.pi * y ^ (σ - 1) := by
          congr 1; rw [mul_comm, ← Real.rpow_add_one hy0.ne']; congr 1; ring
  have htail : IntegrableOn (fun y : ℝ ↦ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2)) (Ioi 1) := by
    have hmaj : IntegrableOn (fun y : ℝ ↦ y ^ (σ - 2)) (Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith : σ - 2 < -1) zero_lt_one
    refine Integrable.mono' hmaj (hmeas.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := zero_lt_one.trans hy
    have hnn : 0 ≤ |Real.sin (2 * Real.pi * y)| * y ^ (σ - 2) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hy0.le _)
    rw [Real.norm_of_nonneg hnn]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hy0.le _) (Real.abs_sin_le_one _)
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1)]
  exact hloc.union htail

private lemma integrableOn_abs_sin_comp_mul_Ioi {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    {n : ℕ} (hn : n ≠ 0) :
    IntegrableOn
      (fun y : ℝ ↦ |Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (σ - 2))
      (Ioi 0) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbase := integrableOn_abs_sin_two_pi_mul_rpow_Ioi hσ0 hσ1
  have himg : (fun y : ℝ ↦ (n : ℝ) * y) '' Ioi 0 = Ioi 0 := by
    ext u
    simp only [mem_image, mem_Ioi]
    exact ⟨fun ⟨y, hy, h⟩ ↦ h ▸ mul_pos hn_pos hy,
      fun hu ↦ ⟨u / n, div_pos hu hn_pos, mul_div_cancel₀ u hn_pos.ne'⟩⟩
  have hderiv : ∀ y ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun y : ℝ ↦ (n : ℝ) * y) (n : ℝ) (Ioi 0) y := fun y _ ↦ by
    simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).hasDerivWithinAt
  have hinj : InjOn (fun y : ℝ ↦ (n : ℝ) * y) (Ioi 0) := fun _ _ _ _ h ↦
    mul_left_cancel₀ hn_pos.ne' h
  have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (g := fun u : ℝ ↦ |Real.sin (2 * Real.pi * u)| * u ^ (σ - 2))
  have hsub : IntegrableOn
      (fun y : ℝ ↦ (n : ℝ)⁻¹ * (|(n : ℝ)| •
        (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (σ - 2)))) (Ioi 0) :=
    (hiff.mp (himg.symm ▸ hbase)).const_mul (n : ℝ)⁻¹
  refine hsub.congr_fun (fun y _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_of_pos hn_pos, smul_eq_mul, inv_mul_cancel_left₀ hn_pos.ne']

private lemma integrableOn_conreyFTerm_mul_cpow_Ioi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (n : ℕ) :
    IntegrableOn (fun y : ℝ ↦ (conreyFTerm y n : ℂ) * (y : ℂ) ^ (s - 2)) (Ioi 0) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hcomp := integrableOn_abs_sin_comp_mul_Ioi hs0 hs1 hn
    have hmaj : IntegrableOn
        (fun y : ℝ ↦ (n : ℝ) ^ (-s.re) *
          (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)))
        (Ioi 0) :=
      hcomp.const_mul _
    have hcont : ContinuousOn (fun y : ℝ ↦ (conreyFTerm y n : ℂ) * (y : ℂ) ^ (s - 2)) (Ioi 0) := by
      refine ContinuousOn.mul ?_ (fun y hy ↦ (Complex.continuousAt_ofReal_cpow_const y (s - 2)
        (Or.inr (ne_of_gt hy))).continuousWithinAt)
      exact (Complex.continuous_ofReal.comp (by
        have hfn : (fun y : ℝ ↦ conreyFTerm y n) =
            fun y ↦ (liouville n : ℝ) * Real.sin (2 * Real.pi * n * y) / (n : ℝ) ^ 2 := by
          ext y; exact conreyFTerm_apply hn
        rw [hfn]; fun_prop)).continuousOn
    refine Integrable.mono' hmaj (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, re_ofNat, conreyFTerm_apply hn,
      abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
    have hlam : |(liouville n : ℝ)| ≤ 1 := by
      rw [liouville_apply hn]; push_cast; simp
    have hy_eq : y ^ (s.re - 2) = (n : ℝ) ^ (2 - s.re) * ((n : ℝ) * y) ^ (s.re - 2) := by
      rw [Real.mul_rpow hn_pos.le hy0.le, ← mul_assoc, ← Real.rpow_add hn_pos,
        show 2 - s.re + (s.re - 2) = 0 by ring, Real.rpow_zero, one_mul]
    have hpow_eq : (n : ℝ) ^ (2 - s.re) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-s.re) := by
      rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hn_pos]
      congr 1; ring
    calc |(liouville n : ℝ)| * |Real.sin (2 * Real.pi * n * y)| / (n : ℝ) ^ 2 * y ^ (s.re - 2)
        ≤ 1 * |Real.sin (2 * Real.pi * n * y)| / (n : ℝ) ^ 2 * y ^ (s.re - 2) := by
          gcongr
      _ = (n : ℝ) ^ (2 - s.re) / (n : ℝ) ^ 2 *
            (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)) := by
          rw [hy_eq]; ring_nf
      _ = (n : ℝ) ^ (-s.re) *
            (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)) := by
          rw [hpow_eq]

section MellinTerms

open scoped LSeries.notation

private lemma integral_conreyFTerm_mul_cpow_Ioi {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1)
    (n : ℕ) :
    (∫ y in Ioi (0 : ℝ), (conreyFTerm y n : ℂ) * (y : ℂ) ^ (s - 2)) =
      (Real.pi : ℂ) * conreyXKern s * LSeries.term ↗liouville (s + 1) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    let g₀ : ℝ → ℂ := fun u ↦ ((Real.sin (2 * Real.pi * u) / Real.pi : ℝ) : ℂ)
    have hm : (∫ u in Ioi (0 : ℝ), g₀ u * (u : ℂ) ^ (s - 2)) = conreyXKern s := by
      have hm0 := mellin_sin_two_pi_div_pi hs0 hs1
      rw [mellin] at hm0
      rw [← hm0]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      dsimp only [g₀]
      rw [smul_eq_mul, mul_comm, show s - 1 - 1 = s - 2 by ring]
    have heq : EqOn (fun y : ℝ ↦ (conreyFTerm y n : ℂ) * (y : ℂ) ^ (s - 2))
        (fun y : ℝ ↦ ((liouville n : ℂ) * (Real.pi : ℂ) / (n : ℂ) ^ 2 * (n : ℂ) ^ (2 - s)) *
          (g₀ ((n : ℝ) * y) * (((n : ℝ) * y : ℝ) : ℂ) ^ (s - 2))) (Ioi 0) := fun y hy ↦ by
      have hy0 : 0 < y := hy
      have hterm : (conreyFTerm y n : ℂ) =
          (liouville n : ℂ) * (Real.pi : ℂ) / (n : ℂ) ^ 2 * g₀ ((n : ℝ) * y) := by
        rw [conreyFTerm_apply hn]
        dsimp only [g₀]
        push_cast
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        field_simp [hpi, hnC]
      have hcpow : (y : ℂ) ^ (s - 2) =
          (n : ℂ) ^ (2 - s) * (((n : ℝ) * y : ℝ) : ℂ) ^ (s - 2) := by
        have hny : (((n : ℝ) * y : ℝ) : ℂ) ^ (s - 2) = (n : ℂ) ^ (s - 2) * (y : ℂ) ^ (s - 2) := by
          push_cast
          exact Complex.mul_cpow_ofReal_nonneg hn_pos.le hy0.le (s - 2)
        rw [hny, ← mul_assoc, ← Complex.cpow_add _ _ hnC,
          show (2 - s) + (s - 2) = 0 by ring, Complex.cpow_zero, one_mul]
      dsimp only
      rw [hterm, hcpow]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      MeasureTheory.integral_comp_mul_left_Ioi
        (fun u : ℝ ↦ g₀ u * (u : ℂ) ^ (s - 2)) 0 hn_pos,
      mul_zero, Complex.real_smul, hm, LSeries.term_of_ne_zero hn]
    have hpow : (n : ℂ) ^ (2 - s) * ((n : ℝ)⁻¹ : ℂ) / (n : ℂ) ^ 2 = ((n : ℂ) ^ (s + 1))⁻¹ := by
      have h1 : ((n : ℝ)⁻¹ : ℂ) = (n : ℂ) ^ (-1 : ℂ) := by
        push_cast; rw [Complex.cpow_neg_one]
      have h2 : ((n : ℂ) ^ 2)⁻¹ = (n : ℂ) ^ (-2 : ℂ) := by
        rw [← Complex.cpow_natCast (n : ℂ) 2, ← Complex.cpow_neg]
        norm_cast
      rw [div_eq_mul_inv, h1, h2, ← Complex.cpow_add _ _ hnC, ← Complex.cpow_add _ _ hnC,
        ← Complex.cpow_neg]
      congr 1; ring
    calc ((liouville n : ℂ) * (Real.pi : ℂ) / (n : ℂ) ^ 2 * (n : ℂ) ^ (2 - s)) *
          ((((n : ℝ)⁻¹ : ℝ) : ℂ) * conreyXKern s)
        = (Real.pi : ℂ) * conreyXKern s * (liouville n : ℂ) *
            ((n : ℂ) ^ (2 - s) * ((n : ℝ)⁻¹ : ℂ) / (n : ℂ) ^ 2) := by push_cast; ring
      _ = (Real.pi : ℂ) * conreyXKern s * ((liouville n : ℂ) / (n : ℂ) ^ (s + 1)) := by
          rw [hpow, div_eq_mul_inv]; ring

/-- Mellin transform identity (`L269`): for `0 < Re(s) < 1`,
`∫_{0}^{∞} f(y) y^{s-2} dy = π X(1-s) ζ(2s+2) / ((1-s) ζ(s+1))` (`conreyZetaIntegrand s`). -/
theorem conreyF_mellin_eq_conreyZetaIntegrand {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    (∫ y in Ioi (0 : ℝ), (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) = conreyZetaIntegrand s := by
  let F : ℕ → ℝ → ℂ := fun n y ↦ (conreyFTerm y n : ℂ) * (y : ℂ) ^ (s - 2)
  have hsum_pt : ∀ y : ℝ, (∑' n : ℕ, F n y) = (conreyF y : ℂ) * (y : ℂ) ^ (s - 2) := fun y ↦ by
    have hs_real := hasSum_conreyF y
    have hs_cplx : HasSum (fun n : ℕ ↦ (conreyFTerm y n : ℂ)) (conreyF y : ℂ) :=
      Complex.ofRealCLM.hasSum hs_real
    exact (hs_cplx.mul_right ((y : ℂ) ^ (s - 2))).tsum_eq
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Ioi 0)) :=
    integrableOn_conreyFTerm_mul_cpow_Ioi hs0 hs1
  let C : ℝ := ∫ u in Ioi (0 : ℝ), |Real.sin (2 * Real.pi * u)| * u ^ (s.re - 2)
  have hnorm_le : ∀ n : ℕ, ∫ y in Ioi (0 : ℝ), ‖F n y‖ ≤ C * (n : ℝ) ^ (-(s.re + 1)) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, conreyFTerm_zero, Complex.ofReal_zero, zero_mul, norm_zero, integral_zero,
        Nat.cast_zero]
      exact mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun u hu ↦
        mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (le_of_lt hu) _))
        (Real.rpow_nonneg le_rfl _)
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hle_pt : ∀ᵐ y ∂(volume.restrict (Ioi 0)),
          ‖F n y‖ ≤ (n : ℝ) ^ (-s.re) *
            (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
        have hy0 : 0 < y := hy
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos hy0, sub_re, re_ofNat, conreyFTerm_apply hn,
          abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
        have hlam : |(liouville n : ℝ)| ≤ 1 := by
          rw [liouville_apply hn]; push_cast; simp
        have hy_eq : y ^ (s.re - 2) = (n : ℝ) ^ (2 - s.re) * ((n : ℝ) * y) ^ (s.re - 2) := by
          rw [Real.mul_rpow hn_pos.le hy0.le, ← mul_assoc, ← Real.rpow_add hn_pos,
            show 2 - s.re + (s.re - 2) = 0 by ring, Real.rpow_zero, one_mul]
        have hpow_eq : (n : ℝ) ^ (2 - s.re) / (n : ℝ) ^ 2 = (n : ℝ) ^ (-s.re) := by
          rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_sub hn_pos]
          congr 1; ring
        calc |(liouville n : ℝ)| * |Real.sin (2 * Real.pi * n * y)| / (n : ℝ) ^ 2 * y ^ (s.re - 2)
            ≤ 1 * |Real.sin (2 * Real.pi * n * y)| / (n : ℝ) ^ 2 * y ^ (s.re - 2) := by gcongr
          _ = (n : ℝ) ^ (2 - s.re) / (n : ℝ) ^ 2 *
                (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)) := by
              rw [hy_eq]; ring_nf
          _ = (n : ℝ) ^ (-s.re) *
                (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2)) := by
              rw [hpow_eq]
      have hint_rhs : IntegrableOn
          (fun y : ℝ ↦ (n : ℝ) ^ (-s.re) *
            (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2))) (Ioi 0) :=
        (integrableOn_abs_sin_comp_mul_Ioi hs0 hs1 hn).const_mul _
      have hscale : (∫ y in Ioi (0 : ℝ), (n : ℝ) ^ (-s.re) *
            (|Real.sin (2 * Real.pi * ((n : ℝ) * y))| * ((n : ℝ) * y) ^ (s.re - 2))) =
          C * (n : ℝ) ^ (-(s.re + 1)) := by
        rw [integral_const_mul,
          MeasureTheory.integral_comp_mul_left_Ioi
            (fun u : ℝ ↦ |Real.sin (2 * Real.pi * u)| * u ^ (s.re - 2)) 0 hn_pos,
          mul_zero, smul_eq_mul]
        have hpow : (n : ℝ) ^ (-s.re) * (n : ℝ)⁻¹ = (n : ℝ) ^ (-(s.re + 1)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_add hn_pos]; ring_nf
        calc (n : ℝ) ^ (-s.re) * ((n : ℝ)⁻¹ * C) = C * ((n : ℝ) ^ (-s.re) * (n : ℝ)⁻¹) := by ring
          _ = C * (n : ℝ) ^ (-(s.re + 1)) := by rw [hpow]
      exact (integral_mono_ae (hF_int n).norm hint_rhs hle_pt).trans_eq hscale
  have hsum_maj : Summable (fun n : ℕ ↦ C * (n : ℝ) ^ (-(s.re + 1))) := by
    have hnat : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(s.re + 1))) := by
      simpa [Real.rpow_neg] using Real.summable_nat_rpow.mpr (by linarith : -(s.re + 1) < -1)
    exact hnat.mul_left C
  have hF_sum : Summable (fun n : ℕ ↦ ∫ y in Ioi (0 : ℝ), ‖F n y‖) :=
    Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hnorm_le hsum_maj
  have hitsum := integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hlhs : (∫ y in Ioi (0 : ℝ), (conreyF y : ℂ) * (y : ℂ) ^ (s - 2)) =
      ∫ y in Ioi (0 : ℝ), ∑' n : ℕ, F n y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ (hsum_pt y).symm
  rw [hlhs, ← hitsum]
  simp_rw [F, integral_conreyFTerm_mul_cpow_Ioi hs0 hs1]
  rw [tsum_mul_left]
  have hs_re1 : 1 < (s + 1).re := by simp [hs0]
  have hL : (∑' n : ℕ, LSeries.term ↗liouville (s + 1) n) =
      riemannZeta (2 * (s + 1)) / riemannZeta (s + 1) := by
    simpa only [LSeries] using ArithmeticFunction.LSeries_liouville hs_re1
  have hs0' : s ≠ 0 := fun h ↦ by simp [h] at hs0
  have hs1' : s ≠ 1 := fun h ↦ by simp [h] at hs1
  rw [hL, show 2 * (s + 1) = 2 * s + 2 by ring, conreyZetaIntegrand_eq hs0' hs1']
  ring

end MellinTerms

/-! ### 2. Antiderivative `conreyFPrimitive` and analytic continuation of `I₂(s)` -/

/-- The antiderivative $F(x) = \int_0^x f(t)\,dt$ (`L273`). -/
noncomputable def conreyFPrimitive (x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..x, conreyF t

theorem conreyFPrimitive_def :
    conreyFPrimitive = fun x ↦ ∫ t in (0 : ℝ)..x, conreyF t := by rfl

theorem conreyFPrimitive_apply (x : ℝ) :
    conreyFPrimitive x = ∫ t in (0 : ℝ)..x, conreyF t := by rfl

@[simp]
theorem conreyFPrimitive_zero : conreyFPrimitive 0 = 0 := by
  simp [conreyFPrimitive]

theorem hasDerivAt_conreyFPrimitive (x : ℝ) :
    HasDerivAt conreyFPrimitive (conreyF x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_conreyF.intervalIntegrable 0 x)
    (continuous_conreyF.stronglyMeasurableAtFilter _ _) continuous_conreyF.continuousAt

theorem continuous_conreyFPrimitive : Continuous conreyFPrimitive :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_conreyFPrimitive x).continuousAt

private lemma conreyF_periodic : Function.Periodic conreyF 1 := conreyF_add_one

@[simp]
theorem conreyFPrimitive_one : conreyFPrimitive 1 = 0 := by
  rw [conreyFPrimitive_apply, show (1 : ℝ) = 0 + 1 by norm_num,
    conreyF_periodic.intervalIntegral_add_eq 0 (-1 / 2),
    show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    show (-1 / 2 : ℝ) = -(1 / 2) by norm_num]
  have hodd : ∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), conreyF t =
      -∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), conreyF t := by
    calc ∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), conreyF t
        = ∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), conreyF (-t) := by
            simpa only [neg_neg] using
              (intervalIntegral.integral_comp_neg conreyF (a := -(1 / 2 : ℝ))
                (b := (1 / 2 : ℝ))).symm
      _ = ∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), -conreyF t := by
            refine intervalIntegral.integral_congr fun t _ ↦ conreyF_neg t
      _ = -∫ t in -(1 / 2 : ℝ)..(1 / 2 : ℝ), conreyF t := intervalIntegral.integral_neg
  linarith

@[simp]
theorem conreyFPrimitive_add_one (x : ℝ) :
    conreyFPrimitive (x + 1) = conreyFPrimitive x := by
  rw [conreyFPrimitive_apply, conreyFPrimitive_apply,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_conreyF.intervalIntegrable 0 x)
      (continuous_conreyF.intervalIntegrable x (x + 1)),
    conreyF_periodic.intervalIntegral_add_eq x 0, zero_add,
    ← conreyFPrimitive_apply 1, conreyFPrimitive_one, add_zero]

theorem conreyFPrimitive_add_int (x : ℝ) (k : ℤ) :
    conreyFPrimitive (x + k) = conreyFPrimitive x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, conreyFPrimitive_add_one, ih]
  | pred i ih =>
    have h := conreyFPrimitive_add_one (x + (-i - 1 : ℤ))
    rw [show x + ((-i - 1 : ℤ) : ℝ) + 1 = x + (-i : ℤ) by push_cast; ring] at h
    rw [← ih, ← h]

@[simp]
theorem conreyFPrimitive_natCast (n : ℕ) : conreyFPrimitive (n : ℝ) = 0 := by
  have h := conreyFPrimitive_add_int 0 n
  simpa using h

@[simp]
theorem conreyFPrimitive_intCast (k : ℤ) : conreyFPrimitive (k : ℝ) = 0 := by
  have h := conreyFPrimitive_add_int 0 k
  simpa using h

theorem abs_conreyFPrimitive_le (x : ℝ) : |conreyFPrimitive x| ≤ Real.pi ^ 2 / 6 := by
  have hper : conreyFPrimitive x = conreyFPrimitive (Int.fract x) := by
    have h := conreyFPrimitive_add_int (Int.fract x) ⌊x⌋
    rwa [Int.fract_add_floor] at h
  rw [hper, conreyFPrimitive_apply]
  have hfr0 : 0 ≤ Int.fract x := Int.fract_nonneg x
  have hfr1 : Int.fract x ≤ 1 := (Int.fract_lt_one x).le
  calc |∫ t in (0 : ℝ)..Int.fract x, conreyF t|
      = ‖∫ t in (0 : ℝ)..Int.fract x, conreyF t‖ := (Real.norm_eq_abs _).symm
    _ ≤ (Real.pi ^ 2 / 6) * |Int.fract x - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun t _ ↦ by
          simpa only [Real.norm_eq_abs] using abs_conreyF_le t
    _ = (Real.pi ^ 2 / 6) * Int.fract x := by rw [sub_zero, abs_of_nonneg hfr0]
    _ ≤ (Real.pi ^ 2 / 6) * 1 := by gcongr
    _ = Real.pi ^ 2 / 6 := mul_one _

/-- Analytically continued upper Mellin tail $I_2(s)$ on $\mathrm{Re}(s) < 2$ (`L270–278`)
with cutoff $N \ge 1$. -/
noncomputable def conreyI2 (N : ℕ) (s : ℂ) : ℂ :=
  (∫ x in ((1 / (N : ℝ)) : ℝ)..(N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) -
    (s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3)

theorem conreyI2_def (N : ℕ) :
    conreyI2 N = fun s ↦
      (∫ x in ((1 / (N : ℝ)) : ℝ)..(N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) -
        (s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3) := by
  rfl

@[simp]
theorem conreyI2_apply (N : ℕ) (s : ℂ) :
    conreyI2 N s =
      (∫ x in ((1 / (N : ℝ)) : ℝ)..(N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) -
        (s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3) := by
  rfl

private lemma integrableOn_conreyFPrimitive_mul_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : s.re < 2) :
    IntegrableOn (fun x : ℝ ↦ (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3)) (Ioi (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmaj : IntegrableOn (fun x : ℝ ↦ (Real.pi ^ 2 / 6) * x ^ (s.re - 3)) (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 3 < -1) hN_pos).const_mul _
  have hcont : ContinuousOn (fun x : ℝ ↦ (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3))
      (Ioi (N : ℝ)) :=
    (Complex.continuous_ofReal.comp continuous_conreyFPrimitive).continuousOn.mul
      fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const x (s - 3)
        (Or.inr (hN_pos.trans hx).ne')).continuousWithinAt
  refine Integrable.mono' hmaj (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx0 : 0 < x := hN_pos.trans hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, re_ofNat]
  exact mul_le_mul_of_nonneg_right (abs_conreyFPrimitive_le x) (Real.rpow_nonneg hx0.le _)

private lemma integral_conreyF_Ioi_eq_ibp {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s.re < 1) :
    (∫ x in Ioi (N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) =
      -(s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let u : ℝ → ℂ := fun x ↦ (conreyFPrimitive x : ℂ)
  let u' : ℝ → ℂ := fun x ↦ (conreyF x : ℂ)
  let v : ℝ → ℂ := fun x ↦ (x : ℂ) ^ (s - 2)
  let v' : ℝ → ℂ := fun x ↦ (s - 2) * (x : ℂ) ^ (s - 3)
  have hu : ∀ x ∈ Ioi (N : ℝ), HasDerivAt u (u' x) x := fun x _ ↦ by
    simpa [u, u'] using (hasDerivAt_conreyFPrimitive x).ofReal_comp
  have hv : ∀ x ∈ Ioi (N : ℝ), HasDerivAt v (v' x) x := fun x hx ↦ by
    have hx0 : 0 < x := hN_pos.trans hx
    have hslit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hx0)
    have hpow := ((hasDerivAt_id (x : ℂ)).cpow_const (c := s - 2) hslit).comp_ofReal
    refine hpow.congr_deriv ?_
    simp only [v', id_eq, mul_one, show s - 2 - 1 = s - 3 by ring]
  have hint_uv' : IntegrableOn (u * v') (Ioi (N : ℝ)) := by
    have hbase := integrableOn_conreyFPrimitive_mul_cpow hN (by linarith : s.re < 2)
    have hmul : IntegrableOn (fun x : ℝ ↦ (s - 2) * (u x * (x : ℂ) ^ (s - 3))) (Ioi (N : ℝ)) :=
      hbase.const_mul (s - 2)
    refine hmul.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    dsimp only [Pi.mul_def, u, v']
    ring
  have hint_u'v : IntegrableOn (u' * v) (Ioi (N : ℝ)) := by
    have hmaj : IntegrableOn (fun x : ℝ ↦ (Real.pi ^ 2 / 6) * x ^ (s.re - 2)) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 2 < -1) hN_pos).const_mul _
    refine Integrable.mono' hmaj
      (((continuousOn_conreyF_mul_cpow s).mono (fun x hx ↦ hN_pos.trans hx)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hN_pos.trans hx
    rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (abs_conreyF_le x) (Real.rpow_nonneg hx0.le _)
  have hzero : Tendsto (u * v) (𝓝[>] (N : ℝ)) (𝓝 0) := by
    have hcont_u : ContinuousAt u (N : ℝ) :=
      (Complex.continuous_ofReal.comp continuous_conreyFPrimitive).continuousAt
    have hcont_v : ContinuousAt v (N : ℝ) :=
      Complex.continuousAt_ofReal_cpow_const (N : ℝ) (s - 2) (Or.inr hN_pos.ne')
    have hlim := (hcont_u.mul hcont_v).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (N : ℝ)))
    have hval : (u * v) (N : ℝ) = 0 := by
      dsimp [u, v]
      rw [conreyFPrimitive_natCast, Complex.ofReal_zero, zero_mul]
    rwa [hval] at hlim
  have hinfty : Tendsto (u * v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd : ∀ᶠ x in atTop, ‖(u * v) x‖ ≤ (Real.pi ^ 2 / 6) * x ^ (s.re - 2) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
      rw [Pi.mul_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, re_ofNat]
      exact mul_le_mul_of_nonneg_right (abs_conreyFPrimitive_le x) (Real.rpow_nonneg hx0.le _)
    have hlim : Tendsto (fun x : ℝ ↦ (Real.pi ^ 2 / 6) * x ^ (s.re - 2)) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < -(s.re - 2))).const_mul
        (Real.pi ^ 2 / 6)
    exact squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbd hlim
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv hint_uv' hint_u'v hzero
    hinfty
  simp only [sub_self, zero_sub, u, u', v, v'] at hibp
  have hpull : (∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * ((s - 2) * (x : ℂ) ^ (s - 3))) =
      (s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by ring
  change (∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * ((s - 2) * (x : ℂ) ^ (s - 3))) =
      -(∫ x in Ioi (N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) at hibp
  rw [hpull] at hibp
  calc (∫ x in Ioi (N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))
      = -(-(∫ x in Ioi (N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))) := (neg_neg _).symm
    _ = -((s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3)) := by
        rw [← hibp]
    _ = -(s - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3) := by ring

theorem conreyI2_eq_integral_Ioi {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : s.re < 1) :
    conreyI2 N s = ∫ x in Ioi (1 / (N : ℝ)), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : 1 / (N : ℝ) ≤ (N : ℝ) := (div_le_one_of_le₀ hN_ge1 hN_pos.le).trans hN_ge1
  have hdisj : Disjoint (Ioc (1 / (N : ℝ)) (N : ℝ)) (Ioi (N : ℝ)) := Set.Ioc_disjoint_Ioi_same
  have hunion : Ioi (1 / (N : ℝ)) = Ioc (1 / (N : ℝ)) (N : ℝ) ∪ Ioi (N : ℝ) :=
    (Set.Ioc_union_Ioi_eq_Ioi hle).symm
  have hint1 : IntegrableOn (fun x : ℝ ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))
      (Ioc (1 / (N : ℝ)) (N : ℝ)) := by
    have hIcc : IntegrableOn (fun x : ℝ ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))
        (Icc (1 / (N : ℝ)) (N : ℝ)) :=
      ((continuousOn_conreyF_mul_cpow s).mono
        (fun x hx ↦ (div_pos one_pos hN_pos).trans_le (mem_Icc.mp hx).1)).integrableOn_Icc
    exact hIcc.mono_set Set.Ioc_subset_Icc_self
  have hint2 : IntegrableOn (fun x : ℝ ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) (Ioi (N : ℝ)) := by
    have hmaj : IntegrableOn (fun x : ℝ ↦ (Real.pi ^ 2 / 6) * x ^ (s.re - 2)) (Ioi (N : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : s.re - 2 < -1) hN_pos).const_mul _
    refine Integrable.mono' hmaj
      (((continuousOn_conreyF_mul_cpow s).mono (fun x hx ↦ hN_pos.trans hx)).aestronglyMeasurable
        measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := hN_pos.trans hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, re_ofNat]
    exact mul_le_mul_of_nonneg_right (abs_conreyF_le x) (Real.rpow_nonneg hx0.le _)
  rw [hunion, setIntegral_union hdisj measurableSet_Ioi hint1 hint2,
    ← intervalIntegral.integral_of_le hle, integral_conreyF_Ioi_eq_ibp hN hs, conreyI2_apply]
  ring

private lemma abs_log_le_of_mem_Icc_inv {A x : ℝ} (hA : 1 ≤ A) (hx1 : 1 / A ≤ x) (hx2 : x ≤ A) :
    |Real.log x| ≤ Real.log A := by
  have hA0 : 0 < A := zero_lt_one.trans_le hA
  have hx0 : 0 < x := (div_pos one_pos hA0).trans_le hx1
  rcases le_or_gt 1 x with hx_ge | hx_lt
  · rw [abs_of_nonneg (Real.log_nonneg hx_ge)]
    exact Real.log_le_log hx0 hx2
  · rw [abs_of_nonpos (Real.log_nonpos hx0.le hx_lt.le), ← Real.log_inv]
    have hinv : x⁻¹ ≤ A := by
      rw [inv_le_comm₀ hx0 hA0, ← one_div]
      exact hx1
    exact Real.log_le_log (inv_pos.mpr hx0) hinv

private lemma differentiable_conreyI2_left {N : ℕ} (hN : 1 ≤ N) :
    Differentiable ℂ (fun s : ℂ ↦
      ∫ x in ((1 / (N : ℝ)) : ℝ)..(N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hle : 1 / (N : ℝ) ≤ (N : ℝ) := (div_le_one_of_le₀ hN_ge1 hN_pos.le).trans hN_ge1
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s x ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2)
  let F' : ℂ → ℝ → ℂ := fun s x ↦ (conreyF x : ℂ) * ((x : ℂ) ^ (s - 2) * Complex.log (x : ℂ))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ι (1 / (N : ℝ)) N)) :=
    fun s ↦ by
      rw [Set.uIoc_of_le hle]
      exact ((continuousOn_conreyF_mul_cpow s).mono
        (fun x hx ↦ (div_pos one_pos hN_pos).trans (mem_Ioc.mp hx).1)).aestronglyMeasurable
        measurableSet_Ioc
  have hF_int : IntervalIntegrable (F s₀) volume (1 / (N : ℝ)) N := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hle]
    exact (((continuousOn_conreyF_mul_cpow s₀).mono
      (fun x hx ↦ (div_pos one_pos hN_pos).trans_le (mem_Icc.mp hx).1)).integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF'_cont : ContinuousOn (F' s₀) (Icc (1 / (N : ℝ)) N) := by
    have heq : EqOn (F' s₀) (fun x : ℝ ↦ (conreyF x : ℂ) *
        ((x : ℂ) ^ (s₀ - 2) * (Real.log x : ℂ))) (Icc (1 / (N : ℝ)) N) := fun x hx ↦ by
      have hx0 : 0 < x := (div_pos one_pos hN_pos).trans_le (mem_Icc.mp hx).1
      simp [F', Complex.ofReal_log hx0.le]
    refine ContinuousOn.congr ?_ heq
    refine (Complex.continuous_ofReal.comp continuous_conreyF).continuousOn.mul ?_
    refine ContinuousOn.mul ?_ ?_
    · intro x hx
      exact (Complex.continuousAt_ofReal_cpow_const x (s₀ - 2)
        (Or.inr ((div_pos one_pos hN_pos).trans_le (mem_Icc.mp hx).1).ne')).continuousWithinAt
    · exact Complex.continuous_ofReal.continuousOn.comp
        (Real.continuousOn_log.mono fun x hx hx0 ↦ by
          rw [Set.mem_singleton_iff] at hx0
          have := (div_pos one_pos hN_pos).trans_le (mem_Icc.mp hx).1
          linarith) (fun _ _ ↦ Set.mem_univ _)
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ι (1 / (N : ℝ)) N)) := by
    rw [Set.uIoc_of_le hle]
    exact (hF'_cont.mono Set.Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let M : ℝ := (Real.pi ^ 2 / 6) * Real.exp ((|s₀.re| + 3) * Real.log N) * Real.log N
  have hbound_int : IntervalIntegrable (fun _ : ℝ ↦ M) volume (1 / (N : ℝ)) N :=
    intervalIntegrable_const
  have h_bound : ∀ᵐ x ∂volume, x ∈ Ι (1 / (N : ℝ)) N → ∀ s ∈ Metric.ball s₀ 1,
      ‖F' s x‖ ≤ M := by
    refine .of_forall fun x hx s hs ↦ ?_
    rw [Set.uIoc_of_le hle] at hx
    rcases mem_Ioc.mp hx with ⟨hx1, hx2⟩
    have hx_pos : 0 < x := (div_pos one_pos hN_pos).trans hx1
    have hlog_bd : |Real.log x| ≤ Real.log N := abs_log_le_of_mem_Icc_inv hN_ge1 hx1.le hx2
    have hs_re : |s.re - s₀.re| < 1 := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      rw [Metric.mem_ball, dist_eq_norm] at hs
      rw [sub_re] at h1
      linarith
    have hs_abs : |s.re - 2| ≤ |s₀.re| + 3 := by
      have h1 : |s.re - s₀.re| ≤ 1 := hs_re.le
      have h2 : |s.re| ≤ |s₀.re| + 1 := by
        calc |s.re| = |s₀.re + (s.re - s₀.re)| := by ring_nf
          _ ≤ |s₀.re| + |s.re - s₀.re| := abs_add_le _ _
          _ ≤ |s₀.re| + 1 := by linarith
      calc |s.re - 2| ≤ |s.re| + |(-2 : ℝ)| := abs_add_le _ _
        _ ≤ |s₀.re| + 1 + 2 := by norm_num; linarith
        _ = |s₀.re| + 3 := by ring
    have hrpow_bd : x ^ (s.re - 2) ≤ Real.exp ((|s₀.re| + 3) * Real.log N) := by
      rw [Real.rpow_def_of_pos hx_pos]
      refine Real.exp_le_exp.mpr ?_
      calc Real.log x * (s.re - 2) ≤ |Real.log x * (s.re - 2)| := le_abs_self _
        _ = |Real.log x| * |s.re - 2| := abs_mul _ _
        _ ≤ Real.log N * (|s₀.re| + 3) :=
            mul_le_mul hlog_bd hs_abs (abs_nonneg _) (Real.log_nonneg hN_ge1)
        _ = (|s₀.re| + 3) * Real.log N := by ring
    have hlog_eq : ‖Complex.log (x : ℂ)‖ = |Real.log x| := by
      rw [← Complex.ofReal_log hx_pos.le, Complex.norm_real, Real.norm_eq_abs]
    dsimp only [F', M]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, sub_re, re_ofNat, hlog_eq]
    have hnn1 : 0 ≤ (Real.pi ^ 2 / 6) * x ^ (s.re - 2) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx_pos.le _)
    calc |conreyF x| * (x ^ (s.re - 2) * |Real.log x|)
        = (|conreyF x| * x ^ (s.re - 2)) * |Real.log x| := by ring
      _ ≤ ((Real.pi ^ 2 / 6) * Real.exp ((|s₀.re| + 3) * Real.log N)) * Real.log N := by
          gcongr
          exact abs_conreyF_le x
  have h_diff : ∀ᵐ x ∂volume, x ∈ Ι (1 / (N : ℝ)) N → ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z : ℂ ↦ F z x) (F' s x) s := by
    refine .of_forall fun x hx s _ ↦ ?_
    rw [Set.uIoc_of_le hle] at hx
    have hx_pos : 0 < x := (div_pos one_pos hN_pos).trans (mem_Ioc.mp hx).1
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx_pos.ne'
    have hpow : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z - 2))
        ((x : ℂ) ^ (s - 2) * Complex.log (x : ℂ)) s := by
      simpa using ((hasDerivAt_id s).sub_const (2 : ℂ)).const_cpow (Or.inl hx_ne)
    exact hpow.const_mul (conreyF x : ℂ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) (.of_forall hF_meas) hF_int hF'_meas
    h_bound hbound_int h_diff).2.differentiableAt

private lemma differentiableOn_conreyI2_right {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3))
      {s : ℂ | s.re < 2} := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  intro s₀ hs₀
  change s₀.re < 2 at hs₀
  set δ₀ : ℝ := (2 - s₀.re) / 2
  have hδ₀ : 0 < δ₀ := by dsimp [δ₀]; linarith
  let F : ℂ → ℝ → ℂ := fun s x ↦ (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (s - 3)
  let F' : ℂ → ℝ → ℂ := fun s x ↦
    (conreyFPrimitive x : ℂ) * ((x : ℂ) ^ (s - 3) * Complex.log (x : ℂ))
  have hF_meas : ∀ s : ℂ, AEStronglyMeasurable (F s) (volume.restrict (Ioi (N : ℝ))) := fun s ↦ by
    have hcont : ContinuousOn (F s) (Ioi (N : ℝ)) :=
      (Complex.continuous_ofReal.comp continuous_conreyFPrimitive).continuousOn.mul
        fun x hx ↦ (Complex.continuousAt_ofReal_cpow_const x (s - 3)
          (Or.inr (hN_pos.trans hx).ne')).continuousWithinAt
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  have hF_int : IntegrableOn (F s₀) (Ioi (N : ℝ)) :=
    integrableOn_conreyFPrimitive_mul_cpow hN hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Ioi (N : ℝ))) := by
    have hcont : ContinuousOn (F' s₀) (Ioi (N : ℝ)) := by
      have heq : EqOn (F' s₀) (fun x : ℝ ↦ (conreyFPrimitive x : ℂ) *
          ((x : ℂ) ^ (s₀ - 3) * (Real.log x : ℂ))) (Ioi (N : ℝ)) := fun x hx ↦ by
        have hx0 : 0 < x := hN_pos.trans hx
        simp [F', Complex.ofReal_log hx0.le]
      refine ContinuousOn.congr ?_ heq
      refine (Complex.continuous_ofReal.comp continuous_conreyFPrimitive).continuousOn.mul ?_
      refine ContinuousOn.mul ?_ ?_
      · intro x hx
        exact (Complex.continuousAt_ofReal_cpow_const x (s₀ - 3)
          (Or.inr (hN_pos.trans hx).ne')).continuousWithinAt
      · exact Complex.continuous_ofReal.continuousOn.comp
          (Real.continuousOn_log.mono fun x hx hx0 ↦ by
            rw [Set.mem_singleton_iff] at hx0
            have := hN_pos.trans hx
            linarith) (fun _ _ ↦ Set.mem_univ _)
    exact hcont.aestronglyMeasurable measurableSet_Ioi
  let bound : ℝ → ℝ := fun x ↦ (Real.pi ^ 2 / 6) * (2 / δ₀) * x ^ (-1 - δ₀ / 2)
  have hbound_int : IntegrableOn bound (Ioi (N : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ₀ / 2 < -1) hN_pos).const_mul _
  have h_bound : ∀ᵐ x ∂(volume.restrict (Ioi (N : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ₀, ‖F' s x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s hs
    have hx_ge1 : 1 ≤ x := hN_ge1.trans (mem_Ioi.mp hx).le
    have hx0 : 0 < x := zero_lt_one.trans_le hx_ge1
    have hs_re : s.re ≤ 2 - δ₀ := by
      have h1 := Complex.abs_re_le_norm (s - s₀)
      have h2 : ‖s - s₀‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hs
      rw [sub_re] at h1
      have hlt := (abs_lt.mp (h1.trans_lt h2)).2
      dsimp only [δ₀] at hlt ⊢
      linarith
    have hlog_le : Real.log x ≤ (2 / δ₀) * x ^ (δ₀ / 2) := by
      have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx0 (δ₀ / 2))
      have hlog_pow : Real.log (x ^ (δ₀ / 2)) = (δ₀ / 2) * Real.log x :=
        Real.log_rpow hx0 (δ₀ / 2)
      have h1 : (δ₀ / 2) * Real.log x ≤ x ^ (δ₀ / 2) := by linarith
      calc Real.log x = (2 / δ₀) * ((δ₀ / 2) * Real.log x) := by field_simp [hδ₀.ne']
        _ ≤ (2 / δ₀) * x ^ (δ₀ / 2) := by gcongr
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx_ge1
    have hlog_eq : ‖Complex.log (x : ℂ)‖ = Real.log x := by
      rw [← Complex.ofReal_log hx0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hlog_nn]
    have hpow_le : x ^ (s.re - 3) ≤ x ^ (-1 - δ₀) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by linarith)
    have hpow_prod : x ^ (-1 - δ₀) * x ^ (δ₀ / 2) = x ^ (-1 - δ₀ / 2) := by
      rw [← Real.rpow_add hx0]
      congr 1; ring
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hx0, sub_re, re_ofNat, hlog_eq]
    calc |conreyFPrimitive x| * (x ^ (s.re - 3) * Real.log x)
        ≤ (Real.pi ^ 2 / 6) * (x ^ (-1 - δ₀) * ((2 / δ₀) * x ^ (δ₀ / 2))) := by
          gcongr
          exact abs_conreyFPrimitive_le x
      _ = (Real.pi ^ 2 / 6) * (2 / δ₀) * (x ^ (-1 - δ₀) * x ^ (δ₀ / 2)) := by ring
      _ = (Real.pi ^ 2 / 6) * (2 / δ₀) * x ^ (-1 - δ₀ / 2) := by rw [hpow_prod]
  have h_diff : ∀ᵐ x ∂(volume.restrict (Ioi (N : ℝ))),
      ∀ s ∈ Metric.ball s₀ δ₀, HasDerivAt (fun z : ℂ ↦ F z x) (F' s x) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx s _
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hN_pos.trans hx).ne'
    have hpow : HasDerivAt (fun z : ℂ ↦ (x : ℂ) ^ (z - 3))
        ((x : ℂ) ^ (s - 3) * Complex.log (x : ℂ)) s := by
      simpa using ((hasDerivAt_id s).sub_const (3 : ℂ)).const_cpow (Or.inl hx_ne)
    exact hpow.const_mul (conreyFPrimitive x : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds s₀ hδ₀)
    (.of_forall hF_meas) hF_int hF'_meas h_bound hbound_int
    h_diff).2.differentiableAt.differentiableWithinAt

/-- Analyticity of the continued upper tail `conreyI2 N` on `{s : ℂ | s.re < 2}`. -/
theorem analyticOnNhd_conreyI2 {N : ℕ} (hN : 1 ≤ N) :
    AnalyticOnNhd ℂ (conreyI2 N) {s : ℂ | s.re < 2} := by
  have hopen : IsOpen {s : ℂ | s.re < 2} := isOpen_lt Complex.continuous_re continuous_const
  have hdiff : DifferentiableOn ℂ (conreyI2 N) {s : ℂ | s.re < 2} := by
    intro s hs
    change DifferentiableWithinAt ℂ (fun w : ℂ ↦ conreyI2 N w) {w : ℂ | w.re < 2} s
    simp_rw [conreyI2_def]
    have hL : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ ∫ x in 1 / (N : ℝ)..(N : ℝ), (conreyF x : ℂ) * (x : ℂ) ^ (w - 2))
        {w : ℂ | w.re < 2} s :=
      (differentiable_conreyI2_left hN s).differentiableWithinAt
    have hR : DifferentiableWithinAt ℂ
        (fun w : ℂ ↦ (w - 2) * ∫ x in Ioi (N : ℝ), (conreyFPrimitive x : ℂ) * (x : ℂ) ^ (w - 3))
        {w : ℂ | w.re < 2} s :=
      (differentiableWithinAt_id.fun_sub (differentiableWithinAt_const (2 : ℂ))).fun_mul
        (differentiableOn_conreyI2_right hN s hs)
    exact hL.fun_sub hR
  exact hdiff.analyticOnNhd hopen

/-! ### 3. Theorem 1 and general `δ > 0` extension (`L55–57`, `L62–63`, `L259–285`) -/

private lemma image_one_div_Ioi {A : ℝ} (hA : 0 < A) :
    (fun u : ℝ ↦ 1 / u) '' Ioi A = Ioo 0 (1 / A) := by
  ext x
  simp only [mem_image, mem_Ioi, mem_Ioo]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu0 : 0 < u := hA.trans hu
    exact ⟨div_pos one_pos hu0, one_div_lt_one_div_of_lt hA hu⟩
  · rintro ⟨hx0, hxA⟩
    refine ⟨1 / x, (lt_one_div hx0 hA).mp hxA, ?_⟩
    rw [one_div_one_div]

private lemma integrableOn_conreyF_inv_mul_cpow {A : ℝ} (hA : 0 < A) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun u : ℝ ↦ (conreyF (1 / u) : ℂ) * (u : ℂ) ^ (-s)) (Ioi A) ∧
      (∫ u in Ioi A, (conreyF (1 / u) : ℂ) * (u : ℂ) ^ (-s)) =
        ∫ x in Ioo 0 (1 / A), (conreyF x : ℂ) * (x : ℂ) ^ (s - 2) := by
  have hint_x := integrableOn_conreyF_mul_cpow_Ioo hs (1 / A)
  have hderiv : ∀ u ∈ Ioi A,
      HasDerivWithinAt (fun u : ℝ ↦ 1 / u) (-(u ^ 2)⁻¹) (Ioi A) u := fun u hu ↦ by
    have hu0 : u ≠ 0 := (hA.trans hu).ne'
    have hd := (hasDerivAt_inv hu0).hasDerivWithinAt (s := Ioi A)
    simpa [one_div, neg_div] using hd
  have hinj : InjOn (fun u : ℝ ↦ 1 / u) (Ioi A) := fun _ _ _ _ h ↦ by
    simpa [one_div] using h
  have heq : EqOn
      (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • ((conreyF (1 / u) : ℂ) * ((1 / u : ℝ) : ℂ) ^ (s - 2)))
      (fun u : ℝ ↦ (conreyF (1 / u) : ℂ) * (u : ℂ) ^ (-s)) (Ioi A) := fun u hu ↦ by
    have hu0 : 0 < u := hA.trans hu
    have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu0.ne'
    have hpow_inv : ((1 / u : ℝ) : ℂ) ^ (s - 2) = (u : ℂ) ^ (2 - s) := by
      have hcp : ((1 / u : ℝ) : ℂ) ^ (s - 2) * (u : ℂ) ^ (s - 2) = 1 := by
        rw [← Complex.mul_cpow_ofReal_nonneg (div_nonneg zero_le_one hu0.le) hu0.le]
        push_cast
        rw [div_mul_cancel₀ 1 huC, Complex.one_cpow]
      have hinv := eq_inv_of_mul_eq_one_left hcp
      rw [hinv, ← Complex.cpow_neg]
      congr 1; ring
    have hpow2 : (|-(u ^ 2)⁻¹| : ℝ) • ((u : ℂ) ^ (2 - s)) = (u : ℂ) ^ (-s) := by
      rw [abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hu0)), Complex.real_smul]
      have hcast : (((u ^ 2)⁻¹ : ℝ) : ℂ) = (u : ℂ) ^ (-2 : ℂ) := by
        push_cast
        rw [← Complex.cpow_natCast (u : ℂ) 2, ← Complex.cpow_neg]
        norm_cast
      rw [hcast, ← Complex.cpow_add _ _ huC]
      congr 1; ring
    dsimp only
    rw [hpow_inv, Complex.real_smul]
    calc ((|-(u ^ 2)⁻¹| : ℝ) : ℂ) * ((conreyF (1 / u) : ℂ) * (u : ℂ) ^ (2 - s))
        = (conreyF (1 / u) : ℂ) * (((|-(u ^ 2)⁻¹| : ℝ) : ℂ) * (u : ℂ) ^ (2 - s)) := by ring
      _ = (conreyF (1 / u) : ℂ) * ((|-(u ^ 2)⁻¹| : ℝ) • (u : ℂ) ^ (2 - s)) := by
          rw [Complex.real_smul]
      _ = (conreyF (1 / u) : ℂ) * (u : ℂ) ^ (-s) := by rw [hpow2]
  have himg := image_one_div_Ioi hA
  have hint_smul : IntegrableOn
      (fun u : ℝ ↦ |-(u ^ 2)⁻¹| • ((conreyF (1 / u) : ℂ) * ((1 / u : ℝ) : ℂ) ^ (s - 2)))
      (Ioi A) :=
    (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hderiv hinj
      (g := fun x : ℝ ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))).mp (himg.symm ▸ hint_x)
  have hint_u : IntegrableOn (fun u : ℝ ↦ (conreyF (1 / u) : ℂ) * (u : ℂ) ^ (-s)) (Ioi A) :=
    hint_smul.congr_fun heq measurableSet_Ioi
  have heq_int := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun x : ℝ ↦ (conreyF x : ℂ) * (x : ℂ) ^ (s - 2))
  rw [himg, setIntegral_congr_fun measurableSet_Ioi heq] at heq_int
  exact ⟨hint_u, heq_int.symm⟩

private lemma meromorphicOn_conreyZetaIntegrand :
    MeromorphicOn conreyZetaIntegrand {s : ℂ | -(1 / 2 : ℝ) < s.re} := by
  intro s hs
  change -(1 / 2 : ℝ) < s.re at hs
  have h1 : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) := fun z ↦
      (differentiableAt_const (2 : ℂ)).mul
        ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow differentiableAt_id.neg
          (Or.inl (by simp [Real.pi_pos])))
    exact hdiff.analyticAt s
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) s := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) {z : ℂ | -1 < z.re} :=
      fun z hz ↦ by
        change -1 < z.re at hz
        have hz_ne : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := fun m hm ↦ by
          have hre := congrArg Complex.re hm
          simp only [add_re, one_re, neg_re, natCast_re] at hre
          linarith [Nat.cast_nonneg (α := ℝ) m]
        exact ((Complex.differentiableAt_Gamma (z + 1) hz_ne).comp z
          (differentiableAt_id.add_const 1)).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s
      (by change -1 < s.re; linarith)
  have hcos : AnalyticAt ℂ cosDivOneSub s := analyticAt_cosDivOneSub s
  have hz2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2)) s := by
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2))
        {z : ℂ | -(1 / 2 : ℝ) < z.re} := fun z hz ↦ by
      change -(1 / 2 : ℝ) < z.re at hz
      have hz_ne : 2 * z + 2 ≠ 1 := fun h ↦ by
        have hre := congrArg Complex.re h
        simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re] at hre
        linarith
      exact ((differentiableAt_riemannZeta hz_ne).comp z
        (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).add_const
          2)).differentiableWithinAt
    exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hs
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦
      (Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma (z + 1) *
        cosDivOneSub z * riemannZeta (2 * z + 2))) s :=
    analyticAt_const.mul (((h1.mul hG).mul hcos).mul hz2)
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta₁ (z + 1)) s :=
    (differentiable_riemannZeta₁.comp (differentiable_id.add_const 1)).analyticAt s
  have hdiv : MeromorphicAt (fun z : ℂ ↦
      ((Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma (z + 1) *
        cosDivOneSub z * riemannZeta (2 * z + 2))) / riemannZeta₁ (z + 1)) s :=
    hnum.meromorphicAt.div hden.meromorphicAt
  simpa only [conreyZetaIntegrand_def] using hdiv

/-- **Theorem 1 (general `δ > 0` extension, `L62–63`)**: if `f(x) ≥ 0` on `[0, δ]` for some
`δ > 0`, then the Riemann Hypothesis is true. -/
theorem conrey_theorem_one_of_pos {δ : ℝ} (hδ : 0 < δ)
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyF x) :
    _root_.RiemannHypothesis := by
  let N₀ : ℕ := Nat.ceil (1 / δ)
  have hN₀_pos_nat : 0 < N₀ := Nat.ceil_pos.mpr (div_pos one_pos hδ)
  have hN₀ : 1 ≤ N₀ := hN₀_pos_nat
  have hN₀_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀
  have hinv_le : 1 / (N₀ : ℝ) ≤ δ := by
    rw [div_le_iff₀ hN₀_pos]
    have hceil : 1 / δ ≤ (N₀ : ℝ) := Nat.le_ceil _
    linarith [(div_le_iff₀ hδ).mp hceil]
  let g : ℝ → ℝ := fun u ↦ conreyF (1 / u)
  have hg_meas : Measurable g :=
    continuous_conreyF.measurable.comp (measurable_const.div measurable_id)
  have hg_nonneg : ∀ u : ℝ, (N₀ : ℝ) ≤ u → 0 ≤ g u := fun u hu ↦ by
    have hu_pos : 0 < u := hN₀_pos.trans_le hu
    have hmem : 1 / u ∈ Set.Icc (0 : ℝ) δ := by
      refine ⟨div_nonneg zero_le_one hu_pos.le, ?_⟩
      exact (one_div_le_one_div_of_le hN₀_pos hu).trans hinv_le
    exact hf (1 / u) hmem
  have hint_g : ∀ σ : ℝ, 0 < σ → IntegrableOn (fun u : ℝ ↦ g u * u ^ (-σ)) (Ioi (N₀ : ℝ)) :=
    fun σ hσ ↦ by
      have hintC := (integrableOn_conreyF_inv_mul_cpow hN₀_pos (s := (σ : ℂ))
        (by simpa using hσ)).1
      have hint_re := hintC.re
      refine hint_re.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
      have hu0 : 0 < u := hN₀_pos.trans hu
      dsimp only [g]
      rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow hu0.le (-σ), ← Complex.ofReal_mul]
      rfl
  let I_tail : ℂ → ℂ := fun z ↦ ∫ u in Ioi (N₀ : ℝ), (g u : ℂ) * (u : ℂ) ^ (-z)
  let F : ℂ → ℂ := fun z ↦
    if z.re < 1 then conreyZetaIntegrand z - conreyI2 N₀ z else I_tail z
  have hF_strip : ∀ z : ℂ, 0 < z.re → z.re < 1 →
      conreyZetaIntegrand z - conreyI2 N₀ z = I_tail z := fun z hz0 hz1 ↦ by
    have hdisj : Disjoint (Ioo (0 : ℝ) (1 / (N₀ : ℝ))) (Ici (1 / (N₀ : ℝ))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2 h1.2
    have hunion : Ioi (0 : ℝ) = Ioo (0 : ℝ) (1 / (N₀ : ℝ)) ∪ Ici (1 / (N₀ : ℝ)) := by
      ext x; simp only [mem_Ioi, mem_union, mem_Ioo, mem_Ici]
      exact ⟨fun hx ↦ (lt_or_ge x (1 / (N₀ : ℝ))).imp (fun h ↦ ⟨hx, h⟩) id,
        fun h ↦ h.elim (fun h1 ↦ h1.1) (lt_of_lt_of_le (div_pos one_pos hN₀_pos))⟩
    have hint_all := integrableOn_conreyF_mul_cpow_Ioi hz0 hz1
    have hint_left : IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (z - 2))
        (Ioo 0 (1 / (N₀ : ℝ))) :=
      integrableOn_conreyF_mul_cpow_Ioo hz0 (1 / (N₀ : ℝ))
    have hint_right : IntegrableOn (fun y : ℝ ↦ (conreyF y : ℂ) * (y : ℂ) ^ (z - 2))
        (Ici (1 / (N₀ : ℝ))) :=
      hint_all.mono_set (fun x hx ↦ (div_pos one_pos hN₀_pos).trans_le hx)
    have hmell := conreyF_mellin_eq_conreyZetaIntegrand hz0 hz1
    rw [hunion, setIntegral_union hdisj measurableSet_Ici hint_left hint_right,
      integral_Ici_eq_integral_Ioi,
      ← (integrableOn_conreyF_inv_mul_cpow hN₀_pos hz0).2,
      ← conreyI2_eq_integral_Ioi hN₀ hz1] at hmell
    linear_combination hmell.symm
  have hF_eq : ∀ z : ℂ, 0 < z.re → I_tail z = F z := fun z hz ↦ by
    dsimp only [F]
    split_ifs with hz1
    · exact (hF_strip z hz hz1).symm
    · rfl
  have hI_tail_an : AnalyticOnNhd ℂ I_tail {z : ℂ | 0 < z.re} := by
    let w : ℝ → ℝ := fun v ↦ Real.exp v * g ((N₀ : ℝ) * Real.exp v)
    have hw_meas : Measurable w :=
      Real.continuous_exp.measurable.mul
        (hg_meas.comp (measurable_const.mul Real.continuous_exp.measurable))
    have hw_nonneg : ∀ v : ℝ, 0 ≤ v → 0 ≤ w v := fun v hv ↦
      mul_nonneg (Real.exp_pos v).le
        (hg_nonneg ((N₀ : ℝ) * Real.exp v) (le_mul_of_one_le_right hN₀_pos.le (Real.one_le_exp hv)))
    have hw_int : ∀ σ : ℝ, 0 < σ →
        IntegrableOn (fun v : ℝ ↦ w v * Real.exp (-σ * v)) (Ioi 0) := fun σ hσ ↦
      (MeasureTheory.integrableOn_mellin_tail_iff_laplace hN₀_pos g σ).mp (hint_g σ hσ)
    have hL_an := MeasureTheory.analyticOnNhd_laplace_re_gt hw_meas hw_nonneg hw_int
    have hΦ_an : AnalyticOnNhd ℂ (fun z : ℂ ↦ ((N₀ : ℂ) * (N₀ : ℂ) ^ (-z))) univ := by
      have hfn : (fun z : ℂ ↦ (N₀ : ℂ) * (N₀ : ℂ) ^ (-z)) =
          fun z : ℂ ↦ (N₀ : ℂ) * Complex.exp (Complex.log (N₀ : ℂ) * (-z)) := by
        ext z; rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hN₀_pos_nat.ne')]
      rw [hfn]
      exact fun z _ ↦ by fun_prop
    have hI_eq : I_tail = fun z : ℂ ↦ ((N₀ : ℂ) * (N₀ : ℂ) ^ (-z)) *
        ∫ v in Ioi (0 : ℝ), (w v : ℂ) * Complex.exp (-z * v) := by
      ext z
      exact MeasureTheory.integral_mellin_tail_eq_cpow_mul_laplace hN₀_pos g z
    rw [hI_eq]
    exact fun z hz ↦ (hΦ_an z (Set.mem_univ z)).mul (hL_an z hz)
  have hF_mero : MeromorphicOn F {z : ℂ | -(1 / 2 : ℝ) < z.re} := by
    intro z hz
    by_cases hz0 : 0 < z.re
    · have hev : F =ᶠ[𝓝 z] I_tail := Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0)
        (fun w hw ↦ (hF_eq w hw).symm)
      exact (hI_tail_an z hz0).meromorphicAt.congr (hev.symm.filter_mono nhdsWithin_le_nhds)
    · have hz1 : z.re < 1 := by linarith [not_lt.mp hz0]
      have hev : F =ᶠ[𝓝 z] (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) :=
        Filter.eventuallyEq_of_mem
          ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz1)
          (fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h)
      have hm1 := meromorphicOn_conreyZetaIntegrand z hz
      have hm2 := (analyticOnNhd_conreyI2 hN₀ z
        (by linarith [not_lt.mp hz0] : z.re < 2)).meromorphicAt
      have hev' : (conreyZetaIntegrand - conreyI2 N₀) =ᶠ[𝓝[≠] z] F :=
        (hev.symm).filter_mono nhdsWithin_le_nhds
      exact (hm1.sub hm2).congr hev'
  have hF_an : ∀ s : ℝ, -(1 / 2 : ℝ) < s → AnalyticAt ℂ F (s : ℂ) := fun s hs ↦ by
    by_cases hs0 : 0 < s
    · have hz0 : (s : ℂ) ∈ {z : ℂ | 0 < z.re} := by simpa using hs0
      have hev : F =ᶠ[𝓝 (s : ℂ)] I_tail := Filter.eventuallyEq_of_mem
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz0)
        (fun w hw ↦ (hF_eq w hw).symm)
      exact (hI_tail_an (s : ℂ) hz0).congr hev.symm
    · have hs1 : (s : ℂ).re < 1 := by simp; linarith [not_lt.mp hs0]
      have hev : F =ᶠ[𝓝 (s : ℂ)] (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) :=
        Filter.eventuallyEq_of_mem
          ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hs1)
          (fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h)
      have han_I2 : AnalyticAt ℂ (conreyI2 N₀) (s : ℂ) :=
        analyticOnNhd_conreyI2 hN₀ (s : ℂ) (by simp; linarith [not_lt.mp hs0])
      have hs_zeta : riemannZeta₁ ((s : ℂ) + 1) ≠ 0 := by
        rcases eq_or_lt_of_le (not_lt.mp hs0) with rfl | hs_neg
        · simp [riemannZeta₁_one]
        · have hs1_ne : (s : ℂ) + 1 ≠ 1 := fun h ↦ by
            have hre := congrArg Complex.re h
            simp at hre
            linarith
          have hs_mem : 0 < s + 1 ∧ s + 1 < 1 := ⟨by linarith, by linarith⟩
          have hz_ne : riemannZeta ((s : ℂ) + 1) ≠ 0 := by
            simpa [Complex.ofReal_add, Complex.ofReal_one] using
              riemannZeta_ne_zero_of_real_mem_Ioo hs_mem.1 hs_mem.2
          have hrel := riemannZeta_eq_inv_sub_mul hs1_ne
          rw [add_sub_cancel_right] at hrel
          intro h0
          rw [h0, mul_zero] at hrel
          exact hz_ne hrel
      have han_Z : AnalyticAt ℂ conreyZetaIntegrand (s : ℂ) :=
        analyticAt_conreyZetaIntegrand (by simp; linarith)
          (fun h ↦ by
            have hre := congrArg Complex.re h
            simp at hre
            linarith)
          hs_zeta
      exact (han_Z.sub han_I2).congr hev.symm
  rw [riemannHypothesis_iff_ne_zero_of_half_lt_re]
  intro ρ hρ_half hρ_ne hρ_zero
  have hρ_lt : ρ.re < 1 := by
    by_contra hge
    exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hρ_zero
  set z : ℂ := ρ - 1
  have hz_gt : -(1 / 2 : ℝ) < z.re := by simp [z]; linarith
  have hz_lt0 : z.re < 0 := by simp [z]; linarith
  have hord_F : 0 ≤ meromorphicOrderAt F z :=
    MeasureTheory.mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi hN₀_pos hg_meas
      hg_nonneg hint_g hF_mero hF_eq hF_an hz_gt
  have hev_F : F =ᶠ[𝓝 z] (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) :=
    Filter.eventuallyEq_of_mem
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds (by linarith : z.re < 1))
      (fun w hw ↦ ite_eq_left_iff.mpr fun h ↦ absurd hw h)
  have hev_F_ne : F =ᶠ[𝓝[≠] z] (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) :=
    hev_F.filter_mono nhdsWithin_le_nhds
  rw [meromorphicOrderAt_congr hev_F_ne] at hord_F
  have han_I2 : AnalyticAt ℂ (conreyI2 N₀) z :=
    analyticOnNhd_conreyI2 hN₀ z (by linarith : z.re < 2)
  have hm_sub : MeromorphicAt (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) z :=
    (meromorphicOn_conreyZetaIntegrand z hz_gt).sub han_I2.meromorphicAt
  have hord_Z : 0 ≤ meromorphicOrderAt conreyZetaIntegrand z := by
    have hsplit : conreyZetaIntegrand =
        (fun w ↦ conreyZetaIntegrand w - conreyI2 N₀ w) + conreyI2 N₀ := by
      ext w; simp [Pi.add_apply]
    rw [hsplit]
    exact (le_min hord_F han_I2.meromorphicOrderAt_nonneg).trans
      (meromorphicOrderAt_add hm_sub han_I2.meromorphicAt)
  have hρ_im : ρ.im ≠ 0 := by
    intro him
    have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl him
    rw [hρ_eq] at hρ_zero
    exact riemannZeta_ne_zero_of_real_mem_Ioo (by linarith) hρ_lt hρ_zero
  have hz_im : z.im ≠ 0 := by simpa [z] using hρ_im
  have hz_not_int : ∀ k : ℤ, z ≠ k := fun k hk ↦ hz_im (by simp [hk])
  have hz_not_neg : ∀ n : ℕ, z ≠ -n := fun n hn ↦ hz_im (by simp [hn])
  let num : ℂ → ℂ := fun w ↦ (Real.pi : ℂ) * conreyXKern w * riemannZeta (2 * w + 2)
  let den : ℂ → ℂ := fun w ↦ riemannZeta (w + 1)
  have hev_Z : conreyZetaIntegrand =ᶠ[𝓝[≠] z] (fun w ↦ num w / den w) := by
    refine (Filter.eventuallyEq_of_mem
      ((isOpen_lt Complex.continuous_re continuous_const).mem_nhds hz_lt0)
      fun w hw ↦ ?_).filter_mono nhdsWithin_le_nhds
    have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hw
    have hw1 : w ≠ 1 := fun h ↦ by
      have hbad : (1 : ℝ) < 0 := by simpa [h] using hw
      norm_num at hbad
    exact conreyZetaIntegrand_eq hw0 hw1
  have han_num : AnalyticAt ℂ num z := by
    have hz2 : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (2 * w + 2)) z := by
      have hdiff : DifferentiableOn ℂ (fun w : ℂ ↦ riemannZeta (2 * w + 2))
          {w : ℂ | -(1 / 2 : ℝ) < w.re} := fun w hw ↦ by
        have hw_ne : 2 * w + 2 ≠ 1 := fun h ↦ by
          have hbad : -(1 / 2 : ℝ) < -(1 / 2 : ℝ) := by
            simp [show w = -(1 / 2 : ℂ) by linear_combination h / 2] at hw
          exact lt_irrefl _ hbad
        exact ((differentiableAt_riemannZeta hw_ne).comp w
          (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).add_const
            2)).differentiableWithinAt
      exact (hdiff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) z hz_gt
    exact (analyticAt_const.mul (analyticAt_conreyXKern hz_not_neg)).mul hz2
  have hnum_ne : num z ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hz1 : z ≠ 1 := fun h ↦ by
      have hre := congrArg Complex.re h
      rw [one_re] at hre; linarith
    have hkern : conreyXKern z ≠ 0 := by
      rw [conreyXKern_eq_div hz1]
      exact div_ne_zero (conreyX_one_sub_ne_zero hz_not_int) (sub_ne_zero.mpr hz1.symm)
    have hz2 : riemannZeta (2 * z + 2) ≠ 0 := by
      rw [show 2 * z + 2 = 2 * ρ by simp [z]; ring]
      exact riemannZeta_ne_zero_of_one_lt_re (by simp; linarith)
    exact mul_ne_zero (mul_ne_zero hpi hkern) hz2
  have hord_num : meromorphicOrderAt num z = 0 := by
    rw [han_num.meromorphicOrderAt_eq, han_num.analyticOrderAt_eq_zero.mpr hnum_ne]
    simp
  have han_den_on : AnalyticOnNhd ℂ den {w : ℂ | w.re < 0} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_)
      (isOpen_lt Complex.continuous_re continuous_const)
    have hw_ne : w + 1 ≠ 1 := fun h ↦ by
      have hbad : (0 : ℝ) < 0 := by
        simp [show w = 0 by linear_combination h] at hw
      exact lt_irrefl 0 hbad
    exact ((differentiableAt_riemannZeta hw_ne).comp w
      (differentiableAt_id.add_const 1)).differentiableWithinAt
  have han_den : AnalyticAt ℂ den z := han_den_on z hz_lt0
  have hden_zero : den z = 0 := by
    simp only [den, z, sub_add_cancel]
    exact hρ_zero
  have hden_ne_top : analyticOrderAt den z ≠ ⊤ := by
    intro htop
    have hvan := han_den_on.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_halfSpace_re_lt (0 : ℝ)).isPreconnected hz_lt0
      (analyticOrderAt_eq_top.mp htop)
    have hm1 : (-1 : ℂ) ∈ {w : ℂ | w.re < 0} := by simp
    have hval := hvan hm1
    simp only [den, neg_add_cancel, riemannZeta_zero] at hval
    norm_num at hval
  have hden_pos : 0 < analyticOrderAt den z :=
    han_den.analyticOrderAt_ne_zero.mpr hden_zero |>.bot_lt
  obtain ⟨k, hk_eq⟩ := ENat.ne_top_iff_exists.mp hden_ne_top
  have hk_pos : 0 < k := by
    rw [← hk_eq] at hden_pos
    exact_mod_cast hden_pos
  have hord_den : meromorphicOrderAt den z = (k : ℤ) := by
    rw [han_den.meromorphicOrderAt_eq, ← hk_eq, ENat.map_natCast]
  have hord_div : meromorphicOrderAt (fun w ↦ num w / den w) z = (-(k : ℤ) : WithTop ℤ) := by
    change meromorphicOrderAt (num / den) z = (-(k : ℤ) : WithTop ℤ)
    rw [meromorphicOrderAt_div han_num.meromorphicAt han_den.meromorphicAt, hord_num, hord_den,
      zero_sub]
  rw [meromorphicOrderAt_congr hev_Z, hord_div] at hord_Z
  have hle0 : (0 : ℤ) ≤ -(k : ℤ) := WithTop.coe_le_coe.mp hord_Z
  omega

/-- **Theorem 1 (`L55–57`)**: if `f(x) ≥ 0` for all `0 ≤ x ≤ 1/4`, then the Riemann Hypothesis
is true. -/
theorem conrey_theorem_one (hf : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ conreyF x) :
    _root_.RiemannHypothesis :=
  conrey_theorem_one_of_pos (by norm_num : (0 : ℝ) < 1 / 4) hf

/-! ### 4. Theorem 3, `q ≡ 3 [MOD 4]` variant, and implication from Conjecture 1 -/

/-- **Theorem 3 (general `δ > 0` extension, `L122–126`)**: if `f_q(x) ≥ 0` on `[0, δ]` for all
primes `q ≡ 3 [MOD 8]`, then the Riemann Hypothesis is true. -/
theorem conrey_theorem_three_of_pos {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ q : ℕ, Nat.Prime q → q ≡ 3 [MOD 8] → ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) :
    _root_.RiemannHypothesis :=
  conrey_theorem_one_of_pos hδ (conreyF_nonneg_of_forall_prime_modEq_eight hq)

/-- **Theorem 3 (`L122–126`)**: if `f_q(x) ≥ 0` for all `0 ≤ x ≤ 1/4` and all primes
`q ≡ 3 [MOD 8]`, then the Riemann Hypothesis is true. -/
theorem conrey_theorem_three
    (hq : ∀ q : ℕ, Nat.Prime q → q ≡ 3 [MOD 8] →
      ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ conreyFq q x) :
    _root_.RiemannHypothesis :=
  conrey_theorem_three_of_pos (by norm_num : (0 : ℝ) < 1 / 4) hq

/-- **Theorem 3 (`q ≡ 3 [MOD 4]` variant, `L128`)**: if `f_q(x) ≥ 0` on `[0, δ]` for all primes
`q ≡ 3 [MOD 4]`, then the Riemann Hypothesis is true. -/
theorem conrey_theorem_three_modEq_four {δ : ℝ} (hδ : 0 < δ)
    (hq : ∀ q : ℕ, Nat.Prime q → q ≡ 3 [MOD 4] → ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) :
    _root_.RiemannHypothesis :=
  conrey_theorem_one_of_pos hδ (conreyF_nonneg_of_forall_prime_modEq_four hq)

/-- Conrey's Conjecture 1 (`conreyConj1`) implies the Riemann Hypothesis. -/
theorem conrey_rh_of_conreyConj1 (hconj : conreyConj1) :
    _root_.RiemannHypothesis :=
  conrey_theorem_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    (conreyF_nonneg_of_conreyConj1 hconj)

end Papers.arxiv_2404_19647

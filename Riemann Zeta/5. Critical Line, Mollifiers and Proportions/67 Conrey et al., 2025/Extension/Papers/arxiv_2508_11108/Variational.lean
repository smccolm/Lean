module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Brian Conrey, David W. Farmer,
   Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh, "Short mollifiers of the
   Riemann zeta-function", arXiv:2508.11108v2, https://arxiv.org/abs/2508.11108v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.PolynomialApprox

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Variational Reduction, Euler–Lagrange Equations, and Polynomial Approximation

This module formalizes Section 2.1 (L288–292), Section 2.2 (`eqn:cpr` through `eqn:K1`), and
Section 3 (`eqn:diffeq`, `eqn:sdiffeq`, `eqn:finalK`, `simplcPRQ`, and the strict-convexity
global minimizer theorem solving Problem `\ref{mainprob}`) of J. B. Conrey, D. W. Farmer,
C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`).

## Main declarations

* `Papers.«arxiv-2508.11108».oddExtensionS`: odd-reflection extension of a function on `[0, R]`
  to `ℝ` satisfying `S(t) + S(-t) = 1`.
* `Papers.«arxiv-2508.11108».cVal_linearP_eq`,
  `Papers.«arxiv-2508.11108».JVal_change_of_vars`,
  `Papers.«arxiv-2508.11108».integral_exp_mul_S_mul_deriv`,
  `Papers.«arxiv-2508.11108».JVal_eq_KVal`,
  `Papers.«arxiv-2508.11108».KVal_eq_Ioo_zero_R`,
  `Papers.«arxiv-2508.11108».KVal_eq_KStar`: Section 2.2 functional simplifications for
  `P(x) = x` and `θ = R⁻¹ √(3/5)`.
* `Papers.«arxiv-2508.11108».first_variation_KStar`,
  `Papers.«arxiv-2508.11108».eulerLagrange_iff_ode`,
  `Papers.«arxiv-2508.11108».KStar_on_shell`,
  `Papers.«arxiv-2508.11108».cVal_on_shell`: first variation, Euler–Lagrange ODE equivalence,
  and on-shell simplifications from Section 3.
* `Papers.«arxiv-2508.11108».KStar_excess_eq`,
  `Papers.«arxiv-2508.11108».KStar_le_of_eulerLagrange`,
  `Papers.«arxiv-2508.11108».cVal_le_of_eulerLagrange`,
  `Papers.«arxiv-2508.11108».kappaVal_ge_of_eulerLagrange`: strict-convexity global optimality
  of Euler–Lagrange solutions solving Problem `\ref{mainprob}`.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - Section 2.2 (`\label{eqn:cpr}`, `\label{eqn:J}`, `\label{eqn:S}`, `\label{eqn:newJ}`,
    `\label{eqn:K0}`, `\label{eqn:K}`, `\label{eqn:K1}`, L321–378): `cVal_linearP_eq`,
    `JVal_change_of_vars`, `integral_exp_mul_S_mul_deriv`, `JVal_eq_KVal`,
    `KVal_eq_Ioo_zero_R`, `KVal_eq_KStar`.
  - Section 3 (`\label{eqn:diffeq}`, `\label{eqn:sdiffeq}`, `\label{eqn:finalK}`,
    `\label{simplcPRQ}`, `\label{mainprob}`, L390–425): `first_variation_KStar`,
    `eulerLagrange_iff_ode`, `KStar_on_shell`, `cVal_on_shell`, `KStar_excess_eq`,
    `KStar_le_of_eulerLagrange`, `cVal_le_of_eulerLagrange`, `kappaVal_ge_of_eulerLagrange`.

-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2508_11108

/-! ### 1. Interval Calculus Helpers -/

private theorem hasDerivAt_of_contDiffOn_one {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt f (deriv f t) t := by
  have hnhds : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hdiff : DifferentiableAt ℝ f t :=
    (hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt hnhds
  exact hdiff.hasDerivAt

private theorem eqOn_Ioo_derivWithin_Icc {a b : ℝ} {f : ℝ → ℝ} :
    EqOn (deriv f) (derivWithin f (Icc a b)) (Ioo a b) := by
  intro t ht
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

private theorem continuousOn_derivWithin_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

private theorem intervalIntegrable_deriv_of_contDiffOn_one {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (deriv f) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hint : IntervalIntegrable (derivWithin f (Icc a b)) volume a b :=
      (continuousOn_derivWithin_Icc hlt hf).intervalIntegrable_of_Icc hab
    refine hint.congr_ae ?_
    rw [uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦
      (eqOn_Ioo_derivWithin_Icc hx).symm

private theorem intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (h : EqOn f g (Ioo a b)) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  refine intervalIntegral.integral_congr_ae ?_
  rw [uIoc_of_le hab]
  have hsub : {x : ℝ | ¬(x ∈ Ioc a b → f x = g x)} ⊆ {a, b} := by
    intro x hx
    simp only [mem_ofPred_eq, not_imp] at hx
    by_cases hxb : x = b
    · exact mem_insert_of_mem a (mem_singleton_iff.mpr hxb)
    · exact absurd (h ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hxb⟩) hx.2
  exact measure_mono_null hsub ((Set.toFinite {a, b}).measure_zero volume)

private theorem contDiffOn_derivWithin_of_contDiffOn_two {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) := by
  have h2 : ContDiffOn ℝ ((1 : ℕ) + 1) f (Icc a b) := hf
  exact ((contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Icc hab)).mp h2).2.2

private theorem hasDerivAt_deriv_of_contDiffOn_two {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 2 f (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    contDiffOn_derivWithin_of_contDiffOn_two hab hf
  have hnhds : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hdiff_w : DifferentiableAt ℝ (derivWithin f (Icc a b)) t :=
    (h1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt hnhds
  have hev : derivWithin f (Icc a b) =ᶠ[nhds t] deriv f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (eqOn_Ioo_derivWithin_Icc hs).symm
  exact (hdiff_w.congr_of_eventuallyEq hev.symm).hasDerivAt

private theorem intervalIntegrable_deriv_deriv_of_contDiffOn_two {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ 2 f (Icc a b)) :
    IntervalIntegrable (deriv (deriv f)) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
      contDiffOn_derivWithin_of_contDiffOn_two hlt hf
    have hint : IntervalIntegrable (deriv (derivWithin f (Icc a b))) volume a b :=
      intervalIntegrable_deriv_of_contDiffOn_one hab h1
    refine hint.congr_ae ?_
    rw [uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ ?_
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with s hs
    exact (eqOn_Ioo_derivWithin_Icc hs).symm

private theorem intervalIntegrable_mul_contOn_left {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ f x * g x) volume a b :=
  hg.continuousOn_mul (by rwa [uIcc_of_le hab])

private theorem intervalIntegrable_mul_contOn_right {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun x : ℝ ↦ f x * g x) volume a b :=
  hf.mul_continuousOn (by rwa [uIcc_of_le hab])

private theorem intervalIntegrable_deriv_sq_of_contDiffOn_one {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (fun x : ℝ ↦ deriv f x ^ 2) volume a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact IntervalIntegrable.refl
  · have hint : IntervalIntegrable (fun x : ℝ ↦ derivWithin f (Icc a b) x ^ 2) volume a b :=
      ((continuousOn_derivWithin_Icc hlt hf).pow 2).intervalIntegrable_of_Icc hab
    refine hint.congr_ae ?_
    rw [uIoc_of_le hab, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun x hx ↦ by
      dsimp only
      rw [eqOn_Ioo_derivWithin_Icc hx]

/-! ### 2. Admissibility Bridges and Odd-Reflection Extension -/

/-- Odd-reflection extension `S_ext(t)` of a function `S` on `[0, R]` to `ℝ`, defined by
`S_ext(t) = S(t)` for `0 ≤ t` and `S_ext(t) = 1 - S(-t)` for `t < 0`. -/
def oddExtensionS (S : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then S t else 1 - S (-t)

/-- Definitional expansion of `oddExtensionS`. -/
theorem oddExtensionS_def (S : ℝ → ℝ) :
    oddExtensionS S = fun t : ℝ ↦ if 0 ≤ t then S t else 1 - S (-t) := rfl

/-- Evaluation of `oddExtensionS` for `0 ≤ t`. -/
theorem oddExtensionS_of_nonneg (S : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    oddExtensionS S t = S t := by
  simp [oddExtensionS, ht]

/-- Evaluation of `oddExtensionS` for `t < 0`. -/
theorem oddExtensionS_of_neg (S : ℝ → ℝ) {t : ℝ} (ht : t < 0) :
    oddExtensionS S t = 1 - S (-t) := by
  simp [oddExtensionS, not_le.mpr ht]

/-- Reflection identity `oddExtensionS S t + oddExtensionS S (-t) = 1` whenever `S 0 = 1 / 2`. -/
theorem oddExtensionS_add_neg {S : ℝ → ℝ} (hS0 : S 0 = 1 / 2) (t : ℝ) :
    oddExtensionS S t + oddExtensionS S (-t) = 1 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [oddExtensionS_of_neg S hlt, oddExtensionS_of_nonneg S (by linarith)]; ring
  · rw [neg_zero, oddExtensionS_of_nonneg S le_rfl, hS0]; norm_num
  · rw [oddExtensionS_of_nonneg S hgt.le, oddExtensionS_of_neg S (by linarith), neg_neg]; ring

/-- Rescaling an `AdmissibleQ` function via `S(t) = Q(t / (2R) + 1/2)` preserves admissibility. -/
theorem AdmissibleQ.admissibleS {R : ℝ} (hR : 0 < R) {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) :
    AdmissibleS R (fun t : ℝ ↦ Q (t / (2 * R) + 1 / 2)) := by
  have hmaps : MapsTo (fun t : ℝ ↦ t / (2 * R) + 1 / 2) (Icc (-R) R) (Icc 0 1) := by
    intro t ht
    refine ⟨?_, ?_⟩
    · have h1 : -R / (2 * R) ≤ t / (2 * R) := div_le_div_of_nonneg_right ht.1 (by positivity)
      have h2 : -R / (2 * R) = -(1 / 2) := by field_simp [hR.ne']
      linarith
    · have h1 : t / (2 * R) ≤ R / (2 * R) := div_le_div_of_nonneg_right ht.2 (by positivity)
      have h2 : R / (2 * R) = 1 / 2 := by field_simp [hR.ne']
      linarith
  refine ⟨?_, ?_, ?_⟩
  · exact hQ.1.comp ((contDiffOn_id.div_const (2 * R)).add contDiffOn_const) hmaps
  · dsimp only
    have h0 : -R / (2 * R) + 1 / 2 = 0 := by field_simp [hR.ne']; ring
    rw [h0, hQ.2.1]
  · intro t ht
    dsimp only
    have h1 : -t / (2 * R) + 1 / 2 = 1 - (t / (2 * R) + 1 / 2) := by field_simp [hR.ne']; ring
    rw [h1]
    exact hQ.2.2 (t / (2 * R) + 1 / 2) (hmaps ht)

/-- Rescaling an `AdmissibleS` function via `Q(y) = S(2R(y - 1/2))` preserves admissibility. -/
theorem AdmissibleS.admissibleQ {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S) :
    AdmissibleQ (fun y : ℝ ↦ S (2 * R * (y - 1 / 2))) := by
  have hmaps : MapsTo (fun y : ℝ ↦ 2 * R * (y - 1 / 2)) (Icc 0 1) (Icc (-R) R) := fun y hy ↦
    ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  refine ⟨?_, ?_, ?_⟩
  · exact hS.1.comp (contDiffOn_const.mul (contDiffOn_id.sub contDiffOn_const)) hmaps
  · dsimp only
    have h0 : 2 * R * ((0 : ℝ) - 1 / 2) = -R := by ring
    rw [h0, hS.2.1]
  · intro y hy
    dsimp only
    have h1 : 2 * R * ((1 - y) - 1 / 2) = -(2 * R * (y - 1 / 2)) := by ring
    rw [h1]
    exact hS.2.2 (2 * R * (y - 1 / 2)) (hmaps hy)

/-- The odd-reflection extension of a `C¹` function on `[0, R]` with `S(0) = 1/2` and `S(R) = 0`
is `AdmissibleS R` (in particular, `C¹` across `t = 0`). -/
theorem admissibleS_oddExtensionS {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ}
    (hS : ContDiffOn ℝ 1 S (Icc 0 R)) (hS0 : S 0 = 1 / 2) (hSR : S R = 0) :
    AdmissibleS R (oddExtensionS S) := by
  let g : ℝ → ℝ := fun t ↦ if 0 ≤ t then derivWithin S (Icc 0 R) t else derivWithin S (Icc 0 R) (-t)
  have hS_cont : ContinuousOn S (Icc 0 R) := hS.continuousOn
  have hg_right : ContinuousOn (derivWithin S (Icc 0 R)) (Icc 0 R) :=
    continuousOn_derivWithin_Icc hR hS
  have hmaps_neg : MapsTo (fun t : ℝ ↦ -t) (Icc (-R) 0) (Icc 0 R) := fun t ht ↦
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hunion : Icc (-R) R = Icc (-R) 0 ∪ Icc 0 R := (Icc_union_Icc_eq_Icc (by linarith) hR.le).symm
  have hExt_cont : ContinuousOn (oddExtensionS S) (Icc (-R) R) := by
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have h1 : ContinuousOn (fun t : ℝ ↦ 1 - S (-t)) (Icc (-R) 0) :=
        continuousOn_const.sub (hS_cont.comp continuous_neg.continuousOn hmaps_neg)
      refine h1.congr fun t ht ↦ ?_
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · exact oddExtensionS_of_neg S hlt
      · dsimp only; rw [oddExtensionS_of_nonneg S le_rfl, neg_zero, hS0]; norm_num
    · exact hS_cont.congr fun t ht ↦ oddExtensionS_of_nonneg S ht.1
  have hg_cont : ContinuousOn g (Icc (-R) R) := by
    rw [hunion]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
    · have h1 : ContinuousOn (fun t : ℝ ↦ derivWithin S (Icc 0 R) (-t)) (Icc (-R) 0) :=
        hg_right.comp continuous_neg.continuousOn hmaps_neg
      refine h1.congr fun t ht ↦ ?_
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · simp [g, not_le.mpr hlt]
      · simp [g]
    · exact hg_right.congr fun t ht ↦ by simp [g, ht.1]
  have hderiv : ∀ t ∈ Icc (-R) R, HasDerivWithinAt (oddExtensionS S) (g t) (Icc (-R) R) t := by
    intro t ht
    rcases lt_trichotomy t 0 with hlt | rfl | hgt
    · have hnt : -t ∈ Icc 0 R := ⟨by linarith, by linarith [ht.1]⟩
      have hdS : HasDerivWithinAt S (derivWithin S (Icc 0 R) (-t)) (Icc 0 R) (-t) :=
        (hS.differentiableOn one_ne_zero (-t) hnt).hasDerivWithinAt
      have hdComp : HasDerivWithinAt (fun u : ℝ ↦ 1 - S (-u))
          (derivWithin S (Icc 0 R) (-t)) (Icc (-R) 0) t := by
        simpa using (HasDerivWithinAt.comp t hdS (hasDerivAt_neg t).hasDerivWithinAt
          hmaps_neg).const_sub 1
      have hev : oddExtensionS S =ᶠ[nhds t] fun u : ℝ ↦ 1 - S (-u) := by
        filter_upwards [Iio_mem_nhds hlt] with u hu; exact oddExtensionS_of_neg S hu
      have hdAll : HasDerivWithinAt (oddExtensionS S) (derivWithin S (Icc 0 R) (-t))
          (Icc (-R) 0) t :=
        hdComp.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
          (oddExtensionS_of_neg S hlt)
      have hnhds : Icc (-R) 0 ∈ nhdsWithin t (Icc (-R) R) := by
        rw [mem_nhdsWithin]
        exact ⟨Iio 0, isOpen_Iio, hlt, fun u hu ↦ ⟨hu.2.1, le_of_lt hu.1⟩⟩
      simpa [g, not_le.mpr hlt] using hdAll.mono_of_mem_nhdsWithin hnhds
    · have hdPos : HasDerivWithinAt (oddExtensionS S) (derivWithin S (Icc 0 R) 0) (Icc 0 R) 0 := by
        have hdS : HasDerivWithinAt S (derivWithin S (Icc 0 R) 0) (Icc 0 R) 0 :=
          (hS.differentiableOn one_ne_zero 0 ⟨le_rfl, hR.le⟩).hasDerivWithinAt
        exact hdS.congr (fun u hu ↦ oddExtensionS_of_nonneg S hu.1)
          (oddExtensionS_of_nonneg S le_rfl)
      have hdNeg :
          HasDerivWithinAt (oddExtensionS S) (derivWithin S (Icc 0 R) 0) (Icc (-R) 0) 0 := by
        have hdS : HasDerivWithinAt S (derivWithin S (Icc 0 R) 0) (Icc 0 R) (-0) := by
          simpa using (hS.differentiableOn one_ne_zero 0 ⟨le_rfl, hR.le⟩).hasDerivWithinAt
        have h1 : HasDerivWithinAt (fun u : ℝ ↦ 1 - S (-u))
            (derivWithin S (Icc 0 R) 0) (Icc (-R) 0) 0 := by
          simpa using (HasDerivWithinAt.comp (0 : ℝ) hdS (hasDerivAt_neg (0 : ℝ)).hasDerivWithinAt
            hmaps_neg).const_sub 1
        refine h1.congr (fun u hu ↦ ?_) ?_
        · rcases lt_or_eq_of_le hu.2 with hlt | rfl
          · exact oddExtensionS_of_neg S hlt
          · rw [oddExtensionS_of_nonneg S le_rfl, neg_zero, hS0]; norm_num
        · rw [oddExtensionS_of_nonneg S le_rfl, neg_zero, hS0]; norm_num
      rw [hunion]
      simpa [g] using hdNeg.union hdPos
    · have hdS : HasDerivWithinAt S (derivWithin S (Icc 0 R) t) (Icc 0 R) t :=
        (hS.differentiableOn one_ne_zero t ⟨hgt.le, ht.2⟩).hasDerivWithinAt
      have hdPos : HasDerivWithinAt (oddExtensionS S) (derivWithin S (Icc 0 R) t) (Icc 0 R) t :=
        hdS.congr (fun u hu ↦ oddExtensionS_of_nonneg S hu.1) (oddExtensionS_of_nonneg S hgt.le)
      have hnhds : Icc 0 R ∈ nhdsWithin t (Icc (-R) R) := by
        rw [mem_nhdsWithin]
        exact ⟨Ioi 0, isOpen_Ioi, hgt, fun u hu ↦ ⟨le_of_lt hu.1, hu.2.2⟩⟩
      simpa [g, hgt.le] using hdPos.mono_of_mem_nhdsWithin hnhds
  have huniq : UniqueDiffOn ℝ (Icc (-R) R) := uniqueDiffOn_Icc (by linarith : -R < R)
  refine ⟨?_, ?_, fun t _ ↦ oddExtensionS_add_neg hS0 t⟩
  · have h1 : ContDiffOn ℝ ((0 : ℕ) + 1) (oddExtensionS S) (Icc (-R) R) := by
      rw [contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun t ht ↦ (hderiv t ht).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
      rw [Nat.cast_zero, contDiffOn_zero]
      exact hg_cont.congr fun t ht ↦ (hderiv t ht).derivWithin (huniq t ht)
    exact h1
  · rw [oddExtensionS_of_neg S (by linarith), neg_neg, hSR]; norm_num

/-! ### 3. Section 2.2 Functional Simplifications -/

private theorem hasDerivAt_weightW {R : ℝ} {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 1 Q (Icc 0 1))
    {y : ℝ} (hy : y ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (weightW R Q) (Real.exp (R * y) * (R * Q y + deriv Q y)) y := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (R * s)) (Real.exp (R * y) * R) y := by
    simpa [mul_comm] using ((hasDerivAt_id y).const_mul R).exp
  have hmul : HasDerivAt (fun s : ℝ ↦ Real.exp (R * s) * Q s)
      ((Real.exp (R * y) * R) * Q y + Real.exp (R * y) * deriv Q y) y :=
    hexp.mul (hasDerivAt_of_contDiffOn_one hQ hy)
  rw [(weightW_def R Q).symm] at hmul
  convert hmul using 1
  ring

private theorem contDiffOn_weightW {R : ℝ} {Q : ℝ → ℝ} (hQ : ContDiffOn ℝ 1 Q (Icc 0 1)) :
    ContDiffOn ℝ 1 (weightW R Q) (Icc 0 1) := by
  rw [weightW_def]
  exact ((contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn).mul hQ

/-- General identity for `c(P, Q, R)` when `P(x) = x`, before substituting boundary values
`Q(0) = 1` and `Q(1) = 0`. -/
theorem cVal_linearP_general {Q : ℝ → ℝ} {R θ : ℝ} (hθ : 0 < θ)
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 1)) :
    cVal (fun x ↦ x) Q R θ =
      1 + (Real.exp (2 * R) * Q 1 ^ 2 - Q 0 ^ 2) / 2 + JVal Q R θ := by
  have hθne : θ ≠ 0 := hθ.ne'
  have hw : ContDiffOn ℝ 1 (weightW R Q) (Icc 0 1) := contDiffOn_weightW hQ
  have hw_cont : ContinuousOn (weightW R Q) (Icc 0 1) := hw.continuousOn
  have hw'_int : IntervalIntegrable (deriv (weightW R Q)) volume 0 1 :=
    intervalIntegrable_deriv_of_contDiffOn_one zero_le_one hw
  have hw_sq_int : IntervalIntegrable (fun y : ℝ ↦ weightW R Q y ^ 2) volume 0 1 :=
    (hw_cont.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hw'_sq_int : IntervalIntegrable (fun y : ℝ ↦ deriv (weightW R Q) y ^ 2) volume 0 1 :=
    intervalIntegrable_deriv_sq_of_contDiffOn_one zero_le_one hw
  have hww'_int : IntervalIntegrable (fun y : ℝ ↦ weightW R Q y * deriv (weightW R Q) y)
      volume 0 1 :=
    intervalIntegrable_mul_contOn_left zero_le_one hw_cont hw'_int
  have hinner : ∀ y : ℝ,
      ∫ x in (0 : ℝ)..1, (weightW R Q y * deriv (fun s : ℝ ↦ s) x +
        θ * deriv (weightW R Q) y * x) ^ 2 =
        weightW R Q y ^ 2 + θ * (weightW R Q y * deriv (weightW R Q) y) +
          (θ ^ 2 / 3) * deriv (weightW R Q) y ^ 2 := by
    intro y
    set A : ℝ := weightW R Q y
    set B : ℝ := θ * deriv (weightW R Q) y
    have hexpand : ∀ x : ℝ, (A * deriv (fun s : ℝ ↦ s) x + B * x) ^ 2 =
        A ^ 2 + (2 * A * B) * x + B ^ 2 * x ^ 2 := by
      intro x
      have hd1 : deriv (fun s : ℝ ↦ s) x = 1 := by simp
      rw [hd1]
      ring
    simp_rw [hexpand]
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ A ^ 2) volume 0 1 := intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun x : ℝ ↦ (2 * A * B) * x) volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun x : ℝ ↦ B ^ 2 * x ^ 2) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    simp only [integral_id, integral_pow, smul_eq_mul, sub_zero, one_mul, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Nat.reduceAdd, one_pow]
    dsimp only [B]
    ring
  have hftc : ∫ y in (0 : ℝ)..1, weightW R Q y * deriv (weightW R Q) y =
      (Real.exp (2 * R) * Q 1 ^ 2 - Q 0 ^ 2) / 2 := by
    have hF_cont : ContinuousOn (fun y : ℝ ↦ (1 / 2) * weightW R Q y ^ 2) (Icc 0 1) :=
      continuousOn_const.mul (hw_cont.pow 2)
    have hF_deriv : ∀ y ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (1 / 2) * weightW R Q s ^ 2)
          (weightW R Q y * deriv (weightW R Q) y) y := by
      intro y hy
      convert ((hasDerivAt_of_contDiffOn_one hw hy).pow 2).const_mul (1 / 2 : ℝ) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hF_cont hF_deriv hww'_int]
    simp only [weightW_apply, mul_one, mul_zero, Real.exp_zero, one_mul]
    rw [mul_pow, ← Real.exp_nat_mul]
    simp only [Nat.cast_ofNat]
    ring
  rw [cVal_def, JVal_def]
  simp_rw [hinner]
  have hsplit : ∀ y : ℝ,
      (1 / θ) * (weightW R Q y ^ 2 + θ * (weightW R Q y * deriv (weightW R Q) y) +
        (θ ^ 2 / 3) * deriv (weightW R Q) y ^ 2) =
        ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2) +
          weightW R Q y * deriv (weightW R Q) y := by
    intro y; field_simp [hθne]; ring
  have hJ_int : IntervalIntegrable
      (fun y : ℝ ↦ (1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2)
      volume 0 1 :=
    (hw_sq_int.const_mul (1 / θ)).add (hw'_sq_int.const_mul (θ / 3))
  rw [← intervalIntegral.integral_const_mul (1 / θ) _]
  simp_rw [hsplit]
  rw [intervalIntegral.integral_add hJ_int hww'_int, hftc]
  ring

/-- Equation (`eqn:cpr`, L323) for `P(x) = x` and admissible `Q`: `c(P, Q, R) = 1/2 + J(Q)`. -/
theorem cVal_linearP_eq {Q : ℝ → ℝ} {R θ : ℝ} (hθ : 0 < θ) (hQ : AdmissibleQ Q) :
    cVal (fun x ↦ x) Q R θ = 1 / 2 + JVal Q R θ := by
  rw [cVal_linearP_general hθ hQ.1, hQ.2.1, hQ.eval_one]
  ring

/-- Change-of-variables formula (L336) expressing `J_{R, θ}(Q)` in terms of `S(t) = Q(t/(2R) + 1/2)`
on `[-R, R]`. -/
theorem JVal_change_of_vars {Q : ℝ → ℝ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 1)) :
    JVal Q R θ =
      (Real.exp R / (2 * R)) *
        ∫ t in (-R)..R, ((1 / θ) * Real.exp t * Q (t / (2 * R) + 1 / 2) ^ 2 +
          (θ / 3) * R ^ 2 * Real.exp t *
            (Q (t / (2 * R) + 1 / 2) + 2 * deriv (fun s : ℝ ↦ Q (s / (2 * R) + 1 / 2)) t) ^ 2) := by
  have h2Rne : (2 * R)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
  have hθne : θ ≠ 0 := hθ.ne'
  set S : ℝ → ℝ := fun t ↦ Q (t / (2 * R) + 1 / 2)
  have hderiv_S : ∀ t ∈ Ioo (-R) R,
      deriv S t = deriv Q (t / (2 * R) + 1 / 2) * (1 / (2 * R)) := by
    intro t ht
    have hy : t / (2 * R) + 1 / 2 ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · have h1 : -R / (2 * R) < t / (2 * R) := div_lt_div_of_pos_right ht.1 (by positivity)
        have h2 : -R / (2 * R) = -(1 / 2) := by field_simp [hR.ne']
        linarith
      · have h1 : t / (2 * R) < R / (2 * R) := div_lt_div_of_pos_right ht.2 (by positivity)
        have h2 : R / (2 * R) = 1 / 2 := by field_simp [hR.ne']
        linarith
    have hQ' : HasDerivAt Q (deriv Q (t / (2 * R) + 1 / 2)) (t / (2 * R) + 1 / 2) :=
      hasDerivAt_of_contDiffOn_one hQ hy
    have haff : HasDerivAt (fun s : ℝ ↦ s / (2 * R) + 1 / 2) (1 / (2 * R)) t := by
      simpa using ((hasDerivAt_id t).div_const (2 * R)).add_const (1 / 2 : ℝ)
    exact (hQ'.comp t haff).deriv
  have hcov :
      ∫ t in (-R)..R, ((1 / θ) * Real.exp t * S t ^ 2 +
        (θ / 3) * R ^ 2 * Real.exp t * (S t + 2 * deriv S t) ^ 2) =
      ∫ t in (-R)..R, ((1 / θ) * Real.exp t * Q (t / (2 * R) + 1 / 2) ^ 2 +
        (θ / 3) * R ^ 2 * Real.exp t *
          (Q (t / (2 * R) + 1 / 2) + deriv Q (t / (2 * R) + 1 / 2) / R) ^ 2) := by
    refine intervalIntegral_congr_Ioo (by linarith) fun t ht ↦ ?_
    rw [hderiv_S t ht]
    dsimp only [S]
    congr 2
    field_simp [hR.ne']
  rw [hcov]
  let g : ℝ → ℝ := fun y ↦
    (1 / θ) * Real.exp (2 * R * y - R) * Q y ^ 2 +
      (θ / 3) * R ^ 2 * Real.exp (2 * R * y - R) * (Q y + deriv Q y / R) ^ 2
  have haff_int :
      (∫ t in (-R)..R, g ((2 * R)⁻¹ * t + 1 / 2)) =
        ((2 * R)⁻¹)⁻¹ * ∫ y in ((2 * R)⁻¹ * (-R) + 1 / 2)..((2 * R)⁻¹ * R + 1 / 2), g y := by
    simpa [smul_eq_mul] using intervalIntegral.integral_comp_mul_add h2Rne (1 / 2 : ℝ) (f := g)
      (a := -R) (b := R)
  have ha_eq : (2 * R)⁻¹ * (-R) + 1 / 2 = 0 := by field_simp [hR.ne']; ring
  have hb_eq : (2 * R)⁻¹ * R + 1 / 2 = 1 := by field_simp [hR.ne']; ring
  have hcomp_eq : ∀ t : ℝ, g ((2 * R)⁻¹ * t + 1 / 2) =
      (1 / θ) * Real.exp t * Q (t / (2 * R) + 1 / 2) ^ 2 +
        (θ / 3) * R ^ 2 * Real.exp t *
          (Q (t / (2 * R) + 1 / 2) + deriv Q (t / (2 * R) + 1 / 2) / R) ^ 2 := by
    intro t
    have h1 : (2 * R)⁻¹ * t + 1 / 2 = t / (2 * R) + 1 / 2 := by ring
    have h2 : 2 * R * (t / (2 * R) + 1 / 2) - R = t := by field_simp [hR.ne']; ring
    dsimp only [g]
    rw [h1, h2]
  simp_rw [← hcomp_eq]
  rw [haff_int, ha_eq, hb_eq, inv_inv, JVal_def]
  have hJ_congr :
      ∫ y in (0 : ℝ)..1, ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2) =
        ∫ y in (0 : ℝ)..1, (Real.exp R / (2 * R)) * (2 * R * g y) := by
    refine intervalIntegral_congr_Ioo zero_le_one fun y hy ↦ ?_
    rw [weightW_apply, (hasDerivAt_weightW hQ hy).deriv]
    have hexp_sq : Real.exp (R * y) ^ 2 = Real.exp R * Real.exp (2 * R * y - R) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    dsimp only [g]
    calc (1 / θ) * (Real.exp (R * y) * Q y) ^ 2 +
          (θ / 3) * (Real.exp (R * y) * (R * Q y + deriv Q y)) ^ 2
        = Real.exp (R * y) ^ 2 * ((1 / θ) * Q y ^ 2 + (θ / 3) * (R * Q y + deriv Q y) ^ 2) := by
            ring
      _ = (Real.exp R * Real.exp (2 * R * y - R)) *
            ((1 / θ) * Q y ^ 2 + (θ / 3) * R ^ 2 * (Q y + deriv Q y / R) ^ 2) := by
            rw [hexp_sq]; congr 1; field_simp [hR.ne']
      _ = (Real.exp R / (2 * R)) * (2 * R *
            ((1 / θ) * Real.exp (2 * R * y - R) * Q y ^ 2 +
              (θ / 3) * R ^ 2 * Real.exp (2 * R * y - R) * (Q y + deriv Q y / R) ^ 2)) := by
            field_simp [hR.ne', hθne]
  rw [hJ_congr, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Integration-by-parts identity (L343) on `[-R, R]` for admissible `S`:
`∫_{-R}^R e^t S(t) S'(t) dt = -e^{-R}/2 - (1/2) ∫_{-R}^R e^t S(t)^2 dt`. -/
theorem integral_exp_mul_S_mul_deriv {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S) :
    ∫ t in (-R)..R, Real.exp t * S t * deriv S t =
      -Real.exp (-R) / 2 - (1 / 2) * ∫ t in (-R)..R, Real.exp t * S t ^ 2 := by
  have hab : -R ≤ R := by linarith
  have hS_cont : ContinuousOn S (Icc (-R) R) := hS.1.continuousOn
  have hS'_int : IntervalIntegrable (deriv S) volume (-R) R :=
    intervalIntegrable_deriv_of_contDiffOn_one hab hS.1
  have hexp_cont : ContinuousOn Real.exp (Icc (-R) R) := Real.continuous_exp.continuousOn
  have h_sq_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * S t ^ 2) volume (-R) R :=
    (hexp_cont.mul (hS_cont.pow 2)).intervalIntegrable_of_Icc hab
  have h_prod_int : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * S t * deriv S t) volume (-R) R :=
    intervalIntegrable_mul_contOn_left hab (hexp_cont.mul hS_cont) hS'_int
  have hftc :
      ∫ t in (-R)..R, (Real.exp t * S t ^ 2 + 2 * (Real.exp t * S t * deriv S t)) =
        Real.exp R * S R ^ 2 - Real.exp (-R) * S (-R) ^ 2 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hexp_cont.mul (hS_cont.pow 2)) ?_ (h_sq_int.add (h_prod_int.const_mul 2))
    intro t ht
    convert (Real.hasDerivAt_exp t).mul ((hasDerivAt_of_contDiffOn_one hS.1 ht).pow 2) using 1
    dsimp only [Pi.pow_apply]
    ring
  rw [intervalIntegral.integral_add h_sq_int (h_prod_int.const_mul 2),
    intervalIntegral.integral_const_mul, hS.2.1, (hS.eval_right_and_zero hR.le).1] at hftc
  linarith

/-- Equation (`eqn:newJ`, L347): `J(Q) = -(θ/3) R + (e^R / (2R)) K_{θ, R}(S)`. -/
theorem JVal_eq_KVal {Q : ℝ → ℝ} {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hQ : ContDiffOn ℝ 1 Q (Icc 0 1))
    (hS : AdmissibleS R (fun t : ℝ ↦ Q (t / (2 * R) + 1 / 2))) :
    JVal Q R θ =
      -(θ / 3) * R + (Real.exp R / (2 * R)) * KVal (fun t : ℝ ↦ Q (t / (2 * R) + 1 / 2)) R θ := by
  set S : ℝ → ℝ := fun t ↦ Q (t / (2 * R) + 1 / 2)
  have hab : -R ≤ R := by linarith
  have hS_cont : ContinuousOn S (Icc (-R) R) := hS.1.continuousOn
  have hS'_int : IntervalIntegrable (deriv S) volume (-R) R :=
    intervalIntegrable_deriv_of_contDiffOn_one hab hS.1
  have hexp_cont : ContinuousOn Real.exp (Icc (-R) R) := Real.continuous_exp.continuousOn
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * S t ^ 2) volume (-R) R :=
    (hexp_cont.mul (hS_cont.pow 2)).intervalIntegrable_of_Icc hab
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * S t * deriv S t) volume (-R) R :=
    intervalIntegrable_mul_contOn_left hab (hexp_cont.mul hS_cont) hS'_int
  have hi3 : IntervalIntegrable (fun t : ℝ ↦ Real.exp t * deriv S t ^ 2) volume (-R) R :=
    intervalIntegrable_mul_contOn_left hab hexp_cont
      (intervalIntegrable_deriv_sq_of_contDiffOn_one hab hS.1)
  rw [JVal_change_of_vars hR hθ hQ, KVal_def]
  have hint_eq :
      ∫ t in (-R)..R,
          ((1 / θ) * Real.exp t * S t ^ 2 +
            (θ / 3) * R ^ 2 * Real.exp t * (S t + 2 * deriv S t) ^ 2) =
        ∫ t in (-R)..R,
          (((1 / θ) + (θ / 3) * R ^ 2) * (Real.exp t * S t ^ 2) +
            ((4 * θ / 3) * R ^ 2) * (Real.exp t * S t * deriv S t) +
            ((4 * θ / 3) * R ^ 2) * (Real.exp t * deriv S t ^ 2)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  have hintK_eq :
      ∫ t in (-R)..R, Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2) =
        ∫ t in (-R)..R,
          (c0Val R θ * (Real.exp t * S t ^ 2) + c1Val R θ * (Real.exp t * deriv S t ^ 2)) :=
    intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hint_eq, hintK_eq,
    intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _),
    intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
    intervalIntegral.integral_add (hi1.const_mul _) (hi3.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_exp_mul_S_mul_deriv hR hS,
    c0Val_def, c1Val_def]
  have hexp_cancel : Real.exp R * Real.exp (-R) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h1 : (Real.exp R / (2 * R)) * ((4 * θ / 3) * R ^ 2 * (-Real.exp (-R) / 2)) =
      -(θ / 3) * R := by
    calc (Real.exp R / (2 * R)) * ((4 * θ / 3) * R ^ 2 * (-Real.exp (-R) / 2))
        = -((θ / 3) * R) * (Real.exp R * Real.exp (-R)) := by field_simp [hR.ne']; ring
      _ = -(θ / 3) * R := by rw [hexp_cancel]; ring
  calc (Real.exp R / (2 * R)) *
        (((1 / θ + θ / 3 * R ^ 2) * ∫ t in (-R)..R, Real.exp t * S t ^ 2) +
          4 * θ / 3 * R ^ 2 * (-Real.exp (-R) / 2 - 1 / 2 * ∫ t in (-R)..R, Real.exp t * S t ^ 2) +
          4 * θ / 3 * R ^ 2 * ∫ t in (-R)..R, Real.exp t * deriv S t ^ 2)
      = (Real.exp R / (2 * R)) * ((4 * θ / 3) * R ^ 2 * (-Real.exp (-R) / 2)) +
          (Real.exp R / (2 * R)) *
            (((1 / θ - θ / 3 * R ^ 2) * ∫ t in (-R)..R, Real.exp t * S t ^ 2) +
              4 * θ / 3 * R ^ 2 * ∫ t in (-R)..R, Real.exp t * deriv S t ^ 2) := by ring
    _ = -(θ / 3) * R + (Real.exp R / (2 * R)) *
          (((1 / θ - θ / 3 * R ^ 2) * ∫ t in (-R)..R, Real.exp t * S t ^ 2) +
            4 * θ / 3 * R ^ 2 * ∫ t in (-R)..R, Real.exp t * deriv S t ^ 2) := by rw [h1]

/-- Equation (`eqn:K`, L357): folding `[-R, R]` onto `[0, R]` using `S(t) + S(-t) = 1`. -/
theorem KVal_eq_Ioo_zero_R {R θ : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S) :
    KVal S R θ =
      ∫ t in (0 : ℝ)..R,
        (Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2) +
          Real.exp (-t) * (c0Val R θ * (1 - S t) ^ 2 + c1Val R θ * deriv S t ^ 2)) := by
  have hab : -R ≤ R := by linarith
  have hS_cont : ContinuousOn S (Icc (-R) R) := hS.1.continuousOn
  have hexp_cont : ContinuousOn Real.exp (Icc (-R) R) := Real.continuous_exp.continuousOn
  let f : ℝ → ℝ := fun t ↦ Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2)
  have hf_int : IntervalIntegrable f volume (-R) R :=
    intervalIntegrable_mul_contOn_left hab hexp_cont
      (((hS_cont.pow 2).intervalIntegrable_of_Icc hab).const_mul (c0Val R θ) |>.add
        ((intervalIntegrable_deriv_sq_of_contDiffOn_one hab hS.1).const_mul (c1Val R θ)))
  have hf_left : IntervalIntegrable f volume (-R) 0 :=
    hf_int.mono_set (by
      rw [uIcc_of_le (by linarith), uIcc_of_le hab]
      exact Icc_subset_Icc_right hR.le)
  have hf_right : IntervalIntegrable f volume 0 R :=
    hf_int.mono_set (by
      rw [uIcc_of_le hR.le, uIcc_of_le hab]
      exact Icc_subset_Icc_left (by linarith))
  have hderiv_neg : ∀ t ∈ Ioo (0 : ℝ) R, deriv S (-t) = deriv S t := by
    intro t ht
    have hnt : -t ∈ Ioo (-R) R := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have ht' : t ∈ Ioo (-R) R := ⟨by linarith [ht.1], ht.2⟩
    have h1 : HasDerivAt (fun u : ℝ ↦ S u + S (-u)) (deriv S t + deriv S (-t) * (-1)) t :=
      (hasDerivAt_of_contDiffOn_one hS.1 ht').add
        ((hasDerivAt_of_contDiffOn_one hS.1 hnt).comp t (hasDerivAt_neg t))
    have hev : (fun u : ℝ ↦ S u + S (-u)) =ᶠ[nhds t] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [Ioo_mem_nhds ht'.1 ht'.2] with u hu
      exact hS.2.2 u (Ioo_subset_Icc_self hu)
    have h0 : deriv (fun u : ℝ ↦ S u + S (-u)) t = 0 := by rw [hev.deriv_eq, deriv_const]
    linarith [h1.deriv]
  rw [KVal_def, ← intervalIntegral.integral_add_adjacent_intervals hf_left hf_right]
  have hneg_int : ∫ t in (-R)..(0 : ℝ), f t = ∫ t in (0 : ℝ)..R, f (-t) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := R)
    rw [neg_zero] at hcomp
    exact hcomp.symm
  rw [hneg_int]
  have hf_neg_int : IntervalIntegrable (fun t : ℝ ↦ f (-t)) volume 0 R := by
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * (c0Val R θ * S (-t) ^ 2 + c1Val R θ * deriv S t ^ 2)
    have hmaps : MapsTo (fun t : ℝ ↦ -t) (Icc 0 R) (Icc (-R) R) := fun t ht ↦
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hg_int : IntervalIntegrable g volume 0 R :=
      intervalIntegrable_mul_contOn_left hR.le
        (Real.continuous_exp.comp continuous_neg).continuousOn
        ((((hS_cont.comp continuous_neg.continuousOn hmaps).pow 2).intervalIntegrable_of_Icc
          hR.le).const_mul (c0Val R θ) |>.add
          ((intervalIntegrable_deriv_sq_of_contDiffOn_one hR.le
            (hS.1.mono (Icc_subset_Icc_left (by linarith)))).const_mul (c1Val R θ)))
    refine hg_int.congr_ae ?_
    rw [uIoc_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      dsimp only [f, g]
      rw [hderiv_neg t ht]
  rw [← intervalIntegral.integral_add hf_neg_int hf_right]
  refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
  have hsym : S (-t) = 1 - S t := by linarith [hS.2.2 t ⟨by linarith [ht.1], ht.2.le⟩]
  dsimp only [f]
  rw [hsym, hderiv_neg t ht]
  ring

private theorem thetaFromR_eq (R : ℝ) : thetaFromR R = R⁻¹ * Real.sqrt (3 / 5) := rfl

/-- Equation (`eqn:K1`, L377): at `θ = R⁻¹ √(3/5)`, `K_{θ, R}(S) = K*_R(S)`. -/
theorem KVal_eq_KStar {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S) :
    KVal S R (thetaFromR R) = KStar S R := by
  obtain ⟨hc0, hc1⟩ := c0Val_eq_c1Val_of_thetaFromR hR
  rw [KVal_eq_Ioo_zero_R hR hS, KStar_def]
  have hrew : ∀ t : ℝ,
      Real.exp t * (c0Val R (thetaFromR R) * S t ^ 2 + c1Val R (thetaFromR R) * deriv S t ^ 2) +
        Real.exp (-t) *
          (c0Val R (thetaFromR R) * (1 - S t) ^ 2 + c1Val R (thetaFromR R) * deriv S t ^ 2) =
        (4 / (5 * thetaFromR R)) *
          (Real.exp t * (S t ^ 2 + deriv S t ^ 2) +
            Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)) := by
    intro t; rw [hc0, hc1]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_const_mul, thetaFromR_eq]

/-! ### 4. Section 3: Calculus of Variations, Euler–Lagrange Equations, and Optimality -/

private theorem cosh_eq_half_exp_add (t : ℝ) :
    Real.cosh t = (Real.exp t + Real.exp (-t)) / 2 :=
  Real.cosh_eq t

private theorem integral_cosh_mul_deriv_mul_deriv_eq_neg {R : ℝ} (hR : 0 < R) {S η : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hη : ContDiffOn ℝ 1 η (Icc 0 R))
    (hη0 : η 0 = 0) (hηR : η R = 0) :
    ∫ t in (0 : ℝ)..R, (deriv S t * Real.cosh t) * deriv η t =
      -∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t := by
  let u : ℝ → ℝ := fun t ↦ derivWithin S (Icc 0 R) t * Real.cosh t
  let u' : ℝ → ℝ := fun t ↦
    derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
      derivWithin S (Icc 0 R) t * Real.sinh t
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS1' : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
    contDiffOn_derivWithin_of_contDiffOn_two hR hS
  have hu_cont : ContinuousOn u (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact (continuousOn_derivWithin_Icc hR hS1).mul Real.continuous_cosh.continuousOn
  have hη_uicc : ContinuousOn η (uIcc 0 R) := by rw [uIcc_of_le hR.le]; exact hη.continuousOn
  have hu'_cont : ContinuousOn u' (Icc 0 R) :=
    ((continuousOn_derivWithin_Icc hR hS1').mul Real.continuous_cosh.continuousOn).add
      ((continuousOn_derivWithin_Icc hR hS1).mul Real.continuous_sinh.continuousOn)
  have hu_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt u (u' t) t := by
    rw [min_eq_left hR.le, max_eq_right hR.le]
    intro t ht
    have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
        (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
      rw [← eqOn_Ioo_derivWithin_Icc ht]; exact hasDerivAt_of_contDiffOn_one hS1' ht
    exact hd1.mul (Real.hasDerivAt_cosh t)
  have hη_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt η (derivWithin η (Icc 0 R) t) t := by
    rw [min_eq_left hR.le, max_eq_right hR.le]
    intro t ht; rw [← eqOn_Ioo_derivWithin_Icc ht]; exact hasDerivAt_of_contDiffOn_one hη ht
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := η) hu_cont hη_uicc hu_deriv hη_deriv
    (hu'_cont.intervalIntegrable_of_Icc hR.le)
    ((continuousOn_derivWithin_Icc hR hη).intervalIntegrable_of_Icc hR.le)
  rw [hηR, hη0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h_lhs :
      ∫ t in (0 : ℝ)..R, (deriv S t * Real.cosh t) * deriv η t =
        ∫ t in (0 : ℝ)..R, u t * derivWithin η (Icc 0 R) t := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    dsimp only [u]; rw [eqOn_Ioo_derivWithin_Icc ht, eqOn_Ioo_derivWithin_Icc ht]
  have h_rhs :
      ∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t =
        ∫ t in (0 : ℝ)..R, u' t * η t := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hev : (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) =ᶠ[nhds t]
        fun s : ℝ ↦ deriv S s * Real.cosh s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; rw [eqOn_Ioo_derivWithin_Icc hs]
    have hu_t : HasDerivAt u (u' t) t := by
      apply hu_deriv; rw [min_eq_left hR.le, max_eq_right hR.le]; exact ht
    rw [← hev.deriv_eq, hu_t.deriv]
  rw [h_lhs, hibp, h_rhs]

/-- Exact second-order expansion of `K*_R(S + η)` around `S` for perturbations `η` vanishing at `0`
and `R`. -/
theorem KStar_add_perturbation {R : ℝ} (hR : 0 < R) {S η : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hη : ContDiffOn ℝ 1 η (Icc 0 R))
    (hη0 : η 0 = 0) (hηR : η R = 0) :
    KStar (fun t : ℝ ↦ S t + η t) R =
      KStar S R +
        (16 / (5 * thetaFromR R)) *
          (∫ t in (0 : ℝ)..R,
            (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
              (1 / 2) * Real.exp (-t)) * η t) +
        (8 / (5 * thetaFromR R)) *
          ∫ t in (0 : ℝ)..R, Real.cosh t * (η t ^ 2 + deriv η t ^ 2) := by
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS_cont : ContinuousOn S (Icc 0 R) := hS1.continuousOn
  have hη_cont : ContinuousOn η (Icc 0 R) := hη.continuousOn
  have hS'_int : IntervalIntegrable (deriv S) volume 0 R :=
    intervalIntegrable_deriv_of_contDiffOn_one hR.le hS1
  have hS'2_int : IntervalIntegrable (fun t : ℝ ↦ deriv S t ^ 2) volume 0 R :=
    intervalIntegrable_deriv_sq_of_contDiffOn_one hR.le hS1
  have hη'2_int : IntervalIntegrable (fun t : ℝ ↦ deriv η t ^ 2) volume 0 R :=
    intervalIntegrable_deriv_sq_of_contDiffOn_one hR.le hη
  have hexp_pos_cont : ContinuousOn Real.exp (Icc 0 R) := Real.continuous_exp.continuousOn
  have hexp_neg_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Icc 0 R) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hcosh_cont : ContinuousOn Real.cosh (Icc 0 R) := Real.continuous_cosh.continuousOn
  let base : ℝ → ℝ := fun t ↦
    Real.exp t * (S t ^ 2 + deriv S t ^ 2) + Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)
  let lin1 : ℝ → ℝ := fun t ↦ (2 * Real.cosh t * S t - Real.exp (-t)) * η t
  let lin2 : ℝ → ℝ := fun t ↦ (deriv S t * Real.cosh t) * deriv η t
  let quad : ℝ → ℝ := fun t ↦ Real.cosh t * (η t ^ 2 + deriv η t ^ 2)
  have hbase_int : IntervalIntegrable base volume 0 R :=
    (intervalIntegrable_mul_contOn_left hR.le hexp_pos_cont
      (((hS_cont.pow 2).intervalIntegrable_of_Icc hR.le).add hS'2_int)).add
      (intervalIntegrable_mul_contOn_left hR.le hexp_neg_cont
        ((((continuousOn_const.sub hS_cont).pow 2).intervalIntegrable_of_Icc hR.le).add hS'2_int))
  have hlin1_int : IntervalIntegrable lin1 volume 0 R :=
    (((hcosh_cont.const_mul 2 |>.mul hS_cont).sub hexp_neg_cont).mul
      hη_cont).intervalIntegrable_of_Icc hR.le
  have hlin2_int : IntervalIntegrable lin2 volume 0 R := by
    have h1 : IntervalIntegrable (fun t : ℝ ↦ Real.cosh t * deriv S t) volume 0 R :=
      intervalIntegrable_mul_contOn_left hR.le hcosh_cont hS'_int
    have h2 : IntervalIntegrable (fun t : ℝ ↦ deriv S t * Real.cosh t) volume 0 R :=
      h1.congr fun t _ ↦ mul_comm _ _
    have h3 : IntervalIntegrable
        (fun t : ℝ ↦ (deriv S t * Real.cosh t) * derivWithin η (Icc 0 R) t) volume 0 R :=
      intervalIntegrable_mul_contOn_right hR.le h2 (continuousOn_derivWithin_Icc hR hη)
    refine h3.congr_ae ?_
    rw [uIoc_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ by
      dsimp only [lin2]
      congr 1
      exact (eqOn_Ioo_derivWithin_Icc ht).symm
  have hquad_int : IntervalIntegrable quad volume 0 R :=
    intervalIntegrable_mul_contOn_left hR.le hcosh_cont
      (((hη_cont.pow 2).intervalIntegrable_of_Icc hR.le).add hη'2_int)
  rw [KStar_def, KStar_def, ← thetaFromR_eq]
  have hcongr :
      ∫ t in (0 : ℝ)..R,
        (Real.exp t * ((S t + η t) ^ 2 + deriv (fun s : ℝ ↦ S s + η s) t ^ 2) +
          Real.exp (-t) * ((1 - (S t + η t)) ^ 2 + deriv (fun s : ℝ ↦ S s + η s) t ^ 2)) =
      ∫ t in (0 : ℝ)..R, (base t + 2 * lin1 t + 4 * lin2 t + 2 * quad t) := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hd : deriv (fun s : ℝ ↦ S s + η s) t = deriv S t + deriv η t :=
      ((hasDerivAt_of_contDiffOn_one hS1 ht).add (hasDerivAt_of_contDiffOn_one hη ht)).deriv
    have hch : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by rw [cosh_eq_half_exp_add]; ring
    dsimp only [base, lin1, lin2, quad]
    rw [hd]
    calc Real.exp t * ((S t + η t) ^ 2 + (deriv S t + deriv η t) ^ 2) +
          Real.exp (-t) * ((1 - (S t + η t)) ^ 2 + (deriv S t + deriv η t) ^ 2)
        = (Real.exp t * (S t ^ 2 + deriv S t ^ 2) +
            Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)) +
          2 * ((Real.exp t + Real.exp (-t)) * S t - Real.exp (-t)) * η t +
          2 * (Real.exp t + Real.exp (-t)) * deriv S t * deriv η t +
          (Real.exp t + Real.exp (-t)) * (η t ^ 2 + deriv η t ^ 2) := by ring
      _ = (Real.exp t * (S t ^ 2 + deriv S t ^ 2) +
            Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)) +
          2 * ((2 * Real.cosh t * S t - Real.exp (-t)) * η t) +
          4 * ((deriv S t * Real.cosh t) * deriv η t) +
          2 * (Real.cosh t * (η t ^ 2 + deriv η t ^ 2)) := by rw [hch]; ring
  rw [hcongr,
    intervalIntegral.integral_add
      ((hbase_int.add (hlin1_int.const_mul 2)).add (hlin2_int.const_mul 4))
      (hquad_int.const_mul 2),
    intervalIntegral.integral_add (hbase_int.add (hlin1_int.const_mul 2)) (hlin2_int.const_mul 4),
    intervalIntegral.integral_add hbase_int (hlin1_int.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_cosh_mul_deriv_mul_deriv_eq_neg hR hS hη hη0 hηR]
  have hEL_int :
      (∫ t in (0 : ℝ)..R, lin1 t) -
        2 * ∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t =
      2 * ∫ t in (0 : ℝ)..R,
        (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
          (1 / 2) * Real.exp (-t)) * η t := by
    have hd_int : IntervalIntegrable
        (fun t : ℝ ↦ deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t) volume 0 R := by
      have hS1' : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
        contDiffOn_derivWithin_of_contDiffOn_two hR hS
      let u' : ℝ → ℝ := fun t ↦
        derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
          derivWithin S (Icc 0 R) t * Real.sinh t
      have hu'_cont : ContinuousOn (fun t : ℝ ↦ u' t * η t) (Icc 0 R) :=
        (((continuousOn_derivWithin_Icc hR hS1').mul hcosh_cont).add
          ((continuousOn_derivWithin_Icc hR hS1).mul Real.continuous_sinh.continuousOn)).mul
            hη_cont
      refine (hu'_cont.intervalIntegrable_of_Icc hR.le).congr_ae ?_
      rw [uIoc_of_le hR.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_
      have hev : (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) =ᶠ[nhds t]
          fun s : ℝ ↦ deriv S s * Real.cosh s := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; rw [eqOn_Ioo_derivWithin_Icc hs]
      have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
          (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
        rw [← eqOn_Ioo_derivWithin_Icc ht]; exact hasDerivAt_of_contDiffOn_one hS1' ht
      have hu_eq : deriv (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) t = u' t :=
        (hd1.mul (Real.hasDerivAt_cosh t)).deriv
      dsimp only
      rw [← hu_eq, hev.deriv_eq]
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub hlin1_int (hd_int.const_mul 2),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp only [lin1]; ring
  dsimp only [quad]
  set I0 : ℝ := ∫ t in (0 : ℝ)..R, base t
  set Ia : ℝ := ∫ t in (0 : ℝ)..R, lin1 t
  set Ib : ℝ := ∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t
  set Id : ℝ := ∫ t in (0 : ℝ)..R, Real.cosh t * (η t ^ 2 + deriv η t ^ 2)
  calc (4 / (5 * thetaFromR R)) * (((I0 + 2 * Ia) + 4 * -Ib) + 2 * Id)
      = (4 / (5 * thetaFromR R)) * I0 +
          (8 / (5 * thetaFromR R)) * (Ia - 2 * Ib) +
          (8 / (5 * thetaFromR R)) * Id := by ring
    _ = (4 / (5 * thetaFromR R)) * I0 +
          (8 / (5 * thetaFromR R)) *
            (2 * ∫ t in (0 : ℝ)..R,
              (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
                (1 / 2) * Real.exp (-t)) * η t) +
          (8 / (5 * thetaFromR R)) * Id := by rw [hEL_int]
    _ = _ := by ring

/-- First variation (L392–394) of `K*_R` at `S` along a `C¹` test function `φ` with
`φ(0) = φ(R) = 0`. -/
theorem first_variation_KStar {R : ℝ} (hR : 0 < R) {S φ : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hφ : ContDiffOn ℝ 1 φ (Icc 0 R))
    (hφ0 : φ 0 = 0) (hφR : φ R = 0) :
    HasDerivAt (fun ε : ℝ ↦ KStar (fun t : ℝ ↦ S t + ε * φ t) R)
      ((16 / (5 * thetaFromR R)) *
        ∫ t in (0 : ℝ)..R,
          (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
            (1 / 2) * Real.exp (-t)) * φ t) 0 := by
  let c : ℝ := 16 / (5 * thetaFromR R)
  let c2 : ℝ := 8 / (5 * thetaFromR R)
  let I1 : ℝ := ∫ t in (0 : ℝ)..R,
    (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
      (1 / 2) * Real.exp (-t)) * φ t
  let I2 : ℝ := ∫ t in (0 : ℝ)..R, Real.cosh t * (φ t ^ 2 + deriv φ t ^ 2)
  have hpoly : ∀ ε : ℝ,
      KStar (fun t : ℝ ↦ S t + ε * φ t) R = KStar S R + c * I1 * ε + c2 * I2 * ε ^ 2 := by
    intro ε
    have hη : ContDiffOn ℝ 1 (fun t : ℝ ↦ ε * φ t) (Icc 0 R) := contDiffOn_const.mul hφ
    have hK := KStar_add_perturbation hR hS hη (by simp [hφ0]) (by simp [hφR])
    have hlin :
        ∫ t in (0 : ℝ)..R,
          (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
            (1 / 2) * Real.exp (-t)) * (ε * φ t) = ε * I1 := by
      have hrew : ∀ t : ℝ,
          (Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
            (1 / 2) * Real.exp (-t)) * (ε * φ t) =
          ε * ((Real.cosh t * S t - deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t -
            (1 / 2) * Real.exp (-t)) * φ t) := fun t ↦ by ring
      simp_rw [hrew]
      exact intervalIntegral.integral_const_mul ε _
    have hquad :
        ∫ t in (0 : ℝ)..R, Real.cosh t * ((ε * φ t) ^ 2 + deriv (fun s : ℝ ↦ ε * φ s) t ^ 2) =
          ε ^ 2 * I2 := by
      have hcongr :
          ∫ t in (0 : ℝ)..R, Real.cosh t * ((ε * φ t) ^ 2 + deriv (fun s : ℝ ↦ ε * φ s) t ^ 2) =
          ∫ t in (0 : ℝ)..R, ε ^ 2 * (Real.cosh t * (φ t ^ 2 + deriv φ t ^ 2)) := by
        refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
        rw [((hasDerivAt_of_contDiffOn_one hφ ht).const_mul ε).deriv]
        ring
      rw [hcongr]
      exact intervalIntegral.integral_const_mul (ε ^ 2) _
    calc KStar (fun t : ℝ ↦ S t + ε * φ t) R
        = KStar S R + (16 / (5 * thetaFromR R)) * (ε * I1) +
            (8 / (5 * thetaFromR R)) * (ε ^ 2 * I2) := by
          rw [hK]; congr 2; exact congrArg _ hlin
      _ = KStar S R + c * I1 * ε + c2 * I2 * ε ^ 2 := by dsimp only [c, c2]; ring
  rw [funext hpoly]
  have hd : HasDerivAt (fun ε : ℝ ↦ KStar S R + c * I1 * ε + c2 * I2 * ε ^ 2)
      (0 + c * I1 * 1 + c2 * I2 * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    ((hasDerivAt_const (0 : ℝ) (KStar S R)).add ((hasDerivAt_id (0 : ℝ)).const_mul (c * I1))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (c2 * I2))
  convert hd using 1
  dsimp only [c, I1]
  ring

/-- Equivalence between the divergence-form Euler–Lagrange equation (`eqn:diffeq`) and the
expanded second-order ODE (`eqn:sdiffeq`) at any point where `S'` is differentiable. -/
theorem eulerLagrange_iff_ode_of_differentiableAt {S : ℝ → ℝ} {t : ℝ}
    (hS' : DifferentiableAt ℝ (deriv S) t) :
    deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t = S t * Real.cosh t - (1 / 2) * Real.exp (-t) ↔
      deriv (deriv S) t + Real.tanh t * deriv S t - (S t - 1 / (1 + Real.exp (2 * t))) = 0 := by
  have hd : deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t =
      deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t :=
    (hS'.hasDerivAt.mul (Real.hasDerivAt_cosh t)).deriv
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hexp_ne : 1 + Real.exp (2 * t) ≠ 0 := by positivity
  have hforcing : (1 / 2) * Real.exp (-t) = Real.cosh t * (1 / (1 + Real.exp (2 * t))) := by
    rw [cosh_eq_half_exp_add]
    have h1 : Real.exp (-t) * (1 + Real.exp (2 * t)) = Real.exp t + Real.exp (-t) := by
      rw [mul_add, mul_one, ← Real.exp_add, show -t + 2 * t = t by ring, add_comm]
    field_simp [hexp_ne]; linarith
  rw [hd, Real.tanh_eq_sinh_div_cosh, hforcing]
  constructor
  · intro h
    have hmul : (deriv (deriv S) t + (Real.sinh t / Real.cosh t) * deriv S t -
        (S t - 1 / (1 + Real.exp (2 * t)))) * Real.cosh t = 0 := by
      calc (deriv (deriv S) t + (Real.sinh t / Real.cosh t) * deriv S t -
            (S t - 1 / (1 + Real.exp (2 * t)))) * Real.cosh t
          = deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t -
              (S t * Real.cosh t - Real.cosh t * (1 / (1 + Real.exp (2 * t)))) := by
              field_simp [hcosh_ne]
        _ = 0 := sub_eq_zero.mpr h
    exact (mul_eq_zero.mp hmul).resolve_right hcosh_ne
  · intro h
    have hmul : (deriv (deriv S) t + (Real.sinh t / Real.cosh t) * deriv S t -
        (S t - 1 / (1 + Real.exp (2 * t)))) * Real.cosh t = 0 := by rw [h, zero_mul]
    have hexp2 : deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t -
        (S t * Real.cosh t - Real.cosh t * (1 / (1 + Real.exp (2 * t)))) = 0 := by
      calc deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t -
            (S t * Real.cosh t - Real.cosh t * (1 / (1 + Real.exp (2 * t))))
          = (deriv (deriv S) t + (Real.sinh t / Real.cosh t) * deriv S t -
              (S t - 1 / (1 + Real.exp (2 * t)))) * Real.cosh t := by field_simp [hcosh_ne]
        _ = 0 := hmul
    exact sub_eq_zero.mp hexp2

/-- Equivalence between (`eqn:diffeq`) and (`eqn:sdiffeq`) (L398–401) on `(0, R)` for `C²`
functions `S` on `[0, R]`. -/
theorem eulerLagrange_iff_ode {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) {t : ℝ} (ht : t ∈ Ioo 0 R) :
    deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t = S t * Real.cosh t - (1 / 2) * Real.exp (-t) ↔
      deriv (deriv S) t + Real.tanh t * deriv S t - (S t - 1 / (1 + Real.exp (2 * t))) = 0 :=
  eulerLagrange_iff_ode_of_differentiableAt
    (hasDerivAt_deriv_of_contDiffOn_two hR hS ht).differentiableAt

/-- On-shell evaluation (`eqn:finalK`, L417) of `K*_R(S)` when `S` satisfies the Euler–Lagrange
equation (`eqn:diffeq`) and boundary conditions `S(0) = 1/2`, `S(R) = 0`. -/
theorem KStar_on_shell {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hS0_diff : DifferentiableAt ℝ S 0)
    (hS0 : S 0 = 1 / 2) (hSR : S R = 0)
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t =
        S t * Real.cosh t - (1 / 2) * Real.exp (-t)) :
    KStar S R =
      (4 / (5 * thetaFromR R)) *
        (1 - Real.exp (-R) - deriv S 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t) := by
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS_cont : ContinuousOn S (Icc 0 R) := hS1.continuousOn
  have hS'_int : IntervalIntegrable (deriv S) volume 0 R :=
    intervalIntegrable_deriv_of_contDiffOn_one hR.le hS1
  have hcosh_cont : ContinuousOn Real.cosh (Icc 0 R) := Real.continuous_cosh.continuousOn
  have hexp_neg_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Icc 0 R) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  let v : ℝ → ℝ := fun t ↦ derivWithin S (Icc 0 R) t * Real.cosh t
  let v' : ℝ → ℝ := fun t ↦
    derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
      derivWithin S (Icc 0 R) t * Real.sinh t
  have hS1' : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
    contDiffOn_derivWithin_of_contDiffOn_two hR hS
  have hv_cont : ContinuousOn v (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]; exact (continuousOn_derivWithin_Icc hR hS1).mul hcosh_cont
  have hv'_cont : ContinuousOn v' (Icc 0 R) :=
    ((continuousOn_derivWithin_Icc hR hS1').mul hcosh_cont).add
      ((continuousOn_derivWithin_Icc hR hS1).mul Real.continuous_sinh.continuousOn)
  have hv_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt v (v' t) t := by
    rw [min_eq_left hR.le, max_eq_right hR.le]
    intro t ht
    have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
        (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
      rw [← eqOn_Ioo_derivWithin_Icc ht]; exact hasDerivAt_of_contDiffOn_one hS1' ht
    exact hd1.mul (Real.hasDerivAt_cosh t)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := S) (v := v) (by rwa [uIcc_of_le hR.le]) hv_cont
    (fun t ht ↦ by
      rw [min_eq_left hR.le, max_eq_right hR.le] at ht
      exact hasDerivAt_of_contDiffOn_one hS1 ht)
    hv_deriv hS'_int (hv'_cont.intervalIntegrable_of_Icc hR.le)
  have hv0 : v 0 = deriv S 0 := by
    dsimp only [v]
    rw [Real.cosh_zero, mul_one,
      hS0_diff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR 0 ⟨le_rfl, hR.le⟩)]
  rw [hSR, zero_mul, hS0, hv0, zero_sub] at hibp
  have hibp_lhs :
      ∫ t in (0 : ℝ)..R, deriv S t * v t = ∫ t in (0 : ℝ)..R, deriv S t ^ 2 * Real.cosh t := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    dsimp only [v]; rw [← eqOn_Ioo_derivWithin_Icc ht]; ring
  have hibp_rhs :
      ∫ t in (0 : ℝ)..R, S t * v' t =
        ∫ t in (0 : ℝ)..R, (S t ^ 2 * Real.cosh t - (1 / 2) * (Real.exp (-t) * S t)) := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hev : (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) =ᶠ[nhds t]
        fun s : ℝ ↦ deriv S s * Real.cosh s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs; rw [eqOn_Ioo_derivWithin_Icc hs]
    have hv_t : HasDerivAt v (v' t) t := by
      apply hv_deriv; rw [min_eq_left hR.le, max_eq_right hR.le]; exact ht
    rw [hv_t.deriv.symm.trans hev.deriv_eq, hEL t ht]; ring
  rw [hibp_lhs, hibp_rhs] at hibp
  have hi_sq_cosh : IntervalIntegrable (fun t : ℝ ↦ S t ^ 2 * Real.cosh t) volume 0 R :=
    ((hS_cont.pow 2).mul hcosh_cont).intervalIntegrable_of_Icc hR.le
  have hi_dsq_cosh :
      IntervalIntegrable (fun t : ℝ ↦ deriv S t ^ 2 * Real.cosh t) volume 0 R :=
    intervalIntegrable_mul_contOn_right hR.le
      (intervalIntegrable_deriv_sq_of_contDiffOn_one hR.le hS1) hcosh_cont
  have hi_exp_S : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t) * S t) volume 0 R :=
    (hexp_neg_cont.mul hS_cont).intervalIntegrable_of_Icc hR.le
  have hi_exp : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t)) volume 0 R :=
    hexp_neg_cont.intervalIntegrable_of_Icc hR.le
  rw [intervalIntegral.integral_sub hi_sq_cosh (hi_exp_S.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul] at hibp
  have hexp_int : ∫ t in (0 : ℝ)..R, Real.exp (-t) = 1 - Real.exp (-R) := by
    have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) R,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-t)) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (-(Real.exp (-t) * (-1))) t :=
        ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).neg
      rwa [mul_neg_one, neg_neg] at hd
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      hR.le hexp_neg_cont.neg hF_deriv hi_exp]
    dsimp only [Pi.neg_apply]; rw [neg_zero, Real.exp_zero]; ring
  rw [KStar_def, ← thetaFromR_eq]
  have hrew : ∀ t : ℝ,
      Real.exp t * (S t ^ 2 + deriv S t ^ 2) + Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2) =
        2 * (S t ^ 2 * Real.cosh t) + 2 * (deriv S t ^ 2 * Real.cosh t) -
          2 * (Real.exp (-t) * S t) + Real.exp (-t) := fun t ↦ by rw [cosh_eq_half_exp_add]; ring
  simp_rw [hrew]
  rw [intervalIntegral.integral_add
      (((hi_sq_cosh.const_mul 2).add (hi_dsq_cosh.const_mul 2)).sub (hi_exp_S.const_mul 2)) hi_exp,
    intervalIntegral.integral_sub ((hi_sq_cosh.const_mul 2).add (hi_dsq_cosh.const_mul 2))
      (hi_exp_S.const_mul 2),
    intervalIntegral.integral_add (hi_sq_cosh.const_mul 2) (hi_dsq_cosh.const_mul 2),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hexp_int]
  congr 1
  linarith [hibp]

/-- On-shell evaluation (`simplcPRQ`, L422) of `c(P, Q, R)` for `P(x) = x`, `θ = R⁻¹ √(3/5)`,
and `Q(y) = S_ext(2R(y - 1/2))` when `S` solves (`eqn:diffeq`) with `S(0) = 1/2`, `S(R) = 0`. -/
theorem cVal_on_shell {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hS0_diff : DifferentiableAt ℝ S 0)
    (hS0 : S 0 = 1 / 2) (hSR : S R = 0)
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t =
        S t * Real.cosh t - (1 / 2) * Real.exp (-t)) :
    cVal (fun x ↦ x) (fun y : ℝ ↦ oddExtensionS S (2 * R * (y - 1 / 2))) R (thetaFromR R) =
      1 / 2 + (1 / Real.sqrt 15) *
        (-1 + 2 * Real.exp R *
          (1 - Real.exp (-R) - deriv S 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t)) := by
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS_adm : AdmissibleS R (oddExtensionS S) := admissibleS_oddExtensionS hR hS1 hS0 hSR
  have hQ_adm : AdmissibleQ (fun y : ℝ ↦ oddExtensionS S (2 * R * (y - 1 / 2))) :=
    hS_adm.admissibleQ hR
  have hQ_res : (fun t : ℝ ↦ oddExtensionS S (2 * R * ((t / (2 * R) + 1 / 2) - 1 / 2))) =
      oddExtensionS S := by ext t; congr 1; field_simp [hR.ne']; ring
  have hK_ext : KStar (oddExtensionS S) R = KStar S R := by
    rw [KStar_def, KStar_def]; congr 1
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hev : oddExtensionS S =ᶠ[nhds t] S := by
      filter_upwards [Ioi_mem_nhds ht.1] with u hu; exact oddExtensionS_of_nonneg S hu.le
    rw [oddExtensionS_of_nonneg S ht.1.le, hev.deriv_eq]
  rw [cVal_linearP_eq (thetaFromR_pos hR) hQ_adm,
    JVal_eq_KVal hR (thetaFromR_pos hR) hQ_adm.1 (by simpa only [hQ_res] using hS_adm),
    hQ_res, KVal_eq_KStar hR hS_adm, hK_ext, KStar_on_shell hR hS hS0_diff hS0 hSR hEL]
  have hsq15 : Real.sqrt (3 / 5) * Real.sqrt 15 = 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 5 : ℝ) * 15 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hsqrt15_ne : Real.sqrt 15 ≠ 0 := by positivity
  have hsqrt35_ne : Real.sqrt (3 / 5) ≠ 0 := by positivity
  have h1 : thetaFromR R / 3 * R = 1 / Real.sqrt 15 := by
    rw [thetaFromR_eq]
    calc R⁻¹ * Real.sqrt (3 / 5) / 3 * R = (Real.sqrt (3 / 5) / 3) * (R⁻¹ * R) := by ring
      _ = Real.sqrt (3 / 5) / 3 := by rw [inv_mul_cancel₀ hR.ne', mul_one]
      _ = 1 / Real.sqrt 15 := by field_simp [hsqrt15_ne]; linarith
  have h5 : 5 * Real.sqrt (3 / 5) = Real.sqrt 15 := by
    have hmul : (5 * Real.sqrt (3 / 5)) * Real.sqrt (3 / 5) = Real.sqrt 15 * Real.sqrt (3 / 5) := by
      calc (5 * Real.sqrt (3 / 5)) * Real.sqrt (3 / 5)
          = 5 * (Real.sqrt (3 / 5) * Real.sqrt (3 / 5)) := by ring
        _ = 3 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
        _ = Real.sqrt 15 * Real.sqrt (3 / 5) := by linarith
    exact mul_right_cancel₀ hsqrt35_ne hmul
  have h2 : Real.exp R / (2 * R) * (4 / (5 * thetaFromR R)) =
      1 / Real.sqrt 15 * (2 * Real.exp R) := by
    rw [thetaFromR_eq]
    calc Real.exp R / (2 * R) * (4 / (5 * (R⁻¹ * Real.sqrt (3 / 5))))
        = (2 * Real.exp R / (5 * Real.sqrt (3 / 5))) * (R * R⁻¹) := by
            field_simp [hR.ne', hsqrt35_ne]; norm_num
      _ = 2 * Real.exp R / Real.sqrt 15 := by rw [mul_inv_cancel₀ hR.ne', mul_one, h5]
      _ = 1 / Real.sqrt 15 * (2 * Real.exp R) := by ring
  set X : ℝ := 1 - Real.exp (-R) - deriv S 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t
  calc 1 / 2 + (-(thetaFromR R / 3) * R + Real.exp R / (2 * R) * (4 / (5 * thetaFromR R) * X))
      = 1 / 2 + (-(thetaFromR R / 3 * R) +
          (Real.exp R / (2 * R) * (4 / (5 * thetaFromR R))) * X) := by ring
    _ = 1 / 2 + (-(1 / Real.sqrt 15) + (1 / Real.sqrt 15 * (2 * Real.exp R)) * X) := by
          rw [h1, h2]
    _ = 1 / 2 + (1 / Real.sqrt 15) * (-1 + 2 * Real.exp R * X) := by ring

/-! ### 5. Strict-Convexity Global Optimality (Solution of Problem `\ref{mainprob}`) -/

/-- Exact positive-definite excess identity for `K*_R` around an Euler–Lagrange solution `S_opt`,
expressing `K*_R(S_comp) - K*_R(S_opt)` as a positive-definite quadratic integral. -/
theorem KStar_excess_eq {R : ℝ} (hR : 0 < R) {S_opt S_comp : ℝ → ℝ}
    (hOpt : ContDiffOn ℝ 2 S_opt (Icc 0 R)) (hOpt0 : S_opt 0 = 1 / 2) (hOptR : S_opt R = 0)
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv S_opt s * Real.cosh s) t =
        S_opt t * Real.cosh t - (1 / 2) * Real.exp (-t))
    (hComp : ContDiffOn ℝ 1 S_comp (Icc 0 R)) (hComp0 : S_comp 0 = 1 / 2) (hCompR : S_comp R = 0) :
    KStar S_comp R - KStar S_opt R =
      (8 / (5 * thetaFromR R)) *
        ∫ t in (0 : ℝ)..R,
          Real.cosh t * ((S_comp t - S_opt t) ^ 2 + (deriv S_comp t - deriv S_opt t) ^ 2) := by
  let η : ℝ → ℝ := fun t ↦ S_comp t - S_opt t
  have hOpt1 : ContDiffOn ℝ 1 S_opt (Icc 0 R) := hOpt.of_le (by norm_num)
  have hη : ContDiffOn ℝ 1 η (Icc 0 R) := hComp.sub hOpt1
  have hsum : (fun t : ℝ ↦ S_opt t + η t) = S_comp := by ext t; dsimp only [η]; ring
  have hK := KStar_add_perturbation hR hOpt hη
    (by simp [η, hComp0, hOpt0]) (by simp [η, hCompR, hOptR])
  rw [hsum] at hK
  have hvanish :
      ∫ t in (0 : ℝ)..R,
        (Real.cosh t * S_opt t - deriv (fun s : ℝ ↦ deriv S_opt s * Real.cosh s) t -
          (1 / 2) * Real.exp (-t)) * η t = 0 := by
    have h0 :
        ∫ t in (0 : ℝ)..R,
          (Real.cosh t * S_opt t - deriv (fun s : ℝ ↦ deriv S_opt s * Real.cosh s) t -
            (1 / 2) * Real.exp (-t)) * η t =
        ∫ t in (0 : ℝ)..R, (0 : ℝ) := by
      refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
      rw [hEL t ht]; ring
    rw [h0, intervalIntegral.integral_zero]
  have hderiv_η :
      ∫ t in (0 : ℝ)..R, Real.cosh t * (η t ^ 2 + deriv η t ^ 2) =
      ∫ t in (0 : ℝ)..R,
        Real.cosh t * ((S_comp t - S_opt t) ^ 2 + (deriv S_comp t - deriv S_opt t) ^ 2) := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hd : deriv η t = deriv S_comp t - deriv S_opt t :=
      ((hasDerivAt_of_contDiffOn_one hComp ht).sub (hasDerivAt_of_contDiffOn_one hOpt1 ht)).deriv
    dsimp only [η]; rw [hd]
  calc KStar S_comp R - KStar S_opt R
      = (KStar S_opt R + (16 / (5 * thetaFromR R)) * 0 +
          (8 / (5 * thetaFromR R)) *
            ∫ t in (0 : ℝ)..R,
              Real.cosh t * ((S_comp t - S_opt t) ^ 2 + (deriv S_comp t - deriv S_opt t) ^ 2)) -
          KStar S_opt R := by
        rw [hK]
        congr 2
        · exact congrArg _ (congrArg _ hvanish)
        · exact congrArg _ hderiv_η
    _ = (8 / (5 * thetaFromR R)) *
          ∫ t in (0 : ℝ)..R,
            Real.cosh t * ((S_comp t - S_opt t) ^ 2 + (deriv S_comp t - deriv S_opt t) ^ 2) := by
        ring

/-- Global minimizer theorem for `K*_R` (solving Problem `\ref{mainprob}`): any `C²` solution
`S_opt` of the Euler–Lagrange equation (`eqn:diffeq`) with `S_opt(0) = 1/2` and `S_opt(R) = 0`
minimizes `K*_R` among all `C¹` competitors `S_comp` with `S_comp(0) = 1/2` and `S_comp(R) = 0`. -/
theorem KStar_le_of_eulerLagrange {R : ℝ} (hR : 0 < R) {S_opt S_comp : ℝ → ℝ}
    (hOpt : ContDiffOn ℝ 2 S_opt (Icc 0 R)) (hOpt0 : S_opt 0 = 1 / 2) (hOptR : S_opt R = 0)
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv S_opt s * Real.cosh s) t =
        S_opt t * Real.cosh t - (1 / 2) * Real.exp (-t))
    (hComp : ContDiffOn ℝ 1 S_comp (Icc 0 R)) (hComp0 : S_comp 0 = 1 / 2) (hCompR : S_comp R = 0) :
    KStar S_opt R ≤ KStar S_comp R := by
  have hθ : 0 < thetaFromR R := thetaFromR_pos hR
  have hexcess := KStar_excess_eq hR hOpt hOpt0 hOptR hEL hComp hComp0 hCompR
  have hnonneg :
      0 ≤ (8 / (5 * thetaFromR R)) *
        ∫ t in (0 : ℝ)..R,
          Real.cosh t * ((S_comp t - S_opt t) ^ 2 + (deriv S_comp t - deriv S_opt t) ^ 2) := by
    refine mul_nonneg (by positivity) ?_
    refine intervalIntegral.integral_nonneg hR.le fun t _ ↦ ?_
    have hcosh : 0 ≤ Real.cosh t := (Real.cosh_pos t).le
    positivity
  linarith

/-- Global optimality of an Euler–Lagrange optimizer `Q_opt` for `c(P, Q, R)` when `P(x) = x` and
`θ = R⁻¹ √(3/5)`. -/
theorem cVal_le_of_eulerLagrange {R : ℝ} (hR : 0 < R) {Q_opt Q_comp : ℝ → ℝ}
    (hQ_opt : AdmissibleQ Q_opt) (hQ_comp : AdmissibleQ Q_comp)
    (hOpt2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ Q_opt (t / (2 * R) + 1 / 2)) (Icc 0 R))
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Q_opt (u / (2 * R) + 1 / 2)) s * Real.cosh s) t =
        Q_opt (t / (2 * R) + 1 / 2) * Real.cosh t - (1 / 2) * Real.exp (-t)) :
    cVal (fun x ↦ x) Q_opt R (thetaFromR R) ≤ cVal (fun x ↦ x) Q_comp R (thetaFromR R) := by
  have hθ : 0 < thetaFromR R := thetaFromR_pos hR
  have hS_opt : AdmissibleS R (fun t : ℝ ↦ Q_opt (t / (2 * R) + 1 / 2)) := hQ_opt.admissibleS hR
  have hS_comp : AdmissibleS R (fun t : ℝ ↦ Q_comp (t / (2 * R) + 1 / 2)) := hQ_comp.admissibleS hR
  have hOpt_bdry := hS_opt.eval_right_and_zero hR.le
  have hComp_bdry := hS_comp.eval_right_and_zero hR.le
  have hK_le : KStar (fun t : ℝ ↦ Q_opt (t / (2 * R) + 1 / 2)) R ≤
      KStar (fun t : ℝ ↦ Q_comp (t / (2 * R) + 1 / 2)) R :=
    KStar_le_of_eulerLagrange hR hOpt2 hOpt_bdry.2 hOpt_bdry.1 hEL
      (hS_comp.1.mono (Icc_subset_Icc_left (by linarith))) hComp_bdry.2 hComp_bdry.1
  rw [cVal_linearP_eq hθ hQ_opt, cVal_linearP_eq hθ hQ_comp,
    JVal_eq_KVal hR hθ hQ_opt.1 hS_opt, JVal_eq_KVal hR hθ hQ_comp.1 hS_comp,
    KVal_eq_KStar hR hS_opt, KVal_eq_KStar hR hS_comp]
  have hscale : 0 ≤ Real.exp R / (2 * R) := by positivity
  nlinarith

/-- Global optimality of an Euler–Lagrange optimizer `Q_opt` for the critical-zero proportion
lower bound `κ(P, Q, R)` when `P(x) = x` and `θ = R⁻¹ √(3/5)`. -/
theorem kappaVal_ge_of_eulerLagrange {R : ℝ} (hR : 0 < R) {Q_opt Q_comp : ℝ → ℝ}
    (hQ_opt : AdmissibleQ Q_opt) (hQ_comp : AdmissibleQ Q_comp)
    (hOpt2 : ContDiffOn ℝ 2 (fun t : ℝ ↦ Q_opt (t / (2 * R) + 1 / 2)) (Icc 0 R))
    (hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Q_opt (u / (2 * R) + 1 / 2)) s * Real.cosh s) t =
        Q_opt (t / (2 * R) + 1 / 2) * Real.cosh t - (1 / 2) * Real.exp (-t)) :
    kappaVal (fun x ↦ x) Q_comp R (thetaFromR R) ≤ kappaVal (fun x ↦ x) Q_opt R (thetaFromR R) := by
  have hc_pos : 0 < cVal (fun x ↦ x) Q_opt R (thetaFromR R) :=
    cVal_pos (fun x ↦ x) Q_opt R (thetaFromR_pos hR)
  have hc_le := cVal_le_of_eulerLagrange hR hQ_opt hQ_comp hOpt2 hEL
  have hlog : Real.log (cVal (fun x ↦ x) Q_opt R (thetaFromR R)) ≤
      Real.log (cVal (fun x ↦ x) Q_comp R (thetaFromR R)) :=
    Real.log_le_log hc_pos hc_le
  rw [kappaVal_def, kappaVal_def]
  have hdiv : Real.log (cVal (fun x ↦ x) Q_opt R (thetaFromR R)) / R ≤
      Real.log (cVal (fun x ↦ x) Q_comp R (thetaFromR R)) / R :=
    div_le_div_of_nonneg_right hlog hR.le
  linarith

end Papers.arxiv_2508_11108

end

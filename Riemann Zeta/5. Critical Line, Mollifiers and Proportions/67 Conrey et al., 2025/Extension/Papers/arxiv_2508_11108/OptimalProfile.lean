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

public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.HypergeometricODE
public import Papers.arxiv_2508_11108.Variational

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Optimal Euler–Lagrange Profile and Solution of Problem 1

This module establishes the global `C²(ℝ)` regularity, boundary conditions, inhomogeneous
Euler–Lagrange ODE, admissibility, and strict-convexity variational optimality (solving Problem 1,
`\label{mainprob}`) of `SOpt R`, `QOpt R`, and `QTheta θ` from Sections 2.1, 2.2, 3, and 3.1 of
J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`), proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `SOpt_zero`, `SOpt_right`, `SOpt_left`, `contDiff_SOpt`, `contDiffOn_SOpt_Icc`, `SOpt_ode`:
  boundary values, global `C²(ℝ)` smoothness across `t = 0`, and Euler–Lagrange ODE on `[0, R]`.
* `contDiffOn_SOpt_symm`, `admissibleS_SOpt`, `admissibleQ_QOpt`, `admissibleQ_QTheta`,
  `admissibleQDeriv_QOpt`, `admissibleQDeriv_QTheta`: `AdmissibleS`, `AdmissibleQ`, and
  `AdmissibleQDeriv` regularity for `SOpt`, `QOpt`, and `QTheta`.
* `KStar_SOpt_eq`, `cVal_QOpt_eq`, `KStar_SOpt_le`, `SOpt_unique_minimizer`, `cVal_QOpt_le`,
  `kappaVal_QOpt_ge`, `problem_mainprob_witness`: complete solution of Problem 1
  (`\label{mainprob}`), on-shell formulas, optimality, uniqueness, and a witness at `R = 1`.

## Source correspondence (`1_Latest_9_Aug.tex`)

* `\label{functeqn}` (L147), `\label{Q-funcopt}` (L290), `\label{S-funcopt}` (L340):
  admissibility theorems for `SOpt`, `QOpt`, `QTheta`.
* Problem 1 (`\label{mainprob}`, L380–382), `\label{eqn:finalK}` (L417), `\label{simplcPRQ}`
  (L422): `KStar_SOpt_eq`, `cVal_QOpt_eq`, `KStar_SOpt_le`, `SOpt_unique_minimizer`,
  `cVal_QOpt_le`, `kappaVal_QOpt_ge`, `problem_mainprob_witness`.
* `\label{eqn: mainODEbdry}` (L433–438), `\label{eqn: SRT}` (L440–442): `SOpt_zero`,
  `SOpt_right`, `SOpt_left`, `contDiff_SOpt`, `contDiffOn_SOpt_Icc`, `SOpt_ode`,
  `contDiffOn_SOpt_symm`.

-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Real Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. Smoothness and Interval Integration Helpers -/

private lemma differentiable_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Differentiable ℝ f :=
  hf.differentiable (by decide)

private lemma differentiable_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv f) :=
  ((hf.of_le le_top : ContDiff ℝ (1 + 1) f).deriv').differentiable (by decide)

private lemma contDiff_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) : ContDiff ℝ 1 (deriv f) := by
  have h2 : ContDiff ℝ (1 + 1) f := by rw [show (1 : WithTop ℕ∞) + 1 = 2 by norm_num]; exact hf
  exact h2.deriv'

private lemma contDiff_deriv2_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 0 (deriv (deriv f)) := by
  have h1 : ContDiff ℝ (0 + 1) (deriv f) := by
    rw [show (0 : WithTop ℕ∞) + 1 = 1 by norm_num]; exact contDiff_deriv_of_two hf
  exact h1.deriv'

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

/-! ### 2. Variation of Parameters, Regularity, Boundary Conditions, and ODE -/

private lemma contDiff_div_wronDenom {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    ContDiff ℝ ⊤ fun u ↦ f u / (wronskianW u * (1 + Real.exp (2 * u))) :=
  hf.div (contDiff_wronskianW.mul (contDiff_const.add ((contDiff_const.mul contDiff_id).exp)))
    fun u ↦ (mul_pos (wronskianW_pos u) (by linarith [Real.exp_pos (2 * u)])).ne'

private lemma contDiff_v1Fun : ContDiff ℝ ⊤ v1Fun := by
  rw [show v1Fun = fun u ↦ g2 u / (wronskianW u * (1 + Real.exp (2 * u))) from funext v1Fun_apply]
  exact contDiff_div_wronDenom contDiff_g2

private lemma contDiff_v2Fun : ContDiff ℝ ⊤ v2Fun := by
  rw [show v2Fun = fun u ↦ -(g1 u / (wronskianW u * (1 + Real.exp (2 * u)))) from
    funext v2Fun_apply]
  exact (contDiff_div_wronDenom contDiff_g1).neg

private lemma hasDerivAt_w1Fun (t : ℝ) : HasDerivAt w1Fun (v1Fun t) t := by
  rw [show w1Fun = fun s ↦ ∫ u in (0 : ℝ)..s, v1Fun u from funext w1Fun_apply]
  have hc := contDiff_v1Fun.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma hasDerivAt_w2Fun (t : ℝ) : HasDerivAt w2Fun (v2Fun t) t := by
  rw [show w2Fun = fun s ↦ ∫ u in (0 : ℝ)..s, v2Fun u from funext w2Fun_apply]
  have hc := contDiff_v2Fun.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

private lemma contDiff_w1Fun : ContDiff ℝ 2 w1Fun := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_w1Fun t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv w1Fun = v1Fun from funext fun t ↦ (hasDerivAt_w1Fun t).deriv]
  exact contDiff_v1Fun.of_le le_top

private lemma contDiff_w2Fun : ContDiff ℝ 2 w2Fun := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_w2Fun t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [show deriv w2Fun = v2Fun from funext fun t ↦ (hasDerivAt_w2Fun t).deriv]
  exact contDiff_v2Fun.of_le le_top

private def SPlus (R t : ℝ) : ℝ :=
  C1Val R * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t

private lemma contDiff_SPlus (R : ℝ) : ContDiff ℝ 2 (SPlus R) :=
  (((contDiff_const.mul (contDiff_fFun.of_le le_top)).add (contDiff_g0Fun.of_le le_top)).add
    ((contDiff_g1.of_le le_top).mul contDiff_w1Fun)).add
      ((contDiff_g2.of_le le_top).mul contDiff_w2Fun)

private lemma SPlus_zero (R : ℝ) : SPlus R 0 = 1 / 2 := by
  have hg2 : g2 0 ≠ 0 := g2_zero_pos.ne'
  dsimp only [SPlus]
  rw [fFun_apply, g0Fun_apply, w1Fun_apply, w2Fun_apply]
  simp only [integral_same, mul_zero, add_zero]
  field_simp [hg2]
  ring

private lemma hasDerivAt_SPlus (R t : ℝ) :
    HasDerivAt (SPlus R)
      (C1Val R * deriv fFun t + deriv g0Fun t +
        deriv g1 t * w1Fun t + deriv g2 t * w2Fun t) t := by
  have h1 := (((differentiable_of_top contDiff_fFun t).hasDerivAt.const_mul (C1Val R)).add
    (differentiable_of_top contDiff_g0Fun t).hasDerivAt).add
    (((differentiable_of_top contDiff_g1 t).hasDerivAt.mul (hasDerivAt_w1Fun t)).add
      ((differentiable_of_top contDiff_g2 t).hasDerivAt.mul (hasDerivAt_w2Fun t)))
  have hfun : ((fun y : ℝ ↦ C1Val R * fFun y) + g0Fun + (g1 * w1Fun + g2 * w2Fun)) =
      SPlus R := by
    ext s
    dsimp only [SPlus, Pi.add_apply, Pi.mul_apply]
    ring
  rw [hfun] at h1
  refine h1.congr_deriv ?_
  have hcancel : g1 t * v1Fun t + g2 t * v2Fun t = 0 := by rw [v1Fun_apply, v2Fun_apply]; ring
  linear_combination hcancel

private lemma hasDerivAt_deriv_SPlus (R t : ℝ) :
    HasDerivAt (deriv (SPlus R))
      (C1Val R * deriv (deriv fFun) t + deriv (deriv g0Fun) t +
        deriv (deriv g1) t * w1Fun t + deriv (deriv g2) t * w2Fun t -
        (1 + Real.exp (2 * t))⁻¹) t := by
  have hd_eq : deriv (SPlus R) = fun s ↦ C1Val R * deriv fFun s + deriv g0Fun s +
      deriv g1 s * w1Fun s + deriv g2 s * w2Fun s :=
    funext fun s ↦ (hasDerivAt_SPlus R s).deriv
  rw [hd_eq]
  have h2 := (((differentiable_deriv_of_top contDiff_fFun t).hasDerivAt.const_mul (C1Val R)).add
    (differentiable_deriv_of_top contDiff_g0Fun t).hasDerivAt).add
    (((differentiable_deriv_of_top contDiff_g1 t).hasDerivAt.mul (hasDerivAt_w1Fun t)).add
      ((differentiable_deriv_of_top contDiff_g2 t).hasDerivAt.mul (hasDerivAt_w2Fun t)))
  have hfun : ((fun y : ℝ ↦ C1Val R * deriv fFun y) + deriv g0Fun +
      (deriv g1 * w1Fun + deriv g2 * w2Fun)) =
      fun s ↦ C1Val R * deriv fFun s + deriv g0Fun s +
        deriv g1 s * w1Fun s + deriv g2 s * w2Fun s := by
    ext s
    dsimp only [Pi.add_apply, Pi.mul_apply]
    ring
  rw [hfun] at h2
  refine h2.congr_deriv ?_
  have he_ne : 1 + Real.exp (2 * t) ≠ 0 := by linarith [Real.exp_pos (2 * t)]
  have hw_ne : wronskianW t ≠ 0 := wronskianW_ne_zero t
  have hwr : deriv g1 t * v1Fun t + deriv g2 t * v2Fun t = -(1 + Real.exp (2 * t))⁻¹ := by
    rw [v1Fun_apply, v2Fun_apply]
    set W : ℝ := wronskianW t
    have hW_eq : g1 t * deriv g2 t - deriv g1 t * g2 t = W := (wronskianW_eq_scalarWronskian t).symm
    have hden : W * (1 + Real.exp (2 * t)) ≠ 0 := mul_ne_zero hw_ne he_ne
    calc deriv g1 t * (g2 t / (W * (1 + Real.exp (2 * t)))) +
          deriv g2 t * -(g1 t / (W * (1 + Real.exp (2 * t))))
        = -(g1 t * deriv g2 t - deriv g1 t * g2 t) / (W * (1 + Real.exp (2 * t))) := by ring
      _ = -W / (W * (1 + Real.exp (2 * t))) := by rw [hW_eq]
      _ = -(1 + Real.exp (2 * t))⁻¹ := by field_simp [hden, he_ne]
  linear_combination hwr

private lemma SPlus_ode (R t : ℝ) :
    deriv (deriv (SPlus R)) t + Real.tanh t * deriv (SPlus R) t - SPlus R t +
      (1 + Real.exp (2 * t))⁻¹ = 0 := by
  rw [(hasDerivAt_deriv_SPlus R t).deriv, (hasDerivAt_SPlus R t).deriv]
  dsimp only [SPlus]
  linear_combination C1Val R * fFun_homog_ode t + g0Fun_homog_ode t +
    w1Fun t * g1_homog_ode t + w2Fun t * g2_homog_ode t

private lemma SPlus_deriv2_zero (R : ℝ) : deriv (deriv (SPlus R)) 0 = 0 := by
  have hode := SPlus_ode R 0
  rw [Real.tanh_zero, zero_mul, add_zero, SPlus_zero R, mul_zero, Real.exp_zero] at hode
  norm_num at hode
  exact hode

private lemma SOpt_eq_SPlus_of_nonneg {R t : ℝ} (ht : 0 ≤ t) : SOpt R t = SPlus R t :=
  SOpt_of_nonneg ht

private lemma SOpt_eq_one_sub_SPlus_of_nonpos {R t : ℝ} (ht : t ≤ 0) :
    SOpt R t = 1 - SPlus R (-t) := by
  rcases ht.lt_or_eq with hlt | rfl
  · rw [SOpt_of_neg hlt, SOpt_of_nonneg (by linarith)]
    rfl
  · rw [SOpt_eq_SPlus_of_nonneg le_rfl, neg_zero, SPlus_zero R]
    norm_num

private lemma hasDerivAt_SOpt (R t : ℝ) :
    HasDerivAt (SOpt R)
      (if 0 ≤ t then deriv (SPlus R) t else deriv (SPlus R) (-t)) t := by
  have hplus : HasDerivAt (SPlus R) (deriv (SPlus R) t) t :=
    ((contDiff_SPlus R).differentiable (by decide) t).hasDerivAt
  have hminus : HasDerivAt (fun s : ℝ ↦ 1 - SPlus R (-s)) (deriv (SPlus R) (-t)) t := by
    refine (((contDiff_SPlus R).differentiable (by decide) (-t)).hasDerivAt.comp t
      (hasDerivAt_neg t)).const_sub (1 : ℝ) |>.congr_deriv ?_
    ring
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : SOpt R =ᶠ[𝓝 t] fun s : ℝ ↦ 1 - SPlus R (-s) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      exact SOpt_eq_one_sub_SPlus_of_nonpos (le_of_lt hs)
    simp only [not_le.mpr hlt, ↓reduceIte]
    exact hminus.congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]
    have h1 : HasDerivWithinAt (SOpt R) (deriv (SPlus R) 0) (Ici 0) 0 :=
      hplus.hasDerivWithinAt.congr (fun s hs ↦ SOpt_eq_SPlus_of_nonneg hs)
        (SOpt_eq_SPlus_of_nonneg le_rfl)
    have h2 : HasDerivWithinAt (SOpt R) (deriv (SPlus R) 0) (Iic 0) 0 := by
      have h2' := hminus.hasDerivWithinAt (s := Iic 0)
      rw [neg_zero] at h2'
      exact h2'.congr (fun s hs ↦ SOpt_eq_one_sub_SPlus_of_nonpos hs)
        (SOpt_eq_one_sub_SPlus_of_nonpos le_rfl)
    have hu := h1.union h2
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hu
  · have hev : SOpt R =ᶠ[𝓝 t] SPlus R := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      exact SOpt_eq_SPlus_of_nonneg (le_of_lt hs)
    simp only [hgt.le, ↓reduceIte]
    exact hplus.congr_of_eventuallyEq hev

private lemma deriv_SOpt_eq (R : ℝ) :
    deriv (SOpt R) = fun t : ℝ ↦ if 0 ≤ t then deriv (SPlus R) t else deriv (SPlus R) (-t) :=
  funext fun t ↦ (hasDerivAt_SOpt R t).deriv

private lemma hasDerivAt_deriv_SOpt (R t : ℝ) :
    HasDerivAt (deriv (SOpt R))
      (if 0 ≤ t then deriv (deriv (SPlus R)) t else -deriv (deriv (SPlus R)) (-t)) t := by
  rw [deriv_SOpt_eq R]
  have hdS' : Differentiable ℝ (deriv (SPlus R)) :=
    (contDiff_deriv_of_two (contDiff_SPlus R)).differentiable (by decide)
  have hplus : HasDerivAt (deriv (SPlus R)) (deriv (deriv (SPlus R)) t) t := (hdS' t).hasDerivAt
  have hminus : HasDerivAt (fun s : ℝ ↦ deriv (SPlus R) (-s)) (-deriv (deriv (SPlus R)) (-t)) t :=
    ((hdS' (-t)).hasDerivAt.comp t (hasDerivAt_neg t)).congr_deriv (by ring)
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hev : (fun s : ℝ ↦ if 0 ≤ s then deriv (SPlus R) s else deriv (SPlus R) (-s)) =ᶠ[𝓝 t]
        fun s : ℝ ↦ deriv (SPlus R) (-s) := by
      filter_upwards [isOpen_Iio.mem_nhds hlt] with s hs
      simp only [not_le.mpr hs, ↓reduceIte]
    simp only [not_le.mpr hlt, ↓reduceIte]
    exact hminus.congr_of_eventuallyEq hev
  · simp only [le_rfl, ↓reduceIte]
    have h0 : deriv (deriv (SPlus R)) 0 = 0 := SPlus_deriv2_zero R
    have h1 : HasDerivWithinAt
        (fun s : ℝ ↦ if 0 ≤ s then deriv (SPlus R) s else deriv (SPlus R) (-s))
        (deriv (deriv (SPlus R)) 0) (Ici 0) 0 :=
      hplus.hasDerivWithinAt.congr (fun s (hs : 0 ≤ s) ↦ by simp only [hs, ↓reduceIte])
        (by simp only [le_rfl, ↓reduceIte])
    have h2 : HasDerivWithinAt
        (fun s : ℝ ↦ if 0 ≤ s then deriv (SPlus R) s else deriv (SPlus R) (-s))
        (deriv (deriv (SPlus R)) 0) (Iic 0) 0 := by
      have h2' := hminus.hasDerivWithinAt (s := Iic 0)
      rw [neg_zero, h0, neg_zero] at h2'
      rw [h0]
      exact h2'.congr (fun s (hs : s ≤ 0) ↦ by
        rcases hs.lt_or_eq with hlt | rfl
        · simp only [not_le.mpr hlt, ↓reduceIte]
        · simp only [le_rfl, ↓reduceIte, neg_zero])
        (by simp only [le_rfl, ↓reduceIte, neg_zero])
    have hu := h1.union h2
    rwa [Ici_union_Iic, hasDerivWithinAt_univ] at hu
  · have hev : (fun s : ℝ ↦ if 0 ≤ s then deriv (SPlus R) s else deriv (SPlus R) (-s)) =ᶠ[𝓝 t]
        deriv (SPlus R) := by
      filter_upwards [isOpen_Ioi.mem_nhds hgt] with s hs
      simp only [le_of_lt hs, ↓reduceIte]
    simp only [hgt.le, ↓reduceIte]
    exact hplus.congr_of_eventuallyEq hev

/-- Global `C²(ℝ)` smoothness of the odd-reflected optimizer `SOpt R`. -/
theorem contDiff_SOpt (R : ℝ) : ContDiff ℝ 2 (SOpt R) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_SOpt R t).differentiableAt, fun h ↦ absurd h (by decide), ?_⟩
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_deriv_SOpt R t).differentiableAt, ?_⟩
  rw [show deriv (deriv (SOpt R)) = fun t ↦
      if 0 ≤ t then deriv (deriv (SPlus R)) t else -deriv (deriv (SPlus R)) (-t) from
    funext fun t ↦ (hasDerivAt_deriv_SOpt R t).deriv]
  have hc_plus : Continuous (deriv (deriv (SPlus R))) :=
    (contDiff_deriv2_of_two (contDiff_SPlus R)).continuous
  refine Continuous.if ?_ hc_plus (hc_plus.comp continuous_neg).neg
  intro a ha
  change a ∈ frontier (Ici (0 : ℝ)) at ha
  rw [frontier_Ici, mem_singleton_iff] at ha
  subst ha
  rw [neg_zero, SPlus_deriv2_zero R, neg_zero]

/-- Boundary value `S_R(0) = 1 / 2` for `R > 0`. -/
theorem SOpt_zero {R : ℝ} (_hR : 0 < R) : SOpt R 0 = 1 / 2 := by
  rw [SOpt_eq_SPlus_of_nonneg le_rfl, SPlus_zero R]

/-- Boundary value `S_R(R) = 0` for `R > 0`. -/
theorem SOpt_right {R : ℝ} (hR : 0 < R) : SOpt R R = 0 := by
  have hg10_eq : g1 0 = FMinus 0 := by rw [g1_apply, mul_zero, Real.exp_zero, one_mul]
  have hg20_eq : g2 0 = FPlus 0 := by rw [g2_apply, mul_zero, Real.exp_zero, one_mul]
  rw [SOpt_of_nonneg hR.le, C1Val_def, fFun_apply, g0Fun_apply,
    hg10_eq, hg20_eq, g1_apply, g2_apply]
  dsimp only
  have hg20 : FPlus 0 ≠ 0 := by have h := g2_zero_pos.ne'; rwa [hg20_eq] at h
  have hD : 2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R ≠ 0 :=
    C1Val_denom_ne_zero hR
  have hexp : Real.exp (phiGold * R) =
      Real.exp (-phiGold⁻¹ * R) * Real.exp (Real.sqrt 5 * R) := by
    rw [← Real.exp_add, ← phiGold_add_inv]
    ring_nf
  rw [hexp]
  set e1 : ℝ := Real.exp (-phiGold⁻¹ * R)
  set e2 : ℝ := Real.exp (Real.sqrt 5 * R)
  set D : ℝ := 2 * FMinus R * FPlus 0 - 2 * e2 * FMinus 0 * FPlus R
  have hD' : D ≠ 0 := hD
  field_simp [hg20, hD']
  dsimp only [D]
  ring

/-- Boundary value `S_R(-R) = 1` for `R > 0`. -/
theorem SOpt_left {R : ℝ} (hR : 0 < R) : SOpt R (-R) = 1 := by
  have h := SOpt_add_neg R (-R)
  rw [neg_neg, SOpt_right hR, add_zero] at h
  exact h

/-- `SOpt R` is `C²` on `[0, R]` for every `R > 0`. -/
theorem contDiffOn_SOpt_Icc {R : ℝ} (_hR : 0 < R) : ContDiffOn ℝ 2 (SOpt R) (Icc 0 R) :=
  (contDiff_SOpt R).contDiffOn

/-- `SOpt R` solves the inhomogeneous Euler–Lagrange ODE on `[0, R]`. -/
theorem SOpt_ode {R : ℝ} (_hR : 0 < R) {t : ℝ} (ht : t ∈ Icc 0 R) :
    deriv (deriv (SOpt R)) t + Real.tanh t * deriv (SOpt R) t - SOpt R t +
      (1 + Real.exp (2 * t))⁻¹ = 0 := by
  rw [(hasDerivAt_deriv_SOpt R t).deriv, (hasDerivAt_SOpt R t).deriv]
  simp only [ht.1, ↓reduceIte, SOpt_eq_SPlus_of_nonneg ht.1]
  exact SPlus_ode R t

/-! ### 3. Admissibility of Optimal Profiles -/

/-- `SOpt R` is `C¹` on the symmetric interval `[-R, R]` for every `R > 0`. -/
theorem contDiffOn_SOpt_symm {R : ℝ} (_hR : 0 < R) : ContDiffOn ℝ 1 (SOpt R) (Icc (-R) R) :=
  ((contDiff_SOpt R).of_le (by decide)).contDiffOn

/-- `SOpt R` is admissible on `[-R, R]` for every `R > 0`. -/
theorem admissibleS_SOpt {R : ℝ} (hR : 0 < R) : AdmissibleS R (SOpt R) :=
  ⟨contDiffOn_SOpt_symm hR, SOpt_left hR, fun t _ ↦ SOpt_add_neg R t⟩

/-- `QOpt R` is admissible on `[0, 1]` for every `R > 0`. -/
theorem admissibleQ_QOpt {R : ℝ} (hR : 0 < R) : AdmissibleQ (QOpt R) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show QOpt R = fun y ↦ SOpt R (2 * R * (y - 1 / 2)) from funext (QOpt_apply R)]
    exact (((contDiff_SOpt R).of_le (by decide)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  · rw [QOpt_apply, show 2 * R * ((0 : ℝ) - 1 / 2) = -R by ring]
    exact SOpt_left hR
  · intro y _
    rw [QOpt_apply, QOpt_apply, show 2 * R * (1 - y - 1 / 2) = -(2 * R * (y - 1 / 2)) by ring]
    exact SOpt_add_neg R (2 * R * (y - 1 / 2))

/-- `QTheta θ` is admissible on `[0, 1]` for every `θ > 0`. -/
theorem admissibleQ_QTheta {θ : ℝ} (hθ : 0 < θ) : AdmissibleQ (QTheta θ) :=
  (show QTheta θ = QOpt (RFromTheta θ) from funext (QTheta_apply θ)) ▸
    admissibleQ_QOpt (RFromTheta_pos hθ)

private lemma contDiff_QOpt (R : ℝ) : ContDiff ℝ 1 (QOpt R) := by
  rw [show QOpt R = fun y ↦ SOpt R (2 * R * (y - 1 / 2)) from funext (QOpt_apply R)]
  exact ((contDiff_SOpt R).of_le (by decide)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- `QOpt R` satisfies the derivative-symmetry admissibility condition `AdmissibleQDeriv`
for every `R > 0`. -/
theorem admissibleQDeriv_QOpt {R : ℝ} (hR : 0 < R) : AdmissibleQDeriv (QOpt R) :=
  (admissibleQ_QOpt hR).admissibleQDeriv (contDiff_QOpt R)

/-- `QTheta θ` satisfies the derivative-symmetry admissibility condition `AdmissibleQDeriv`
for every `θ > 0`. -/
theorem admissibleQDeriv_QTheta {θ : ℝ} (hθ : 0 < θ) : AdmissibleQDeriv (QTheta θ) :=
  (show QTheta θ = QOpt (RFromTheta θ) from funext (QTheta_apply θ)) ▸
    admissibleQDeriv_QOpt (RFromTheta_pos hθ)

/-! ### 4. Solution of Problem 1: Optimal Values, Minimality, and Uniqueness -/

private lemma SOpt_eulerLagrange {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R) :
    deriv (fun s : ℝ ↦ deriv (SOpt R) s * Real.cosh s) t =
      SOpt R t * Real.cosh t - (1 / 2) * Real.exp (-t) := by
  rw [eulerLagrange_iff_ode hR (contDiffOn_SOpt_Icc hR) ht]
  have hode := SOpt_ode hR (Ioo_subset_Icc_self ht)
  rw [one_div]
  linarith

private lemma oddExtensionS_SOpt (R : ℝ) : oddExtensionS (SOpt R) = SOpt R := by
  ext t
  by_cases ht : 0 ≤ t
  · exact oddExtensionS_of_nonneg (SOpt R) ht
  · rw [oddExtensionS_of_neg (SOpt R) (not_le.mp ht), SOpt_of_neg (not_le.mp ht)]

private lemma QOpt_rescale_eq {R : ℝ} (hR : 0 < R) :
    (fun t : ℝ ↦ QOpt R (t / (2 * R) + 1 / 2)) = SOpt R := by
  ext t
  rw [QOpt_apply, add_sub_cancel_right, mul_div_cancel₀ _ (by positivity)]

private lemma QOpt_eulerLagrange {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) R) :
    deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ QOpt R (u / (2 * R) + 1 / 2)) s * Real.cosh s) t =
      QOpt R (t / (2 * R) + 1 / 2) * Real.cosh t - (1 / 2) * Real.exp (-t) := by
  have hres := QOpt_rescale_eq hR
  rw [hres, congrFun hres t]
  exact SOpt_eulerLagrange hR ht

/-- On-shell evaluation of `K*_R(S_R)` in terms of `S_R'(0)` and `∫₀^R e^{-t} S_R(t) dt`. -/
theorem KStar_SOpt_eq {R : ℝ} (hR : 0 < R) :
    KStar (SOpt R) R =
      (4 / (5 * thetaFromR R)) *
        (1 - Real.exp (-R) - deriv (SOpt R) 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * SOpt R t) :=
  KStar_on_shell hR (contDiffOn_SOpt_Icc hR) (hasDerivAt_SOpt R 0).differentiableAt
    (SOpt_zero hR) (SOpt_right hR) fun _ ht ↦ SOpt_eulerLagrange hR ht

/-- On-shell evaluation of `c(x, Q_R, R, θ(R))` in terms of `S_R'(0)` and
`∫₀^R e^{-t} S_R(t) dt`. -/
theorem cVal_QOpt_eq {R : ℝ} (hR : 0 < R) :
    cVal (fun x ↦ x) (QOpt R) R (thetaFromR R) =
      1 / 2 + (1 / Real.sqrt 15) *
        (-1 + 2 * Real.exp R *
          (1 - Real.exp (-R) - deriv (SOpt R) 0 -
            ∫ t in (0 : ℝ)..R, Real.exp (-t) * SOpt R t)) := by
  have hQ : (fun y : ℝ ↦ oddExtensionS (SOpt R) (2 * R * (y - 1 / 2))) = QOpt R := by
    ext y
    rw [oddExtensionS_SOpt R, QOpt_apply]
  have hc := cVal_on_shell hR (contDiffOn_SOpt_Icc hR) (hasDerivAt_SOpt R 0).differentiableAt
    (SOpt_zero hR) (SOpt_right hR) fun _ ht ↦ SOpt_eulerLagrange hR ht
  rwa [hQ] at hc

/-- Global minimality of `SOpt R` for `KStar`: `KStar (SOpt R) R ≤ KStar S R` for every
`AdmissibleS R S`. -/
theorem KStar_SOpt_le {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S) :
    KStar (SOpt R) R ≤ KStar S R := by
  have hbdry := hS.eval_right_and_zero hR.le
  exact KStar_le_of_eulerLagrange hR (contDiffOn_SOpt_Icc hR) (SOpt_zero hR) (SOpt_right hR)
    (fun _ ht ↦ SOpt_eulerLagrange hR ht)
    (hS.1.mono (Icc_subset_Icc_left (by linarith))) hbdry.2 hbdry.1

/-- Uniqueness of the global minimizer `SOpt R`: every `AdmissibleS R S` satisfying
`KStar S R ≤ KStar (SOpt R) R` agrees with `SOpt R` everywhere on `[-R, R]`. -/
theorem SOpt_unique_minimizer {R : ℝ} (hR : 0 < R) {S : ℝ → ℝ} (hS : AdmissibleS R S)
    (hmin : KStar S R ≤ KStar (SOpt R) R) : ∀ t ∈ Icc (-R) R, S t = SOpt R t := by
  have hbdry := hS.eval_right_and_zero hR.le
  have hS_pos : ContDiffOn ℝ 1 S (Icc 0 R) := hS.1.mono (Icc_subset_Icc_left (by linarith))
  have hexcess := KStar_excess_eq hR (contDiffOn_SOpt_Icc hR) (SOpt_zero hR) (SOpt_right hR)
    (fun _ ht ↦ SOpt_eulerLagrange hR ht) hS_pos hbdry.2 hbdry.1
  let dS : ℝ → ℝ := derivWithin S (Icc (-R) R)
  let gW : ℝ → ℝ := fun t ↦
    Real.cosh t * ((S t - SOpt R t) ^ 2 + (dS t - deriv (SOpt R) t) ^ 2)
  let φ : ℝ → ℝ := fun t ↦ Real.cosh t * (S t - SOpt R t) ^ 2
  have hS_cont : ContinuousOn S (Icc 0 R) := hS_pos.continuousOn
  have hSOpt_cont : ContinuousOn (SOpt R) (Icc 0 R) := (contDiff_SOpt R).continuous.continuousOn
  have hdS_cont : ContinuousOn dS (Icc 0 R) :=
    (hS.1.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith : -R < R)) le_rfl).mono
      (Icc_subset_Icc_left (by linarith))
  have hdSOpt_cont : ContinuousOn (deriv (SOpt R)) (Icc 0 R) :=
    (contDiff_deriv_of_two (contDiff_SOpt R)).continuous.continuousOn
  have hφ_cont : ContinuousOn φ (Icc 0 R) :=
    Real.continuous_cosh.continuousOn.mul ((hS_cont.sub hSOpt_cont).pow 2)
  have hgW_cont : ContinuousOn gW (Icc 0 R) :=
    Real.continuous_cosh.continuousOn.mul
      (((hS_cont.sub hSOpt_cont).pow 2).add ((hdS_cont.sub hdSOpt_cont).pow 2))
  have hcongr :
      ∫ t in (0 : ℝ)..R,
          Real.cosh t * ((S t - SOpt R t) ^ 2 + (deriv S t - deriv (SOpt R) t) ^ 2) =
        ∫ t in (0 : ℝ)..R, gW t := by
    refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
    have hd : deriv S t = dS t :=
      (derivWithin_of_mem_nhds (Icc_mem_nhds (by linarith [ht.1]) ht.2)).symm
    dsimp only [gW]
    rw [hd]
  have hcoeff_pos : 0 < 8 / (5 * thetaFromR R) := by
    have hθ := thetaFromR_pos hR
    positivity
  have hgW_nonpos : ∫ t in (0 : ℝ)..R, gW t ≤ 0 := by
    rw [hcongr] at hexcess
    by_contra hpos
    push Not at hpos
    have hmul : 0 < (8 / (5 * thetaFromR R)) * ∫ t in (0 : ℝ)..R, gW t :=
      mul_pos hcoeff_pos hpos
    linarith
  have hφ_le_int : ∫ t in (0 : ℝ)..R, φ t ≤ ∫ t in (0 : ℝ)..R, gW t :=
    intervalIntegral.integral_mono hR.le (hφ_cont.intervalIntegrable_of_Icc hR.le)
      (hgW_cont.intervalIntegrable_of_Icc hR.le) fun t ↦
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (Real.cosh_pos t).le
  have hφ_nonpos : ∫ t in (0 : ℝ)..R, φ t ≤ 0 := le_trans hφ_le_int hgW_nonpos
  have hIcc_pos : ∀ t ∈ Icc (0 : ℝ) R, S t = SOpt R t := by
    intro t ht
    by_contra hne
    have hφ_pos : 0 < φ t :=
      mul_pos (Real.cosh_pos t) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    have hint_pos : 0 < ∫ s in (0 : ℝ)..R, φ s :=
      intervalIntegral.integral_pos hR hφ_cont
        (fun s _ ↦ mul_nonneg (Real.cosh_pos s).le (sq_nonneg _)) ⟨t, ht, hφ_pos⟩
    linarith
  intro t ht
  by_cases ht0 : 0 ≤ t
  · exact hIcc_pos t ⟨ht0, ht.2⟩
  · have hnt : -t ∈ Icc (0 : ℝ) R := ⟨by linarith, by linarith [ht.1]⟩
    have hneg := hIcc_pos (-t) hnt
    linarith [hS.2.2 t ht, SOpt_add_neg R t]

/-- Global optimality of `QOpt R` for the mollified second-moment constant `c(x, Q, R, θ(R))`
among all `AdmissibleQ` functions. -/
theorem cVal_QOpt_le {R : ℝ} (hR : 0 < R) {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) :
    cVal (fun x ↦ x) (QOpt R) R (thetaFromR R) ≤ cVal (fun x ↦ x) Q R (thetaFromR R) :=
  cVal_le_of_eulerLagrange hR (admissibleQ_QOpt hR) hQ
    (QOpt_rescale_eq hR ▸ contDiffOn_SOpt_Icc hR) fun _ ht ↦ QOpt_eulerLagrange hR ht

/-- Global optimality of `QOpt R` for the critical-zero proportion lower bound
`κ(x, Q, R, θ(R))` among all `AdmissibleQ` functions. -/
theorem kappaVal_QOpt_ge {R : ℝ} (hR : 0 < R) {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) :
    kappaVal (fun x ↦ x) Q R (thetaFromR R) ≤ kappaVal (fun x ↦ x) (QOpt R) R (thetaFromR R) :=
  kappaVal_ge_of_eulerLagrange hR (admissibleQ_QOpt hR) hQ
    (QOpt_rescale_eq hR ▸ contDiffOn_SOpt_Icc hR) fun _ ht ↦ QOpt_eulerLagrange hR ht

/-- Unconditional non-degenerate witness for Problem 1 at `R = 1`, certifying admissibility of
`SOpt 1` and `QOpt 1`, boundary values, Euler–Lagrange ODE on `[0, 1]`, on-shell value formulas,
uniqueness of the minimizer, and global optimality among all admissible competitors. -/
theorem problem_mainprob_witness :
    let R : ℝ := 1
    let S : ℝ → ℝ := SOpt R
    let Q : ℝ → ℝ := QOpt R
    0 < thetaFromR R ∧
      AdmissibleS R S ∧
      AdmissibleQ Q ∧
      AdmissibleQDeriv Q ∧
      S 0 = 1 / 2 ∧
      S R = 0 ∧
      S (-R) = 1 ∧
      (∀ t ∈ Icc (0 : ℝ) R,
        deriv (deriv S) t + Real.tanh t * deriv S t - S t + (1 + Real.exp (2 * t))⁻¹ = 0) ∧
      KStar S R =
        (4 / (5 * thetaFromR R)) *
          (1 - Real.exp (-R) - deriv S 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t) ∧
      cVal (fun x ↦ x) Q R (thetaFromR R) =
        1 / 2 + (1 / Real.sqrt 15) *
          (-1 + 2 * Real.exp R *
            (1 - Real.exp (-R) - deriv S 0 - ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t)) ∧
      (∀ S_comp : ℝ → ℝ, AdmissibleS R S_comp → KStar S R ≤ KStar S_comp R) ∧
      (∀ S_comp : ℝ → ℝ, AdmissibleS R S_comp → KStar S_comp R ≤ KStar S R →
        ∀ t ∈ Icc (-R) R, S_comp t = S t) ∧
      (∀ Q_comp : ℝ → ℝ, AdmissibleQ Q_comp →
        cVal (fun x ↦ x) Q R (thetaFromR R) ≤ cVal (fun x ↦ x) Q_comp R (thetaFromR R) ∧
        kappaVal (fun x ↦ x) Q_comp R (thetaFromR R) ≤
          kappaVal (fun x ↦ x) Q R (thetaFromR R)) := by
  intro R S Q
  have hR : 0 < R := by dsimp only [R]; exact zero_lt_one
  exact ⟨thetaFromR_pos hR, admissibleS_SOpt hR, admissibleQ_QOpt hR,
    admissibleQDeriv_QOpt hR, SOpt_zero hR, SOpt_right hR, SOpt_left hR,
    fun _ ht ↦ SOpt_ode hR ht, KStar_SOpt_eq hR, cVal_QOpt_eq hR,
    fun _ hS ↦ KStar_SOpt_le hR hS, fun _ hS hmin ↦ SOpt_unique_minimizer hR hS hmin,
    fun _ hQ ↦ ⟨cVal_QOpt_le hR hQ, kappaVal_QOpt_ge hR hQ⟩⟩

end Papers.arxiv_2508_11108

end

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
public import Papers.arxiv_2508_11108.HypergeometricODE
public import Papers.arxiv_2508_11108.OptimalProfile
public import Papers.arxiv_2508_11108.Variational

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proof of the Main Theorem and Polynomial Mollifier Corollary

This module formalizes Section 5 (*Proof of Theorem `\ref{precimain}`*, L721–791), the main
result **Theorem 1** (`\label{precimain}`, L303–305), and the `C¹`-polynomial approximation
corollary from Section 2.1 (L288–292) of J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and
C. L. Turnage-Butterbaugh, *Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`),
completely unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2508.11108».STrialInfty`, `Papers.«arxiv-2508.11108».STrial`,
  `Papers.«arxiv-2508.11108».STrialExt`, `Papers.«arxiv-2508.11108».QTrial`: smooth explicit
  exponential-linear trial profiles on `[0, R]` and their admissible odd-reflection extensions.
* `Papers.«arxiv-2508.11108».tendsto_integral_STrialInfty`,
  `Papers.«arxiv-2508.11108».tendsto_integral_STrial`,
  `Papers.«arxiv-2508.11108».tendsto_exp_neg_mul_cVal_QTrial`: exact asymptotic evaluation
  `e^{-R} c(x, Q_trial, R) → 877 / (384 √15)` as `R → +∞`.
* `Papers.«arxiv-2508.11108».rat_sqrt15_lt_exp_neg_two_div_sqrt15`: strict inequality
  `877 / (384 √15) < e^{-2 / √15}`.
* `Papers.«arxiv-2508.11108».thm_precimain`: Theorem 1 (`\label{precimain}`, L303–305), proving
  `∃ θ₀ > 0, ∀ θ ∈ (0, θ₀), AdmissibleQ (QTheta θ) ∧ 2 θ / 3 < κ(x, QTheta θ, R(θ), θ) ∧ 0 < κ`.
* `Papers.«arxiv-2508.11108».exists_polynomial_admissibleQ_kappa_gt`: Section 2.1 + Theorem 1
  polynomial corollary, yielding admissible polynomials `p` with `κ(x, p, R(θ), θ) > 2 θ / 3`.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - Section 5 (`\label{sec: proof}`, L721–791): `STrialInfty`, `STrial`, `QTrial`,
    `tendsto_exp_neg_mul_cVal_QTrial`, `rat_sqrt15_lt_exp_neg_two_div_sqrt15`,
    `exists_R_kappaVal_QOpt_gt`.
  - Theorem 1 (`\label{precimain}`, L303–305): `thm_precimain`.
  - Section 2.1 (L288–292) + Theorem 1: `exists_polynomial_admissibleQ_kappa_gt`.

-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Real Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. Calculus and Exponential Integral Helpers -/

private lemma thetaFromR_eq (R : ℝ) : thetaFromR R = R⁻¹ * Real.sqrt (3 / 5) := rfl

private lemma RFromTheta_eq (θ : ℝ) : RFromTheta θ = θ⁻¹ * Real.sqrt (3 / 5) := rfl

private lemma intervalIntegral_congr_Ioo {a b : ℝ} (hab : a ≤ b) {f g : ℝ → ℝ}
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

private lemma integral_exp_neg_mul {α : ℝ} (hα : α ≠ 0) (R : ℝ) :
    ∫ t in (0 : ℝ)..R, Real.exp (-α * t) = (1 - Real.exp (-α * R)) / α := by
  have hcont : Continuous fun t : ℝ ↦ -Real.exp (-α * t) / α :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg).div_const α
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) R,
      HasDerivAt (fun s : ℝ ↦ -Real.exp (-α * s) / α) (Real.exp (-α * t)) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ -α * s) (-α) t := by
      simpa using (hasDerivAt_id t).const_mul (-α)
    have h2 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-α * s) / α)
        (-(Real.exp (-α * t) * (-α)) / α) t :=
      (((Real.hasDerivAt_exp (-α * t)).comp t h1).neg).div_const α
    refine h2.congr_deriv ?_
    field_simp [hα]
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-α * t)) volume 0 R :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [mul_zero, Real.exp_zero]
  field_simp [hα]
  ring

private lemma tendsto_exp_neg_mul_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (fun R : ℝ ↦ Real.exp (-α * R)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun R : ℝ ↦ -α * R) atTop atBot :=
    tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα)
  exact Real.tendsto_exp_atBot.comp hlim

private lemma tendsto_mul_exp_neg_half_atTop :
    Tendsto (fun R : ℝ ↦ R * Real.exp (-R / 2)) atTop (𝓝 0) := by
  have htop : Tendsto (fun R : ℝ ↦ 4 * Real.exp (-(1 / 4 : ℝ) * R)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul 4
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    positivity
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h1 : R / 4 ≤ Real.exp (R / 4) := by linarith [Real.add_one_le_exp (R / 4)]
    have h2 : Real.exp (R / 4) * Real.exp (-R / 2) = Real.exp (-(1 / 4) * R) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hpos : 0 ≤ Real.exp (-R / 2) := (Real.exp_pos _).le
    calc R * Real.exp (-R / 2) = 4 * ((R / 4) * Real.exp (-R / 2)) := by ring
      _ ≤ 4 * (Real.exp (R / 4) * Real.exp (-R / 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hpos) (by norm_num)
      _ = 4 * Real.exp (-(1 / 4) * R) := by rw [h2]

private lemma exp_neg_ge_cubic {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ Real.exp (-x) := by
  let g1 : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  let g2 : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hg1_mono : MonotoneOn g1 (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (((continuous_const.sub continuous_id).add
        ((continuous_id.pow 2).div_const 2)).sub
        (Real.continuous_exp.comp continuous_neg)).continuousOn
    · exact ((((differentiable_const _).sub differentiable_id).add
        ((differentiable_id.pow 2).div_const 2)).sub
        (Real.differentiable_exp.comp differentiable_neg)).differentiableOn
    · intro t _
      have hd : HasDerivAt g1 (-1 + t + Real.exp (-t)) t := by
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2) (0 - 1 + (2 * t) / 2) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        exact (hpoly.sub hexp).congr_deriv (by ring)
      rw [hd.deriv]
      linarith [Real.add_one_le_exp (-t)]
  have hg1_nonneg : ∀ t ≥ (0 : ℝ), 0 ≤ g1 t := by
    intro t ht
    have h0 : g1 0 = 0 := by simp [g1]
    linarith [hg1_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht]
  have hg2_mono : MonotoneOn g2 (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp continuous_neg).sub
        (((continuous_const.sub continuous_id).add
          ((continuous_id.pow 2).div_const 2)).sub
          ((continuous_id.pow 3).div_const 6))).continuousOn
    · exact ((Real.differentiable_exp.comp differentiable_neg).sub
        ((((differentiable_const _).sub differentiable_id).add
          ((differentiable_id.pow 2).div_const 2)).sub
          ((differentiable_id.pow 3).div_const 6))).differentiableOn
    · intro t ht
      have hd : HasDerivAt g2 (g1 t) t := by
        have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t :=
          ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by ring)
        have hpoly : HasDerivAt (fun s : ℝ ↦ 1 - s + s ^ 2 / 2 - s ^ 3 / 6)
            (0 - 1 + t - t ^ 2 / 2) t :=
          (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
            (((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring))).sub
            (((hasDerivAt_pow 3 t).div_const 6).congr_deriv (by ring))
        refine (hexp.sub hpoly).congr_deriv ?_
        dsimp only [g1]
        ring
      rw [hd.deriv]
      exact hg1_nonneg t (mem_Ici.mp (interior_subset ht))
  have h0 : g2 0 = 0 := by
    dsimp only [g2]
    norm_num
  have hx' := hg2_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  dsimp only [g2] at hx'
  norm_num at hx'
  linarith

/-! ### 2. Smooth Comparison Trial Profile and Admissibility -/

/-- Limiting exponential trial profile `S_{∞, trial}(t) := (5/4) e^{-3t/2} - (3/4) e^{-2t}` on
`[0, ∞)` matching the leading behavior of `S_R(t)` as `R → ∞`. -/
def STrialInfty (t : ℝ) : ℝ :=
  (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t)

/-- Definitional expansion of `STrialInfty`. -/
theorem STrialInfty_def :
    STrialInfty = fun t : ℝ ↦ (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t) :=
  rfl

/-- Evaluation of `STrialInfty`. -/
@[simp, grind =]
theorem STrialInfty_apply (t : ℝ) :
    STrialInfty t = (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t) := rfl

/-- Boundary value `STrialInfty 0 = 1 / 2`. -/
theorem STrialInfty_zero : STrialInfty 0 = 1 / 2 := by
  rw [STrialInfty_apply]
  norm_num

/-- `STrialInfty` is `C^∞` on `ℝ`. -/
theorem contDiff_STrialInfty : ContDiff ℝ ⊤ STrialInfty := by
  rw [STrialInfty_def]
  exact (contDiff_const.mul ((contDiff_const.mul contDiff_id).div_const 2).exp).sub
    (contDiff_const.mul (contDiff_const.mul contDiff_id).exp)

/-- Derivative formula for `STrialInfty`. -/
theorem deriv_STrialInfty (t : ℝ) :
    deriv STrialInfty t = (-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (5 / 4) * Real.exp (-3 * s / 2))
      ((-15 / 8) * Real.exp (-3 * t / 2)) t :=
    (((Real.hasDerivAt_exp (-3 * t / 2)).comp t
      (((hasDerivAt_id t).const_mul (-3 : ℝ)).div_const 2)).const_mul (5 / 4 : ℝ)).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ (3 / 4) * Real.exp (-2 * s))
      ((-3 / 2) * Real.exp (-2 * t)) t :=
    (((Real.hasDerivAt_exp (-2 * t)).comp t
      ((hasDerivAt_id t).const_mul (-2 : ℝ))).const_mul (3 / 4 : ℝ)).congr_deriv
      (by ring)
  have hsub : STrialInfty =
      (fun s : ℝ ↦ (5 / 4) * Real.exp (-3 * s / 2)) - (fun s : ℝ ↦ (3 / 4) * Real.exp (-2 * s)) :=
    rfl
  rw [hsub, (h1.sub h2).deriv]
  ring

/-- Boundary-adjusted smooth trial profile on `[0, R]` (`R > 0`) satisfying `S(0) = 1/2` and
`S(R) = 0`. -/
def STrial (R t : ℝ) : ℝ :=
  (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t) -
    ((5 / 4) * Real.exp (-3 * R / 2) - (3 / 4) * Real.exp (-2 * R)) * (t / R)

/-- Definitional expansion of `STrial`. -/
theorem STrial_def (R : ℝ) :
    STrial R = fun t : ℝ ↦
      (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t) -
        ((5 / 4) * Real.exp (-3 * R / 2) - (3 / 4) * Real.exp (-2 * R)) * (t / R) := rfl

/-- Evaluation of `STrial`. -/
@[simp, grind =]
theorem STrial_apply (R t : ℝ) :
    STrial R t =
      (5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t) -
        ((5 / 4) * Real.exp (-3 * R / 2) - (3 / 4) * Real.exp (-2 * R)) * (t / R) := rfl

/-- Boundary value `STrial R 0 = 1 / 2`. -/
theorem STrial_zero (R : ℝ) : STrial R 0 = 1 / 2 := by
  rw [STrial_apply]
  norm_num

/-- Boundary value `STrial R R = 0` for `R > 0`. -/
theorem STrial_right {R : ℝ} (hR : 0 < R) : STrial R R = 0 := by
  rw [STrial_apply, div_self hR.ne', mul_one, sub_self]

/-- `STrial R` is `C^∞` on `ℝ`. -/
theorem contDiff_STrial (R : ℝ) : ContDiff ℝ ⊤ (STrial R) := by
  have heq : STrial R = fun t : ℝ ↦ STrialInfty t - STrialInfty R * (t / R) := by
    ext t
    rw [STrial_apply, STrialInfty_apply, STrialInfty_apply]
  rw [heq]
  exact contDiff_STrialInfty.sub (contDiff_const.mul (contDiff_id.div_const R))

/-- `STrial R` is `C¹` on `[0, R]`. -/
theorem contDiffOn_STrial_Icc (R : ℝ) : ContDiffOn ℝ 1 (STrial R) (Icc 0 R) :=
  ((contDiff_STrial R).of_le le_top).contDiffOn

/-- Derivative formula for `STrial R`. -/
theorem deriv_STrial (R t : ℝ) :
    deriv (STrial R) t = deriv STrialInfty t - STrialInfty R / R := by
  have heq : STrial R = STrialInfty - (fun s : ℝ ↦ STrialInfty R * (s / R)) := by
    ext s
    dsimp only [Pi.sub_apply]
    rw [STrial_apply, STrialInfty_apply, STrialInfty_apply]
  have hd1 : HasDerivAt STrialInfty (deriv STrialInfty t) t :=
    ((contDiff_STrialInfty.differentiable (by decide)) t).hasDerivAt
  have hd2 : HasDerivAt (fun s : ℝ ↦ STrialInfty R * (s / R)) (STrialInfty R / R) t :=
    (((hasDerivAt_id t).div_const R).const_mul (STrialInfty R)).congr_deriv (by ring)
  rw [heq, (hd1.sub hd2).deriv]

/-- Odd-reflection extension `STrialExt R` of `STrial R` to `ℝ`. -/
def STrialExt (R : ℝ) : ℝ → ℝ :=
  oddExtensionS (STrial R)

/-- Definitional expansion of `STrialExt`. -/
theorem STrialExt_def (R : ℝ) : STrialExt R = oddExtensionS (STrial R) := rfl

/-- Evaluation of `STrialExt`. -/
@[simp, grind =]
theorem STrialExt_apply (R t : ℝ) : STrialExt R t = oddExtensionS (STrial R) t := rfl

/-- `STrialExt R` is `AdmissibleS R` for every `R > 0`. -/
theorem admissibleS_STrialExt {R : ℝ} (hR : 0 < R) : AdmissibleS R (STrialExt R) :=
  admissibleS_oddExtensionS hR (contDiffOn_STrial_Icc R) (STrial_zero R) (STrial_right hR)

/-- Comparison trial function `QTrial R y := STrialExt R (2 * R * (y - 1 / 2))` on `[0, 1]`. -/
def QTrial (R y : ℝ) : ℝ :=
  STrialExt R (2 * R * (y - 1 / 2))

/-- Definitional expansion of `QTrial`. -/
theorem QTrial_def (R : ℝ) : QTrial R = fun y : ℝ ↦ STrialExt R (2 * R * (y - 1 / 2)) := rfl

/-- Evaluation of `QTrial`. -/
@[simp, grind =]
theorem QTrial_apply (R y : ℝ) : QTrial R y = STrialExt R (2 * R * (y - 1 / 2)) := rfl

/-- `QTrial R` is `AdmissibleQ` for every `R > 0`. -/
theorem admissibleQ_QTrial {R : ℝ} (hR : 0 < R) : AdmissibleQ (QTrial R) :=
  (admissibleS_STrialExt hR).admissibleQ hR

/-! ### 3. Asymptotic Evaluation of the Trial Functional -/

private lemma trial_infty_integrand_eq (t : ℝ) :
    Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
      Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2) =
      Real.exp (-t) + (325 / 64) * Real.exp (-2 * t) - 10 * Real.exp (-5 * t / 2) +
        (69 / 16) * Real.exp (-3 * t) + (325 / 64) * Real.exp (-4 * t) -
        (15 / 2) * Real.exp (-9 * t / 2) + (45 / 16) * Real.exp (-5 * t) := by
  have he1 : Real.exp t * Real.exp (-3 * t / 2) ^ 2 = Real.exp (-2 * t) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he2 : Real.exp t * (Real.exp (-3 * t / 2) * Real.exp (-2 * t)) = Real.exp (-5 * t / 2) := by
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he3 : Real.exp t * Real.exp (-2 * t) ^ 2 = Real.exp (-3 * t) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he4 : Real.exp (-t) * Real.exp (-3 * t / 2) = Real.exp (-5 * t / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he5 : Real.exp (-t) * Real.exp (-2 * t) = Real.exp (-3 * t) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have he6 : Real.exp (-t) * Real.exp (-3 * t / 2) ^ 2 = Real.exp (-4 * t) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he7 : Real.exp (-t) * (Real.exp (-3 * t / 2) * Real.exp (-2 * t)) =
      Real.exp (-9 * t / 2) := by
    rw [← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have he8 : Real.exp (-t) * Real.exp (-2 * t) ^ 2 = Real.exp (-5 * t) := by
    rw [sq, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [STrialInfty_apply, deriv_STrialInfty]
  calc Real.exp t *
          (((5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t)) ^ 2 +
            ((-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t)) ^ 2) +
        Real.exp (-t) *
          ((1 - ((5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t))) ^ 2 +
            ((-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t)) ^ 2)
      = (325 / 64) * (Real.exp t * Real.exp (-3 * t / 2) ^ 2) -
          (15 / 2) * (Real.exp t * (Real.exp (-3 * t / 2) * Real.exp (-2 * t))) +
          (45 / 16) * (Real.exp t * Real.exp (-2 * t) ^ 2) +
          Real.exp (-t) -
          (5 / 2) * (Real.exp (-t) * Real.exp (-3 * t / 2)) +
          (3 / 2) * (Real.exp (-t) * Real.exp (-2 * t)) +
          (325 / 64) * (Real.exp (-t) * Real.exp (-3 * t / 2) ^ 2) -
          (15 / 2) * (Real.exp (-t) * (Real.exp (-3 * t / 2) * Real.exp (-2 * t))) +
          (45 / 16) * (Real.exp (-t) * Real.exp (-2 * t) ^ 2) := by ring
    _ = _ := by
          rw [he1, he2, he3, he4, he5, he6, he7, he8]
          ring

/-- Exact limiting functional integral `∫₀^R I_∞(t) dt → 877 / 768` as `R → +∞`. -/
theorem tendsto_integral_STrialInfty :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
      (Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
        Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2)))
      atTop (𝓝 (877 / 768)) := by
  have heval : ∀ R : ℝ,
      (∫ t in (0 : ℝ)..R,
        (Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
          Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2))) =
      877 / 768 -
        (Real.exp (-1 * R) + (325 / 128) * Real.exp (-2 * R) -
          4 * Real.exp (-(5 / 2) * R) + (23 / 16) * Real.exp (-3 * R) +
          (325 / 256) * Real.exp (-4 * R) - (5 / 3) * Real.exp (-(9 / 2) * R) +
          (9 / 16) * Real.exp (-5 * R)) := by
    intro R
    have hcongr :
        (∫ t in (0 : ℝ)..R,
          (Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
            Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2))) =
        ∫ t in (0 : ℝ)..R,
          (Real.exp (-1 * t) + (325 / 64) * Real.exp (-2 * t) +
            (-10) * Real.exp (-(5 / 2) * t) + (69 / 16) * Real.exp (-3 * t) +
            (325 / 64) * Real.exp (-4 * t) + (-15 / 2) * Real.exp (-(9 / 2) * t) +
            (45 / 16) * Real.exp (-5 * t)) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [trial_infty_integrand_eq t]
      have h1 : Real.exp (-t) = Real.exp (-1 * t) := by ring_nf
      have h2 : Real.exp (-5 * t / 2) = Real.exp (-(5 / 2) * t) := by ring_nf
      have h3 : Real.exp (-9 * t / 2) = Real.exp (-(9 / 2) * t) := by ring_nf
      rw [h1, h2, h3]
      ring
    have hi : ∀ α : ℝ, IntervalIntegrable (fun t : ℝ ↦ Real.exp (-α * t)) volume 0 R := fun α ↦
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 R
    rw [hcongr,
      intervalIntegral.integral_add
        (((((hi 1).add ((hi 2).const_mul _)).add ((hi (5 / 2)).const_mul _)).add
          ((hi 3).const_mul _)).add ((hi 4).const_mul _)|>.add ((hi (9 / 2)).const_mul _))
        ((hi 5).const_mul _),
      intervalIntegral.integral_add
        ((((hi 1).add ((hi 2).const_mul _)).add ((hi (5 / 2)).const_mul _)).add
          ((hi 3).const_mul _)|>.add ((hi 4).const_mul _))
        ((hi (9 / 2)).const_mul _),
      intervalIntegral.integral_add
        (((hi 1).add ((hi 2).const_mul _)).add ((hi (5 / 2)).const_mul _)|>.add
          ((hi 3).const_mul _))
        ((hi 4).const_mul _),
      intervalIntegral.integral_add
        ((hi 1).add ((hi 2).const_mul _)|>.add ((hi (5 / 2)).const_mul _))
        ((hi 3).const_mul _),
      intervalIntegral.integral_add ((hi 1).add ((hi 2).const_mul _)) ((hi (5 / 2)).const_mul _),
      intervalIntegral.integral_add (hi 1) ((hi 2).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_exp_neg_mul (by norm_num : (1 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (2 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (5 / 2 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (3 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (4 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (9 / 2 : ℝ) ≠ 0),
      integral_exp_neg_mul (by norm_num : (5 : ℝ) ≠ 0)]
    ring
  simp_rw [heval]
  have h0 :
      Tendsto (fun R : ℝ ↦
        Real.exp (-1 * R) + (325 / 128) * Real.exp (-2 * R) -
          4 * Real.exp (-(5 / 2) * R) + (23 / 16) * Real.exp (-3 * R) +
          (325 / 256) * Real.exp (-4 * R) - (5 / 3) * Real.exp (-(9 / 2) * R) +
          (9 / 16) * Real.exp (-5 * R)) atTop (𝓝 0) := by
    have hlim :=
      ((((((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 1)).add
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 2)).const_mul (325 / 128))).sub
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 5 / 2)).const_mul 4)).add
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 3)).const_mul (23 / 16))).add
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 4)).const_mul (325 / 256))).sub
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 9 / 2)).const_mul (5 / 3))).add
        ((tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 5)).const_mul (9 / 16))
    simpa only [mul_zero, add_zero, sub_zero] using hlim
  simpa only [sub_zero] using tendsto_const_nhds.sub h0

private lemma abs_STrialInfty_le {t : ℝ} (ht : 0 ≤ t) : |STrialInfty t| ≤ 2 := by
  have he1 : 0 ≤ Real.exp (-3 * t / 2) := (Real.exp_pos _).le
  have he2 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have he1_le : Real.exp (-3 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [STrialInfty_apply]
  calc |(5 / 4) * Real.exp (-3 * t / 2) - (3 / 4) * Real.exp (-2 * t)|
      ≤ |(5 / 4) * Real.exp (-3 * t / 2)| + |(3 / 4) * Real.exp (-2 * t)| := abs_sub _ _
    _ = (5 / 4) * Real.exp (-3 * t / 2) + (3 / 4) * Real.exp (-2 * t) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (5 / 4) * 1 + (3 / 4) * 1 := by linarith
    _ = 2 := by norm_num

private lemma abs_deriv_STrialInfty_le {t : ℝ} (ht : 0 ≤ t) : |deriv STrialInfty t| ≤ 4 := by
  have he1 : 0 ≤ Real.exp (-3 * t / 2) := (Real.exp_pos _).le
  have he2 : 0 ≤ Real.exp (-2 * t) := (Real.exp_pos _).le
  have he1_le : Real.exp (-3 * t / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have he2_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [deriv_STrialInfty]
  calc |(-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t)|
      ≤ |(-15 / 8) * Real.exp (-3 * t / 2)| + |(3 / 2) * Real.exp (-2 * t)| := abs_add_le _ _
    _ = (15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t) := by
          rw [abs_mul, abs_of_neg (by norm_num : (-15 / 8 : ℝ) < 0), abs_of_nonneg he1,
            abs_of_nonneg (by positivity)]
          ring
    _ ≤ (15 / 8) * 1 + (3 / 2) * 1 := by linarith
    _ ≤ 4 := by norm_num

private lemma abs_STrialInfty_R_le {R : ℝ} (hR : 0 ≤ R) :
    |STrialInfty R| ≤ 2 * Real.exp (-3 * R / 2) := by
  have he1 : 0 ≤ Real.exp (-3 * R / 2) := (Real.exp_pos _).le
  have he2 : 0 ≤ Real.exp (-2 * R) := (Real.exp_pos _).le
  have he2_le : Real.exp (-2 * R) ≤ Real.exp (-3 * R / 2) := Real.exp_le_exp.mpr (by linarith)
  rw [STrialInfty_apply]
  calc |(5 / 4) * Real.exp (-3 * R / 2) - (3 / 4) * Real.exp (-2 * R)|
      ≤ |(5 / 4) * Real.exp (-3 * R / 2)| + |(3 / 4) * Real.exp (-2 * R)| := abs_sub _ _
    _ = (5 / 4) * Real.exp (-3 * R / 2) + (3 / 4) * Real.exp (-2 * R) := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    _ ≤ (5 / 4) * Real.exp (-3 * R / 2) + (3 / 4) * Real.exp (-3 * R / 2) := by linarith
    _ = 2 * Real.exp (-3 * R / 2) := by ring

private lemma trial_integrand_diff_bound {R t : ℝ} (hR : 1 ≤ R) (ht : t ∈ Icc (0 : ℝ) R) :
    |(Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
        Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)) -
      (Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
        Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2))| ≤
      68 * Real.exp (-R / 2) := by
  have hR_pos : 0 < R := by linarith
  set S : ℝ := STrialInfty t
  set S' : ℝ := deriv STrialInfty t
  set b : ℝ := STrialInfty R
  set u : ℝ := b * (t / R)
  set v : ℝ := b / R
  have hb : |b| ≤ 2 * Real.exp (-3 * R / 2) := abs_STrialInfty_R_le hR_pos.le
  have hu : |u| ≤ 2 * Real.exp (-3 * R / 2) := by
    have htr : |t / R| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg ht.1 hR_pos.le), div_le_one hR_pos]
      exact ht.2
    rw [abs_mul]
    nlinarith [abs_nonneg b, abs_nonneg (t / R)]
  have hv : |v| ≤ 2 * Real.exp (-3 * R / 2) := by
    rw [abs_div, abs_of_pos hR_pos, div_le_iff₀ hR_pos]
    nlinarith [abs_nonneg b]
  have hu_le2 : |u| ≤ 2 := by
    have : Real.exp (-3 * R / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hv_le2 : |v| ≤ 2 := by
    have : Real.exp (-3 * R / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hS : |S| ≤ 2 := abs_STrialInfty_le ht.1
  have hS' : |S'| ≤ 4 := abs_deriv_STrialInfty_le ht.1
  have h1S : |1 - S| ≤ 3 := by
    have htri : |1 - S| ≤ 1 + |S| := by simpa using abs_sub (1 : ℝ) S
    linarith
  have hexp_t : Real.exp t ≤ Real.exp R := Real.exp_le_exp.mpr ht.2
  have hexp_nt : Real.exp (-t) ≤ Real.exp R := Real.exp_le_exp.mpr (by linarith [ht.1])
  have hexp_prod : Real.exp R * (2 * Real.exp (-3 * R / 2)) = 2 * Real.exp (-R / 2) := by
    have h1 : Real.exp R * Real.exp (-3 * R / 2) = Real.exp (-R / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    linarith
  have hST : STrial R t = S - u := by
    dsimp only [S, u, b]
    rw [STrial_apply, STrialInfty_apply, STrialInfty_apply]
  have hdST : deriv (STrial R) t = S' - v := deriv_STrial R t
  have hdiff_id :
      (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
          Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)) -
        (Real.exp t * (S ^ 2 + S' ^ 2) +
          Real.exp (-t) * ((1 - S) ^ 2 + S' ^ 2)) =
      Real.exp t * (-2 * S * u + u ^ 2 - 2 * S' * v + v ^ 2) +
        Real.exp (-t) * (2 * (1 - S) * u + u ^ 2 - 2 * S' * v + v ^ 2) := by
    rw [hST, hdST]
    ring
  have hpoly1 : |-2 * S * u + u ^ 2 - 2 * S' * v + v ^ 2| ≤
      32 * Real.exp (-3 * R / 2) := by
    have h1 : |-2 * S * u| ≤ 4 * |u| := by
      calc |-2 * S * u| = 2 * |S| * |u| := by
            rw [abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0)]
            ring
        _ ≤ 2 * 2 * |u| := by gcongr
        _ = 4 * |u| := by ring
    have h2 : |u ^ 2| ≤ 2 * |u| := by
      calc |u ^ 2| = |u| * |u| := by rw [abs_pow, sq]
        _ ≤ 2 * |u| := by gcongr
    have h3 : |2 * S' * v| ≤ 8 * |v| := by
      calc |2 * S' * v| = 2 * |S'| * |v| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
        _ ≤ 2 * 4 * |v| := by gcongr
        _ = 8 * |v| := by ring
    have h4 : |v ^ 2| ≤ 2 * |v| := by
      calc |v ^ 2| = |v| * |v| := by rw [abs_pow, sq]
        _ ≤ 2 * |v| := by gcongr
    have ht1 := abs_add_le (-2 * S * u + u ^ 2 - 2 * S' * v) (v ^ 2)
    have ht2 := abs_sub (-2 * S * u + u ^ 2) (2 * S' * v)
    have ht3 := abs_add_le (-2 * S * u) (u ^ 2)
    calc |-2 * S * u + u ^ 2 - 2 * S' * v + v ^ 2|
        ≤ |-2 * S * u + u ^ 2 - 2 * S' * v| + |v ^ 2| := ht1
      _ ≤ (|-2 * S * u + u ^ 2| + |2 * S' * v|) + |v ^ 2| := by gcongr
      _ ≤ ((|-2 * S * u| + |u ^ 2|) + |2 * S' * v|) + |v ^ 2| := by gcongr
      _ ≤ ((4 * |u| + 2 * |u|) + 8 * |v|) + 2 * |v| := by gcongr
      _ = 6 * |u| + 10 * |v| := by ring
      _ ≤ 6 * (2 * Real.exp (-3 * R / 2)) + 10 * (2 * Real.exp (-3 * R / 2)) := by gcongr
      _ = 32 * Real.exp (-3 * R / 2) := by ring
  have hpoly2 : |2 * (1 - S) * u + u ^ 2 - 2 * S' * v + v ^ 2| ≤
      36 * Real.exp (-3 * R / 2) := by
    have h1 : |2 * (1 - S) * u| ≤ 6 * |u| := by
      calc |2 * (1 - S) * u| = 2 * |1 - S| * |u| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
        _ ≤ 2 * 3 * |u| := by gcongr
        _ = 6 * |u| := by ring
    have h2 : |u ^ 2| ≤ 2 * |u| := by
      calc |u ^ 2| = |u| * |u| := by rw [abs_pow, sq]
        _ ≤ 2 * |u| := by gcongr
    have h3 : |2 * S' * v| ≤ 8 * |v| := by
      calc |2 * S' * v| = 2 * |S'| * |v| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (2 : ℝ) > 0)]
        _ ≤ 2 * 4 * |v| := by gcongr
        _ = 8 * |v| := by ring
    have h4 : |v ^ 2| ≤ 2 * |v| := by
      calc |v ^ 2| = |v| * |v| := by rw [abs_pow, sq]
        _ ≤ 2 * |v| := by gcongr
    have ht1 := abs_add_le (2 * (1 - S) * u + u ^ 2 - 2 * S' * v) (v ^ 2)
    have ht2 := abs_sub (2 * (1 - S) * u + u ^ 2) (2 * S' * v)
    have ht3 := abs_add_le (2 * (1 - S) * u) (u ^ 2)
    calc |2 * (1 - S) * u + u ^ 2 - 2 * S' * v + v ^ 2|
        ≤ |2 * (1 - S) * u + u ^ 2 - 2 * S' * v| + |v ^ 2| := ht1
      _ ≤ (|2 * (1 - S) * u + u ^ 2| + |2 * S' * v|) + |v ^ 2| := by gcongr
      _ ≤ ((|2 * (1 - S) * u| + |u ^ 2|) + |2 * S' * v|) + |v ^ 2| := by gcongr
      _ ≤ ((6 * |u| + 2 * |u|) + 8 * |v|) + 2 * |v| := by gcongr
      _ = 8 * |u| + 10 * |v| := by ring
      _ ≤ 8 * (2 * Real.exp (-3 * R / 2)) + 10 * (2 * Real.exp (-3 * R / 2)) := by gcongr
      _ = 36 * Real.exp (-3 * R / 2) := by ring
  change |(Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
      Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)) -
    (Real.exp t * (S ^ 2 + S' ^ 2) +
      Real.exp (-t) * ((1 - S) ^ 2 + S' ^ 2))| ≤ 68 * Real.exp (-R / 2)
  rw [hdiff_id]
  have hterm1 :
      |Real.exp t * (-2 * S * u + u ^ 2 - 2 * S' * v + v ^ 2)| ≤
        32 * Real.exp (-R / 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos t)]
    have h1 := mul_le_mul hexp_t hpoly1 (abs_nonneg _) (Real.exp_pos R).le
    linarith
  have hterm2 :
      |Real.exp (-t) * (2 * (1 - S) * u + u ^ 2 - 2 * S' * v + v ^ 2)| ≤
        36 * Real.exp (-R / 2) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have h1 := mul_le_mul hexp_nt hpoly2 (abs_nonneg _) (Real.exp_pos R).le
    linarith
  have htri := abs_add_le
    (Real.exp t * (-2 * S * u + u ^ 2 - 2 * S' * v + v ^ 2))
    (Real.exp (-t) * (2 * (1 - S) * u + u ^ 2 - 2 * S' * v + v ^ 2))
  linarith

/-- The boundary-adjusted trial profile `STrial R` has the same limiting functional integral
`877 / 768` as `R → +∞`. -/
theorem tendsto_integral_STrial :
    Tendsto (fun R : ℝ ↦ ∫ t in (0 : ℝ)..R,
      (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
        Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)))
      atTop (𝓝 (877 / 768)) := by
  let I : ℝ → ℝ := fun R ↦ ∫ t in (0 : ℝ)..R,
    (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
      Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2))
  let I0 : ℝ → ℝ := fun R ↦ ∫ t in (0 : ℝ)..R,
    (Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
      Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2))
  have hdiff_zero : Tendsto (fun R : ℝ ↦ I R - I0 R) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have htop : Tendsto (fun R : ℝ ↦ 68 * (R * Real.exp (-R / 2))) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_mul_exp_neg_half_atTop.const_mul 68
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ norm_nonneg _
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
      have hR_pos : 0 < R := by linarith
      rw [Real.norm_eq_abs]
      let f : ℝ → ℝ := fun t ↦
        Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
          Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)
      let g : ℝ → ℝ := fun t ↦
        Real.exp t * (STrialInfty t ^ 2 + deriv STrialInfty t ^ 2) +
          Real.exp (-t) * ((1 - STrialInfty t) ^ 2 + deriv STrialInfty t ^ 2)
      have hf_cont : Continuous f := by
        have hd : Continuous (deriv (STrial R)) := by
          rw [show deriv (STrial R) = fun t ↦ deriv STrialInfty t - STrialInfty R / R from
            funext (deriv_STrial R)]
          rw [show deriv STrialInfty = fun t ↦
            (-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t) from
            funext deriv_STrialInfty]
          fun_prop
        have hS : Continuous (STrial R) := (contDiff_STrial R).continuous
        dsimp only [f]
        fun_prop
      have hg_cont : Continuous g := by
        have hd : Continuous (deriv STrialInfty) := by
          rw [show deriv STrialInfty = fun t ↦
            (-15 / 8) * Real.exp (-3 * t / 2) + (3 / 2) * Real.exp (-2 * t) from
            funext deriv_STrialInfty]
          fun_prop
        have hS : Continuous STrialInfty := contDiff_STrialInfty.continuous
        dsimp only [g]
        fun_prop
      have hsub_int : I R - I0 R = ∫ t in (0 : ℝ)..R, (f t - g t) :=
        (intervalIntegral.integral_sub (hf_cont.intervalIntegrable 0 R)
          (hg_cont.intervalIntegrable 0 R)).symm
      rw [hsub_int]
      have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (f := fun t : ℝ ↦ f t - g t) hR_pos.le
      have hmono :
          ∫ t in (0 : ℝ)..R, |f t - g t| ≤ ∫ _ in (0 : ℝ)..R, (68 * Real.exp (-R / 2)) := by
        refine intervalIntegral.integral_mono_on hR_pos.le
          ((hf_cont.sub hg_cont).abs.intervalIntegrable 0 R) intervalIntegrable_const ?_
        intro t ht
        exact trial_integrand_diff_bound hR ht
      have hconst : ∫ _ in (0 : ℝ)..R, (68 * Real.exp (-R / 2)) = 68 * (R * Real.exp (-R / 2)) := by
        simp
      linarith
  have hsum : Tendsto (fun R : ℝ ↦ (I R - I0 R) + I0 R) atTop (𝓝 (0 + 877 / 768)) :=
    hdiff_zero.add tendsto_integral_STrialInfty
  simpa only [sub_add_cancel, zero_add] using hsum

/-- Exact asymptotic limit `e^{-R} c(x, Q_trial, R) → 877 / (384 √15)` as `R → +∞`. -/
theorem tendsto_exp_neg_mul_cVal_QTrial :
    Tendsto (fun R : ℝ ↦ Real.exp (-R) * cVal (fun x ↦ x) (QTrial R) R (thetaFromR R))
      atTop (𝓝 (877 / (384 * Real.sqrt 15))) := by
  have hev :
      (fun R : ℝ ↦ Real.exp (-R) * cVal (fun x ↦ x) (QTrial R) R (thetaFromR R)) =ᶠ[atTop]
        fun R : ℝ ↦ Real.exp (-R) * (1 / 2 - 1 / Real.sqrt 15) +
          (2 / Real.sqrt 15) *
            ∫ t in (0 : ℝ)..R,
              (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
                Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    have hQ : AdmissibleQ (QTrial R) := admissibleQ_QTrial hR
    have hS : AdmissibleS R (STrialExt R) := admissibleS_STrialExt hR
    have hQ_res : (fun t : ℝ ↦ QTrial R (t / (2 * R) + 1 / 2)) = STrialExt R := by
      ext t
      rw [QTrial_apply]
      congr 1
      field_simp [hR.ne']
      ring
    have hK_ext : KStar (STrialExt R) R = KStar (STrial R) R := by
      rw [KStar_def, KStar_def]
      congr 1
      refine intervalIntegral_congr_Ioo hR.le fun t ht ↦ ?_
      have hev_t : STrialExt R =ᶠ[𝓝 t] STrial R := by
        filter_upwards [Ioi_mem_nhds ht.1] with u hu
        rw [STrialExt_apply, oddExtensionS_of_nonneg (STrial R) hu.le]
      rw [STrialExt_apply, oddExtensionS_of_nonneg (STrial R) ht.1.le, hev_t.deriv_eq]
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
      have hmul :
          (5 * Real.sqrt (3 / 5)) * Real.sqrt (3 / 5) = Real.sqrt 15 * Real.sqrt (3 / 5) := by
        calc (5 * Real.sqrt (3 / 5)) * Real.sqrt (3 / 5)
            = 5 * (Real.sqrt (3 / 5) * Real.sqrt (3 / 5)) := by ring
          _ = 3 := by rw [Real.mul_self_sqrt (by norm_num)]; norm_num
          _ = Real.sqrt 15 * Real.sqrt (3 / 5) := by linarith
      exact mul_right_cancel₀ hsqrt35_ne hmul
    have h2 : Real.exp R / (2 * R) * (4 / (5 * thetaFromR R)) =
        (2 / Real.sqrt 15) * Real.exp R := by
      rw [thetaFromR_eq]
      calc Real.exp R / (2 * R) * (4 / (5 * (R⁻¹ * Real.sqrt (3 / 5))))
          = (2 * Real.exp R / (5 * Real.sqrt (3 / 5))) * (R * R⁻¹) := by
              field_simp [hR.ne', hsqrt35_ne]; norm_num
        _ = 2 * Real.exp R / Real.sqrt 15 := by rw [mul_inv_cancel₀ hR.ne', mul_one, h5]
        _ = (2 / Real.sqrt 15) * Real.exp R := by ring
    have hexp_cancel : Real.exp (-R) * Real.exp R = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    rw [cVal_linearP_eq (thetaFromR_pos hR) hQ,
      JVal_eq_KVal hR (thetaFromR_pos hR) hQ.1 (by simpa only [hQ_res] using hS),
      hQ_res, KVal_eq_KStar hR hS, hK_ext, KStar_def, ← thetaFromR_eq]
    set J : ℝ := ∫ t in (0 : ℝ)..R,
      (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
        Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2))
    calc Real.exp (-R) *
          (1 / 2 + (-(thetaFromR R / 3) * R + Real.exp R / (2 * R) * (4 / (5 * thetaFromR R) * J)))
        = Real.exp (-R) *
            (1 / 2 - (thetaFromR R / 3 * R) +
              (Real.exp R / (2 * R) * (4 / (5 * thetaFromR R))) * J) := by ring
      _ = Real.exp (-R) * (1 / 2 - 1 / Real.sqrt 15) +
            (2 / Real.sqrt 15) * (Real.exp (-R) * Real.exp R) * J := by rw [h1, h2]; ring
      _ = Real.exp (-R) * (1 / 2 - 1 / Real.sqrt 15) + (2 / Real.sqrt 15) * J := by
            rw [hexp_cancel, mul_one]
  refine Tendsto.congr' hev.symm ?_
  have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-R) * (1 / 2 - 1 / Real.sqrt 15)) atTop (𝓝 0) := by
    have hlim := (tendsto_exp_neg_mul_atTop (by norm_num : (0 : ℝ) < 1)).mul_const
      (1 / 2 - 1 / Real.sqrt 15)
    simpa only [neg_one_mul, zero_mul] using hlim
  have h2 : Tendsto (fun R : ℝ ↦ (2 / Real.sqrt 15) *
      ∫ t in (0 : ℝ)..R,
        (Real.exp t * (STrial R t ^ 2 + deriv (STrial R) t ^ 2) +
          Real.exp (-t) * ((1 - STrial R t) ^ 2 + deriv (STrial R) t ^ 2)))
      atTop (𝓝 (877 / (384 * Real.sqrt 15))) := by
    have hlim := tendsto_integral_STrial.const_mul (2 / Real.sqrt 15)
    convert hlim using 2
    ring
  simpa only [zero_add] using h1.add h2

/-! ### 4. Strict Numerical Bound and Proof of Theorem 1 -/

/-- Strict rational-radical-exponential inequality `877 / (384 √15) < e^{-2 / √15}`. -/
theorem rat_sqrt15_lt_exp_neg_two_div_sqrt15 :
    877 / (384 * Real.sqrt 15) < Real.exp (-2 / Real.sqrt 15) := by
  set s : ℝ := Real.sqrt 15
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_sq : s ^ 2 = 15 := Real.sq_sqrt (by norm_num)
  have hs_gt : 387 / 100 < s := by nlinarith
  set x : ℝ := 2 / s
  have hx_pos : 0 < x := by positivity
  have hexp := exp_neg_ge_cubic hx_pos.le
  have hneg : -x = -2 / s := by dsimp only [x]; ring
  rw [hneg] at hexp
  have hx_id : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 = 17 / 15 - 94 / (45 * s) := by
    dsimp only [x]
    have hs_cube : s ^ 3 = 15 * s := by
      calc s ^ 3 = s ^ 2 * s := by ring
        _ = 15 * s := by rw [hs_sq]
    have h1 : (2 / s) ^ 2 / 2 = 2 / 15 := by
      rw [div_pow, hs_sq]
      norm_num
    have h2 : (2 / s) ^ 3 / 6 = 4 / (45 * s) := by
      rw [div_pow, hs_cube]
      field_simp [hs_pos.ne']
      norm_num
    rw [h1, h2]
    field_simp [hs_pos.ne']
    ring
  have hrat : 877 / (384 * s) < 17 / 15 - 94 / (45 * s) := by
    rw [lt_sub_iff_add_lt]
    have h11520 : 0 < 11520 * s := by positivity
    rw [← mul_lt_mul_iff_of_pos_left h11520]
    have hlhs : (11520 * s) * (877 / (384 * s) + 94 / (45 * s)) = 50374 := by
      field_simp [hs_pos.ne']
      norm_num
    have hrhs : (11520 * s) * (17 / 15) = 13056 * s := by ring
    rw [hlhs, hrhs]
    linarith
  linarith

/-- For all sufficiently large `R > 0`, the optimal linear-combination function `QOpt R`
satisfies `κ(x, QOpt R, R, θ(R)) > 2 θ(R) / 3`. -/
theorem exists_R_kappaVal_QOpt_gt :
    ∃ R₀ > 0, ∀ R ≥ R₀,
      2 * thetaFromR R / 3 < kappaVal (fun x ↦ x) (QOpt R) R (thetaFromR R) := by
  have hev : ∀ᶠ R : ℝ in atTop,
      Real.exp (-R) * cVal (fun x ↦ x) (QTrial R) R (thetaFromR R) <
        Real.exp (-2 / Real.sqrt 15) :=
    tendsto_exp_neg_mul_cVal_QTrial.eventually
      (eventually_lt_nhds rat_sqrt15_lt_exp_neg_two_div_sqrt15)
  rw [eventually_atTop] at hev
  obtain ⟨R₁, hR₁⟩ := hev
  refine ⟨max R₁ 1, by positivity, fun R hR ↦ ?_⟩
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) ((le_max_right R₁ 1).trans hR)
  have hR_ge : R₁ ≤ R := (le_max_left R₁ 1).trans hR
  have htrial_lt :
      cVal (fun x ↦ x) (QTrial R) R (thetaFromR R) < Real.exp (R - 2 / Real.sqrt 15) := by
    have hmul := mul_lt_mul_of_pos_left (hR₁ R hR_ge) (Real.exp_pos R)
    have hlhs : Real.exp R * (Real.exp (-R) * cVal (fun x ↦ x) (QTrial R) R (thetaFromR R)) =
        cVal (fun x ↦ x) (QTrial R) R (thetaFromR R) := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    have hrhs : Real.exp R * Real.exp (-2 / Real.sqrt 15) = Real.exp (R - 2 / Real.sqrt 15) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [hlhs, hrhs] at hmul
  have hQOpt_res : (fun t : ℝ ↦ QOpt R (t / (2 * R) + 1 / 2)) = SOpt R := by
    ext t
    rw [QOpt_apply]
    congr 1
    field_simp [hR_pos.ne']
    ring
  have hQOpt_pt : ∀ u : ℝ, QOpt R (u / (2 * R) + 1 / 2) = SOpt R u := congrFun hQOpt_res
  have hEL : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ QOpt R (u / (2 * R) + 1 / 2)) s * Real.cosh s) t =
        QOpt R (t / (2 * R) + 1 / 2) * Real.cosh t - (1 / 2) * Real.exp (-t) := by
    intro t ht
    rw [hQOpt_res, hQOpt_pt t, eulerLagrange_iff_ode hR_pos (contDiffOn_SOpt_Icc hR_pos) ht]
    have hode := SOpt_ode hR_pos (Ioo_subset_Icc_self ht)
    rw [one_div]
    linarith
  have hopt_le : cVal (fun x ↦ x) (QOpt R) R (thetaFromR R) ≤
      cVal (fun x ↦ x) (QTrial R) R (thetaFromR R) :=
    cVal_le_of_eulerLagrange hR_pos (admissibleQ_QOpt hR_pos) (admissibleQ_QTrial hR_pos)
      (hQOpt_res ▸ contDiffOn_SOpt_Icc hR_pos) hEL
  have hopt_pos : 0 < cVal (fun x ↦ x) (QOpt R) R (thetaFromR R) :=
    cVal_pos (fun x ↦ x) (QOpt R) R (thetaFromR_pos hR_pos)
  have hlog : Real.log (cVal (fun x ↦ x) (QOpt R) R (thetaFromR R)) < R - 2 / Real.sqrt 15 := by
    calc Real.log (cVal (fun x ↦ x) (QOpt R) R (thetaFromR R))
        < Real.log (Real.exp (R - 2 / Real.sqrt 15)) :=
          Real.log_lt_log hopt_pos (lt_of_le_of_lt hopt_le htrial_lt)
      _ = R - 2 / Real.sqrt 15 := Real.log_exp _
  have hdiv : Real.log (cVal (fun x ↦ x) (QOpt R) R (thetaFromR R)) / R <
      1 - 2 / (R * Real.sqrt 15) := by
    rw [div_lt_iff₀ hR_pos]
    have hrhs : (1 - 2 / (R * Real.sqrt 15)) * R = R - 2 / Real.sqrt 15 := by
      have hsqrt15 : Real.sqrt 15 ≠ 0 := by positivity
      field_simp [hR_pos.ne', hsqrt15]
    linarith
  have hsq15 : Real.sqrt (3 / 5) * Real.sqrt 15 = 3 := by
    rw [← Real.sqrt_mul (by norm_num), show (3 / 5 : ℝ) * 15 = 3 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h2theta : 2 * thetaFromR R / 3 = 2 / (R * Real.sqrt 15) := by
    have hsqrt15 : Real.sqrt 15 ≠ 0 := by positivity
    rw [thetaFromR_eq]
    field_simp [hR_pos.ne', hsqrt15]
    linarith
  rw [kappaVal_def]
  linarith

/-- **Theorem 1** (`\label{precimain}`, L303–305): there exists `θ₀ > 0` such that for every
`θ ∈ (0, θ₀)`, the function `Q_θ` is `C¹`-admissible (`AdmissibleQ (QTheta θ)`) and satisfies
`κ(x, Q_θ, R(θ), θ) > 2 θ / 3 > 0`. -/
theorem thm_precimain :
    ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀,
      AdmissibleQ (QTheta θ) ∧
      2 * θ / 3 < kappaVal (fun x ↦ x) (QTheta θ) (RFromTheta θ) θ ∧
      0 < kappaVal (fun x ↦ x) (QTheta θ) (RFromTheta θ) θ := by
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_R_kappaVal_QOpt_gt
  refine ⟨thetaFromR R₀, thetaFromR_pos hR₀_pos, fun θ hθ ↦ ?_⟩
  have hθ_pos : 0 < θ := hθ.1
  have hR_pos : 0 < RFromTheta θ := RFromTheta_pos hθ_pos
  have hR_ge : R₀ ≤ RFromTheta θ := by
    have hlt := hθ.2
    rw [thetaFromR_eq] at hlt
    have hmul : θ * R₀ < Real.sqrt (3 / 5) := by
      calc θ * R₀ < (R₀⁻¹ * Real.sqrt (3 / 5)) * R₀ := mul_lt_mul_of_pos_right hlt hR₀_pos
        _ = (R₀⁻¹ * R₀) * Real.sqrt (3 / 5) := by ring
        _ = Real.sqrt (3 / 5) := by rw [inv_mul_cancel₀ hR₀_pos.ne', one_mul]
    have hR_gt : R₀ < RFromTheta θ := by
      rw [RFromTheta_eq]
      calc R₀ = (θ⁻¹ * θ) * R₀ := by rw [inv_mul_cancel₀ hθ_pos.ne', one_mul]
        _ = θ⁻¹ * (θ * R₀) := by ring
        _ < θ⁻¹ * Real.sqrt (3 / 5) := mul_lt_mul_of_pos_left hmul (inv_pos.mpr hθ_pos)
    exact hR_gt.le
  have hκ : 2 * θ / 3 < kappaVal (fun x ↦ x) (QTheta θ) (RFromTheta θ) θ := by
    have h := hR₀ (RFromTheta θ) hR_ge
    rwa [thetaFromR_RFromTheta hθ_pos.ne',
      ← show QTheta θ = QOpt (RFromTheta θ) from funext (QTheta_apply θ)] at h
  exact ⟨admissibleQ_QTheta hθ_pos, hκ, lt_trans (by positivity) hκ⟩

/-! ### 5. Section 2.1 Polynomial Mollifier Corollary -/

private lemma cVal_diff_le_of_C1_close {R θ M ε : ℝ} (hR : 0 < R) (hθ : 0 < θ)
    (hM : 0 ≤ M) (hε1 : ε ≤ 1)
    {Q P : ℝ → ℝ} (hQ : AdmissibleQ Q) (hP : AdmissibleQ P)
    (hQ_bd : ∀ y ∈ Ioo (0 : ℝ) 1, |Q y| ≤ M)
    (hQ'_bd : ∀ y ∈ Ioo (0 : ℝ) 1, |deriv Q y| ≤ M)
    (hPQ : ∀ y ∈ Ioo (0 : ℝ) 1, |P y - Q y| ≤ ε)
    (hPQ' : ∀ y ∈ Ioo (0 : ℝ) 1, |deriv P y - deriv Q y| ≤ ε) :
    |cVal (fun x ↦ x) P R θ - cVal (fun x ↦ x) Q R θ| ≤
      ((1 / θ) * (Real.exp R ^ 2 * (2 * M + 1)) +
        (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1))) * ε := by
  have hP_cont : ContinuousOn (weightW R P) (Icc 0 1) := by
    rw [weightW_def]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hP.1.continuousOn
  have hQ_cont : ContinuousOn (weightW R Q) (Icc 0 1) := by
    rw [weightW_def]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).mul
      hQ.1.continuousOn
  have hP'_int : IntervalIntegrable (fun y : ℝ ↦ deriv (weightW R P) y ^ 2) volume 0 1 := by
    have hwP : ContDiffOn ℝ 1 (weightW R P) (Icc 0 1) := by
      rw [weightW_def]
      exact ((contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn).mul hP.1
    have hint : IntervalIntegrable (fun y : ℝ ↦ derivWithin (weightW R P) (Icc 0 1) y ^ 2)
        volume 0 1 :=
      ((hwP.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).pow
        2).intervalIntegrable_of_Icc zero_le_one
    refine hint.congr_ae ?_
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
      dsimp only
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  have hQ'_int : IntervalIntegrable (fun y : ℝ ↦ deriv (weightW R Q) y ^ 2) volume 0 1 := by
    have hwQ : ContDiffOn ℝ 1 (weightW R Q) (Icc 0 1) := by
      rw [weightW_def]
      exact ((contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn).mul hQ.1
    have hint : IntervalIntegrable (fun y : ℝ ↦ derivWithin (weightW R Q) (Icc 0 1) y ^ 2)
        volume 0 1 :=
      ((hwQ.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl).pow
        2).intervalIntegrable_of_Icc zero_le_one
    refine hint.congr_ae ?_
    rw [uIoc_of_le zero_le_one, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ by
      dsimp only
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
  let fP : ℝ → ℝ := fun y ↦ (1 / θ) * weightW R P y ^ 2 + (θ / 3) * deriv (weightW R P) y ^ 2
  let fQ : ℝ → ℝ := fun y ↦ (1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2
  have hfP_int : IntervalIntegrable fP volume 0 1 :=
    (((hP_cont.pow 2).intervalIntegrable_of_Icc zero_le_one).const_mul (1 / θ)).add
      (hP'_int.const_mul (θ / 3))
  have hfQ_int : IntervalIntegrable fQ volume 0 1 :=
    (((hQ_cont.pow 2).intervalIntegrable_of_Icc zero_le_one).const_mul (1 / θ)).add
      (hQ'_int.const_mul (θ / 3))
  have hpt : ∀ y ∈ Ioo (0 : ℝ) 1,
      |fP y - fQ y| ≤
        ((1 / θ) * (Real.exp R ^ 2 * (2 * M + 1)) +
          (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1))) * ε := by
    intro y hy
    have hnhds : Icc (0 : ℝ) 1 ∈ nhds y := Icc_mem_nhds hy.1 hy.2
    have hdP_at : HasDerivAt P (deriv P y) y :=
      ((hP.1.differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).differentiableAt
        hnhds).hasDerivAt
    have hdQ_at : HasDerivAt Q (deriv Q y) y :=
      ((hQ.1.differentiableOn one_ne_zero y (Ioo_subset_Icc_self hy)).differentiableAt
        hnhds).hasDerivAt
    have hexp_d : HasDerivAt (fun s : ℝ ↦ Real.exp (R * s)) (Real.exp (R * y) * R) y := by
      simpa [mul_comm] using ((hasDerivAt_id y).const_mul R).exp
    have hwP_d : deriv (weightW R P) y = Real.exp (R * y) * (R * P y + deriv P y) := by
      rw [weightW_def]
      convert (hexp_d.mul hdP_at).deriv using 1
      ring
    have hwQ_d : deriv (weightW R Q) y = Real.exp (R * y) * (R * Q y + deriv Q y) := by
      rw [weightW_def]
      convert (hexp_d.mul hdQ_at).deriv using 1
      ring
    have hexp_le : Real.exp (R * y) ≤ Real.exp R := Real.exp_le_exp.mpr (by nlinarith [hy.2])
    have hexp_pos : 0 < Real.exp (R * y) := Real.exp_pos _
    have hwQ_bd : |weightW R Q y| ≤ Real.exp R * M := by
      rw [weightW_apply, abs_mul, abs_of_pos hexp_pos]
      exact mul_le_mul hexp_le (hQ_bd y hy) (abs_nonneg _) (Real.exp_pos R).le
    have hw_diff : |weightW R P y - weightW R Q y| ≤ Real.exp R * ε := by
      have heq : weightW R P y - weightW R Q y = Real.exp (R * y) * (P y - Q y) := by
        rw [weightW_apply, weightW_apply]; ring
      rw [heq, abs_mul, abs_of_pos hexp_pos]
      exact mul_le_mul hexp_le (hPQ y hy) (abs_nonneg _) (Real.exp_pos R).le
    have hwP_bd : |weightW R P y| ≤ Real.exp R * (M + 1) := by
      have htri : |weightW R P y| ≤ |weightW R Q y| + |weightW R P y - weightW R Q y| := by
        simpa using abs_add_le (weightW R Q y) (weightW R P y - weightW R Q y)
      have : Real.exp R * ε ≤ Real.exp R * 1 :=
        mul_le_mul_of_nonneg_left hε1 (Real.exp_pos R).le
      linarith
    have hw_sq : |weightW R P y ^ 2 - weightW R Q y ^ 2| ≤
        Real.exp R ^ 2 * (2 * M + 1) * ε := by
      have hfac : weightW R P y ^ 2 - weightW R Q y ^ 2 =
          (weightW R P y + weightW R Q y) * (weightW R P y - weightW R Q y) := by ring
      rw [hfac, abs_mul]
      have hsum : |weightW R P y + weightW R Q y| ≤ Real.exp R * (2 * M + 1) := by
        have := abs_add_le (weightW R P y) (weightW R Q y)
        linarith
      calc |weightW R P y + weightW R Q y| * |weightW R P y - weightW R Q y|
          ≤ (Real.exp R * (2 * M + 1)) * (Real.exp R * ε) :=
            mul_le_mul hsum hw_diff (abs_nonneg _) (by positivity)
        _ = Real.exp R ^ 2 * (2 * M + 1) * ε := by ring
    have hdwQ_bd : |deriv (weightW R Q) y| ≤ Real.exp R * (R + 1) * M := by
      rw [hwQ_d, abs_mul, abs_of_pos hexp_pos]
      have h1 : |R * Q y + deriv Q y| ≤ (R + 1) * M := by
        calc |R * Q y + deriv Q y| ≤ |R * Q y| + |deriv Q y| := abs_add_le _ _
          _ = R * |Q y| + |deriv Q y| := by rw [abs_mul, abs_of_pos hR]
          _ ≤ R * M + M := by nlinarith [hQ_bd y hy, hQ'_bd y hy]
          _ = (R + 1) * M := by ring
      calc Real.exp (R * y) * |R * Q y + deriv Q y|
          ≤ Real.exp R * ((R + 1) * M) :=
            mul_le_mul hexp_le h1 (abs_nonneg _) (Real.exp_pos R).le
        _ = Real.exp R * (R + 1) * M := by ring
    have hdw_diff : |deriv (weightW R P) y - deriv (weightW R Q) y| ≤
        Real.exp R * (R + 1) * ε := by
      have heq : deriv (weightW R P) y - deriv (weightW R Q) y =
          Real.exp (R * y) * (R * (P y - Q y) + (deriv P y - deriv Q y)) := by
        rw [hwP_d, hwQ_d]; ring
      rw [heq, abs_mul, abs_of_pos hexp_pos]
      have h1 : |R * (P y - Q y) + (deriv P y - deriv Q y)| ≤ (R + 1) * ε := by
        calc |R * (P y - Q y) + (deriv P y - deriv Q y)|
            ≤ |R * (P y - Q y)| + |deriv P y - deriv Q y| := abs_add_le _ _
          _ = R * |P y - Q y| + |deriv P y - deriv Q y| := by rw [abs_mul, abs_of_pos hR]
          _ ≤ R * ε + ε := by nlinarith [hPQ y hy, hPQ' y hy]
          _ = (R + 1) * ε := by ring
      calc Real.exp (R * y) * |R * (P y - Q y) + (deriv P y - deriv Q y)|
          ≤ Real.exp R * ((R + 1) * ε) :=
            mul_le_mul hexp_le h1 (abs_nonneg _) (Real.exp_pos R).le
        _ = Real.exp R * (R + 1) * ε := by ring
    have hdwP_bd : |deriv (weightW R P) y| ≤ Real.exp R * (R + 1) * (M + 1) := by
      have htri : |deriv (weightW R P) y| ≤
          |deriv (weightW R Q) y| + |deriv (weightW R P) y - deriv (weightW R Q) y| := by
        simpa using abs_add_le (deriv (weightW R Q) y)
          (deriv (weightW R P) y - deriv (weightW R Q) y)
      have : Real.exp R * (R + 1) * ε ≤ Real.exp R * (R + 1) * 1 :=
        mul_le_mul_of_nonneg_left hε1 (by positivity)
      linarith
    have hdw_sq : |deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2| ≤
        Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1) * ε := by
      have hfac : deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2 =
          (deriv (weightW R P) y + deriv (weightW R Q) y) *
            (deriv (weightW R P) y - deriv (weightW R Q) y) := by ring
      rw [hfac, abs_mul]
      have hsum : |deriv (weightW R P) y + deriv (weightW R Q) y| ≤
          Real.exp R * (R + 1) * (2 * M + 1) := by
        have := abs_add_le (deriv (weightW R P) y) (deriv (weightW R Q) y)
        linarith
      calc |deriv (weightW R P) y + deriv (weightW R Q) y| *
            |deriv (weightW R P) y - deriv (weightW R Q) y|
          ≤ (Real.exp R * (R + 1) * (2 * M + 1)) * (Real.exp R * (R + 1) * ε) :=
            mul_le_mul hsum hdw_diff (abs_nonneg _) (by positivity)
        _ = Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1) * ε := by ring
    dsimp only [fP, fQ]
    have hsplit : ((1 / θ) * weightW R P y ^ 2 + (θ / 3) * deriv (weightW R P) y ^ 2) -
        ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2) =
        (1 / θ) * (weightW R P y ^ 2 - weightW R Q y ^ 2) +
          (θ / 3) * (deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2) := by ring
    rw [hsplit]
    calc |(1 / θ) * (weightW R P y ^ 2 - weightW R Q y ^ 2) +
            (θ / 3) * (deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2)|
        ≤ |(1 / θ) * (weightW R P y ^ 2 - weightW R Q y ^ 2)| +
            |(θ / 3) * (deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2)| := abs_add_le _ _
      _ = (1 / θ) * |weightW R P y ^ 2 - weightW R Q y ^ 2| +
            (θ / 3) * |deriv (weightW R P) y ^ 2 - deriv (weightW R Q) y ^ 2| := by
            rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / θ),
              abs_of_pos (by positivity : 0 < θ / 3)]
      _ ≤ (1 / θ) * (Real.exp R ^ 2 * (2 * M + 1) * ε) +
            (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1) * ε) := by
            nlinarith [show (0 : ℝ) < 1 / θ by positivity, show (0 : ℝ) < θ / 3 by positivity]
      _ = ((1 / θ) * (Real.exp R ^ 2 * (2 * M + 1)) +
            (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1))) * ε := by ring
  rw [cVal_linearP_eq hθ hP, cVal_linearP_eq hθ hQ, JVal_def, JVal_def]
  have heq : (1 / 2 + ∫ y in (0 : ℝ)..1, fP y) - (1 / 2 + ∫ y in (0 : ℝ)..1, fQ y) =
      ∫ y in (0 : ℝ)..1, (fP y - fQ y) := by
    rw [add_sub_add_left_eq_sub, intervalIntegral.integral_sub hfP_int hfQ_int]
  rw [heq]
  have habs := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun y : ℝ ↦ fP y - fQ y) zero_le_one
  set C : ℝ := (1 / θ) * (Real.exp R ^ 2 * (2 * M + 1)) +
    (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1))
  have hmono : ∫ y in (0 : ℝ)..1, |fP y - fQ y| ≤ ∫ _ in (0 : ℝ)..1, (C * ε) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one
      (hfP_int.sub hfQ_int).abs intervalIntegrable_const ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun y hy ↦ hpt y hy
  have hconst : ∫ _ in (0 : ℝ)..1, (C * ε) = C * ε := by simp
  linarith

/-- **Polynomial Mollifier Corollary** (Section 2.1 L288–292 + Theorem 1): there exists `θ₀ > 0`
such that for every `θ ∈ (0, θ₀)`, there exists a polynomial `p : Polynomial ℝ` satisfying
`AdmissibleQ p.eval`, `AdmissibleQDeriv p.eval`, and `κ(x, p, R(θ), θ) > 2 θ / 3`. -/
theorem exists_polynomial_admissibleQ_kappa_gt :
    ∃ θ₀ > 0, ∀ θ ∈ Ioo (0 : ℝ) θ₀,
      ∃ p : Polynomial ℝ,
        AdmissibleQ p.eval ∧
        AdmissibleQDeriv p.eval ∧
        2 * θ / 3 < kappaVal (fun x ↦ x) p.eval (RFromTheta θ) θ := by
  obtain ⟨θ₀, hθ₀_pos, hmain⟩ := thm_precimain
  refine ⟨θ₀, hθ₀_pos, fun θ hθ ↦ ?_⟩
  obtain ⟨hQ, hκ, _⟩ := hmain θ hθ
  have hθ_pos : 0 < θ := hθ.1
  set R : ℝ := RFromTheta θ
  have hR_pos : 0 < R := RFromTheta_pos hθ_pos
  set Q₀ : ℝ → ℝ := QTheta θ
  have hQ'_cont : ContinuousOn (derivWithin Q₀ (Icc 0 1)) (Icc 0 1) :=
    hQ.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hQ.1.continuousOn.norm.add hQ'_cont.norm)
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hQ_bd : ∀ y ∈ Ioo (0 : ℝ) 1, |Q₀ y| ≤ M := by
    intro y hy
    have h1 := le_trans (le_abs_self _) (hM₀ y (Ioo_subset_Icc_self hy))
    simp only [Pi.add_apply, Real.norm_eq_abs] at h1
    have h2 : |Q₀ y| ≤ |Q₀ y| + |derivWithin Q₀ (Icc 0 1) y| :=
      le_add_of_nonneg_right (abs_nonneg _)
    linarith [le_max_left M₀ 0]
  have hQ'_bd : ∀ y ∈ Ioo (0 : ℝ) 1, |deriv Q₀ y| ≤ M := by
    intro y hy
    have h1 := le_trans (le_abs_self _) (hM₀ y (Ioo_subset_Icc_self hy))
    simp only [Pi.add_apply, Real.norm_eq_abs] at h1
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2)]
    have h2 : |derivWithin Q₀ (Icc 0 1) y| ≤ |Q₀ y| + |derivWithin Q₀ (Icc 0 1) y| :=
      le_add_of_nonneg_left (abs_nonneg _)
    linarith [le_max_left M₀ 0]
  set δ : ℝ := kappaVal (fun x ↦ x) Q₀ R θ - 2 * θ / 3
  have hδ_pos : 0 < δ := sub_pos.mpr hκ
  set η : ℝ := Real.exp (R * (δ / 2)) - 1
  have hη_pos : 0 < η := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by positivity))
  set C : ℝ := (1 / θ) * (Real.exp R ^ 2 * (2 * M + 1)) +
    (θ / 3) * (Real.exp R ^ 2 * (R + 1) ^ 2 * (2 * M + 1))
  have hC_pos : 0 < C := by positivity
  set ε : ℝ := min 1 (η / (2 * C))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  obtain ⟨p, hpQ, hpQDeriv, hp_close, _, hp'_close⟩ :=
    exists_polynomial_admissibleQ_approx hQ hε_pos
  refine ⟨p, hpQ, hpQDeriv, ?_⟩
  have hdiff := cVal_diff_le_of_C1_close hR_pos hθ_pos hM_nonneg (min_le_left _ _)
    hQ hpQ hQ_bd hQ'_bd
    (fun y hy ↦ (hp_close y (Ioo_subset_Icc_self hy)).le)
    (fun y hy ↦ (hp'_close y hy).le)
  have hCε : C * ε ≤ η / 2 := by
    calc C * ε ≤ C * (η / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = η / 2 := by field_simp [hC_pos.ne']
  dsimp only [C] at hCε
  have hcQ₀_ge1 : 1 ≤ cVal (fun x ↦ x) Q₀ R θ := by
    rw [cVal_def]
    have hint : 0 ≤ ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (weightW R Q₀ y * deriv (fun s : ℝ ↦ s) x + θ * deriv (weightW R Q₀) y * x) ^ 2 := by
      refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
      refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
      positivity
    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / θ) hint]
  have hcP_le : cVal (fun x ↦ x) p.eval R θ ≤
      cVal (fun x ↦ x) Q₀ R θ * Real.exp (R * (δ / 2)) := by
    have hdiff_upper := (abs_sub_le_iff.mp hdiff).1
    have h1 : cVal (fun x ↦ x) p.eval R θ ≤ cVal (fun x ↦ x) Q₀ R θ + η := by
      linarith
    have h2 : cVal (fun x ↦ x) Q₀ R θ + η ≤ cVal (fun x ↦ x) Q₀ R θ * (1 + η) := by
      nlinarith
    have h3 : 1 + η = Real.exp (R * (δ / 2)) := by dsimp only [η]; ring
    linarith
  have hcP_pos : 0 < cVal (fun x ↦ x) p.eval R θ := cVal_pos (fun x ↦ x) p.eval R hθ_pos
  have hlog : Real.log (cVal (fun x ↦ x) p.eval R θ) ≤
      Real.log (cVal (fun x ↦ x) Q₀ R θ) + R * (δ / 2) := by
    calc Real.log (cVal (fun x ↦ x) p.eval R θ)
        ≤ Real.log (cVal (fun x ↦ x) Q₀ R θ * Real.exp (R * (δ / 2))) :=
          Real.log_le_log hcP_pos hcP_le
      _ = Real.log (cVal (fun x ↦ x) Q₀ R θ) + Real.log (Real.exp (R * (δ / 2))) :=
          Real.log_mul (by linarith) (Real.exp_pos _).ne'
      _ = Real.log (cVal (fun x ↦ x) Q₀ R θ) + R * (δ / 2) := by rw [Real.log_exp]
  have hdiv : Real.log (cVal (fun x ↦ x) p.eval R θ) / R ≤
      Real.log (cVal (fun x ↦ x) Q₀ R θ) / R + δ / 2 := by
    rw [div_le_iff₀ hR_pos]
    have hrhs : (Real.log (cVal (fun x ↦ x) Q₀ R θ) / R + δ / 2) * R =
        Real.log (cVal (fun x ↦ x) Q₀ R θ) + R * (δ / 2) := by
      field_simp [hR_pos.ne']
    linarith
  rw [kappaVal_def]
  have hκQ₀ : Real.log (cVal (fun x ↦ x) Q₀ R θ) / R = 1 - kappaVal (fun x ↦ x) Q₀ R θ := by
    rw [kappaVal_def]; ring
  dsimp only [δ] at hdiv
  linarith

end Papers.arxiv_2508_11108

end

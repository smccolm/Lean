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

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Core Definitions for Short Mollifiers of the Riemann Zeta-Function

This module defines the functionals, admissibility conditions, hypergeometric fundamental
solutions, Wronskian, and optimal linear-combination functions studied in Sections 1–3 of
J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`).

## Main declarations

* `Papers.«arxiv-2508.11108».QInfty`: Siegel's step function (`\label{eqn: Siegelstep}`).
* `Papers.«arxiv-2508.11108».cVal`, `Papers.«arxiv-2508.11108».one_le_cVal`,
  `Papers.«arxiv-2508.11108».cVal_pos`, `Papers.«arxiv-2508.11108».kappaVal`,
  `Papers.«arxiv-2508.11108».JVal`, `Papers.«arxiv-2508.11108».KVal`,
  `Papers.«arxiv-2508.11108».KStar`, `Papers.«arxiv-2508.11108».c0Val_eq_c1Val_iff`:
  Conrey–Levinson mollified second-moment constant, critical-zero proportion lower bound,
  reduced variational functionals, and balanced parameter equivalence.
* `Papers.«arxiv-2508.11108».AdmissibleP`, `Papers.«arxiv-2508.11108».AdmissibleQ`,
  `Papers.«arxiv-2508.11108».AdmissibleQDeriv`, `Papers.«arxiv-2508.11108».AdmissibleS`,
  `Papers.«arxiv-2508.11108».admissibleQ_iff_admissibleQDeriv_and_eval_one`:
  admissibility conditions and equivalence for mollifier and derivative-combination functions.
* `Papers.«arxiv-2508.11108».phiGold`, `Papers.«arxiv-2508.11108».FPlus`,
  `Papers.«arxiv-2508.11108».FMinus`, `Papers.«arxiv-2508.11108».F1Plus`,
  `Papers.«arxiv-2508.11108».F1Minus`, `Papers.«arxiv-2508.11108».g1`,
  `Papers.«arxiv-2508.11108».g2`, `Papers.«arxiv-2508.11108».fFun`,
  `Papers.«arxiv-2508.11108».g0Fun`, `Papers.«arxiv-2508.11108».wronskianW`,
  `Papers.«arxiv-2508.11108».v1Fun`, `Papers.«arxiv-2508.11108».v2Fun`,
  `Papers.«arxiv-2508.11108».w1Fun`, `Papers.«arxiv-2508.11108».w2Fun`,
  `Papers.«arxiv-2508.11108».C1Val`, `Papers.«arxiv-2508.11108».SOpt`,
  `Papers.«arxiv-2508.11108».QOpt`, `Papers.«arxiv-2508.11108».QTheta`:
  explicit hypergeometric components and variational optimizer.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - `\label{eqn: Siegelstep}` (L210–216): `QInfty`.
  - `\label{molliP}` (L155): `AdmissibleP`.
  - `\label{functeqn}` (L147): `AdmissibleQDeriv`.
  - `\label{Q-funcopt}` (L290): `AdmissibleQ`.
  - `\label{kappaprop}`, `\label{eqn cpqroptim}`, `\label{eqn cpqroptimwy}` (L271–280):
    `weightW`, `cVal`, `kappaVal`.
  - `\label{eqn:J}`, `\label{eqn:S}`, `\label{S-funcopt}`, `\label{eqn:K0}`,
    `\label{eqn:c0c1}`, `\label{eqn:K}`, `\label{simplipara}`, `\label{eqn:K1}` (L326–378):
    `JVal`, `AdmissibleS`, `c0Val`, `c1Val`, `KVal`, `KStar`, `RFromTheta`, `thetaFromR`.
  - `\label{eqn: SRT}`, `\label{const: C1R}`, `\label{spec: Wronsk}` (L440–475):
    `phiGold`, `FPlus`, `FMinus`, `F1Plus`, `F1Minus`, `g1`, `g2`, `fFun`, `g0Fun`, `wronskianW`,
    `v1Fun`, `v2Fun`, `w1Fun`, `w2Fun`, `C1Val`, `SOpt`, `QOpt`, `QTheta`.

-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral
open scoped Real

namespace Papers.arxiv_2508_11108

/-! ### 1. Siegel's Step Function and Admissibility Predicates -/

/-- Siegel's limiting step function `Q_∞ : ℝ → ℝ` on `[0, 1]`, taking value `1` on `[0, 1/2)`,
`1/2` at `1/2`, and `0` on `(1/2, 1]`. -/
def QInfty (y : ℝ) : ℝ :=
  if y < 1 / 2 then 1 else if y = 1 / 2 then 1 / 2 else 0

/-- Definitional expansion of `QInfty`. -/
theorem QInfty_def :
    QInfty = fun y : ℝ ↦ if y < 1 / 2 then 1 else if y = 1 / 2 then 1 / 2 else 0 := rfl

/-- Evaluation of `QInfty` for `y < 1 / 2`. -/
theorem QInfty_of_lt_half {y : ℝ} (hy : y < 1 / 2) : QInfty y = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hy h

/-- Evaluation of `QInfty` at `y = 1 / 2`. -/
theorem QInfty_half : QInfty (1 / 2) = 1 / 2 := by
  norm_num [QInfty_def]

/-- Evaluation of `QInfty` for `1 / 2 < y`. -/
theorem QInfty_of_half_lt {y : ℝ} (hy : 1 / 2 < y) : QInfty y = 0 :=
  (ite_eq_right_iff.mpr fun h ↦ absurd hy (not_lt.mpr h.le)).trans
    (ite_eq_right_iff.mpr fun h ↦ absurd h hy.ne')

/-- Functional reflection symmetry `Q_∞(y) + Q_∞(1 - y) = 1` for all `y : ℝ`. -/
theorem QInfty_add_one_sub (y : ℝ) : QInfty y + QInfty (1 - y) = 1 := by
  rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
  · rw [QInfty_of_lt_half hlt, QInfty_of_half_lt (by linarith)]
    norm_num
  · rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, QInfty_half]
    norm_num
  · rw [QInfty_of_half_lt hgt, QInfty_of_lt_half (by linarith)]
    norm_num

/-- Admissibility of a mollifier weight function `P : ℝ → ℝ`: `C¹` on `[0, 1]` with `P(0) = 0`
and `P(1) = 1`. -/
def AdmissibleP (P : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 P (Icc 0 1) ∧ P 0 = 0 ∧ P 1 = 1

/-- Definitional equivalence for `AdmissibleP`. -/
@[simp, grind =]
theorem admissibleP_iff (P : ℝ → ℝ) :
    AdmissibleP P ↔ ContDiffOn ℝ 1 P (Icc 0 1) ∧ P 0 = 0 ∧ P 1 = 1 := Iff.rfl

/-- Levinson's linear mollifier weight `P(x) = x` is admissible. -/
theorem admissibleP_id : AdmissibleP (fun x : ℝ ↦ x) :=
  ⟨contDiffOn_id, rfl, rfl⟩

/-- Admissibility of a linear-combination function `Q : ℝ → ℝ` in the functional-equation form:
`C¹` on `[0, 1]` with `Q(0) = 1` and `Q'(y) = Q'(1 - y)` on `[0, 1]`. -/
def AdmissibleQDeriv (Q : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, deriv Q y = deriv Q (1 - y)

/-- Definitional equivalence for `AdmissibleQDeriv`. -/
@[simp, grind =]
theorem admissibleQDeriv_iff (Q : ℝ → ℝ) :
    AdmissibleQDeriv Q ↔
      ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, deriv Q y = deriv Q (1 - y) :=
  Iff.rfl

/-- Admissibility of a linear-combination function `Q : ℝ → ℝ` in the odd-reflection form:
`C¹` on `[0, 1]` with `Q(0) = 1` and `Q(y) + Q(1 - y) = 1` for all `y ∈ [0, 1]`. -/
def AdmissibleQ (Q : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, Q y + Q (1 - y) = 1

/-- Definitional equivalence for `AdmissibleQ`. -/
@[simp, grind =]
theorem admissibleQ_iff (Q : ℝ → ℝ) :
    AdmissibleQ Q ↔
      ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, Q y + Q (1 - y) = 1 :=
  Iff.rfl

/-- Any `AdmissibleQ` function satisfies `Q(1) = 0`. -/
theorem AdmissibleQ.eval_one {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) : Q 1 = 0 := by
  have h0 := hQ.2.2 0 ⟨le_rfl, zero_le_one⟩
  rw [hQ.2.1, sub_zero] at h0
  linarith

/-- Any `AdmissibleQ` function satisfies `Q(1 / 2) = 1 / 2`. -/
theorem AdmissibleQ.eval_half {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) : Q (1 / 2) = 1 / 2 := by
  have hh := hQ.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at hh
  linarith

/-- Any `AdmissibleQ` function satisfies `derivWithin Q [0, 1] y = derivWithin Q [0, 1] (1 - y)`
for all `y ∈ [0, 1]`. -/
theorem AdmissibleQ.derivWithin_eq {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) :
    derivWithin Q (Icc 0 1) y = derivWithin Q (Icc 0 1) (1 - y) := by
  have hmaps : MapsTo (fun x : ℝ ↦ 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx ↦
    ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdQ1 : HasDerivWithinAt Q (derivWithin Q (Icc 0 1) y) (Icc 0 1) y :=
    (hQ.1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
  have hdQ2 : HasDerivWithinAt Q (derivWithin Q (Icc 0 1) (1 - y)) (Icc 0 1) (1 - y) :=
    (hQ.1.differentiableOn one_ne_zero (1 - y) (hmaps hy)).hasDerivWithinAt
  have hd_sub : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Icc 0 1) y :=
    ((hasDerivAt_id y).const_sub (1 : ℝ)).hasDerivWithinAt
  have hd_sum :
      HasDerivWithinAt (fun x : ℝ ↦ Q x + Q (1 - x))
        (derivWithin Q (Icc 0 1) y + derivWithin Q (Icc 0 1) (1 - y) * (-1)) (Icc 0 1) y :=
    hdQ1.add (HasDerivWithinAt.comp y hdQ2 hd_sub hmaps)
  have hd_zero : HasDerivWithinAt (fun x : ℝ ↦ Q x + Q (1 - x)) 0 (Icc 0 1) y :=
    (hasDerivWithinAt_const y (Icc 0 1) (1 : ℝ)).congr
      (fun x hx ↦ hQ.2.2 x hx) (hQ.2.2 y hy)
  have huniq :
      derivWithin Q (Icc 0 1) y + derivWithin Q (Icc 0 1) (1 - y) * (-1) = 0 :=
    (hd_sum.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy)).symm.trans
      (hd_zero.derivWithin (uniqueDiffOn_Icc zero_lt_one y hy))
  linarith

/-- Any `AdmissibleQ` function satisfies `Q'(y) = Q'(1 - y)` on `(0, 1)`. -/
theorem AdmissibleQ.deriv_eq_of_mem_Ioo {Q : ℝ → ℝ} (hQ : AdmissibleQ Q) {y : ℝ}
    (hy : y ∈ Ioo (0 : ℝ) 1) :
    deriv Q y = deriv Q (1 - y) := by
  have hny : 1 - y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hy.1 hy.2),
    ← derivWithin_of_mem_nhds (Icc_mem_nhds hny.1 hny.2)]
  exact hQ.derivWithin_eq (Ioo_subset_Icc_self hy)

/-- Every `C¹(ℝ)` function satisfying `AdmissibleQ Q` satisfies `AdmissibleQDeriv Q`. -/
theorem AdmissibleQ.admissibleQDeriv {Q : ℝ → ℝ} (hQ : AdmissibleQ Q)
    (hQ_cd : ContDiff ℝ 1 Q) : AdmissibleQDeriv Q := by
  refine ⟨hQ.1, hQ.2.1, fun y hy ↦ ?_⟩
  have hdiff : Differentiable ℝ Q := hQ_cd.differentiable one_ne_zero
  have hny : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
  rw [← (hdiff y).derivWithin (uniqueDiffOn_Icc zero_lt_one y hy),
    ← (hdiff (1 - y)).derivWithin (uniqueDiffOn_Icc zero_lt_one (1 - y) hny)]
  exact hQ.derivWithin_eq hy

/-- Equivalence between odd-reflection admissibility `AdmissibleQ` and functional-equation
admissibility `AdmissibleQDeriv` with `Q(1) = 0` for `C¹(ℝ)` functions. -/
theorem admissibleQ_iff_admissibleQDeriv_and_eval_one {Q : ℝ → ℝ} (hQ_cd : ContDiff ℝ 1 Q) :
    AdmissibleQ Q ↔ AdmissibleQDeriv Q ∧ Q 1 = 0 := by
  refine ⟨fun hQ ↦ ⟨hQ.admissibleQDeriv hQ_cd, hQ.eval_one⟩, fun ⟨hQD, hQ1⟩ ↦ ?_⟩
  refine ⟨hQD.1, hQD.2.1, fun y hy ↦ ?_⟩
  let F : ℝ → ℝ := fun x ↦ Q x + Q (1 - x)
  have hF0 : F 0 = 1 := by
    dsimp only [F]
    rw [sub_zero, hQD.2.1, hQ1, add_zero]
  rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
  · exact hF0
  · have hdiff : Differentiable ℝ Q := hQ_cd.differentiable one_ne_zero
    have hF_diff : Differentiable ℝ F := fun x ↦
      (hdiff x).add ((hdiff (1 - x)).comp x ((differentiableAt_id).const_sub 1))
    have hF_deriv : ∀ x ∈ Ioo (0 : ℝ) y, HasDerivAt F 0 x := by
      intro x hx
      have hx_icc : x ∈ Icc (0 : ℝ) 1 := ⟨hx.1.le, hx.2.le.trans hy.2⟩
      have hd :=
        (hdiff x).hasDerivAt.add ((hdiff (1 - x)).hasDerivAt.comp x ((hasDerivAt_id x).const_sub 1))
      refine hd.congr_deriv ?_
      rw [hQD.2.2 x hx_icc]
      ring
    obtain ⟨c, _, hc⟩ :=
      exists_hasDerivAt_eq_slope F (fun _ ↦ (0 : ℝ)) hy_pos hF_diff.continuous.continuousOn hF_deriv
    have hy_sub_ne : y - 0 ≠ 0 := sub_ne_zero.mpr hy_pos.ne'
    have hFy_eq : F y = F 0 :=
      sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right hy_sub_ne)
    exact hFy_eq.trans hF0

/-- Admissibility of a rescaled function `S : ℝ → ℝ` on `[-R, R]`: `C¹` on `[-R, R]` with
`S(-R) = 1` and `S(t) + S(-t) = 1` for all `t ∈ [-R, R]`. -/
def AdmissibleS (R : ℝ) (S : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 S (Icc (-R) R) ∧ S (-R) = 1 ∧ ∀ t ∈ Icc (-R) R, S t + S (-t) = 1

/-- Definitional equivalence for `AdmissibleS`. -/
@[simp, grind =]
theorem admissibleS_iff (R : ℝ) (S : ℝ → ℝ) :
    AdmissibleS R S ↔
      ContDiffOn ℝ 1 S (Icc (-R) R) ∧ S (-R) = 1 ∧ ∀ t ∈ Icc (-R) R, S t + S (-t) = 1 :=
  Iff.rfl

/-- Any `AdmissibleS` function with `0 ≤ R` satisfies `S(R) = 0` and `S(0) = 1 / 2`. -/
theorem AdmissibleS.eval_right_and_zero {R : ℝ} (hR : 0 ≤ R) {S : ℝ → ℝ}
    (hS : AdmissibleS R S) : S R = 0 ∧ S 0 = 1 / 2 := by
  have h1 := hS.2.2 (-R) ⟨le_rfl, by linarith⟩
  rw [hS.2.1, neg_neg] at h1
  have h0 := hS.2.2 0 ⟨by linarith, hR⟩
  rw [neg_zero] at h0
  exact ⟨by linarith, by linarith⟩

/-! ### 2. Conrey–Levinson Functionals and Parameter Relations -/

/-- The exponential weight `w(y) := e^{R y} Q(y)`. -/
def weightW (R : ℝ) (Q : ℝ → ℝ) (y : ℝ) : ℝ :=
  Real.exp (R * y) * Q y

/-- Definitional expansion of `weightW`. -/
theorem weightW_def (R : ℝ) (Q : ℝ → ℝ) :
    weightW R Q = fun y : ℝ ↦ Real.exp (R * y) * Q y := rfl

/-- Evaluation of `weightW`. -/
@[simp, grind =]
theorem weightW_apply (R : ℝ) (Q : ℝ → ℝ) (y : ℝ) :
    weightW R Q y = Real.exp (R * y) * Q y := rfl

/-- Conrey's mollified second-moment constant `c(P, Q, R)` from equation (16) (`eqn cpqroptim`). -/
def cVal (P Q : ℝ → ℝ) (R θ : ℝ) : ℝ :=
  1 + (1 / θ) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
    (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2

/-- Definitional expansion of `cVal`. -/
theorem cVal_def (P Q : ℝ → ℝ) (R θ : ℝ) :
    cVal P Q R θ =
      1 + (1 / θ) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2 := rfl

/-- Evaluation of `cVal`. -/
@[simp, grind =]
theorem cVal_apply (P Q : ℝ → ℝ) (R θ : ℝ) :
    cVal P Q R θ =
      1 + (1 / θ) * ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
        (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2 := rfl

/-- Lower bound `1 ≤ c(P, Q, R)` (`\label{eqn cpqroptim}`) for every `P`, `Q`, `R`, and `θ > 0`. -/
theorem one_le_cVal (P Q : ℝ → ℝ) (R : ℝ) {θ : ℝ} (hθ : 0 < θ) : 1 ≤ cVal P Q R θ := by
  rw [cVal_def]
  have hint : 0 ≤ ∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2 := by
    refine intervalIntegral.integral_nonneg zero_le_one fun y _ ↦ ?_
    refine intervalIntegral.integral_nonneg zero_le_one fun x _ ↦ ?_
    positivity
  linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / θ) hint]

/-- Strict positivity `0 < c(P, Q, R)` (`\label{eqn cpqroptim}`) for every `P`, `Q`, `R`, and
`θ > 0`. -/
theorem cVal_pos (P Q : ℝ → ℝ) (R : ℝ) {θ : ℝ} (hθ : 0 < θ) : 0 < cVal P Q R θ :=
  lt_of_lt_of_le zero_lt_one (one_le_cVal P Q R hθ)

/-- Critical-line zero proportion lower bound `κ := 1 - log(c(P, Q, R)) / R` (`kappaprop`). -/
def kappaVal (P Q : ℝ → ℝ) (R θ : ℝ) : ℝ :=
  1 - Real.log (cVal P Q R θ) / R

/-- Definitional expansion of `kappaVal`. -/
theorem kappaVal_def (P Q : ℝ → ℝ) (R θ : ℝ) :
    kappaVal P Q R θ = 1 - Real.log (cVal P Q R θ) / R := rfl

/-- Evaluation of `kappaVal`. -/
@[simp, grind =]
theorem kappaVal_apply (P Q : ℝ → ℝ) (R θ : ℝ) :
    kappaVal P Q R θ = 1 - Real.log (cVal P Q R θ) / R := rfl

/-- Reduced functional `J_{R, θ}(Q)` for `P(x) = x` from equation (20) (`eqn:J`). -/
def JVal (Q : ℝ → ℝ) (R θ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2)

/-- Definitional expansion of `JVal`. -/
theorem JVal_def (Q : ℝ → ℝ) (R θ : ℝ) :
    JVal Q R θ =
      ∫ y in (0 : ℝ)..1, ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2) :=
  rfl

/-- Evaluation of `JVal`. -/
@[simp, grind =]
theorem JVal_apply (Q : ℝ → ℝ) (R θ : ℝ) :
    JVal Q R θ =
      ∫ y in (0 : ℝ)..1, ((1 / θ) * weightW R Q y ^ 2 + (θ / 3) * deriv (weightW R Q) y ^ 2) :=
  rfl

/-- Parameter `c₀(R, θ) := 1 / θ - (θ / 3) R²` (`eqn:c0c1`). -/
def c0Val (R θ : ℝ) : ℝ :=
  1 / θ - (θ / 3) * R ^ 2

/-- Definitional expansion of `c0Val`. -/
theorem c0Val_def (R θ : ℝ) : c0Val R θ = 1 / θ - (θ / 3) * R ^ 2 := rfl

/-- Parameter `c₁(R, θ) := (4 θ / 3) R²` (`eqn:c0c1`). -/
def c1Val (R θ : ℝ) : ℝ :=
  (4 * θ / 3) * R ^ 2

/-- Definitional expansion of `c1Val`. -/
theorem c1Val_def (R θ : ℝ) : c1Val R θ = (4 * θ / 3) * R ^ 2 := rfl

/-- Symmetric-interval functional `K_{θ, R}(S)` from equation (23) (`eqn:K0`). -/
def KVal (S : ℝ → ℝ) (R θ : ℝ) : ℝ :=
  ∫ t in (-R)..R, Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2)

/-- Definitional expansion of `KVal`. -/
theorem KVal_def (S : ℝ → ℝ) (R θ : ℝ) :
    KVal S R θ = ∫ t in (-R)..R, Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2) :=
  rfl

/-- Evaluation of `KVal`. -/
@[simp, grind =]
theorem KVal_apply (S : ℝ → ℝ) (R θ : ℝ) :
    KVal S R θ = ∫ t in (-R)..R, Real.exp t * (c0Val R θ * S t ^ 2 + c1Val R θ * deriv S t ^ 2) :=
  rfl

/-- Balanced functional `K*_R(S)` under `θ = R⁻¹ √(3/5)` from equation (26) (`eqn:K1`). -/
def KStar (S : ℝ → ℝ) (R : ℝ) : ℝ :=
  (4 / (5 * (R⁻¹ * Real.sqrt (3 / 5)))) *
    ∫ t in (0 : ℝ)..R,
      (Real.exp t * (S t ^ 2 + deriv S t ^ 2) + Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2))

/-- Definitional expansion of `KStar`. -/
theorem KStar_def (S : ℝ → ℝ) (R : ℝ) :
    KStar S R =
      (4 / (5 * (R⁻¹ * Real.sqrt (3 / 5)))) *
        ∫ t in (0 : ℝ)..R,
          (Real.exp t * (S t ^ 2 + deriv S t ^ 2) +
            Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)) := rfl

/-- Evaluation of `KStar`. -/
@[simp, grind =]
theorem KStar_apply (S : ℝ → ℝ) (R : ℝ) :
    KStar S R =
      (4 / (5 * (R⁻¹ * Real.sqrt (3 / 5)))) *
        ∫ t in (0 : ℝ)..R,
          (Real.exp t * (S t ^ 2 + deriv S t ^ 2) +
            Real.exp (-t) * ((1 - S t) ^ 2 + deriv S t ^ 2)) := rfl

/-- The balanced parameter `θ(R) = R⁻¹ √(3/5)` (`simplipara`). -/
def thetaFromR (R : ℝ) : ℝ :=
  R⁻¹ * Real.sqrt (3 / 5)

/-- Definitional expansion of `thetaFromR`. -/
theorem thetaFromR_def (R : ℝ) : thetaFromR R = R⁻¹ * Real.sqrt (3 / 5) := rfl

/-- The inverse relation `R(θ) = θ⁻¹ √(3/5)` (`simplipara`). -/
def RFromTheta (θ : ℝ) : ℝ :=
  θ⁻¹ * Real.sqrt (3 / 5)

/-- Definitional expansion of `RFromTheta`. -/
theorem RFromTheta_def (θ : ℝ) : RFromTheta θ = θ⁻¹ * Real.sqrt (3 / 5) := rfl

/-- `thetaFromR` and `RFromTheta` are mutual inverses on positive reals. -/
theorem thetaFromR_RFromTheta {θ : ℝ} (hθ : θ ≠ 0) :
    thetaFromR (RFromTheta θ) = θ := by
  have hsq : Real.sqrt (3 / 5) ≠ 0 := by positivity
  simp only [thetaFromR, RFromTheta, mul_inv, inv_inv]
  field_simp [hθ, hsq]

/-- `RFromTheta` and `thetaFromR` are mutual inverses on positive reals. -/
theorem RFromTheta_thetaFromR {R : ℝ} (hR : R ≠ 0) :
    RFromTheta (thetaFromR R) = R := by
  have hsq : Real.sqrt (3 / 5) ≠ 0 := by positivity
  simp only [thetaFromR, RFromTheta, mul_inv, inv_inv]
  field_simp [hR, hsq]

/-- `RFromTheta θ > 0` whenever `θ > 0`. -/
theorem RFromTheta_pos {θ : ℝ} (hθ : 0 < θ) : 0 < RFromTheta θ := by
  unfold RFromTheta
  positivity

/-- `thetaFromR R > 0` whenever `R > 0`. -/
theorem thetaFromR_pos {R : ℝ} (hR : 0 < R) : 0 < thetaFromR R := by
  unfold thetaFromR
  positivity

/-- Under `θ = R⁻¹ √(3/5)` (`R > 0`), `c₀(R, θ) = c₁(R, θ) = 4 / (5 θ)`. -/
theorem c0Val_eq_c1Val_of_thetaFromR {R : ℝ} (hR : 0 < R) :
    c0Val R (thetaFromR R) = 4 / (5 * thetaFromR R) ∧
      c1Val R (thetaFromR R) = 4 / (5 * thetaFromR R) := by
  have hθ : thetaFromR R ≠ 0 := (thetaFromR_pos hR).ne'
  have hsq : Real.sqrt (3 / 5) ^ 2 = 3 / 5 := Real.sq_sqrt (by norm_num)
  have hθR : thetaFromR R * R = Real.sqrt (3 / 5) := by
    simp only [thetaFromR]
    field_simp [hR.ne']
  have hθ2R2 : thetaFromR R ^ 2 * R ^ 2 = 3 / 5 := by
    calc thetaFromR R ^ 2 * R ^ 2 = (thetaFromR R * R) ^ 2 := by ring
      _ = Real.sqrt (3 / 5) ^ 2 := by rw [hθR]
      _ = 3 / 5 := hsq
  refine ⟨?_, ?_⟩
  · simp only [c0Val_def]
    field_simp [hθ]
    linarith
  · simp only [c1Val_def]
    field_simp [hθ]
    linarith

/-- Assumption 1 (`\label{simplipara}`): for `R, θ > 0`, `c₀(R, θ) = c₁(R, θ)` if and only if
`θ = R⁻¹ √(3/5)`. -/
theorem c0Val_eq_c1Val_iff {R θ : ℝ} (hR : 0 < R) (hθ : 0 < θ) :
    c0Val R θ = c1Val R θ ↔ θ = thetaFromR R := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hθne : θ ≠ 0 := hθ.ne'
    have hRne : R ≠ 0 := hR.ne'
    rw [c0Val_def, c1Val_def] at h
    have hsq : (θ * R) ^ 2 = 3 / 5 := by
      have h1 : 1 / θ - (θ / 3) * R ^ 2 = (4 * θ / 3) * R ^ 2 := h
      have h2 : (1 / θ - (θ / 3) * R ^ 2) * (3 * θ) = ((4 * θ / 3) * R ^ 2) * (3 * θ) :=
        congrArg (· * (3 * θ)) h1
      have h3 : 3 - θ ^ 2 * R ^ 2 = 4 * θ ^ 2 * R ^ 2 := by
        calc 3 - θ ^ 2 * R ^ 2
            = (1 / θ - (θ / 3) * R ^ 2) * (3 * θ) := by field_simp [hθne]
          _ = ((4 * θ / 3) * R ^ 2) * (3 * θ) := h2
          _ = 4 * θ ^ 2 * R ^ 2 := by field_simp [hθne]
      nlinarith
    have hprod : θ * R = Real.sqrt (3 / 5) := by
      rw [← hsq, Real.sqrt_sq (by positivity)]
    rw [thetaFromR_def]
    calc θ = (θ * R) * R⁻¹ := by field_simp [hRne]
      _ = Real.sqrt (3 / 5) * R⁻¹ := by rw [hprod]
      _ = R⁻¹ * Real.sqrt (3 / 5) := mul_comm _ _
  · subst h
    have hc := c0Val_eq_c1Val_of_thetaFromR hR
    exact hc.1.trans hc.2.symm

/-! ### 3. Golden Ratio and Hypergeometric Optimizer Components -/

/-- The golden ratio `φ := (1 + √5) / 2`. -/
def phiGold : ℝ :=
  (1 + Real.sqrt 5) / 2

/-- Definitional expansion of `phiGold`. -/
theorem phiGold_def : phiGold = (1 + Real.sqrt 5) / 2 := rfl

/-- Positivity of `phiGold`. -/
theorem phiGold_pos : 0 < phiGold := by
  unfold phiGold
  positivity

/-- Quadratic equation `φ² = φ + 1`. -/
theorem phiGold_sq : phiGold ^ 2 = phiGold + 1 := by
  unfold phiGold
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Reciprocal identity `φ⁻¹ = (√5 - 1) / 2`. -/
theorem phiGold_inv : phiGold⁻¹ = (Real.sqrt 5 - 1) / 2 := by
  have hne : phiGold ≠ 0 := phiGold_pos.ne'
  apply mul_left_cancel₀ hne
  rw [mul_inv_cancel₀ hne]
  unfold phiGold
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- `φ⁻¹ = φ - 1`. -/
theorem phiGold_inv_eq_sub_one : phiGold⁻¹ = phiGold - 1 := by
  rw [phiGold_inv, phiGold_def]
  ring

/-- `φ + φ⁻¹ = √5`. -/
theorem phiGold_add_inv : phiGold + phiGold⁻¹ = Real.sqrt 5 := by
  rw [phiGold_inv, phiGold_def]
  ring

/-- `φ - φ⁻¹ = 1`. -/
theorem phiGold_sub_inv : phiGold - phiGold⁻¹ = 1 := by
  rw [phiGold_inv, phiGold_def]
  ring

/-- `F⁺(t) := ₂F₁^Pf(1/2, φ; 1/2 + φ; -e^{2t})`. -/
def FPlus (t : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold) (-Real.exp (2 * t))

/-- Definitional expansion of `FPlus`. -/
theorem FPlus_def :
    FPlus = fun t : ℝ ↦
      Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold) (-Real.exp (2 * t)) :=
  rfl

/-- Evaluation of `FPlus`. -/
@[simp, grind =]
theorem FPlus_apply (t : ℝ) :
    FPlus t =
      Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold) (-Real.exp (2 * t)) :=
  rfl

/-- `F⁻(t) := ₂F₁^Pf(1/2, -φ⁻¹; 1/2 - φ⁻¹; -e^{2t})`. -/
def FMinus (t : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹) (-Real.exp (2 * t))

/-- Definitional expansion of `FMinus`. -/
theorem FMinus_def :
    FMinus = fun t : ℝ ↦
      Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
        (-Real.exp (2 * t)) := rfl

/-- Evaluation of `FMinus`. -/
@[simp, grind =]
theorem FMinus_apply (t : ℝ) :
    FMinus t =
      Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
        (-Real.exp (2 * t)) := rfl

/-- `F₁⁺(u) := ₂F₁^Pf(1/2, 1 + φ; 1/2 + φ; -e^{2u})`. -/
def F1Plus (u : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGold) (1 / 2 + phiGold) (-Real.exp (2 * u))

/-- Definitional expansion of `F1Plus`. -/
theorem F1Plus_def :
    F1Plus = fun u : ℝ ↦
      Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGold) (1 / 2 + phiGold)
        (-Real.exp (2 * u)) := rfl

/-- Evaluation of `F1Plus`. -/
@[simp, grind =]
theorem F1Plus_apply (u : ℝ) :
    F1Plus u =
      Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGold) (1 / 2 + phiGold)
        (-Real.exp (2 * u)) := rfl

/-- `F₁⁻(u) := ₂F₁^Pf(3/2, -φ⁻¹; 1/2 - φ⁻¹; -e^{2u})`. -/
def F1Minus (u : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (3 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹) (-Real.exp (2 * u))

/-- Definitional expansion of `F1Minus`. -/
theorem F1Minus_def :
    F1Minus = fun u : ℝ ↦
      Real.ordinaryHypergeometricPfaff (3 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
        (-Real.exp (2 * u)) := rfl

/-- Evaluation of `F1Minus`. -/
@[simp, grind =]
theorem F1Minus_apply (u : ℝ) :
    F1Minus u =
      Real.ordinaryHypergeometricPfaff (3 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
        (-Real.exp (2 * u)) := rfl

/-- First fundamental homogeneous solution `g₁(t) := e^{-φ⁻¹ t} F⁻(t)`. -/
def g1 (t : ℝ) : ℝ :=
  Real.exp (-phiGold⁻¹ * t) * FMinus t

/-- Definitional expansion of `g1`. -/
theorem g1_def : g1 = fun t : ℝ ↦ Real.exp (-phiGold⁻¹ * t) * FMinus t := rfl

/-- Evaluation of `g1`. -/
@[simp, grind =]
theorem g1_apply (t : ℝ) : g1 t = Real.exp (-phiGold⁻¹ * t) * FMinus t := rfl

/-- Second fundamental homogeneous solution `g₂(t) := e^{φ t} F⁺(t)`. -/
def g2 (t : ℝ) : ℝ :=
  Real.exp (phiGold * t) * FPlus t

/-- Definitional expansion of `g2`. -/
theorem g2_def : g2 = fun t : ℝ ↦ Real.exp (phiGold * t) * FPlus t := rfl

/-- Evaluation of `g2`. -/
@[simp, grind =]
theorem g2_apply (t : ℝ) : g2 t = Real.exp (phiGold * t) * FPlus t := rfl

/-- Strict positivity `g₂(0) > 0` (`g₂(0) = F⁺(0) ≥ 2⁻¹/²`). -/
theorem g2_zero_pos : 0 < g2 0 := by
  have hphi : 0 < phiGold := phiGold_pos
  rw [g2_apply, mul_zero, Real.exp_zero, one_mul, FPlus_apply, mul_zero, Real.exp_zero,
    Real.ordinaryHypergeometricPfaff_def]
  have harg : (-1 : ℝ) / (-1 - 1) = 1 / 2 := by norm_num
  rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, harg, ordinaryHypergeometric_eq_tsum]
  have hrad : (1 / 2 : ℝ) ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ (1 / 2)
      (1 / 2 + phiGold - phiGold) (1 / 2 + phiGold)).radius := by
    refine lt_of_lt_of_le ?_
      (TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝔸 := ℝ) (1 / 2)
        (1 / 2 + phiGold - phiGold) (1 / 2 + phiGold))
    simp only [edist_zero_right, Real.eNorm_eq_ofReal_abs]
    norm_num
  have hsumm : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2) (1 / 2 + phiGold - phiGold)
        (1 / 2 + phiGold) n • ((1 / 2 : ℝ) ^ n)) := by
    have hs := (ordinaryHypergeometricSeries ℝ (1 / 2) (1 / 2 + phiGold - phiGold)
      (1 / 2 + phiGold)).summable hrad
    rwa [ordinaryHypergeometricSeries_apply_eq'] at hs
  have h0 : ordinaryHypergeometricCoefficient (1 / 2) (1 / 2 + phiGold - phiGold)
      (1 / 2 + phiGold) 0 • ((1 / 2 : ℝ) ^ 0) = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hterm0 : 1 ≤ ∑' n : ℕ,
      ordinaryHypergeometricCoefficient (1 / 2) (1 / 2 + phiGold - phiGold)
        (1 / 2 + phiGold) n • ((1 / 2 : ℝ) ^ n) := by
    calc (1 : ℝ) = ordinaryHypergeometricCoefficient (1 / 2) (1 / 2 + phiGold - phiGold)
          (1 / 2 + phiGold) 0 • ((1 / 2 : ℝ) ^ 0) := h0.symm
      _ ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient (1 / 2) (1 / 2 + phiGold - phiGold)
          (1 / 2 + phiGold) n • ((1 / 2 : ℝ) ^ n) := by
        refine hsumm.le_tsum 0 fun k _ ↦ ?_
        simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
        have hp1 : 0 < (ascPochhammer ℝ k).eval (1 / 2) := ascPochhammer_pos k (1 / 2) (by norm_num)
        have hp2 : 0 < (ascPochhammer ℝ k).eval (1 / 2 + phiGold - phiGold) :=
          ascPochhammer_pos k (1 / 2 + phiGold - phiGold) (by linarith)
        have hp3 : 0 < (ascPochhammer ℝ k).eval (1 / 2 + phiGold) :=
          ascPochhammer_pos k (1 / 2 + phiGold) (by positivity)
        positivity
  have hpow : 0 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- Homogeneous basis element `f(t) := g₁(t) - (g₁(0) / g₂(0)) g₂(t)` vanishing at `t = 0`. -/
def fFun (t : ℝ) : ℝ :=
  g1 t - (g1 0 / g2 0) * g2 t

/-- Definitional expansion of `fFun`. -/
theorem fFun_def : fFun = fun t : ℝ ↦ g1 t - (g1 0 / g2 0) * g2 t := rfl

/-- Evaluation of `fFun`. -/
@[simp, grind =]
theorem fFun_apply (t : ℝ) : fFun t = g1 t - (g1 0 / g2 0) * g2 t := rfl

/-- Homogeneous solution `g₀(t) := (1 / 2) (g₂(t) / g₂(0))` with `g₀(0) = 1 / 2`. -/
def g0Fun (t : ℝ) : ℝ :=
  (1 / 2) * (g2 t / g2 0)

/-- Definitional expansion of `g0Fun`. -/
theorem g0Fun_def : g0Fun = fun t : ℝ ↦ (1 / 2) * (g2 t / g2 0) := rfl

/-- Evaluation of `g0Fun`. -/
@[simp, grind =]
theorem g0Fun_apply (t : ℝ) : g0Fun t = (1 / 2) * (g2 t / g2 0) := rfl

/-- Explicit Wronskian `𝒲(u) := e^u (2 φ F⁻(u) F₁⁺(u) - F⁺(u) F₁⁻(u))` (`spec: Wronsk`). -/
def wronskianW (u : ℝ) : ℝ :=
  Real.exp u * (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u)

/-- Definitional expansion of `wronskianW`. -/
theorem wronskianW_def :
    wronskianW = fun u : ℝ ↦
      Real.exp u * (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u) := rfl

/-- Evaluation of `wronskianW`. -/
@[simp, grind =]
theorem wronskianW_apply (u : ℝ) :
    wronskianW u = Real.exp u * (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u) := rfl

/-- Variation-of-parameters kernel `v₁(u) := g₂(u) / (𝒲(u) (1 + e^{2u}))`. -/
def v1Fun (u : ℝ) : ℝ :=
  g2 u / (wronskianW u * (1 + Real.exp (2 * u)))

/-- Definitional expansion of `v1Fun`. -/
theorem v1Fun_def : v1Fun = fun u : ℝ ↦ g2 u / (wronskianW u * (1 + Real.exp (2 * u))) := rfl

/-- Evaluation of `v1Fun`. -/
@[simp, grind =]
theorem v1Fun_apply (u : ℝ) : v1Fun u = g2 u / (wronskianW u * (1 + Real.exp (2 * u))) := rfl

/-- Variation-of-parameters kernel `v₂(u) := -g₁(u) / (𝒲(u) (1 + e^{2u}))`. -/
def v2Fun (u : ℝ) : ℝ :=
  -(g1 u / (wronskianW u * (1 + Real.exp (2 * u))))

/-- Definitional expansion of `v2Fun`. -/
theorem v2Fun_def : v2Fun = fun u : ℝ ↦ -(g1 u / (wronskianW u * (1 + Real.exp (2 * u)))) := rfl

/-- Evaluation of `v2Fun`. -/
@[simp, grind =]
theorem v2Fun_apply (u : ℝ) : v2Fun u = -(g1 u / (wronskianW u * (1 + Real.exp (2 * u)))) := rfl

/-- Cumulative variation integral `w₁(t) := ∫₀ᵗ v₁(u) du`. -/
def w1Fun (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, v1Fun u

/-- Definitional expansion of `w1Fun`. -/
theorem w1Fun_def : w1Fun = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, v1Fun u := rfl

/-- Evaluation of `w1Fun`. -/
@[simp, grind =]
theorem w1Fun_apply (t : ℝ) : w1Fun t = ∫ u in (0 : ℝ)..t, v1Fun u := rfl

/-- Cumulative variation integral `w₂(t) := ∫₀ᵗ v₂(u) du`. -/
def w2Fun (t : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..t, v2Fun u

/-- Definitional expansion of `w2Fun`. -/
theorem w2Fun_def : w2Fun = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, v2Fun u := rfl

/-- Evaluation of `w2Fun`. -/
@[simp, grind =]
theorem w2Fun_apply (t : ℝ) : w2Fun t = ∫ u in (0 : ℝ)..t, v2Fun u := rfl

/-- Boundary constant `C₁(R)` enforcing `S_R(R) = 0` from equation (34) (`const: C1R`). -/
def C1Val (R : ℝ) : ℝ :=
  (-2 * FMinus R * FPlus 0 * w1Fun R -
      Real.exp (Real.sqrt 5 * R) * FPlus R * (1 + 2 * FPlus 0 * w2Fun R)) /
    (2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R)

/-- Definitional expansion of `C1Val`. -/
theorem C1Val_def :
    C1Val = fun R : ℝ ↦
      (-2 * FMinus R * FPlus 0 * w1Fun R -
          Real.exp (Real.sqrt 5 * R) * FPlus R * (1 + 2 * FPlus 0 * w2Fun R)) /
        (2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R) := rfl

/-- Optimal Euler–Lagrange solution `S_R(t)` on `[0, R]` extended by `S_R(-t) = 1 - S_R(t)` for
`t < 0` (`eqn: SRT`, `S-funcopt`). -/
def SOpt (R t : ℝ) : ℝ :=
  if 0 ≤ t then
    C1Val R * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t
  else
    1 - (C1Val R * fFun (-t) + g0Fun (-t) + g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t))

/-- Definitional expansion of `SOpt`. -/
theorem SOpt_def (R : ℝ) :
    SOpt R = fun t : ℝ ↦
      if 0 ≤ t then
        C1Val R * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t
      else
        1 - (C1Val R * fFun (-t) + g0Fun (-t) + g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t)) :=
  rfl

/-- Formula for `SOpt R t` when `0 ≤ t`. -/
theorem SOpt_of_nonneg {R t : ℝ} (ht : 0 ≤ t) :
    SOpt R t = C1Val R * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t := by
  simp [SOpt, ht]

/-- Formula for `SOpt R t` when `t < 0`. -/
theorem SOpt_of_neg {R t : ℝ} (ht : t < 0) :
    SOpt R t = 1 - SOpt R (-t) := by
  have hnt : 0 ≤ -t := by linarith
  simp [SOpt, not_le.mpr ht, hnt]

/-- Reflection identity `S_R(t) + S_R(-t) = 1` for all `t : ℝ`. -/
theorem SOpt_add_neg (R t : ℝ) : SOpt R t + SOpt R (-t) = 1 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [SOpt_of_neg hlt]
    ring
  · have hg2 : g2 0 ≠ 0 := g2_zero_pos.ne'
    rw [neg_zero, SOpt_of_nonneg le_rfl, fFun_apply, g0Fun_apply, w1Fun_apply, w2Fun_apply]
    simp only [integral_same, mul_zero, add_zero]
    field_simp [hg2]
    ring
  · have hnt : -t < 0 := by linarith
    rw [SOpt_of_neg hnt, neg_neg]
    ring

/-- Optimal linear-combination function `Q_R(y) := S_R(2 R (y - 1/2))` (`eqn:S`). -/
def QOpt (R y : ℝ) : ℝ :=
  SOpt R (2 * R * (y - 1 / 2))

/-- Definitional expansion of `QOpt`. -/
theorem QOpt_def (R : ℝ) : QOpt R = fun y : ℝ ↦ SOpt R (2 * R * (y - 1 / 2)) := rfl

/-- Evaluation of `QOpt`. -/
@[simp, grind =]
theorem QOpt_apply (R y : ℝ) : QOpt R y = SOpt R (2 * R * (y - 1 / 2)) := rfl

/-- Optimal linear-combination function indexed by mollifier length `θ > 0`:
`Q_θ(y) := Q_{θ⁻¹ √(3/5)}(y)`. -/
def QTheta (θ y : ℝ) : ℝ :=
  QOpt (RFromTheta θ) y

/-- Definitional expansion of `QTheta`. -/
theorem QTheta_def (θ : ℝ) : QTheta θ = fun y : ℝ ↦ QOpt (RFromTheta θ) y := rfl

/-- Evaluation of `QTheta`. -/
@[simp, grind =]
theorem QTheta_apply (θ y : ℝ) : QTheta θ y = QOpt (RFromTheta θ) y := rfl

end Papers.arxiv_2508_11108

end

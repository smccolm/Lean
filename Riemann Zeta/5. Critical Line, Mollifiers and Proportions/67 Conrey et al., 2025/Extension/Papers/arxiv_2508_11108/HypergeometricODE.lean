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

import PaperLib.Analysis.ODE.Wronskian
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Fundamental System, Wronskian, and Euler–Lagrange Boundary-Value Solution

This module formalizes Section 3.1 (*Solving the Euler–Lagrange equation*, L431–482) of
J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`), proving under standard
Lean axioms:

1. **Smoothness and homogeneous ODE**: `FPlus`, `FMinus`, `F1Plus`, `F1Minus`, `g1`, `g2`, `fFun`,
   and `g0Fun` are `C^∞` on `ℝ`, and `g1`, `g2`, `fFun`, `g0Fun` satisfy the homogeneous equation
   `y''(t) + tanh(t) y'(t) - y(t) = 0`.
2. **Contiguous derivative relations and exact Wronskian**: contiguous differentiation formulas for
   `Real.ordinaryHypergeometricPfaff` yield `FPlus'(t) = 2 φ (F1Plus(t) - FPlus(t))` and
   `FMinus'(t) = F1Minus(t) - FMinus(t)`, identifying `wronskianW u` with the differential
   Wronskian `g1 u * deriv g2 u - deriv g1 u * g2 u` and proving Abel's formula
   `wronskianW u = wronskianW 0 / Real.cosh u`, `wronskianW 0 = √5 / 2`, and
   `wronskianW u = √5 / (2 cosh u)`.
3. **Positivity and boundary-determinant nonvanishing**: quantitative series bounds at `t = 0`
   establish `g1 0 < 0`, `75 / 100 < g2 0 < 77 / 100`, `0 < wronskianW 0`, and `0 < deriv g2 0`,
   whence `0 < wronskianW u` for all `u : ℝ`, `0 < g2 t` for all `t ≥ 0`, `fFun R < 0` for all
   `R > 0`, and nonvanishing of the denominator of `C1Val R`.

## Main declarations

* `Papers.«arxiv-2508.11108».contDiff_FPlus`, `Papers.«arxiv-2508.11108».contDiff_FMinus`,
  `Papers.«arxiv-2508.11108».contDiff_F1Plus`, `Papers.«arxiv-2508.11108».contDiff_F1Minus`,
  `Papers.«arxiv-2508.11108».contDiff_g1`, `Papers.«arxiv-2508.11108».contDiff_g2`,
  `Papers.«arxiv-2508.11108».contDiff_fFun`, `Papers.«arxiv-2508.11108».contDiff_g0Fun`,
  `Papers.«arxiv-2508.11108».g1_hasDeriv`, `Papers.«arxiv-2508.11108».g2_hasDeriv`.
* `Papers.«arxiv-2508.11108».g1_homog_ode`, `Papers.«arxiv-2508.11108».g2_homog_ode`,
  `Papers.«arxiv-2508.11108».fFun_homog_ode`, `Papers.«arxiv-2508.11108».g0Fun_homog_ode`.
* `Papers.«arxiv-2508.11108».deriv_FPlus`, `Papers.«arxiv-2508.11108».deriv_FMinus`,
  `Papers.«arxiv-2508.11108».deriv_g1`, `Papers.«arxiv-2508.11108».deriv_g2`,
  `Papers.«arxiv-2508.11108».wronskianW_eq_scalarWronskian`,
  `Papers.«arxiv-2508.11108».wronskianW_eq_div_cosh`,
  `Papers.«arxiv-2508.11108».wronskianW_zero_eq`,
  `Papers.«arxiv-2508.11108».wronskianW_eq_sqrt5_div_two_cosh`,
  `Papers.«arxiv-2508.11108».contDiff_wronskianW`.
* `Papers.«arxiv-2508.11108».g1_zero_neg`, `Papers.«arxiv-2508.11108».g2_zero_bounds`,
  `Papers.«arxiv-2508.11108».wronskianW_zero_pos`, `Papers.«arxiv-2508.11108».wronskianW_pos`,
  `Papers.«arxiv-2508.11108».wronskianW_ne_zero`, `Papers.«arxiv-2508.11108».deriv_g2_zero_pos`,
  `Papers.«arxiv-2508.11108».g2_pos_of_nonneg`, `Papers.«arxiv-2508.11108».fFun_R_neg`,
  `Papers.«arxiv-2508.11108».C1Val_denom_ne_zero`.

## Source correspondence

* `1_Latest_9_Aug.tex` (Section 3.1, L431–482):
  - `\label{const: C1R}` (L468–471): `C1Val_denom_ne_zero`, `fFun_R_neg`.
  - `\label{spec: Wronsk}` (L473–475): `wronskianW_eq_scalarWronskian`,
    `wronskianW_eq_div_cosh`, `wronskianW_zero_eq`, `wronskianW_eq_sqrt5_div_two_cosh`,
    `wronskianW_pos`.
  - Homogeneous ODE & fundamental system (L478–480): `g1_homog_ode`, `g2_homog_ode`.

-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Real Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. Parameter Bounds and Smoothness of Hypergeometric Components -/

private lemma differentiable_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Differentiable ℝ f :=
  hf.differentiable (by decide)

private lemma contDiff_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : ContDiff ℝ 1 (deriv f) :=
  (hf.of_le le_top : ContDiff ℝ (1 + 1) f).deriv'

private lemma differentiable_deriv_of_top {f : ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) :
    Differentiable ℝ (deriv f) :=
  (contDiff_deriv_of_top hf).differentiable (by decide)

private lemma neg_exp_two_mul_lt_half (t : ℝ) : -Real.exp (2 * t) < 1 / 2 := by
  linarith [Real.exp_pos (2 * t)]

private lemma phiGold_lt_two : phiGold < 2 := by
  have hsq : phiGold ^ 2 = phiGold + 1 := phiGold_sq
  have hp : 0 < phiGold := phiGold_pos
  nlinarith

private lemma phiGold_inv_lt_one : phiGold⁻¹ < 1 := by
  rw [phiGold_inv_eq_sub_one]; linarith [phiGold_lt_two]

private lemma phiGold_inv_ne_half : phiGold⁻¹ ≠ 1 / 2 := by
  intro h; have h1 := mul_inv_cancel₀ phiGold_pos.ne'; rw [h] at h1; linarith [phiGold_lt_two]

private lemma half_add_phiGold_add_nat_ne_zero (n : ℕ) : (1 / 2 + phiGold) + n ≠ 0 := by
  have hp : 0 < phiGold := phiGold_pos; positivity

private lemma half_sub_phiGold_inv_add_nat_ne_zero (n : ℕ) : (1 / 2 - phiGold⁻¹) + n ≠ 0 := by
  cases n with
  | zero => simp only [Nat.cast_zero, add_zero, sub_ne_zero]; exact Ne.symm phiGold_inv_ne_half
  | succ m =>
    have h1 := phiGold_inv_lt_one; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith

private lemma contDiff_pfaff_neg_exp (a b c : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))) := by
  rw [← contDiffOn_univ]
  exact (Real.contDiffOn_ordinaryHypergeometricPfaff a b c (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).exp).neg.contDiffOn) fun t _ ↦ neg_exp_two_mul_lt_half t

/-- `FPlus` is `C^∞` on `ℝ`. -/
theorem contDiff_FPlus : ContDiff ℝ ⊤ FPlus := by
  rw [show FPlus = fun t ↦ Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold)
    (-Real.exp (2 * t)) from funext FPlus_apply]
  exact contDiff_pfaff_neg_exp _ _ _

/-- `FMinus` is `C^∞` on `ℝ`. -/
theorem contDiff_FMinus : ContDiff ℝ ⊤ FMinus := by
  rw [show FMinus = fun t ↦ Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹)
    (1 / 2 - phiGold⁻¹) (-Real.exp (2 * t)) from funext FMinus_apply]
  exact contDiff_pfaff_neg_exp _ _ _

/-- `F1Plus` is `C^∞` on `ℝ`. -/
theorem contDiff_F1Plus : ContDiff ℝ ⊤ F1Plus := by
  rw [show F1Plus = fun t ↦ Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGold) (1 / 2 + phiGold)
    (-Real.exp (2 * t)) from funext F1Plus_apply]
  exact contDiff_pfaff_neg_exp _ _ _

/-- `F1Minus` is `C^∞` on `ℝ`. -/
theorem contDiff_F1Minus : ContDiff ℝ ⊤ F1Minus := by
  rw [show F1Minus = fun t ↦ Real.ordinaryHypergeometricPfaff (3 / 2) (-phiGold⁻¹)
    (1 / 2 - phiGold⁻¹) (-Real.exp (2 * t)) from funext F1Minus_apply]
  exact contDiff_pfaff_neg_exp _ _ _

/-- `g1` is `C^∞` on `ℝ`. -/
theorem contDiff_g1 : ContDiff ℝ ⊤ g1 := by
  rw [show g1 = fun t ↦ Real.exp (-phiGold⁻¹ * t) * FMinus t from funext g1_apply]
  exact ((contDiff_const.mul contDiff_id).exp).mul contDiff_FMinus

/-- `g2` is `C^∞` on `ℝ`. -/
theorem contDiff_g2 : ContDiff ℝ ⊤ g2 := by
  rw [show g2 = fun t ↦ Real.exp (phiGold * t) * FPlus t from funext g2_apply]
  exact ((contDiff_const.mul contDiff_id).exp).mul contDiff_FPlus

/-- `fFun` is `C^∞` on `ℝ`. -/
theorem contDiff_fFun : ContDiff ℝ ⊤ fFun := by
  rw [show fFun = fun t ↦ g1 t - (g1 0 / g2 0) * g2 t from funext fFun_apply]
  exact contDiff_g1.sub (contDiff_const.mul contDiff_g2)

/-- `g0Fun` is `C^∞` on `ℝ`. -/
theorem contDiff_g0Fun : ContDiff ℝ ⊤ g0Fun := by
  rw [show g0Fun = fun t ↦ (1 / 2) * (g2 t / g2 0) from funext g0Fun_apply]
  exact contDiff_const.mul (contDiff_g2.div_const _)

/-- First and second derivative differentiability of `g1` at every `t : ℝ`. -/
theorem g1_hasDeriv (t : ℝ) :
    HasDerivAt g1 (deriv g1 t) t ∧ HasDerivAt (deriv g1) (deriv (deriv g1) t) t :=
  ⟨(differentiable_of_top contDiff_g1 t).hasDerivAt,
    (differentiable_deriv_of_top contDiff_g1 t).hasDerivAt⟩

/-- First and second derivative differentiability of `g2` at every `t : ℝ`. -/
theorem g2_hasDeriv (t : ℝ) :
    HasDerivAt g2 (deriv g2 t) t ∧ HasDerivAt (deriv g2) (deriv (deriv g2) t) t :=
  ⟨(differentiable_of_top contDiff_g2 t).hasDerivAt,
    (differentiable_deriv_of_top contDiff_g2 t).hasDerivAt⟩

/-! ### 2. Homogeneous ODE `y'' + tanh(t) y' - y = 0` -/

private lemma tanh_eq_neg_one_add_div_one_sub (t : ℝ) :
    Real.tanh t = -(1 + (-Real.exp (2 * t))) / (1 - (-Real.exp (2 * t))) := by
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hden : 1 - (-Real.exp (2 * t)) ≠ 0 := by linarith [Real.exp_pos (2 * t)]
  have h1e : 1 + Real.exp t ^ 2 ≠ 0 := by positivity
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    show 2 * t = t + t by ring, Real.exp_add, Real.exp_neg]
  field_simp [hcosh_ne, hexp_ne, hden, h1e]; ring

private lemma hasDerivAt_pfaff_neg_exp (a b c : ℝ) (hc : ∀ n : ℕ, c + n ≠ 0) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * s)))
      (2 * (-Real.exp (2 * t)) *
        deriv (Real.ordinaryHypergeometricPfaff a b c) (-Real.exp (2 * t))) t := by
  have hz : HasDerivAt (fun s : ℝ ↦ -Real.exp (2 * s)) (2 * (-Real.exp (2 * t))) t :=
    (((Real.hasDerivAt_exp (2 * t)).comp t
      ((hasDerivAt_id t).const_mul (2 : ℝ))).neg).congr_deriv (by ring)
  have hF : HasDerivAt (Real.ordinaryHypergeometricPfaff a b c)
      (deriv (Real.ordinaryHypergeometricPfaff a b c) (-Real.exp (2 * t))) (-Real.exp (2 * t)) := by
    rw [Real.deriv_ordinaryHypergeometricPfaff a b hc (neg_exp_two_mul_lt_half t)]
    exact Real.hasDerivAt_ordinaryHypergeometricPfaff a b hc (neg_exp_two_mul_lt_half t)
  have hcomp : HasDerivAt (fun s : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * s)))
      (deriv (Real.ordinaryHypergeometricPfaff a b c) (-Real.exp (2 * t)) *
        (2 * (-Real.exp (2 * t)))) t :=
    HasDerivAt.comp (h₂ := Real.ordinaryHypergeometricPfaff a b c)
      (h := fun s : ℝ ↦ -Real.exp (2 * s)) t hF hz
  exact hcomp.congr_deriv (by ring)

private lemma exp_mul_pfaff_homog_ode (α : ℝ) (hα : α ^ 2 - α - 1 = 0)
    (hc : ∀ n : ℕ, (1 / 2 + α) + n ≠ 0) (t : ℝ) :
    let y : ℝ → ℝ := fun s ↦
      Real.exp (α * s) *
        Real.ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α) (-Real.exp (2 * s))
    deriv (deriv y) t + Real.tanh t * deriv y t - y t = 0 := by
  intro y
  set F : ℝ → ℝ := Real.ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α)
  set F' : ℝ → ℝ := deriv F
  set F'' : ℝ → ℝ := deriv F'
  have hc1 : ∀ n : ℕ, ((1 / 2 + α) + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hF'_hasDeriv : ∀ z < (1 / 2 : ℝ), HasDerivAt F' (F'' z) z := by
    intro z hz
    have hnhd : F' =ᶠ[𝓝 z] fun w ↦ (1 / 2) * α / (1 / 2 + α) *
        Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (α + 1) ((1 / 2 + α) + 1) w := by
      filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
      exact Real.deriv_ordinaryHypergeometricPfaff (1 / 2) α hc hw
    have hd := ((Real.hasDerivAt_ordinaryHypergeometricPfaff (1 / 2 + 1) (α + 1) hc1
      hz).const_mul ((1 / 2) * α / (1 / 2 + α))).congr_of_eventuallyEq hnhd
    simpa only [F'', hd.deriv] using hd
  have hy1 : ∀ s : ℝ, HasDerivAt y
      (Real.exp (α * s) * (α * F (-Real.exp (2 * s)) +
        2 * (-Real.exp (2 * s)) * F' (-Real.exp (2 * s)))) s := fun s ↦
    (((Real.hasDerivAt_exp (α * s)).comp s ((hasDerivAt_id s).const_mul α)).mul
      (hasDerivAt_pfaff_neg_exp (1 / 2) α (1 / 2 + α) hc s)).congr_deriv
      (by dsimp [F, F']; ring)
  have hy1_eq : deriv y = fun s : ℝ ↦
      Real.exp (α * s) * (α * F (-Real.exp (2 * s)) +
        2 * (-Real.exp (2 * s)) * F' (-Real.exp (2 * s))) :=
    funext fun s ↦ (hy1 s).deriv
  have hy2 : HasDerivAt (deriv y)
      (Real.exp (α * t) * (4 * (-Real.exp (2 * t)) ^ 2 * F'' (-Real.exp (2 * t)) +
        4 * (α + 1) * (-Real.exp (2 * t)) * F' (-Real.exp (2 * t)) +
        α ^ 2 * F (-Real.exp (2 * t)))) t := by
    rw [hy1_eq]
    have he := (Real.hasDerivAt_exp (α * t)).comp t ((hasDerivAt_id t).const_mul α)
    have hf0 := hasDerivAt_pfaff_neg_exp (1 / 2) α (1 / 2 + α) hc t
    have hz := ((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul (2 : ℝ))).neg
    have hf1 := (hF'_hasDeriv (-Real.exp (2 * t)) (neg_exp_two_mul_lt_half t)).comp t hz
    exact (he.mul ((hf0.const_mul α).add ((hz.const_mul 2).mul hf1))).congr_deriv
      (by dsimp [F, F']; ring)
  set z : ℝ := -Real.exp (2 * t)
  have h1z : 1 - z ≠ 0 := by have := Real.exp_pos (2 * t); dsimp only [z]; linarith
  have hode := Real.ordinaryHypergeometricPfaff_ode (1 / 2) α hc (neg_exp_two_mul_lt_half t)
  change z * (1 - z) * F'' z + ((1 / 2 + α) - (1 / 2 + α + 1) * z) * F' z -
    (1 / 2) * α * F z = 0 at hode
  rw [hy2.deriv, hy1_eq, tanh_eq_neg_one_add_div_one_sub t]
  dsimp only [y]
  change Real.exp (α * t) * (4 * z ^ 2 * F'' z + 4 * (α + 1) * z * F' z + α ^ 2 * F z) +
    -(1 + z) / (1 - z) * (Real.exp (α * t) * (α * F z + 2 * z * F' z)) -
    Real.exp (α * t) * F z = 0
  have hkey : (1 - z) * (4 * z ^ 2 * F'' z + 4 * (α + 1) * z * F' z + α ^ 2 * F z) +
      -(1 + z) * (α * F z + 2 * z * F' z) - (1 - z) * F z = 0 := by
    linear_combination 4 * z * hode + (1 - z) * F z * hα
  have hdiv : Real.exp (α * t) * (4 * z ^ 2 * F'' z + 4 * (α + 1) * z * F' z + α ^ 2 * F z) +
      -(1 + z) / (1 - z) * (Real.exp (α * t) * (α * F z + 2 * z * F' z)) -
      Real.exp (α * t) * F z =
      (Real.exp (α * t) / (1 - z)) *
        ((1 - z) * (4 * z ^ 2 * F'' z + 4 * (α + 1) * z * F' z + α ^ 2 * F z) +
          -(1 + z) * (α * F z + 2 * z * F' z) - (1 - z) * F z) := by
    field_simp [h1z]
  rw [hdiv, hkey, mul_zero]

/-- `g1` solves the homogeneous ODE `y'' + tanh(t) y' - y = 0` on `ℝ`. -/
theorem g1_homog_ode (t : ℝ) : deriv (deriv g1) t + Real.tanh t * deriv g1 t - g1 t = 0 := by
  have hα : (-phiGold⁻¹) ^ 2 - (-phiGold⁻¹) - 1 = 0 := by
    rw [phiGold_inv_eq_sub_one]; linear_combination phiGold_sq
  have hc : ∀ n : ℕ, (1 / 2 + -phiGold⁻¹) + n ≠ 0 := by
    simpa [sub_eq_add_neg] using half_sub_phiGold_inv_add_nat_ne_zero
  rw [show g1 = fun s ↦ Real.exp (-phiGold⁻¹ * s) *
    Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 + -phiGold⁻¹)
      (-Real.exp (2 * s)) from funext fun s ↦ by rw [g1_apply, FMinus_apply, sub_eq_add_neg]]
  exact exp_mul_pfaff_homog_ode (-phiGold⁻¹) hα hc t

/-- `g2` solves the homogeneous ODE `y'' + tanh(t) y' - y = 0` on `ℝ`. -/
theorem g2_homog_ode (t : ℝ) : deriv (deriv g2) t + Real.tanh t * deriv g2 t - g2 t = 0 := by
  have hα : phiGold ^ 2 - phiGold - 1 = 0 := by linear_combination phiGold_sq
  rw [show g2 = fun s ↦ Real.exp (phiGold * s) *
    Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold)
      (-Real.exp (2 * s)) from funext fun s ↦ by rw [g2_apply, FPlus_apply]]
  exact exp_mul_pfaff_homog_ode phiGold hα half_add_phiGold_add_nat_ne_zero t

/-- `fFun` solves the homogeneous ODE `y'' + tanh(t) y' - y = 0` on `ℝ`. -/
theorem fFun_homog_ode (t : ℝ) :
    deriv (deriv fFun) t + Real.tanh t * deriv fFun t - fFun t = 0 := by
  set c : ℝ := g1 0 / g2 0
  have hf : fFun = fun s : ℝ ↦ g1 s - c * g2 s := funext fFun_apply
  have hd1 : ∀ s : ℝ, HasDerivAt fFun (deriv g1 s - c * deriv g2 s) s := fun s ↦ by
    rw [hf]; exact (differentiable_of_top contDiff_g1 s).hasDerivAt.sub
      ((differentiable_of_top contDiff_g2 s).hasDerivAt.const_mul c)
  have hd1_eq : deriv fFun = fun s : ℝ ↦ deriv g1 s - c * deriv g2 s :=
    funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv fFun) (deriv (deriv g1) t - c * deriv (deriv g2) t) t := by
    rw [hd1_eq]; exact (differentiable_deriv_of_top contDiff_g1 t).hasDerivAt.sub
      ((differentiable_deriv_of_top contDiff_g2 t).hasDerivAt.const_mul c)
  rw [hd2.deriv, hd1_eq, hf]; dsimp only
  linear_combination g1_homog_ode t - c * g2_homog_ode t

/-- `g0Fun` solves the homogeneous ODE `y'' + tanh(t) y' - y = 0` on `ℝ`. -/
theorem g0Fun_homog_ode (t : ℝ) :
    deriv (deriv g0Fun) t + Real.tanh t * deriv g0Fun t - g0Fun t = 0 := by
  set c : ℝ := (1 / 2) * (g2 0)⁻¹
  have hg0 : g0Fun = fun s : ℝ ↦ c * g2 s := by ext s; rw [g0Fun_apply, div_eq_mul_inv]; ring
  have hd1 : ∀ s : ℝ, HasDerivAt g0Fun (c * deriv g2 s) s := fun s ↦ by
    rw [hg0]; exact (differentiable_of_top contDiff_g2 s).hasDerivAt.const_mul c
  have hd1_eq : deriv g0Fun = fun s : ℝ ↦ c * deriv g2 s := funext fun s ↦ (hd1 s).deriv
  have hd2 : HasDerivAt (deriv g0Fun) (c * deriv (deriv g2) t) t := by
    rw [hd1_eq]; exact (differentiable_deriv_of_top contDiff_g2 t).hasDerivAt.const_mul c
  rw [hd2.deriv, hd1_eq, hg0]; dsimp only
  linear_combination c * g2_homog_ode t

/-! ### 3. Contiguous Derivative Identities and Exact Wronskian -/

private lemma complex_ascPochhammer_succ_left (n : ℕ) (a : ℂ) :
    (ascPochhammer ℂ (n + 1)).eval a = a * (ascPochhammer ℂ n).eval (a + 1) := by
  have h1 : (Polynomial.X + 1 : Polynomial ℂ) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ ℂ) := by simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, h1,
    ascPochhammer_eval_comp]; simp

private lemma complex_contiguous_coeff_b (a b c : ℂ) (n : ℕ) :
    b * (ordinaryHypergeometricCoefficient a (b + 1) c n -
        ordinaryHypergeometricCoefficient a b c n) =
      (n : ℂ) * ordinaryHypergeometricCoefficient a b c n := by
  have hpoch : b * (ascPochhammer ℂ n).eval (b + 1) = (ascPochhammer ℂ n).eval b * (b + n) := by
    rw [← complex_ascPochhammer_succ_left, ascPochhammer_succ_eval]
  simp only [ordinaryHypergeometricCoefficient]
  calc b * ((n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval (b + 1) *
          ((ascPochhammer ℂ n).eval c)⁻¹ -
        (n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a * (ascPochhammer ℂ n).eval b *
          ((ascPochhammer ℂ n).eval c)⁻¹)
      = (n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
          (b * (ascPochhammer ℂ n).eval (b + 1) - b * (ascPochhammer ℂ n).eval b) *
          ((ascPochhammer ℂ n).eval c)⁻¹ := by ring
    _ = (n.factorial : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
          ((ascPochhammer ℂ n).eval b * (b + n) - b * (ascPochhammer ℂ n).eval b) *
          ((ascPochhammer ℂ n).eval c)⁻¹ := by rw [hpoch]
    _ = _ := by ring

private lemma complex_mul_deriv_ordinaryHypergeometric_eq_sub_b (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {w : ℂ} (hw : ‖w‖ < 1) :
    w * deriv (ordinaryHypergeometric a b c) w =
      b * (ordinaryHypergeometric a (b + 1) c w - ordinaryHypergeometric a b c w) := by
  have hc0 : c ≠ 0 := by simpa using hc 0
  rw [deriv_ordinaryHypergeometric a b hc hw]
  have hshift : HasSum
      (fun n : ℕ ↦ (n : ℂ) * ordinaryHypergeometricCoefficient a b c n * w ^ n)
      (w * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) w)) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
    refine (((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hw).mul_left
      (a * b / c)).mul_left w).congr_fun fun m ↦ ?_
    have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
    have hcoeff : ((m + 1 : ℕ) : ℂ) * ordinaryHypergeometricCoefficient a b c (m + 1) =
        a * b / c * ordinaryHypergeometricCoefficient (a + 1) (b + 1) (c + 1) m := by
      simp only [ordinaryHypergeometricCoefficient, complex_ascPochhammer_succ_left,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      rw [mul_inv, mul_inv]; field_simp [hc0, hm1]
    rw [hcoeff, pow_succ]; ring
  have hrhs : HasSum
      (fun n : ℕ ↦ (n : ℂ) * ordinaryHypergeometricCoefficient a b c n * w ^ n)
      (b * (ordinaryHypergeometric a (b + 1) c w - ordinaryHypergeometric a b c w)) := by
    refine (((hasSum_ordinaryHypergeometric a (b + 1) c hw).sub
      (hasSum_ordinaryHypergeometric a b c hw)).mul_left b).congr_fun fun n ↦ ?_
    rw [← sub_mul, ← mul_assoc _ _ (w ^ n), ← complex_contiguous_coeff_b a b c n]
  exact hshift.unique hrhs

private lemma complex_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_b (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ} (hz : z.re < 1 / 2) :
    z * deriv (Complex.ordinaryHypergeometricPfaff a b c) z =
      b * (Complex.ordinaryHypergeometricPfaff a (b + 1) c z -
        Complex.ordinaryHypergeometricPfaff a b c z) := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  have hopen : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hpre : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy r s hr hs hrs ↦ ?_
    simp only [U, Set.mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    by_cases hr0 : r = 0
    · subst hr0; rw [zero_add] at hrs; subst hrs; linarith
    · have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0); nlinarith
  have hL : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ w * deriv (Complex.ordinaryHypergeometricPfaff a b c) w) U :=
    analyticOnNhd_id.mul
      ((Complex.analyticOnNhd_ordinaryHypergeometricPfaff a b c).deriv_of_isOpen hopen)
  have hR : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ b * (Complex.ordinaryHypergeometricPfaff a (b + 1) c w -
        Complex.ordinaryHypergeometricPfaff a b c w)) U :=
    analyticOnNhd_const.mul ((Complex.analyticOnNhd_ordinaryHypergeometricPfaff a (b + 1) c).sub
      (Complex.analyticOnNhd_ordinaryHypergeometricPfaff a b c))
  have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
    Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
  have hev0 : Complex.ordinaryHypergeometricPfaff a b c =ᶠ[𝓝 (0 : ℂ)]
      ordinaryHypergeometric a b c := by
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one a b hc (lt_trans hw (by norm_num))
      ((Complex.re_le_norm w).trans_lt hw)
  have hev1 : Complex.ordinaryHypergeometricPfaff a (b + 1) c =ᶠ[𝓝 (0 : ℂ)]
      ordinaryHypergeometric a (b + 1) c := by
    filter_upwards [hball] with w hw
    rw [Metric.mem_ball, dist_zero_right] at hw
    exact Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one a (b + 1) hc
      (lt_trans hw (by norm_num)) ((Complex.re_le_norm w).trans_lt hw)
  have hev : (fun w : ℂ ↦ w * deriv (Complex.ordinaryHypergeometricPfaff a b c) w) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ b * (Complex.ordinaryHypergeometricPfaff a (b + 1) c w -
        Complex.ordinaryHypergeometricPfaff a b c w) := by
    filter_upwards [hev0, hev0.deriv, hev1, hball] with w hw0 hwd hw1 hwb
    rw [Metric.mem_ball, dist_zero_right] at hwb
    rw [hwd, hw0, hw1,
      complex_mul_deriv_ordinaryHypergeometric_eq_sub_b a b hc (lt_trans hwb (by norm_num))]
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hL hR hpre
    (by simp [U] : (0 : ℂ) ∈ U) hev hz

private lemma real_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_b (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ} (hz : z < 1 / 2) :
    z * deriv (Real.ordinaryHypergeometricPfaff a b c) z =
      b * (Real.ordinaryHypergeometricPfaff a (b + 1) c z -
        Real.ordinaryHypergeometricPfaff a b c z) := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hzC : (Complex.ofReal z).re < 1 / 2 := by simpa using hz
  have hC := complex_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_b (a : ℂ) (b : ℂ) hcC hzC
  have hdR : Complex.ofReal (deriv (Real.ordinaryHypergeometricPfaff a b c) z) =
      deriv (Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ)) (z : ℂ) := by
    rw [Real.deriv_ordinaryHypergeometricPfaff a b hc hz,
      Complex.deriv_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) hcC hzC]
    have h1 := Real.ordinaryHypergeometricPfaff_ofReal (a + 1) (b + 1) (c + 1) hz
    push_cast at h1 ⊢; rw [h1]
  have h0 := Real.ordinaryHypergeometricPfaff_ofReal a b c hz
  have h1 : Complex.ordinaryHypergeometricPfaff (a : ℂ) ((b : ℂ) + 1) (c : ℂ) (z : ℂ) =
      Complex.ofReal (Real.ordinaryHypergeometricPfaff a (b + 1) c z) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using
      Real.ordinaryHypergeometricPfaff_ofReal a (b + 1) c hz
  rw [← hdR, h0, h1] at hC
  exact Complex.ofReal_injective (by simpa only [Complex.ofReal_mul, Complex.ofReal_sub] using hC)

private lemma real_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_a (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℝ} (hz : z < 1 / 2) :
    z * deriv (Real.ordinaryHypergeometricPfaff a b c) z =
      a * (Real.ordinaryHypergeometricPfaff (a + 1) b c z -
        Real.ordinaryHypergeometricPfaff a b c z) := by
  have hnhd : Real.ordinaryHypergeometricPfaff a b c =ᶠ[𝓝 z]
      Real.ordinaryHypergeometricPfaff b a c := by
    filter_upwards [isOpen_Iio.mem_nhds hz] with w hw
    exact Real.ordinaryHypergeometricPfaff_symm a b hc hw
  rw [hnhd.deriv_eq, real_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_b b a hc hz,
    Real.ordinaryHypergeometricPfaff_symm (a + 1) b hc hz,
    Real.ordinaryHypergeometricPfaff_symm a b hc hz]

/-- Derivative identity `F⁺'(t) = 2 φ (F₁⁺(t) - F⁺(t))`. -/
theorem deriv_FPlus (t : ℝ) : deriv FPlus t = 2 * phiGold * (F1Plus t - FPlus t) := by
  rw [show FPlus = fun s ↦ Real.ordinaryHypergeometricPfaff (1 / 2) phiGold (1 / 2 + phiGold)
    (-Real.exp (2 * s)) from funext FPlus_apply,
    (hasDerivAt_pfaff_neg_exp (1 / 2) phiGold (1 / 2 + phiGold)
      half_add_phiGold_add_nat_ne_zero t).deriv]
  have hcont := real_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_b (1 / 2) phiGold
    half_add_phiGold_add_nat_ne_zero (neg_exp_two_mul_lt_half t)
  rw [show phiGold + 1 = 1 + phiGold by ring, ← F1Plus_apply t, ← FPlus_apply t] at hcont
  dsimp only; rw [← FPlus_apply t]; linear_combination 2 * hcont

/-- Derivative identity `F⁻'(t) = F₁⁻(t) - F⁻(t)`. -/
theorem deriv_FMinus (t : ℝ) : deriv FMinus t = F1Minus t - FMinus t := by
  rw [show FMinus = fun s ↦ Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹)
    (1 / 2 - phiGold⁻¹) (-Real.exp (2 * s)) from funext FMinus_apply,
    (hasDerivAt_pfaff_neg_exp (1 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
      half_sub_phiGold_inv_add_nat_ne_zero t).deriv]
  have hcont := real_mul_deriv_ordinaryHypergeometricPfaff_eq_sub_a (1 / 2) (-phiGold⁻¹)
    half_sub_phiGold_inv_add_nat_ne_zero (neg_exp_two_mul_lt_half t)
  rw [show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num, ← F1Minus_apply t, ← FMinus_apply t] at hcont
  dsimp only; rw [← FMinus_apply t]; linear_combination 2 * hcont

/-- Derivative formula for `g1`. -/
theorem deriv_g1 (t : ℝ) :
    deriv g1 t = -phiGold⁻¹ * g1 t + Real.exp (-phiGold⁻¹ * t) * (F1Minus t - FMinus t) := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-phiGold⁻¹ * s))
      (-phiGold⁻¹ * Real.exp (-phiGold⁻¹ * t)) t :=
    ((Real.hasDerivAt_exp (-phiGold⁻¹ * t)).comp t
      ((hasDerivAt_id t).const_mul (-phiGold⁻¹))).congr_deriv (by ring)
  have hf : HasDerivAt FMinus (F1Minus t - FMinus t) t := by
    rw [← deriv_FMinus t]; exact (differentiable_of_top contDiff_FMinus t).hasDerivAt
  have hprod := he.mul hf
  rw [show g1 = (fun s ↦ Real.exp (-phiGold⁻¹ * s)) * FMinus from funext g1_apply,
    hprod.deriv, Pi.mul_apply]; ring

/-- Derivative formula for `g2`. -/
theorem deriv_g2 (t : ℝ) :
    deriv g2 t =
      phiGold * g2 t + Real.exp (phiGold * t) * (2 * phiGold * (F1Plus t - FPlus t)) := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (phiGold * s))
      (phiGold * Real.exp (phiGold * t)) t :=
    ((Real.hasDerivAt_exp (phiGold * t)).comp t
      ((hasDerivAt_id t).const_mul phiGold)).congr_deriv (by ring)
  have hf : HasDerivAt FPlus (2 * phiGold * (F1Plus t - FPlus t)) t := by
    rw [← deriv_FPlus t]; exact (differentiable_of_top contDiff_FPlus t).hasDerivAt
  have hprod := he.mul hf
  rw [show g2 = (fun s ↦ Real.exp (phiGold * s)) * FPlus from funext g2_apply,
    hprod.deriv, Pi.mul_apply]; ring

/-- Exact identification of `wronskianW u` with the differential Wronskian of `(g1, g2)`
(`spec: Wronsk`). -/
theorem wronskianW_eq_scalarWronskian (u : ℝ) :
    wronskianW u = g1 u * deriv g2 u - deriv g1 u * g2 u := by
  have hexp : Real.exp (-phiGold⁻¹ * u) * Real.exp (phiGold * u) = Real.exp u := by
    rw [← Real.exp_add, show -phiGold⁻¹ * u + phiGold * u = (phiGold - phiGold⁻¹) * u by ring,
      phiGold_sub_inv, one_mul]
  have hphi : -phiGold + phiGold⁻¹ + 1 = 0 := by linear_combination phiGold_inv_eq_sub_one
  rw [wronskianW_apply, deriv_g1, deriv_g2, g1_apply, g2_apply]
  calc Real.exp u * (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u)
      = (Real.exp (-phiGold⁻¹ * u) * Real.exp (phiGold * u)) *
          (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u +
            FMinus u * FPlus u * (-phiGold + phiGold⁻¹ + 1)) := by rw [hexp, hphi]; ring
    _ = _ := by ring

/-- Abel's identity `𝒲(u) = 𝒲(0) / cosh(u)` for all `u : ℝ`. -/
theorem wronskianW_eq_div_cosh (u : ℝ) : wronskianW u = wronskianW 0 / Real.cosh u := by
  have hg1_d : Differentiable ℝ g1 := differentiable_of_top contDiff_g1
  have hg2_d : Differentiable ℝ g2 := differentiable_of_top contDiff_g2
  have hg1'_d : Differentiable ℝ (deriv g1) := differentiable_deriv_of_top contDiff_g1
  have hg2'_d : Differentiable ℝ (deriv g2) := differentiable_deriv_of_top contDiff_g2
  have hcont_tanh : Continuous Real.tanh := by
    rw [show Real.tanh = fun x ↦ -(1 + (-Real.exp (2 * x))) / (1 - (-Real.exp (2 * x))) from
      funext tanh_eq_neg_one_add_div_one_sub]
    have hexp : Continuous fun x : ℝ ↦ Real.exp (2 * x) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact ((continuous_const.add hexp.neg).neg).div (continuous_const.sub hexp.neg)
      fun x ↦ by linarith [Real.exp_pos (2 * x)]
  have habel := TauCeti.scalarWronskian_eq_exp_neg_integral_mul ordConnected_univ
    (p := fun _ : ℝ ↦ (1 : ℝ)) (r := Real.tanh) (q := fun _ : ℝ ↦ (-1 : ℝ))
    (u := g1) (u₁ := deriv g1) (v := g2) (v₁ := deriv g2)
    (fun _ _ ↦ one_ne_zero)
    (by simpa only [div_one] using hcont_tanh.continuousOn)
    (fun t _ ↦ by simpa only [div_one] using (hg1_d t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ (hg1'_d t).hasDerivAt.hasDerivWithinAt.congr_deriv
      (by linear_combination g1_homog_ode t))
    (fun t _ ↦ by simpa only [div_one] using (hg2_d t).hasDerivAt.hasDerivWithinAt)
    (fun t _ ↦ (hg2'_d t).hasDerivAt.hasDerivWithinAt.congr_deriv
      (by linear_combination g2_homog_ode t))
    (mem_univ (0 : ℝ)) (mem_univ u)
  simp only [TauCeti.scalarWronskian_apply, div_one] at habel
  have hint : ∫ s in (0 : ℝ)..u, Real.tanh s = Real.log (Real.cosh u) := by
    have hderiv : ∀ s ∈ uIcc (0 : ℝ) u,
        HasDerivAt (fun r : ℝ ↦ Real.log (Real.cosh r)) (Real.tanh s) s := fun s _ ↦ by
      have hlog := (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
      rwa [← Real.tanh_eq_sinh_div_cosh] at hlog
    rw [integral_eq_sub_of_hasDerivAt hderiv (hcont_tanh.intervalIntegrable 0 u),
      Real.cosh_zero, Real.log_one, sub_zero]
  rw [wronskianW_eq_scalarWronskian u, habel, hint, Real.exp_neg,
    Real.exp_log (Real.cosh_pos u), ← wronskianW_eq_scalarWronskian 0, div_eq_mul_inv, mul_comm]

/-- Exact evaluation `𝒲(0) = √5 / 2` obtained by letting `u → -∞` in
`𝒲(u) = 𝒲(0) / cosh(u)`. -/
theorem wronskianW_zero_eq : wronskianW 0 = Real.sqrt 5 / 2 := by
  have h2u : Tendsto (fun u : ℝ ↦ 2 * u) atBot atBot :=
    tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2)
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (2 * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2u
  have hneg_exp : Tendsto (fun u : ℝ ↦ -Real.exp (2 * u)) atBot (𝓝 0) := by
    simpa only [neg_zero] using hexp.neg
  have hpfaff : ∀ a b c : ℝ,
      Tendsto (fun u : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * u)))
        atBot (𝓝 1) := fun a b c ↦ by
    have hc : ContinuousAt (Real.ordinaryHypergeometricPfaff a b c) 0 :=
      (Real.contDiffOn_ordinaryHypergeometricPfaff a b c (n := ⊤)).continuousOn.continuousAt
        (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [← Real.ordinaryHypergeometricPfaff_zero a b c]
    exact hc.tendsto.comp hneg_exp
  have hFPlus : Tendsto FPlus atBot (𝓝 1) := by
    simpa only [FPlus_def] using hpfaff (1 / 2) phiGold (1 / 2 + phiGold)
  have hFMinus : Tendsto FMinus atBot (𝓝 1) := by
    simpa only [FMinus_def] using hpfaff (1 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
  have hF1Plus : Tendsto F1Plus atBot (𝓝 1) := by
    simpa only [F1Plus_def] using hpfaff (1 / 2) (1 + phiGold) (1 / 2 + phiGold)
  have hF1Minus : Tendsto F1Minus atBot (𝓝 1) := by
    simpa only [F1Minus_def] using hpfaff (3 / 2) (-phiGold⁻¹) (1 / 2 - phiGold⁻¹)
  have hrhs : Tendsto
      (fun u : ℝ ↦ ((Real.exp (2 * u) + 1) / 2) *
        (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u))
      atBot (𝓝 (((0 + 1) / 2) * (2 * phiGold * 1 * 1 - 1 * 1))) :=
    ((hexp.add tendsto_const_nhds).div_const 2).mul
      (((tendsto_const_nhds.mul hFMinus).mul hF1Plus).sub (hFPlus.mul hF1Minus))
  have heq : (fun _ : ℝ ↦ wronskianW 0) =
      fun u : ℝ ↦ ((Real.exp (2 * u) + 1) / 2) *
        (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u) := by
    ext u
    have hw : wronskianW 0 = Real.cosh u * wronskianW u := by
      rw [wronskianW_eq_div_cosh u, mul_div_cancel₀ _ (Real.cosh_pos u).ne']
    rw [hw, wronskianW_apply u, Real.cosh_eq, show 2 * u = u + u by ring, Real.exp_add]
    have hexp_neg : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (Real.exp u + Real.exp (-u)) / 2 *
            (Real.exp u * (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u))
        = ((Real.exp u * Real.exp u + Real.exp (-u) * Real.exp u) / 2) *
            (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u) := by ring
      _ = ((Real.exp u * Real.exp u + 1) / 2) *
            (2 * phiGold * FMinus u * F1Plus u - FPlus u * F1Minus u) := by rw [hexp_neg]
  have hconst : Tendsto (fun _ : ℝ ↦ wronskianW 0) atBot (𝓝 (wronskianW 0)) := tendsto_const_nhds
  rw [heq] at hconst
  have hlim : wronskianW 0 = ((0 + 1) / 2) * (2 * phiGold * 1 * 1 - 1 * 1) :=
    tendsto_nhds_unique hconst hrhs
  rw [hlim, phiGold_def]
  ring

/-- Closed-form Wronskian `𝒲(u) = √5 / (2 cosh(u))` for all `u : ℝ` (`spec: Wronsk`). -/
theorem wronskianW_eq_sqrt5_div_two_cosh (u : ℝ) :
    wronskianW u = Real.sqrt 5 / (2 * Real.cosh u) := by
  rw [wronskianW_eq_div_cosh u, wronskianW_zero_eq, div_div, mul_comm (2 : ℝ) (Real.cosh u)]

/-- `wronskianW` is `C^∞` on `ℝ`. -/
theorem contDiff_wronskianW : ContDiff ℝ ⊤ wronskianW := by
  rw [show wronskianW = fun u ↦ wronskianW 0 / Real.cosh u from funext wronskianW_eq_div_cosh]
  exact contDiff_const.div Real.contDiff_cosh fun u ↦ (Real.cosh_pos u).ne'

/-! ### 4. Positivity of `wronskianW` and Negativity of `fFun R` -/

private lemma geometric_tail_le {f : ℕ → ℝ} (hf : Summable f) (N : ℕ)
    (_hnonneg : ∀ n, N ≤ n → 0 ≤ f n) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n, N ≤ n → f (n + 1) ≤ q * f n) :
    ∑' n : ℕ, f n ≤ (∑ n ∈ Finset.range N, f n) + f N / (1 - q) := by
  have hg : Summable (fun k : ℕ ↦ f (N + k)) := by
    simpa only [Nat.add_comm] using (summable_nat_add_iff N).mpr hf
  have hpow : ∀ k : ℕ, f (N + k) ≤ q ^ k * f N := fun k ↦ by
    induction k with
    | zero => simp
    | succ m ih =>
      calc f (N + (m + 1)) = f ((N + m) + 1) := by ring_nf
        _ ≤ q * f (N + m) := hstep (N + m) (Nat.le_add_right N m)
        _ ≤ q * (q ^ m * f N) := mul_le_mul_of_nonneg_left ih hq0
        _ = q ^ (m + 1) * f N := by rw [pow_succ']; ring
  have htail : ∑' k : ℕ, f (N + k) ≤ f N / (1 - q) := by
    calc ∑' k : ℕ, f (N + k) ≤ ∑' k : ℕ, q ^ k * f N :=
          hg.tsum_le_tsum hpow ((summable_geometric_of_lt_one hq0 hq1).mul_right _)
      _ = (∑' k : ℕ, q ^ k) * f N := tsum_mul_right
      _ = f N / (1 - q) := by rw [tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv, mul_comm]
  rw [← hf.sum_add_tsum_nat_add N]
  simp_rw [Nat.add_comm _ N]; linarith

private lemma geometric_tail_ge_of_nonpos {f : ℕ → ℝ} (hf : Summable f) (N : ℕ)
    (hnonpos : ∀ n, N ≤ n → f n ≤ 0) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hstep : ∀ n, N ≤ n → q * f n ≤ f (n + 1)) :
    (∑ n ∈ Finset.range N, f n) + f N / (1 - q) ≤ ∑' n : ℕ, f n := by
  have h := geometric_tail_le hf.neg N (fun n hn ↦ neg_nonneg.mpr (hnonpos n hn)) hq0 hq1
    (fun n hn ↦ by have := hstep n hn; change -(f (n + 1)) ≤ q * -(f n); linarith)
  simp only [Finset.sum_neg_distrib, tsum_neg, neg_div] at h; linarith

private lemma geometric_tail_ge_of_nonneg {f : ℕ → ℝ} (hf : Summable f) (N : ℕ)
    (hnonneg : ∀ n, N ≤ n → 0 ≤ f n) : ∑ n ∈ Finset.range N, f n ≤ ∑' n : ℕ, f n := by
  have htail : 0 ≤ ∑' k : ℕ, f (N + k) :=
    tsum_nonneg fun k ↦ hnonneg (N + k) (Nat.le_add_right N k)
  rw [← hf.sum_add_tsum_nat_add N]
  simp_rw [Nat.add_comm _ N]; linarith

private lemma geometric_tail_le_of_nonpos {f : ℕ → ℝ} (hf : Summable f) (N : ℕ)
    (hnonpos : ∀ n, N ≤ n → f n ≤ 0) : ∑' n : ℕ, f n ≤ ∑ n ∈ Finset.range N, f n := by
  have h := geometric_tail_ge_of_nonneg hf.neg N (fun n hn ↦ neg_nonneg.mpr (hnonpos n hn))
  simp only [Finset.sum_neg_distrib, tsum_neg] at h; linarith

private lemma summable_hg_half (a b c : ℝ) :
    Summable (fun n : ℕ ↦ ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℝ) ^ n) := by
  simpa only [smul_eq_mul] using
    (hasSum_ordinaryHypergeometric a b c (z := (1 / 2 : ℝ)) (by norm_num)).summable

private lemma hg_half_term_zero (a b c : ℝ) :
    ordinaryHypergeometricCoefficient a b c 0 * (1 / 2 : ℝ) ^ 0 = 1 := by
  simp [ordinaryHypergeometricCoefficient]

private lemma hg_half_term_succ (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) * (1 / 2 : ℝ) ^ (n + 1) =
      ((a + n) * (b + n) / ((c + n) * (n + 1))) * (1 / 2) *
        (ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℝ) ^ n) := by
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcn : c + (n : ℝ) ≠ 0 := hc n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ,
    Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
  rw [mul_inv, mul_inv]; field_simp [hn1, hcn]

private lemma neg_step_bounds {x y a b x_lo x_hi q_lo q_hi : ℝ}
    (hy : y = (a / b) * x) (hx : x ≤ 0) (hx_lo : x_lo < x) (hx_hi : x < x_hi)
    (hq_lo_pos : 0 < q_lo) (hq_lo : q_lo * b < a) (hq_hi : a < q_hi * b) (hb : 0 < b) :
    q_hi * x_lo < y ∧ y < q_lo * x_hi := by
  have h1 : q_lo < a / b := (lt_div_iff₀ hb).mpr hq_lo
  have h2 : a / b < q_hi := (div_lt_iff₀ hb).mpr hq_hi
  rw [hy]; constructor <;> nlinarith

private lemma neg_step_round {x y a b x_lo x_hi q_lo q_hi y_lo y_hi : ℝ}
    (hy : y = (a / b) * x) (hx : x ≤ 0) (hx_lo : x_lo < x) (hx_hi : x < x_hi)
    (hq_lo_pos : 0 < q_lo) (hq_lo : q_lo * b < a) (hq_hi : a < q_hi * b) (hb : 0 < b)
    (hlo : y_lo < q_hi * x_lo) (hhi : q_lo * x_hi < y_hi) :
    y_lo < y ∧ y < y_hi := by
  obtain ⟨h1, h2⟩ := neg_step_bounds hy hx hx_lo hx_hi hq_lo_pos hq_lo hq_hi hb
  exact ⟨lt_trans hlo h1, lt_trans h2 hhi⟩

private lemma sum_range_eight (g : ℕ → ℝ) :
    ∑ n ∈ Finset.range 8, g n = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 := by
  simp [Finset.sum_range_succ, add_assoc]

private lemma hg_half_term_one {a b c : ℝ} (hc0 : c ≠ 0) :
    ordinaryHypergeometricCoefficient a b c 1 * (1 / 2 : ℝ) ^ 1 = a * b / (2 * c) := by
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, ascPochhammer_zero,
    Polynomial.eval_one, Nat.cast_zero, add_zero, one_mul, Nat.factorial_one,
    Nat.cast_one, inv_one, pow_one]
  field_simp [hc0]

private lemma hg_half_nonpos_of_one {a b c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    (hf1 : ordinaryHypergeometricCoefficient a b c 1 * (1 / 2 : ℝ) ^ 1 ≤ 0)
    (ha : ∀ m : ℕ, 0 ≤ a + ((m + 1 : ℕ) : ℝ))
    (hb : ∀ m : ℕ, 0 ≤ b + ((m + 1 : ℕ) : ℝ))
    (hcpos : ∀ m : ℕ, 0 < c + ((m + 1 : ℕ) : ℝ)) :
    ∀ n : ℕ, 1 ≤ n → ordinaryHypergeometricCoefficient a b c n * (1 / 2 : ℝ) ^ n ≤ 0 := by
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction k with
  | zero => simpa using hf1
  | succ m ih =>
    rw [show m + 1 + 1 = (m + 1) + 1 by ring, hg_half_term_succ a b hc]
    have h1 := ha m; have h2 := hb m; have h3 := hcpos m
    have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1 := by positivity
    have hmul : 0 ≤ ((a + ((m + 1 : ℕ) : ℝ)) * (b + ((m + 1 : ℕ) : ℝ)) /
        ((c + ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) + 1))) * (1 / 2) := by positivity
    exact mul_nonpos_of_nonneg_of_nonpos hmul (ih (Nat.succ_pos m))

private lemma sqrt5_bounds : 2236 / 1000 < Real.sqrt 5 ∧ Real.sqrt 5 < 2237 / 1000 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  constructor <;> nlinarith

private lemma sqrt2_bounds : 14142 / 10000 < Real.sqrt 2 ∧ Real.sqrt 2 < 14143 / 10000 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  constructor <;> nlinarith

private lemma phiGold_bounds : 1618 / 1000 < phiGold ∧ phiGold < 16185 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds; rw [phiGold_def]; constructor <;> linarith

private lemma phiGold_inv_bounds : 618 / 1000 < phiGold⁻¹ ∧ phiGold⁻¹ < 6185 / 10000 := by
  obtain ⟨h1, h2⟩ := sqrt5_bounds; rw [phiGold_inv]; constructor <;> linarith

private lemma hg_FPlus_zero_bounds :
    (1069 : ℝ) / 1000 < ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGold) (1 / 2) ∧
      ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGold) (1 / 2) < (1076 : ℝ) / 1000 := by
  let f : ℕ → ℝ := fun n ↦
    ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 + phiGold) n * (1 / 2 : ℝ) ^ n
  have hsum : Summable f := summable_hg_half _ _ _
  have hstep : ∀ n : ℕ, f (n + 1) =
      ((1 / 2 + n) * (1 / 2 + n) / ((1 / 2 + phiGold + n) * (n + 1))) * (1 / 2) * f n :=
    fun n ↦ hg_half_term_succ (1 / 2) (1 / 2) half_add_phiGold_add_nat_ne_zero n
  have hphi_pos : 0 < phiGold := phiGold_pos
  have hnonneg : ∀ n : ℕ, 0 ≤ f n := fun n ↦ by
    induction n with
    | zero => dsimp only [f]; rw [hg_half_term_zero]; norm_num
    | succ m ih =>
      rw [hstep]; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; positivity
  have hratio : ∀ n : ℕ, 3 ≤ n → f (n + 1) ≤ (1 / 2 : ℝ) * f n := fun n _ ↦ by
    rw [hstep]; have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hdiv : (1 / 2 + (n : ℝ)) * (1 / 2 + n) / ((1 / 2 + phiGold + n) * (n + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    have hfn := hnonneg n; nlinarith
  have hf0 : f 0 = 1 := hg_half_term_zero _ _ _
  have hf1 : f 1 = 1 / (8 * (1 / 2 + phiGold)) := by
    dsimp only [f]; rw [hg_half_term_one (by linarith)]; field_simp; norm_num
  have hf2 : f 2 = 9 / (16 * (3 / 2 + phiGold)) * f 1 := by
    have h := hstep 1; change f 2 = _ at h; push_cast at h
    rw [show (1 / 2 : ℝ) + phiGold + 1 = 3 / 2 + phiGold by ring] at h
    rw [h]; field_simp; ring
  have hf3 : f 3 = 25 / (24 * (5 / 2 + phiGold)) * f 2 := by
    have h := hstep 2; change f 3 = _ at h; push_cast at h
    rw [show (1 / 2 : ℝ) + phiGold + 2 = 5 / 2 + phiGold by ring] at h
    rw [h]; field_simp; ring
  obtain ⟨hp1, hp2⟩ := phiGold_bounds
  have hf1_lo : 589 / 10000 < f 1 := by rw [hf1, lt_div_iff₀ (by linarith)]; linarith
  have hf1_hi : f 1 < 591 / 10000 := by rw [hf1, div_lt_iff₀ (by linarith)]; linarith
  have hf2_lo : 106 / 10000 < f 2 := by
    rw [hf2]
    have : 18 / 100 < 9 / (16 * (3 / 2 + phiGold)) := by rw [lt_div_iff₀ (by linarith)]; linarith
    nlinarith
  have hf2_hi : f 2 < 107 / 10000 := by
    rw [hf2]
    have : 9 / (16 * (3 / 2 + phiGold)) < 181 / 1000 := by rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith
  have hf3_hi : f 3 < 28 / 10000 := by
    rw [hf3]
    have : 25 / (24 * (5 / 2 + phiGold)) < 26 / 100 := by rw [div_lt_iff₀ (by linarith)]; linarith
    nlinarith
  have hsum3 : ∑ n ∈ Finset.range 3, f n = f 0 + f 1 + f 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [ordinaryHypergeometric_eq_tsum]; simp_rw [smul_eq_mul]
  change (1069 : ℝ) / 1000 < ∑' n : ℕ, f n ∧ ∑' n : ℕ, f n < (1076 : ℝ) / 1000
  have hlo := geometric_tail_ge_of_nonneg hsum (3 : ℕ) (fun n _ ↦ hnonneg n)
  have hhi := geometric_tail_le hsum (3 : ℕ) (fun n _ ↦ hnonneg n) (q := 1 / 2)
    (by norm_num) (by norm_num) hratio
  rw [hsum3] at hlo hhi; norm_num at hlo hhi; constructor <;> linarith

private lemma hg_F1Plus_zero_bounds :
    (936 : ℝ) / 1000 < ordinaryHypergeometric (1 / 2) (-1 / 2) (1 / 2 + phiGold) (1 / 2) ∧
      ordinaryHypergeometric (1 / 2) (-1 / 2) (1 / 2 + phiGold) (1 / 2) < (938 : ℝ) / 1000 := by
  let f : ℕ → ℝ := fun n ↦
    ordinaryHypergeometricCoefficient (1 / 2) (-1 / 2) (1 / 2 + phiGold) n * (1 / 2 : ℝ) ^ n
  have hsum : Summable f := summable_hg_half _ _ _
  have hstep : ∀ n : ℕ, f (n + 1) =
      ((1 / 2 + n) * (-1 / 2 + n) / ((1 / 2 + phiGold + n) * (n + 1))) * (1 / 2) * f n :=
    fun n ↦ hg_half_term_succ (1 / 2) (-1 / 2) half_add_phiGold_add_nat_ne_zero n
  have hphi_pos : 0 < phiGold := phiGold_pos
  have hf0 : f 0 = 1 := hg_half_term_zero _ _ _
  have hf1 : f 1 = -1 / (8 * (1 / 2 + phiGold)) := by
    dsimp only [f]; rw [hg_half_term_one (by linarith)]; field_simp; norm_num
  have hnonpos : ∀ n : ℕ, 1 ≤ n → f n ≤ 0 :=
    hg_half_nonpos_of_one half_add_phiGold_add_nat_ne_zero
      (by
        change f 1 ≤ 0; rw [hf1]
        exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
      (fun m ↦ by positivity)
      (fun m ↦ by
        have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
        linarith)
      (fun m ↦ by linarith)
  have hratio : ∀ n : ℕ, 3 ≤ n → (1 / 2 : ℝ) * f n ≤ f (n + 1) := fun n hn ↦ by
    rw [hstep]; have hn' : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hdiv : (1 / 2 + (n : ℝ)) * (-1 / 2 + n) / ((1 / 2 + phiGold + n) * (n + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    have hfn := hnonpos n (by omega); nlinarith
  have hf2 : f 2 = 3 / (16 * (3 / 2 + phiGold)) * f 1 := by
    have h := hstep 1; change f 2 = _ at h; push_cast at h
    rw [show (1 / 2 : ℝ) + phiGold + 1 = 3 / 2 + phiGold by ring] at h
    rw [h]; field_simp; ring
  have hf3 : f 3 = 5 / (8 * (5 / 2 + phiGold)) * f 2 := by
    have h := hstep 2; change f 3 = _ at h; push_cast at h
    rw [show (1 / 2 : ℝ) + phiGold + 2 = 5 / 2 + phiGold by ring] at h
    rw [h]; field_simp; ring
  obtain ⟨hp1, hp2⟩ := phiGold_bounds
  have hf1_lo : -591 / 10000 < f 1 := by rw [hf1, lt_div_iff₀ (by linarith)]; linarith
  have hf1_hi : f 1 < -589 / 10000 := by rw [hf1, div_lt_iff₀ (by linarith)]; linarith
  have ⟨hf2_lo, hf2_hi⟩ :=
    neg_step_bounds hf2 (hnonpos 1 le_rfl) hf1_lo hf1_hi (q_lo := 6 / 100) (q_hi := 61 / 1000)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have ⟨hf3_lo, _⟩ :=
    neg_step_bounds hf3 (hnonpos 2 (by omega)) hf2_lo hf2_hi (q_lo := 15 / 100) (q_hi := 16 / 100)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hsum3 : ∑ n ∈ Finset.range 3, f n = f 0 + f 1 + f 2 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [ordinaryHypergeometric_eq_tsum]; simp_rw [smul_eq_mul]
  change (936 : ℝ) / 1000 < ∑' n : ℕ, f n ∧ ∑' n : ℕ, f n < (938 : ℝ) / 1000
  have hlo := geometric_tail_ge_of_nonpos hsum (3 : ℕ) (fun n hn ↦ hnonpos n (by omega))
    (q := 1 / 2) (by norm_num) (by norm_num) hratio
  have hhi := geometric_tail_le_of_nonpos hsum (3 : ℕ) (fun n hn ↦ hnonpos n (by omega))
  rw [hsum3] at hlo hhi; norm_num at hf2_lo hf2_hi hf3_lo hlo hhi; constructor <;> linarith

private lemma hg_half_nonpos_sub_phiGold_inv {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ n : ℕ, 1 ≤ n →
      ordinaryHypergeometricCoefficient a b (1 / 2 - phiGold⁻¹) n * (1 / 2 : ℝ) ^ n ≤ 0 := by
  obtain ⟨hi1, hi2⟩ := phiGold_inv_bounds
  have h1 :
      ordinaryHypergeometricCoefficient a b (1 / 2 - phiGold⁻¹) 1 * (1 / 2 : ℝ) ^ 1 ≤ 0 := by
    rw [hg_half_term_one (by linarith)]
    exact div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  exact hg_half_nonpos_of_one half_sub_phiGold_inv_add_nat_ne_zero h1
    (fun m ↦ by positivity) (fun m ↦ by positivity)
    (fun m ↦ by
      have hm : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
      linarith)

private lemma hg_FMinus_zero_bounds :
    (-175 : ℝ) / 100 < ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) ∧
      ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) < (-109 : ℝ) / 100 := by
  let f : ℕ → ℝ := fun n ↦
    ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) n * (1 / 2 : ℝ) ^ n
  have hsum : Summable f := summable_hg_half _ _ _
  have hstep : ∀ n : ℕ, f (n + 1) =
      ((1 / 2 + n) * (1 / 2 + n) / ((1 / 2 - phiGold⁻¹ + n) * (n + 1))) * (1 / 2) * f n :=
    fun n ↦ hg_half_term_succ (1 / 2) (1 / 2) half_sub_phiGold_inv_add_nat_ne_zero n
  obtain ⟨hi1, hi2⟩ := phiGold_inv_bounds
  have hf0 : f 0 = 1 := hg_half_term_zero _ _ _
  have hf1 : f 1 = 1 / (8 * (1 / 2 - phiGold⁻¹)) := by
    dsimp only [f]; rw [hg_half_term_one (by linarith)]; field_simp; norm_num
  have hnonpos : ∀ n : ℕ, 1 ≤ n → f n ≤ 0 :=
    hg_half_nonpos_sub_phiGold_inv (by norm_num) (by norm_num)
  have hratio : ∀ n : ℕ, 5 ≤ n → (3 / 4 : ℝ) * f n ≤ f (n + 1) := fun n hn ↦ by
    rw [hstep]; have hn' : (5 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hden : 0 < (1 / 2 - phiGold⁻¹ + (n : ℝ)) * (n + 1) := by nlinarith
    have hdiv : (1 / 2 + (n : ℝ)) * (1 / 2 + n) / ((1 / 2 - phiGold⁻¹ + n) * (n + 1)) ≤ 3 / 2 :=
      (div_le_iff₀ hden).mpr (by nlinarith)
    have hfn := hnonpos n (by omega); nlinarith
  have hf2 : f 2 = 9 / (16 * (3 / 2 - phiGold⁻¹)) * f 1 := by
    have h := hstep 1; change f 2 = _ at h; push_cast at h; rw [h]; field_simp; ring
  have hf3 : f 3 = 25 / (24 * (5 / 2 - phiGold⁻¹)) * f 2 := by
    have h := hstep 2; change f 3 = _ at h; push_cast at h; rw [h]; field_simp; ring
  have hf4 : f 4 = 49 / (32 * (7 / 2 - phiGold⁻¹)) * f 3 := by
    have h := hstep 3; change f 4 = _ at h; push_cast at h; rw [h]; field_simp; ring
  have hf5 : f 5 = 81 / (40 * (9 / 2 - phiGold⁻¹)) * f 4 := by
    have h := hstep 4; change f 5 = _ at h; push_cast at h; rw [h]; field_simp; ring
  have hf1_lo : -1064 / 1000 < f 1 := by rw [hf1, lt_div_iff_of_neg (by linarith)]; linarith
  have hf1_hi : f 1 < -1054 / 1000 := by rw [hf1, div_lt_iff_of_neg (by linarith)]; linarith
  have ⟨hf2_lo, hf2_hi⟩ :=
    neg_step_bounds hf2 (hnonpos 1 le_rfl) hf1_lo hf1_hi (q_lo := 637 / 1000) (q_hi := 639 / 1000)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have ⟨hf3_lo, hf3_hi⟩ :=
    neg_step_bounds hf3 (hnonpos 2 (by omega)) hf2_lo hf2_hi
      (q_lo := 553 / 1000) (q_hi := 554 / 1000)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have ⟨hf4_lo, hf4_hi⟩ :=
    neg_step_bounds hf4 (hnonpos 3 (by omega)) hf3_lo hf3_hi
      (q_lo := 531 / 1000) (q_hi := 532 / 1000)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have ⟨hf5_lo, _⟩ :=
    neg_step_bounds hf5 (hnonpos 4 (by omega)) hf4_lo hf4_hi
      (q_lo := 520 / 1000) (q_hi := 522 / 1000)
      (by norm_num) (by linarith) (by linarith) (by linarith)
  have hsum5 : ∑ n ∈ Finset.range 5, f n = f 0 + f 1 + f 2 + f 3 + f 4 := by
    simp [Finset.sum_range_succ, add_assoc]
  rw [ordinaryHypergeometric_eq_tsum]; simp_rw [smul_eq_mul]
  change (-175 : ℝ) / 100 < ∑' n : ℕ, f n ∧ ∑' n : ℕ, f n < (-109 : ℝ) / 100
  have hlo := geometric_tail_ge_of_nonpos hsum (5 : ℕ) (fun n hn ↦ hnonpos n (by omega))
    (q := 3 / 4) (by norm_num) (by norm_num) hratio
  have hhi := geometric_tail_le_of_nonpos hsum (5 : ℕ) (fun n hn ↦ hnonpos n (by omega))
  rw [hsum5] at hlo hhi
  norm_num at hf2_lo hf2_hi hf3_lo hf3_hi hf4_lo hf4_hi hf5_lo hlo hhi
  constructor <;> linarith

private noncomputable def seqF1Minus (n : ℕ) : ℝ :=
  ordinaryHypergeometricCoefficient (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) n * (1 / 2 : ℝ) ^ n

private lemma seqF1Minus_succ (n : ℕ) : seqF1Minus (n + 1) =
    ((3 / 2 + n) * (1 / 2 + n) / ((1 / 2 - phiGold⁻¹ + n) * (n + 1))) * (1 / 2) *
      seqF1Minus n :=
  hg_half_term_succ (3 / 2) (1 / 2) half_sub_phiGold_inv_add_nat_ne_zero n

private lemma seqF1Minus_zero : seqF1Minus 0 = 1 := hg_half_term_zero _ _ _

private lemma seqF1Minus_one : seqF1Minus 1 = 3 / (8 * (1 / 2 - phiGold⁻¹)) := by
  obtain ⟨hi1, hi2⟩ := phiGold_inv_bounds
  dsimp only [seqF1Minus]; rw [hg_half_term_one (by linarith)]; field_simp; norm_num

private lemma seqF1Minus_nonpos : ∀ n : ℕ, 1 ≤ n → seqF1Minus n ≤ 0 :=
  hg_half_nonpos_sub_phiGold_inv (by norm_num) (by norm_num)

private lemma summable_seqF1Minus : Summable seqF1Minus := summable_hg_half _ _ _

private lemma seqF1Minus_apply (n : ℕ) :
    seqF1Minus n =
      ordinaryHypergeometricCoefficient (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) n * (1 / 2 : ℝ) ^ n :=
  rfl

attribute [local irreducible] seqF1Minus

private lemma seqF1Minus_round {k : ℕ} (hk : 1 ≤ k) {a b x_lo x_hi q_lo q_hi y_lo y_hi : ℝ}
    (hy : seqF1Minus (k + 1) = (a / b) * seqF1Minus k) (hx_lo : x_lo < seqF1Minus k)
    (hx_hi : seqF1Minus k < x_hi) (hq_lo_pos : 0 < q_lo) (hq_lo : q_lo * b < a)
    (hq_hi : a < q_hi * b) (hb : 0 < b) (hlo : y_lo < q_hi * x_lo) (hhi : q_lo * x_hi < y_hi) :
    y_lo < seqF1Minus (k + 1) ∧ seqF1Minus (k + 1) < y_hi :=
  neg_step_round hy (seqF1Minus_nonpos k hk)
    hx_lo hx_hi hq_lo_pos hq_lo hq_hi hb hlo hhi

private lemma hg_F1Minus_partial_bounds :
    (-12329 : ℝ) / 1000 < ∑ n ∈ Finset.range 8, seqF1Minus n ∧
      ∑ n ∈ Finset.range 8, seqF1Minus n < (-1210 : ℝ) / 100 ∧
      (-418 : ℝ) / 1000 < seqF1Minus 8 := by
  obtain ⟨hi1, hi2⟩ := phiGold_inv_bounds
  have hf0 : seqF1Minus 0 = 1 := seqF1Minus_zero
  have hf1 : seqF1Minus 1 = 3 / (8 * (1 / 2 - phiGold⁻¹)) := seqF1Minus_one
  have hf2 : seqF1Minus 2 = 15 / (16 * (3 / 2 - phiGold⁻¹)) * seqF1Minus 1 := by
    have h := seqF1Minus_succ 1; push_cast at h; rw [h]; field_simp; ring
  have hf3 : seqF1Minus 3 = 35 / (24 * (5 / 2 - phiGold⁻¹)) * seqF1Minus 2 := by
    have h := seqF1Minus_succ 2; push_cast at h; rw [h]; field_simp; ring
  have hf4 : seqF1Minus 4 = 63 / (32 * (7 / 2 - phiGold⁻¹)) * seqF1Minus 3 := by
    have h := seqF1Minus_succ 3; push_cast at h; rw [h]; field_simp; ring
  have hf5 : seqF1Minus 5 = 99 / (40 * (9 / 2 - phiGold⁻¹)) * seqF1Minus 4 := by
    have h := seqF1Minus_succ 4; push_cast at h; rw [h]; field_simp; ring
  have hf6 : seqF1Minus 6 = 143 / (48 * (11 / 2 - phiGold⁻¹)) * seqF1Minus 5 := by
    have h := seqF1Minus_succ 5; push_cast at h; rw [h]; field_simp; ring
  have hf7 : seqF1Minus 7 = 195 / (56 * (13 / 2 - phiGold⁻¹)) * seqF1Minus 6 := by
    have h := seqF1Minus_succ 6; push_cast at h; rw [h]; field_simp; ring
  have hf1_lo : -3192 / 1000 < seqF1Minus 1 := by
    rw [hf1, lt_div_iff_of_neg (by linarith)]; linarith
  have hf1_hi : seqF1Minus 1 < -3164 / 1000 := by
    rw [hf1, div_lt_iff_of_neg (by linarith)]; linarith
  obtain ⟨hf2_lo, hf2_hi⟩ := seqF1Minus_round le_rfl hf2 hf1_lo hf1_hi (q_lo := 1062 / 1000)
    (q_hi := 1064 / 1000) (y_lo := -3397 / 1000) (y_hi := -3360 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hf3_lo, hf3_hi⟩ := seqF1Minus_round (by omega) hf3 hf2_lo hf2_hi (q_lo := 774 / 1000)
    (q_hi := 776 / 1000) (y_lo := -2637 / 1000) (y_hi := -2600 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hf4_lo, hf4_hi⟩ := seqF1Minus_round (by omega) hf4 hf3_lo hf3_hi (q_lo := 683 / 1000)
    (q_hi := 684 / 1000) (y_lo := -1804 / 1000) (y_hi := -1775 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hf5_lo, hf5_hi⟩ := seqF1Minus_round (by omega) hf5 hf4_lo hf4_hi (q_lo := 637 / 1000)
    (q_hi := 638 / 1000) (y_lo := -1151 / 1000) (y_hi := -1130 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hf6_lo, hf6_hi⟩ := seqF1Minus_round (by omega) hf6 hf5_lo hf5_hi (q_lo := 610 / 1000)
    (q_hi := 611 / 1000) (y_lo := -704 / 1000) (y_hi := -689 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  obtain ⟨hf7_lo, hf7_hi⟩ := seqF1Minus_round (by omega) hf7 hf6_lo hf6_hi (q_lo := 591 / 1000)
    (q_hi := 593 / 1000) (y_lo := -418 / 1000) (y_hi := -407 / 1000)
    (by norm_num) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
  have hf8_ge : seqF1Minus 7 ≤ seqF1Minus 8 := by
    rw [seqF1Minus_succ 7]; push_cast
    have hden : 0 < (1 / 2 - phiGold⁻¹ + 7) * (7 + 1) := by linarith
    have hdiv : (3 / 2 + 7) * (1 / 2 + 7) / ((1 / 2 - phiGold⁻¹ + 7) * (7 + 1)) * (1 / 2) ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hden]; norm_num; linarith
    have hsub : 0 ≤ 1 -
        (3 / 2 + 7) * (1 / 2 + 7) / ((1 / 2 - phiGold⁻¹ + 7) * (7 + 1)) * (1 / 2) := by linarith
    have hprod := mul_nonpos_of_nonneg_of_nonpos hsub (seqF1Minus_nonpos 7 (by omega))
    linarith
  rw [sum_range_eight seqF1Minus]
  exact ⟨by linarith, by linarith, by linarith⟩

private lemma hg_F1Minus_zero_bounds :
    (-1401 : ℝ) / 100 < ordinaryHypergeometric (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) ∧
      ordinaryHypergeometric (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) < (-1210 : ℝ) / 100 := by
  have hsum : Summable seqF1Minus := summable_seqF1Minus
  obtain ⟨hi1, hi2⟩ := phiGold_inv_bounds
  have hnonpos : ∀ n : ℕ, 1 ≤ n → seqF1Minus n ≤ 0 := seqF1Minus_nonpos
  have hratio : ∀ n : ℕ, 8 ≤ n → (3 / 4 : ℝ) * seqF1Minus n ≤ seqF1Minus (n + 1) := fun n hn ↦ by
    rw [seqF1Minus_succ]; have hn' : (8 : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hden : 0 < (1 / 2 - phiGold⁻¹ + (n : ℝ)) * (n + 1) := by nlinarith
    have hdiv : (3 / 2 + (n : ℝ)) * (1 / 2 + n) / ((1 / 2 - phiGold⁻¹ + n) * (n + 1)) ≤ 3 / 2 :=
      (div_le_iff₀ hden).mpr (by nlinarith)
    have hfn := hnonpos n (by omega); nlinarith
  obtain ⟨hs_lo, hs_hi, hf8⟩ := hg_F1Minus_partial_bounds
  rw [ordinaryHypergeometric_eq_tsum]; simp_rw [smul_eq_mul, ← seqF1Minus_apply]
  have hlo := geometric_tail_ge_of_nonpos hsum (8 : ℕ) (fun n hn ↦ hnonpos n (by omega))
    (q := 3 / 4) (by norm_num) (by norm_num) hratio
  have hhi := geometric_tail_le_of_nonpos hsum (8 : ℕ) (fun n hn ↦ hnonpos n (by omega))
  norm_num at hlo hhi; constructor <;> linarith

private lemma two_rpow_neg_half : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
  rw [Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]

private lemma two_rpow_neg_three_halves :
    (2 : ℝ) ^ (-(3 / 2 : ℝ)) = (1 / 2) * (Real.sqrt 2)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = -1 + -(1 / 2 : ℝ) by norm_num,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_neg_one, ← one_div, two_rpow_neg_half]

private lemma FPlus_zero_eq :
    FPlus 0 = (Real.sqrt 2)⁻¹ *
      ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGold) (1 / 2) := by
  rw [FPlus_apply, mul_zero, Real.exp_zero, Real.ordinaryHypergeometricPfaff_def,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, show (-1 : ℝ) / (-1 - 1) = 1 / 2 by norm_num,
    show (1 / 2 + phiGold) - phiGold = 1 / 2 by ring, two_rpow_neg_half]

private lemma F1Plus_zero_eq :
    F1Plus 0 = (Real.sqrt 2)⁻¹ *
      ordinaryHypergeometric (1 / 2) (-1 / 2) (1 / 2 + phiGold) (1 / 2) := by
  rw [F1Plus_apply, mul_zero, Real.exp_zero, Real.ordinaryHypergeometricPfaff_def,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, show (-1 : ℝ) / (-1 - 1) = 1 / 2 by norm_num,
    show (1 / 2 + phiGold) - (1 + phiGold) = -1 / 2 by ring, two_rpow_neg_half]

private lemma FMinus_zero_eq :
    FMinus 0 = (Real.sqrt 2)⁻¹ *
      ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) := by
  rw [FMinus_apply, mul_zero, Real.exp_zero, Real.ordinaryHypergeometricPfaff_def,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, show (-1 : ℝ) / (-1 - 1) = 1 / 2 by norm_num,
    show (1 / 2 - phiGold⁻¹) - (-phiGold⁻¹) = 1 / 2 by ring, two_rpow_neg_half]

private lemma F1Minus_zero_eq :
    F1Minus 0 = (1 / 2) * (Real.sqrt 2)⁻¹ *
      ordinaryHypergeometric (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2) := by
  rw [F1Minus_apply, mul_zero, Real.exp_zero, Real.ordinaryHypergeometricPfaff_def,
    show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, show (-1 : ℝ) / (-1 - 1) = 1 / 2 by norm_num,
    show (1 / 2 - phiGold⁻¹) - (-phiGold⁻¹) = 1 / 2 by ring, two_rpow_neg_three_halves]

/-- Quantitative two-sided bounds `75 / 100 < g₂(0) < 77 / 100`. -/
theorem g2_zero_bounds : 75 / 100 < g2 0 ∧ g2 0 < 77 / 100 := by
  rw [g2_apply, mul_zero, Real.exp_zero, one_mul, FPlus_zero_eq]
  obtain ⟨hs1, hs2⟩ := hg_FPlus_zero_bounds
  obtain ⟨hr1, hr2⟩ := sqrt2_bounds
  have hinv1 : 10000 / 14143 < (Real.sqrt 2)⁻¹ :=
    (lt_inv_comm₀ (by norm_num) (by linarith)).mpr (by linarith)
  have hinv2 : (Real.sqrt 2)⁻¹ < 10000 / 14142 :=
    (inv_lt_comm₀ (by linarith) (by norm_num)).mpr (by linarith)
  constructor <;> nlinarith

/-- Strict negativity `g₁(0) < 0`. -/
theorem g1_zero_neg : g1 0 < 0 := by
  rw [g1_apply, mul_zero, Real.exp_zero, one_mul, FMinus_zero_eq]
  obtain ⟨_, hs2⟩ := hg_FMinus_zero_bounds
  obtain ⟨_, hr2⟩ := sqrt2_bounds
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by linarith)
  nlinarith

/-- Strict positivity `𝒲(0) > 0` (`𝒲(0) > 1 / 2`). -/
theorem wronskianW_zero_pos : 0 < wronskianW 0 := by
  rw [wronskianW_apply, Real.exp_zero, one_mul, FMinus_zero_eq, F1Plus_zero_eq,
    FPlus_zero_eq, F1Minus_zero_eq]
  have hsq2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
  obtain ⟨hp1, hp2⟩ := phiGold_bounds
  obtain ⟨hfp1, hfp2⟩ := hg_FPlus_zero_bounds
  obtain ⟨hf1p1, hf1p2⟩ := hg_F1Plus_zero_bounds
  obtain ⟨hfm1, hfm2⟩ := hg_FMinus_zero_bounds
  obtain ⟨hf1m1, hf1m2⟩ := hg_F1Minus_zero_bounds
  set x1 : ℝ := ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGold) (1 / 2)
  set x2 : ℝ := ordinaryHypergeometric (1 / 2) (-1 / 2) (1 / 2 + phiGold) (1 / 2)
  set x3 : ℝ := ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2)
  set x4 : ℝ := ordinaryHypergeometric (3 / 2) (1 / 2) (1 / 2 - phiGold⁻¹) (1 / 2)
  have hid : 2 * phiGold * ((Real.sqrt 2)⁻¹ * x3) * ((Real.sqrt 2)⁻¹ * x2) -
      ((Real.sqrt 2)⁻¹ * x1) * ((1 / 2) * (Real.sqrt 2)⁻¹ * x4) =
      ((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹) *
        (2 * phiGold * x3 * x2 - (1 / 2) * x1 * x4) := by ring
  rw [hid, hsq2]
  have ha_neg : 2 * phiGold * x3 ≤ 0 := by nlinarith
  have ha : (-567 : ℝ) / 100 < 2 * phiGold * x3 := by nlinarith
  have ht1 : (-532 : ℝ) / 100 < 2 * phiGold * x3 * x2 := by nlinarith
  have hb_neg : -(1 / 2) * x1 ≤ 0 := by linarith
  have hb : (-538 : ℝ) / 1000 < -(1 / 2) * x1 := by linarith
  have ht2 : (646 : ℝ) / 100 < -(1 / 2) * x1 * x4 := by nlinarith
  linarith

/-- Strict positivity `𝒲(u) > 0` for all `u : ℝ`. -/
theorem wronskianW_pos (u : ℝ) : 0 < wronskianW u := by
  rw [wronskianW_eq_div_cosh u]; exact div_pos wronskianW_zero_pos (Real.cosh_pos u)

/-- Nonvanishing `𝒲(u) ≠ 0` for all `u : ℝ`. -/
theorem wronskianW_ne_zero (u : ℝ) : wronskianW u ≠ 0 := (wronskianW_pos u).ne'

/-- Strict positivity `g₂'(0) > 0`. -/
theorem deriv_g2_zero_pos : 0 < deriv g2 0 := by
  rw [deriv_g2 0, g2_apply, mul_zero, Real.exp_zero, one_mul]
  have hid : phiGold * FPlus 0 + 1 * (2 * phiGold * (F1Plus 0 - FPlus 0)) =
      phiGold * (2 * F1Plus 0 - FPlus 0) := by ring
  rw [hid]
  obtain ⟨_, hfp2⟩ := hg_FPlus_zero_bounds
  obtain ⟨hf1p1, _⟩ := hg_F1Plus_zero_bounds
  obtain ⟨_, hr2⟩ := sqrt2_bounds
  have hinv_pos : 0 < (Real.sqrt 2)⁻¹ := inv_pos.mpr (by linarith)
  have hdiff : 0 < 2 * F1Plus 0 - FPlus 0 := by rw [F1Plus_zero_eq, FPlus_zero_eq]; nlinarith
  exact mul_pos phiGold_pos hdiff

/-- Strict positivity `g₂(t) > 0` for all `t ≥ 0`. -/
theorem g2_pos_of_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 < g2 t := by
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ (g2 s ≤ 0 ∨ deriv g2 s ≤ 0)}
  by_contra hnot; push Not at hnot
  have hS_ne : S.Nonempty := ⟨t, ht, Or.inl hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1⟩
  set t₀ : ℝ := sInf S
  have ht₀_nn : 0 ≤ t₀ := le_csInf hS_ne fun _ hs ↦ hs.1
  have hg2_cont : Continuous g2 := contDiff_g2.continuous
  have hg2'_cont : Continuous (deriv g2) := (contDiff_deriv_of_top contDiff_g2).continuous
  have hS_closed : IsClosed S :=
    isClosed_Ici.inter ((isClosed_le hg2_cont continuous_const).union
      (isClosed_le hg2'_cont continuous_const))
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_nn.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0] at ht₀_mem
      rcases ht₀_mem.2 with h1 | h2
      · linarith [g2_zero_pos]
      · linarith [deriv_g2_zero_pos]
    · exact hpos
  have hbefore : ∀ s ∈ Ico (0 : ℝ) t₀, 0 < g2 s ∧ 0 < deriv g2 s := fun s ⟨hs0, hst⟩ ↦ by
    by_contra hbad
    have hsm : s ∈ S := ⟨hs0, by
      by_cases h1 : g2 s ≤ 0
      · exact Or.inl h1
      · push Not at h1; right; by_contra h2; push Not at h2; exact hbad ⟨h1, h2⟩⟩
    exact not_lt.mpr (csInf_le hS_bdd hsm) hst
  have hg2_mono : StrictMonoOn g2 (Icc 0 t₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t₀) hg2_cont.continuousOn fun s hs ↦ by
      rw [interior_Icc] at hs; exact (hbefore s ⟨hs.1.le, hs.2⟩).2
  have hg2_pos_Icc : ∀ s ∈ Icc (0 : ℝ) t₀, 0 < g2 s := fun s ⟨hs0, hst⟩ ↦ by
    rcases hs0.eq_or_lt with rfl | hs_pos
    · exact g2_zero_pos
    · exact lt_trans g2_zero_pos (hg2_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨hs_pos.le, hst⟩ hs_pos)
  let Φ : ℝ → ℝ := fun s ↦ Real.cosh s * deriv g2 s
  have hΦ_deriv : ∀ s : ℝ, HasDerivAt Φ (Real.cosh s * g2 s) s := fun s ↦ by
    refine ((Real.hasDerivAt_cosh s).mul
      ((differentiable_deriv_of_top contDiff_g2 s).hasDerivAt)).congr_deriv ?_
    have hode := g2_homog_ode s
    rw [Real.tanh_eq_sinh_div_cosh] at hode
    have hcosh_ne : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    have hmul : Real.cosh s * (deriv (deriv g2) s +
        Real.sinh s / Real.cosh s * deriv g2 s - g2 s) = 0 := by rw [hode, mul_zero]
    field_simp [hcosh_ne] at hmul; linarith
  have hΦ_mono : StrictMonoOn Φ (Icc 0 t₀) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 t₀)
      (Real.continuous_cosh.mul hg2'_cont).continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hΦ_deriv s).deriv]
        exact mul_pos (Real.cosh_pos s) (hg2_pos_Icc s ⟨hs.1.le, hs.2.le⟩)
  have hΦ0 : 0 < Φ 0 := by dsimp only [Φ]; rw [Real.cosh_zero, one_mul]; exact deriv_g2_zero_pos
  have hg2'_t₀ : 0 < deriv g2 t₀ :=
    pos_of_mul_pos_right (hΦ0.trans (hΦ_mono ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos))
      (Real.cosh_pos t₀).le
  rcases ht₀_mem.2 with h1 | h2
  · linarith [hg2_pos_Icc t₀ ⟨ht₀_pos.le, le_rfl⟩]
  · linarith

/-- Strict negativity `f(R) < 0` for all `R > 0`. -/
theorem fFun_R_neg {R : ℝ} (hR : 0 < R) : fFun R < 0 := by
  let q : ℝ → ℝ := fun t ↦ g1 t / g2 t
  have hq_deriv : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt q (-wronskianW t / (g2 t) ^ 2) t := fun t ht ↦ by
    refine (((differentiable_of_top contDiff_g1 t).hasDerivAt).div
      ((differentiable_of_top contDiff_g2 t).hasDerivAt)
      (g2_pos_of_nonneg ht.1).ne').congr_deriv ?_
    rw [wronskianW_eq_scalarWronskian t]; ring
  have hq_cont : ContinuousOn q (Icc 0 R) :=
    contDiff_g1.continuous.continuousOn.div contDiff_g2.continuous.continuousOn
      fun t ht ↦ (g2_pos_of_nonneg ht.1).ne'
  have hq_anti : StrictAntiOn q (Icc 0 R) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 R) hq_cont fun t ht ↦ by
      rw [interior_Icc] at ht; rw [(hq_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (wronskianW_pos t))
        (sq_pos_of_pos (g2_pos_of_nonneg ht.1.le))
  have hlt : q R < q 0 := hq_anti ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  dsimp only [q] at hlt
  rw [fFun_apply, sub_lt_zero]
  exact (div_lt_iff₀ (g2_pos_of_nonneg hR.le)).mp hlt

/-- Nonvanishing of the denominator of `C₁(R)` (`const: C1R`) for all `R > 0`. -/
theorem C1Val_denom_ne_zero {R : ℝ} (hR : 0 < R) :
    2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R ≠ 0 := by
  have hexp : Real.exp (phiGold * R) =
      Real.exp (-phiGold⁻¹ * R) * Real.exp (Real.sqrt 5 * R) := by
    rw [← Real.exp_add, ← phiGold_add_inv]; ring_nf
  have hg10_eq : g1 0 = FMinus 0 := by rw [g1_apply, mul_zero, Real.exp_zero, one_mul]
  have hg20_eq : g2 0 = FPlus 0 := by rw [g2_apply, mul_zero, Real.exp_zero, one_mul]
  have hg20_pos : 0 < FPlus 0 := by have h := g2_zero_pos; rwa [hg20_eq] at h
  have hf := fFun_R_neg hR
  rw [fFun_apply, hg10_eq, hg20_eq, g1_apply, g2_apply, hexp] at hf
  have hexp_cancel : Real.exp (phiGold⁻¹ * R) * Real.exp (-phiGold⁻¹ * R) = 1 := by
    rw [← Real.exp_add, show phiGold⁻¹ * R + -phiGold⁻¹ * R = 0 by ring, Real.exp_zero]
  have hrel : 2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R =
      2 * FPlus 0 * Real.exp (phiGold⁻¹ * R) *
        (Real.exp (-phiGold⁻¹ * R) * FMinus R -
          FMinus 0 / FPlus 0 *
            (Real.exp (-phiGold⁻¹ * R) * Real.exp (Real.sqrt 5 * R) * FPlus R)) := by
    calc 2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R
        = (2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R) *
            (Real.exp (phiGold⁻¹ * R) * Real.exp (-phiGold⁻¹ * R)) := by rw [hexp_cancel, mul_one]
      _ = 2 * FPlus 0 * Real.exp (phiGold⁻¹ * R) *
            (Real.exp (-phiGold⁻¹ * R) * FMinus R -
              FMinus 0 / FPlus 0 *
                (Real.exp (-phiGold⁻¹ * R) * Real.exp (Real.sqrt 5 * R) * FPlus R)) := by
          field_simp [hg20_pos.ne']
  intro hzero
  rw [hrel, mul_eq_zero] at hzero
  rcases hzero with h1 | h2
  · have hpos : 0 < 2 * FPlus 0 * Real.exp (phiGold⁻¹ * R) :=
      mul_pos (mul_pos (by norm_num) hg20_pos) (Real.exp_pos _)
    linarith
  · linarith

end Papers.arxiv_2508_11108

end

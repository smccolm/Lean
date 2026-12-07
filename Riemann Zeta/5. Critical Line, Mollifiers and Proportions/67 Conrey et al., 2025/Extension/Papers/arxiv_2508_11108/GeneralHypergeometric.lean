module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Brian Conrey, David W. Farmer,
   Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh, "Short mollifiers of the
   Riemann zeta-function", arXiv:2508.11108v2, https://arxiv.org/abs/2508.11108v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Wronskian
public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.Generalization
public import Papers.arxiv_2508_11108.HypergeometricODE

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Generalized Hypergeometric Fundamental System, Non-Degeneracy, and `SOptGen`

This module formalizes the generalized hypergeometric fundamental system, Wronskian evolution,
non-degeneracy properties, and variation-of-parameters Euler–Lagrange solution $S_R(t; c, \beta)$
from Section 7 (*Generalizations and further questions*, L906–938) of J. B. Conrey, D. W. Farmer,
C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh, *Short mollifiers of the Riemann zeta-function*
(`arXiv:2508.11108`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Generalized characteristic exponent and hypergeometric basis**: `phiGen`, `FPlusGen`,
   `FMinusGen`, `F1PlusGen`, `F1MinusGen`, `g1Gen`, `g2Gen`, `wronskianGen`, and specializations at
   $c = -1$.
2. **Homogeneous ODE and exact Wronskian**: `g1Gen_homog_ode`, `g2Gen_homog_ode`,
   `wronskianGen_eq_scalarWronskian`, and Abel's formula `wronskianGen_eq_div_cosh`.
3. **Unconditional non-degeneracy for $c < 1 / 4$**:
   - `g2Gen_pos`: $g_2(t; c) > 0$ for all $t \in \mathbb{R}$ via Pfaff's transformation.
   - `wronskianGen_zero_eq`: $\mathcal{W}(0; c) = \sqrt{1 - 4c} / 2$ via $u \to -\infty$ in Abel's
     identity.
   - `wronskianGen_pos`: $\mathcal{W}(u; c) > 0$ for all $u \in \mathbb{R}$.
   - `fGen_R_neg`: $f(R; c) < 0$ for all $R > 0$ via monotonicity of $g_1(t; c) / g_2(t; c)$.
4. **General variation-of-parameters solution and global optimality**: `SOptGen`,
   `SOptGen_add_neg`, `SOptGen_eq_formula`, `SOptGen_ode_all`, `SOptGen_ode_and_bdry`,
   `SOptGen_neg_one_one_eq_SOpt`, `QOptGen`, `admissibleQGen_QOptGen`, `KGen_on_shell_SOptGen`,
   `KGen_SOptGen_le`, and `section7_generalization_witness`.

## Source correspondence

* `1_Latest_9_Aug.tex` (Section 7, L906–938):
  - Remark 4 (L906): `phiGen_neg_one`, `neg_one_div_phiGen`, `hypergeometricGen_neg_one`,
    `C1Gen_neg_one_one`, `SOptGen_neg_one_one_eq_SOpt`.
  - L910–918: `phiGen`, `g1Gen` (repaired third parameter $1/2 + c/\phi_c$), `g2Gen`, `FPlusGen`,
    `FMinusGen`, `F1PlusGen`, `F1MinusGen`.
  - L920–923: `wronskianGen`, `wronskianGen_eq_scalarWronskian`, `wronskianGen_eq_div_cosh`,
    `wronskianGen_zero_eq`, `wronskianGen_pos`.
  - L926–938 (`\label{eqn: genoptSRt}`): `fGen`, `g0Gen`, `v1Gen`, `v2Gen`, `w1Gen`, `w2Gen`,
    `C1Gen`, `SOptGen`, `SOptGen_ode_and_bdry`, `QOptGen`, `admissibleQGen_QOptGen`,
    `KGen_on_shell_SOptGen`, `KGen_SOptGen_le`.

## Formalization notes

See `Papers/arxiv_2508_11108/Errata.lean` and `Papers/arxiv_2508_11108/README.md`
(`## Formalization Notes`) for the misprinted third hypergeometric parameter in $g_1(t; c)$ at L912.
-/

public section

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter
open scoped Real Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. Generalized Characteristic Exponent and Hypergeometric Basis -/

/-- Generalized characteristic exponent $\phi_c := (1 + \sqrt{1 - 4c}) / 2$ (L910). -/
def phiGen (c : ℝ) : ℝ := (1 + Real.sqrt (1 - 4 * c)) / 2

theorem phiGen_def (c : ℝ) : phiGen c = (1 + Real.sqrt (1 - 4 * c)) / 2 := by
  unfold phiGen; rfl

@[simp, grind =]
theorem phiGen_apply (c : ℝ) : phiGen c = (1 + Real.sqrt (1 - 4 * c)) / 2 := by
  unfold phiGen; rfl

/-- For $c < 1 / 4$, $\phi_c > 1 / 2$. -/
theorem phiGen_gt_half {c : ℝ} (hc : c < 1 / 4) : 1 / 2 < phiGen c := by
  have hpos : 0 < Real.sqrt (1 - 4 * c) := Real.sqrt_pos.mpr (by linarith)
  rw [phiGen_def]
  linarith

/-- For $c < 1 / 4$, $\phi_c > 0$. -/
theorem phiGen_pos {c : ℝ} (hc : c < 1 / 4) : 0 < phiGen c := by
  linarith [phiGen_gt_half hc]

/-- For $c < 1 / 4$, $\phi_c \neq 0$. -/
theorem phiGen_ne_zero {c : ℝ} (hc : c < 1 / 4) : phiGen c ≠ 0 :=
  (phiGen_pos hc).ne'

/-- Quadratic equation $\phi_c^2 - \phi_c + c = 0$ for $c < 1 / 4$. -/
theorem phiGen_sq {c : ℝ} (hc : c < 1 / 4) : phiGen c ^ 2 - phiGen c + c = 0 := by
  have hsq : Real.sqrt (1 - 4 * c) ^ 2 = 1 - 4 * c := Real.sq_sqrt (by linarith)
  rw [phiGen_def]
  nlinarith

/-- Vieta sum identity $\phi_c + c / \phi_c = 1$ for $c < 1 / 4$. -/
theorem phiGen_add_div {c : ℝ} (hc : c < 1 / 4) : phiGen c + c / phiGen c = 1 := by
  have hp := phiGen_ne_zero hc
  have hsq := phiGen_sq hc
  field_simp [hp]
  linarith

/-- Specialization $\phi_{-1} = \phi$ to the golden ratio (Remark 4, L906). -/
theorem phiGen_neg_one : phiGen (-1) = phiGold := by
  rw [phiGen_def, phiGold_def]
  norm_num

/-- Specialization $(-1) / \phi_{-1} = -\phi^{-1}$ (Remark 4, L906). -/
theorem neg_one_div_phiGen : (-1) / phiGen (-1) = -phiGold⁻¹ := by
  rw [phiGen_neg_one]
  ring

/-- Generalized hypergeometric factor $F^+(t; c) := {}_2F_1^{\mathrm{Pf}}(1/2, \phi_c;
1/2 + \phi_c; -e^{2t})$ (L917). -/
def FPlusGen (c t : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) (phiGen c) (1 / 2 + phiGen c) (-Real.exp (2 * t))

theorem FPlusGen_def (c : ℝ) : FPlusGen c = fun t : ℝ ↦
    Real.ordinaryHypergeometricPfaff (1 / 2) (phiGen c) (1 / 2 + phiGen c)
      (-Real.exp (2 * t)) := by
  unfold FPlusGen; rfl

@[simp, grind =]
theorem FPlusGen_apply (c t : ℝ) : FPlusGen c t =
    Real.ordinaryHypergeometricPfaff (1 / 2) (phiGen c) (1 / 2 + phiGen c)
      (-Real.exp (2 * t)) := by
  unfold FPlusGen; rfl

/-- Generalized hypergeometric factor $F^-(t; c) := {}_2F_1^{\mathrm{Pf}}(1/2, c/\phi_c;
1/2 + c/\phi_c; -e^{2t})$ (L917). -/
def FMinusGen (c t : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 + c / phiGen c) (-Real.exp (2 * t))

theorem FMinusGen_def (c : ℝ) : FMinusGen c = fun t : ℝ ↦
    Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
      (-Real.exp (2 * t)) := by
  unfold FMinusGen; rfl

@[simp, grind =]
theorem FMinusGen_apply (c t : ℝ) : FMinusGen c t =
    Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
      (-Real.exp (2 * t)) := by
  unfold FMinusGen; rfl

/-- Shifted hypergeometric factor $F_1^+(u; c) := {}_2F_1^{\mathrm{Pf}}(1/2, 1 + \phi_c;
1/2 + \phi_c; -e^{2u})$ (L918). -/
def F1PlusGen (c u : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGen c) (1 / 2 + phiGen c) (-Real.exp (2 * u))

theorem F1PlusGen_def (c : ℝ) : F1PlusGen c = fun u : ℝ ↦
    Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGen c) (1 / 2 + phiGen c)
      (-Real.exp (2 * u)) := by
  unfold F1PlusGen; rfl

@[simp, grind =]
theorem F1PlusGen_apply (c u : ℝ) : F1PlusGen c u =
    Real.ordinaryHypergeometricPfaff (1 / 2) (1 + phiGen c) (1 / 2 + phiGen c)
      (-Real.exp (2 * u)) := by
  unfold F1PlusGen; rfl

/-- Shifted hypergeometric factor $F_1^-(u; c) := {}_2F_1^{\mathrm{Pf}}(3/2, c/\phi_c;
1/2 + c/\phi_c; -e^{2u})$ (L918). -/
def F1MinusGen (c u : ℝ) : ℝ :=
  Real.ordinaryHypergeometricPfaff (3 / 2) (c / phiGen c) (1 / 2 + c / phiGen c) (-Real.exp (2 * u))

theorem F1MinusGen_def (c : ℝ) : F1MinusGen c = fun u : ℝ ↦
    Real.ordinaryHypergeometricPfaff (3 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
      (-Real.exp (2 * u)) := by
  unfold F1MinusGen; rfl

@[simp, grind =]
theorem F1MinusGen_apply (c u : ℝ) : F1MinusGen c u =
    Real.ordinaryHypergeometricPfaff (3 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
      (-Real.exp (2 * u)) := by
  unfold F1MinusGen; rfl

/-- First fundamental homogeneous solution $g_1(t; c) := e^{(c/\phi_c) t} F^-(t; c)$ (L912, with
repaired third parameter $1/2 + c/\phi_c$ matching $F^-(t; c)$ in L917). -/
def g1Gen (c t : ℝ) : ℝ := Real.exp ((c / phiGen c) * t) * FMinusGen c t

theorem g1Gen_def (c : ℝ) :
    g1Gen c = fun t : ℝ ↦ Real.exp ((c / phiGen c) * t) * FMinusGen c t := by
  unfold g1Gen; rfl

@[simp, grind =]
theorem g1Gen_apply (c t : ℝ) :
    g1Gen c t = Real.exp ((c / phiGen c) * t) * FMinusGen c t := by
  unfold g1Gen; rfl

/-- Second fundamental homogeneous solution $g_2(t; c) := e^{\phi_c t} F^+(t; c)$ (L913). -/
def g2Gen (c t : ℝ) : ℝ := Real.exp (phiGen c * t) * FPlusGen c t

theorem g2Gen_def (c : ℝ) :
    g2Gen c = fun t : ℝ ↦ Real.exp (phiGen c * t) * FPlusGen c t := by
  unfold g2Gen; rfl

@[simp, grind =]
theorem g2Gen_apply (c t : ℝ) :
    g2Gen c t = Real.exp (phiGen c * t) * FPlusGen c t := by
  unfold g2Gen; rfl

/-- Explicit Wronskian $\mathcal{W}(u; c) := e^u (2 \phi_c F^-(u; c) F_1^+(u; c) -
F^+(u; c) F_1^-(u; c))$ (L922). -/
def wronskianGen (c u : ℝ) : ℝ :=
  Real.exp u * (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u)

theorem wronskianGen_def (c : ℝ) : wronskianGen c = fun u : ℝ ↦
    Real.exp u *
      (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u) := by
  unfold wronskianGen; rfl

@[simp, grind =]
theorem wronskianGen_apply (c u : ℝ) : wronskianGen c u =
    Real.exp u *
      (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u) := by
  unfold wronskianGen; rfl

/-- Specialization of `FPlusGen`, `FMinusGen`, `F1PlusGen`, `F1MinusGen`, `g1Gen`, `g2Gen`, and
`wronskianGen` at $c = -1$. -/
theorem hypergeometricGen_neg_one (t : ℝ) :
    FPlusGen (-1) t = FPlus t ∧ FMinusGen (-1) t = FMinus t ∧
      F1PlusGen (-1) t = F1Plus t ∧ F1MinusGen (-1) t = F1Minus t ∧
      g1Gen (-1) t = g1 t ∧ g2Gen (-1) t = g2 t ∧ wronskianGen (-1) t = wronskianW t := by
  have h2 : (-1 : ℝ) / phiGold = -phiGold⁻¹ := by ring
  simp only [FPlusGen_apply, FMinusGen_apply, F1PlusGen_apply, F1MinusGen_apply, g1Gen_apply,
    g2Gen_apply, wronskianGen_apply, FPlus_apply, FMinus_apply, F1Plus_apply, F1Minus_apply,
    g1_apply, g2_apply, wronskianW_apply, phiGen_neg_one, h2]
  exact ⟨trivial, rfl, trivial, rfl, rfl, trivial, rfl⟩

/-! ### 2. Homogeneous ODE and Exact Wronskian Evolution -/

private lemma tanh_eq_exp (t : ℝ) :
    Real.tanh t = (Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t)) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg,
    show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
  field_simp [Real.exp_ne_zero t]
  ring

private lemma continuous_tanh : Continuous Real.tanh := by
  rw [show Real.tanh = fun x ↦ Real.sinh x / Real.cosh x from funext Real.tanh_eq_sinh_div_cosh]
  exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ (Real.cosh_pos x).ne')

section Contiguous

open Polynomial

private lemma complex_pfaff_contiguous_first (a b : ℂ) {γ : ℂ} (hγ : ∀ n : ℕ, γ + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    a * Complex.ordinaryHypergeometricPfaff a b γ z +
      z * deriv (Complex.ordinaryHypergeometricPfaff a b γ) z =
      a * Complex.ordinaryHypergeometricPfaff (a + 1) b γ z := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  have hU_open : IsOpen U := isOpen_lt Complex.continuous_re continuous_const
  have hU_conn : IsPreconnected U := by
    refine Convex.isPreconnected fun x hx y hy u v hu hv huv ↦ ?_
    simp only [U, mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · rw [zero_add] at huv; subst huv; linarith
    · nlinarith
  have hF := Complex.analyticOnNhd_ordinaryHypergeometricPfaff a b γ
  have hL : AnalyticOnNhd ℂ (fun w ↦ a * Complex.ordinaryHypergeometricPfaff a b γ w +
      w * deriv (Complex.ordinaryHypergeometricPfaff a b γ) w) U :=
    (analyticOnNhd_const.mul hF).add (analyticOnNhd_id.mul (hF.deriv_of_isOpen hU_open))
  have hR : AnalyticOnNhd ℂ (fun w ↦ a * Complex.ordinaryHypergeometricPfaff (a + 1) b γ w) U :=
    analyticOnNhd_const.mul (Complex.analyticOnNhd_ordinaryHypergeometricPfaff (a + 1) b γ)
  have hev : (fun w ↦ a * Complex.ordinaryHypergeometricPfaff a b γ w +
      w * deriv (Complex.ordinaryHypergeometricPfaff a b γ) w) =ᶠ[nhds (0 : ℂ)]
      fun w ↦ a * Complex.ordinaryHypergeometricPfaff (a + 1) b γ w := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ nhds (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    have heq0 : Complex.ordinaryHypergeometricPfaff a b γ =ᶠ[nhds (0 : ℂ)]
        ordinaryHypergeometric a b γ := by
      filter_upwards [hball] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one a b hγ
        (lt_trans hw (by norm_num)) ((Complex.re_le_norm w).trans_lt hw)
    filter_upwards [heq0, heq0.deriv, hball] with w hw0 hwd hwb
    rw [Metric.mem_ball, dist_zero_right] at hwb
    have hw1 : ‖w‖ < 1 := lt_trans hwb (by norm_num)
    rw [hw0, hwd, deriv_ordinaryHypergeometric a b hγ hw1,
      Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one (a + 1) b hγ hw1
        ((Complex.re_le_norm w).trans_lt hwb)]
    have hs1 := (hasSum_ordinaryHypergeometric a b γ hw1).mul_left a
    have hs2 : HasSum (fun n : ℕ ↦ (n : ℂ) * ordinaryHypergeometricCoefficient a b γ n * w ^ n)
        (w * (a * b / γ * ordinaryHypergeometric (a + 1) (b + 1) (γ + 1) w)) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.range_one, Finset.sum_singleton, CharP.cast_eq_zero, zero_mul]
      rw [sub_zero]
      have hγ0 : γ ≠ 0 := by simpa using hγ 0
      have hsum := ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (γ + 1) hw1).mul_left
        (a * b / γ)).mul_left w
      refine hsum.congr_fun fun m ↦ ?_
      have hγm : (ascPochhammer ℂ m).eval (γ + 1) ≠ 0 := by
        induction m with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval]
          refine mul_ne_zero ih ?_
          have hk := hγ (k + 1); push_cast at hk; convert hk using 1; ring
      have hm1 : ((m : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hfac : (Nat.factorial m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      have hγm' : (ascPochhammer ℂ m).eval γ ≠ 0 := by
        clear hγm hm1 hfac
        induction m with
        | zero => simp
        | succ k ih =>
          rw [ascPochhammer_succ_eval]
          exact mul_ne_zero ih (hγ k)
      simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one, pow_succ']
      rw [ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
        ascPochhammer_succ_eval, ← ascPochhammer_eval_succ,
        ascPochhammer_succ_eval, ← ascPochhammer_eval_succ]
      field_simp [hm1, hfac, hγ0, hγm, hγm']
    refine (hs1.add hs2).unique ((hasSum_ordinaryHypergeometric (a + 1) b γ hw1).mul_left a
      |>.congr_fun fun n ↦ ?_)
    have hpoch : (a + (n : ℂ)) * (ascPochhammer ℂ n).eval a =
        a * (ascPochhammer ℂ n).eval (a + 1) := by
      have h1 := ascPochhammer_eval_succ n a; linear_combination -h1
    simp only [ordinaryHypergeometricCoefficient]
    calc a * ((Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
          (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval γ)⁻¹ * w ^ n) +
        (n : ℂ) * ((Nat.factorial n : ℂ)⁻¹ * (ascPochhammer ℂ n).eval a *
          (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval γ)⁻¹) * w ^ n
      = ((Nat.factorial n : ℂ)⁻¹ * ((a + (n : ℂ)) * (ascPochhammer ℂ n).eval a) *
          (ascPochhammer ℂ n).eval b * ((ascPochhammer ℂ n).eval γ)⁻¹ * w ^ n) := by ring
      _ = _ := by rw [hpoch]; ring
  exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    hL hR hU_conn (by simp [U] : (0 : ℂ) ∈ U) hev hz

private lemma real_pfaff_contiguous_first (a b : ℝ) {γ x : ℝ} (hγ : ∀ n : ℕ, γ + n ≠ 0)
    (hx : x < 1 / 2) :
    a * Real.ordinaryHypergeometricPfaff a b γ x +
      x * deriv (Real.ordinaryHypergeometricPfaff a b γ) x =
      a * Real.ordinaryHypergeometricPfaff (a + 1) b γ x := by
  have hγC : ∀ n : ℕ, (γ : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hγ n
  have hxC : ((x : ℂ)).re < 1 / 2 := by simpa using hx
  have hC := complex_pfaff_contiguous_first (a : ℂ) (b : ℂ) hγC hxC
  have hd_re : deriv (Real.ordinaryHypergeometricPfaff a b γ) x =
      (deriv (Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (γ : ℂ)) (x : ℂ)).re := by
    have hd1 := ((Complex.analyticOnNhd_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (γ : ℂ) (x : ℂ)
      hxC).differentiableAt).hasDerivAt.comp_ofReal
    have hd2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd1
    have hev : (fun t : ℝ ↦
        (Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (γ : ℂ) (t : ℂ)).re) =ᶠ[nhds x]
        Real.ordinaryHypergeometricPfaff a b γ := by
      filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
      rw [Real.ordinaryHypergeometricPfaff_ofReal a b γ ht, Complex.ofReal_re]
    exact (hd2.congr_of_eventuallyEq hev.symm).deriv
  have h0 := Real.ordinaryHypergeometricPfaff_ofReal a b γ hx
  have h1 := Real.ordinaryHypergeometricPfaff_ofReal (a + 1) b γ hx
  push_cast at h1; rw [h0, h1] at hC
  have hre := congrArg Complex.re hC
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← hd_re] at hre
  exact hre

private lemma real_pfaff_contiguous_second (a b : ℝ) {γ x : ℝ} (hγ : ∀ n : ℕ, γ + n ≠ 0)
    (hx : x < 1 / 2) :
    b * Real.ordinaryHypergeometricPfaff a b γ x +
      x * deriv (Real.ordinaryHypergeometricPfaff a b γ) x =
      b * Real.ordinaryHypergeometricPfaff a (b + 1) γ x := by
  have hev : Real.ordinaryHypergeometricPfaff a b γ =ᶠ[nhds x]
      Real.ordinaryHypergeometricPfaff b a γ := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    exact Real.ordinaryHypergeometricPfaff_symm a b hγ ht
  rw [hev.deriv_eq, Real.ordinaryHypergeometricPfaff_symm a b hγ hx,
    real_pfaff_contiguous_first b a hγ hx, Real.ordinaryHypergeometricPfaff_symm (b + 1) a hγ hx]

end Contiguous

private lemma pfaffBasis_hasDeriv (α : ℝ) (hγ : ∀ n : ℕ, (1 / 2 + α) + n ≠ 0) (t : ℝ) :
    let u : ℝ → ℝ := Real.ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α)
    let F : ℝ → ℝ := fun s ↦ u (-Real.exp (2 * s))
    let h : ℝ → ℝ := fun s ↦ Real.exp (α * s) * F s
    HasDerivAt F (-2 * Real.exp (2 * t) * deriv u (-Real.exp (2 * t))) t ∧
      HasDerivAt (deriv F)
        (-4 * Real.exp (2 * t) * deriv u (-Real.exp (2 * t)) +
          4 * Real.exp (4 * t) * deriv (deriv u) (-Real.exp (2 * t))) t ∧
      HasDerivAt h (Real.exp (α * t) * (α * F t + deriv F t)) t ∧
      HasDerivAt (deriv h)
        (Real.exp (α * t) * (α ^ 2 * F t + 2 * α * deriv F t + deriv (deriv F) t)) t := by
  intro u F h
  have hz_lt : ∀ s : ℝ, -Real.exp (2 * s) < 1 / 2 := fun s ↦ by linarith [Real.exp_pos (2 * s)]
  have hu_cd : ContDiffOn ℝ ⊤ u (Iio (1 / 2 : ℝ)) :=
    Real.contDiffOn_ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α)
  have hu_diff : ∀ z < (1 / 2 : ℝ), DifferentiableAt ℝ u z := fun z hz ↦
    (hu_cd.differentiableOn (by simp) z hz).differentiableAt (isOpen_Iio.mem_nhds hz)
  have hu1_base : ContDiffOn ℝ ⊤
      (Real.ordinaryHypergeometricPfaff (1 / 2 + 1) (α + 1) ((1 / 2 + α) + 1)) (Iio (1 / 2 : ℝ)) :=
    Real.contDiffOn_ordinaryHypergeometricPfaff (1 / 2 + 1) (α + 1) ((1 / 2 + α) + 1)
  have hu1_cd : ContDiffOn ℝ ⊤ (deriv u) (Iio (1 / 2 : ℝ)) :=
    (contDiffOn_const.mul hu1_base).congr
      (fun z hz ↦ Real.deriv_ordinaryHypergeometricPfaff (1 / 2) α hγ hz)
  have hu1_diff : ∀ z < (1 / 2 : ℝ), DifferentiableAt ℝ (deriv u) z := fun z hz ↦
    (hu1_cd.differentiableOn (by simp) z hz).differentiableAt (isOpen_Iio.mem_nhds hz)
  have hz_deriv : ∀ s : ℝ, HasDerivAt (fun r : ℝ ↦ -Real.exp (2 * r)) (-2 * Real.exp (2 * s)) s :=
    fun s ↦ (((hasDerivAt_id s).const_mul 2).exp.neg).congr_deriv (by simp; ring)
  have hF_deriv : ∀ s : ℝ, HasDerivAt F (-2 * Real.exp (2 * s) * deriv u (-Real.exp (2 * s))) s :=
    fun s ↦ show HasDerivAt (u ∘ fun r : ℝ ↦ -Real.exp (2 * r)) _ s from
      ((hu_diff (-Real.exp (2 * s)) (hz_lt s)).hasDerivAt.comp s (hz_deriv s)).congr_deriv (by ring)
  have hF'_eq : deriv F = fun s ↦ -2 * Real.exp (2 * s) * deriv u (-Real.exp (2 * s)) := by
    ext s; exact (hF_deriv s).deriv
  have hF''_deriv : HasDerivAt (deriv F)
      (-4 * Real.exp (2 * t) * deriv u (-Real.exp (2 * t)) +
        4 * Real.exp (4 * t) * deriv (deriv u) (-Real.exp (2 * t))) t := by
    rw [hF'_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (2 * s)) (-4 * Real.exp (2 * t)) t :=
      (((hasDerivAt_id t).const_mul 2).exp.const_mul (-2)).congr_deriv (by simp; ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ deriv u (-Real.exp (2 * s)))
        (-2 * Real.exp (2 * t) * deriv (deriv u) (-Real.exp (2 * t))) t :=
      show HasDerivAt (deriv u ∘ fun r : ℝ ↦ -Real.exp (2 * r)) _ t from
        ((hu1_diff (-Real.exp (2 * t)) (hz_lt t)).hasDerivAt.comp t (hz_deriv t)).congr_deriv
          (by ring)
    have hexp4 : Real.exp (2 * t) * Real.exp (2 * t) = Real.exp (4 * t) := by
      rw [← Real.exp_add]; ring_nf
    exact (h1.mul h2).congr_deriv
      (by linear_combination 4 * deriv (deriv u) (-Real.exp (2 * t)) * hexp4)
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (Real.exp (α * s) * (α * F s + deriv F s)) s := fun s ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * s) * α) s := by
      simpa using ((hasDerivAt_id s).const_mul α).exp
    exact (hexp.mul (hF_deriv s)).congr_deriv (by rw [(hF_deriv s).deriv]; ring)
  have hh'_eq : deriv h = fun s ↦ Real.exp (α * s) * (α * F s + deriv F s) := by
    ext s; exact (hh_deriv s).deriv
  have hh''_deriv : HasDerivAt (deriv h)
      (Real.exp (α * t) * (α ^ 2 * F t + 2 * α * deriv F t + deriv (deriv F) t)) t := by
    rw [hh'_eq]
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (α * r)) (Real.exp (α * t) * α) t := by
      simpa using ((hasDerivAt_id t).const_mul α).exp
    have hlin : HasDerivAt (fun s : ℝ ↦ α * F s + deriv F s)
        (α * deriv F t + deriv (deriv F) t) t :=
      (((hF_deriv t).const_mul α).add hF''_deriv).congr_deriv
        (by rw [hF''_deriv.deriv, (hF_deriv t).deriv])
    exact (hexp.mul hlin).congr_deriv (by rw [(hF_deriv t).deriv]; ring)
  exact ⟨hF_deriv t, hF''_deriv, hh_deriv t, hh''_deriv⟩

private lemma hasDerivAt_self_deriv {f f' : ℝ → ℝ} (hf : ∀ s : ℝ, HasDerivAt f (f' s) s) (t : ℝ) :
    HasDerivAt f (deriv f t) t := by
  have h := hf t
  rwa [h.deriv]

private lemma g1Gen_hasDeriv {c : ℝ} (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (t : ℝ) :
    HasDerivAt (g1Gen c) (deriv (g1Gen c) t) t ∧
      HasDerivAt (deriv (g1Gen c)) (deriv (deriv (g1Gen c)) t) t := by
  refine ⟨hasDerivAt_self_deriv (fun s ↦ (pfaffBasis_hasDeriv (c / phiGen c) hres s).2.2.1) t, ?_⟩
  have h2 : HasDerivAt (deriv (g1Gen c)) _ t := (pfaffBasis_hasDeriv (c / phiGen c) hres t).2.2.2
  rwa [h2.deriv]

private lemma g2Gen_hasDeriv {c : ℝ} (hc : c < 1 / 4) (t : ℝ) :
    HasDerivAt (g2Gen c) (deriv (g2Gen c) t) t ∧
      HasDerivAt (deriv (g2Gen c)) (deriv (deriv (g2Gen c)) t) t := by
  have hres2 : ∀ n : ℕ, (1 / 2 + phiGen c) + n ≠ 0 := fun _ ↦ by
    have hp := phiGen_pos hc
    positivity
  refine ⟨hasDerivAt_self_deriv (fun s ↦ (pfaffBasis_hasDeriv (phiGen c) hres2 s).2.2.1) t, ?_⟩
  have h2 : HasDerivAt (deriv (g2Gen c)) _ t := (pfaffBasis_hasDeriv (phiGen c) hres2 t).2.2.2
  rwa [h2.deriv]

private lemma pfaffBasis_homog_ode {α c : ℝ} (hquad : α ^ 2 - α + c = 0)
    (hγ : ∀ n : ℕ, (1 / 2 + α) + n ≠ 0) (t : ℝ) :
    let h : ℝ → ℝ := fun s ↦ Real.exp (α * s) *
      Real.ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α) (-Real.exp (2 * s))
    deriv (deriv h) t + Real.tanh t * deriv h t + c * h t = 0 := by
  intro h
  set u : ℝ → ℝ := Real.ordinaryHypergeometricPfaff (1 / 2) α (1 / 2 + α)
  set F : ℝ → ℝ := fun s ↦ u (-Real.exp (2 * s))
  have ⟨hF1, hF2, hh1, hh2⟩ := pfaffBasis_hasDeriv α hγ t
  have hx_lt : -Real.exp (2 * t) < 1 / 2 := by linarith [Real.exp_pos (2 * t)]
  have hgauss := Real.ordinaryHypergeometricPfaff_ode (1 / 2) α hγ hx_lt
  have h1exp_ne : 1 + Real.exp (2 * t) ≠ 0 := by positivity
  have hexp4 : Real.exp (4 * t) = Real.exp (2 * t) ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
  have hF_ode : deriv (deriv F) t + (2 * α + Real.tanh t) * deriv F t +
      (2 * α * Real.exp (2 * t) / (1 + Real.exp (2 * t))) * F t = 0 := by
    rw [hF2.deriv, hF1.deriv, hexp4, tanh_eq_exp]
    have hg' : -Real.exp (2 * t) * (1 + Real.exp (2 * t)) *
        deriv (deriv u) (-Real.exp (2 * t)) +
        (1 / 2 + α + (α + 3 / 2) * Real.exp (2 * t)) * deriv u (-Real.exp (2 * t)) -
        (α / 2) * F t = 0 := by dsimp only [F]; convert hgauss using 1; ring
    calc (-4 * Real.exp (2 * t) * deriv u (-Real.exp (2 * t)) +
          4 * Real.exp (2 * t) ^ 2 * deriv (deriv u) (-Real.exp (2 * t))) +
        (2 * α + (Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t))) *
          (-2 * Real.exp (2 * t) * deriv u (-Real.exp (2 * t))) +
        2 * α * Real.exp (2 * t) / (1 + Real.exp (2 * t)) * F t
      = (-4 * Real.exp (2 * t) / (1 + Real.exp (2 * t))) *
          (-Real.exp (2 * t) * (1 + Real.exp (2 * t)) * deriv (deriv u) (-Real.exp (2 * t)) +
            (1 / 2 + α + (α + 3 / 2) * Real.exp (2 * t)) * deriv u (-Real.exp (2 * t)) -
            (α / 2) * F t) := by field_simp [h1exp_ne]; ring
      _ = 0 := by rw [hg', mul_zero]
  have htanh1 : α ^ 2 + α * Real.tanh t + c =
      2 * α * Real.exp (2 * t) / (1 + Real.exp (2 * t)) := by
    rw [tanh_eq_exp]; have hα : α ^ 2 + c = α := by linear_combination hquad
    calc α ^ 2 + α * ((Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t))) + c
        = (α ^ 2 + c) + α * ((Real.exp (2 * t) - 1) / (1 + Real.exp (2 * t))) := by ring
      _ = 2 * α * Real.exp (2 * t) / (1 + Real.exp (2 * t)) := by
          rw [hα]; field_simp [h1exp_ne]; ring
  rw [hh2.deriv, hh1.deriv]
  calc Real.exp (α * t) * (α ^ 2 * F t + 2 * α * deriv F t + deriv (deriv F) t) +
        Real.tanh t * (Real.exp (α * t) * (α * F t + deriv F t)) + c * h t
      = Real.exp (α * t) * (deriv (deriv F) t + (2 * α + Real.tanh t) * deriv F t +
          (α ^ 2 + α * Real.tanh t + c) * F t) := by dsimp only [h]; ring
    _ = 0 := by rw [htanh1, hF_ode, mul_zero]

/-- **First fundamental homogeneous solution** $g_1(t; c)$ solves
$y'' + (\tanh t) y' + c y = 0$ on $\mathbb{R}$ for $c < 1/4$ under non-resonance
$1/2 + c/\phi_c + n \neq 0$ ($\forall n \in \mathbb{N}$). -/
theorem g1Gen_homog_ode {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (t : ℝ) :
    deriv (deriv (g1Gen c)) t + Real.tanh t * deriv (g1Gen c) t + c * g1Gen c t = 0 := by
  have hquad : (c / phiGen c) ^ 2 - (c / phiGen c) + c = 0 := by
    have hdiv : c / phiGen c = 1 - phiGen c := by linear_combination phiGen_add_div hc
    rw [hdiv]; linear_combination phiGen_sq hc
  exact pfaffBasis_homog_ode hquad hres t

/-- **Second fundamental homogeneous solution** $g_2(t; c)$ solves
$y'' + (\tanh t) y' + c y = 0$ on $\mathbb{R}$ for every $c < 1/4$. -/
theorem g2Gen_homog_ode {c : ℝ} (hc : c < 1 / 4) (t : ℝ) :
    deriv (deriv (g2Gen c)) t + Real.tanh t * deriv (g2Gen c) t + c * g2Gen c t = 0 :=
  pfaffBasis_homog_ode (phiGen_sq hc) (fun _ ↦ by have hp := phiGen_pos hc; positivity) t

/-- **Wronskian identity**: for $c < 1/4$ and non-resonant $1/2 + c/\phi_c$, $\mathcal{W}(u; c)$
equals `TauCeti.scalarWronskian (g1Gen c) (deriv (g1Gen c)) (g2Gen c) (deriv (g2Gen c)) u`
(L922). -/
theorem wronskianGen_eq_scalarWronskian {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (u : ℝ) :
    wronskianGen c u =
      TauCeti.scalarWronskian (g1Gen c) (deriv (g1Gen c)) (g2Gen c) (deriv (g2Gen c)) u := by
  have hres2 : ∀ n : ℕ, (1 / 2 + phiGen c) + n ≠ 0 := fun _ ↦ by
    have hp := phiGen_pos hc; positivity
  have ⟨hF1, _, hg1, _⟩ := pfaffBasis_hasDeriv (c / phiGen c) hres u
  have ⟨hF2, _, hg2, _⟩ := pfaffBasis_hasDeriv (phiGen c) hres2 u
  have hg1' : HasDerivAt (g1Gen c) _ u := hg1
  have hg2' : HasDerivAt (g2Gen c) _ u := hg2
  have hz_lt : -Real.exp (2 * u) < 1 / 2 := by linarith [Real.exp_pos (2 * u)]
  have hc1 := real_pfaff_contiguous_first (1 / 2) (c / phiGen c) hres hz_lt
  have hc2 := real_pfaff_contiguous_second (1 / 2) (phiGen c) hres2 hz_lt
  have hd1 : deriv (g1Gen c) u =
      Real.exp ((c / phiGen c) * u) * (F1MinusGen c u - phiGen c * FMinusGen c u) := by
    rw [hg1'.deriv, hF1.deriv]
    have hsub : c / phiGen c - 1 = -phiGen c := by linear_combination phiGen_add_div hc
    have h32 : (1 / 2 + 1 : ℝ) = 3 / 2 := by norm_num
    have hmul : -2 * Real.exp (2 * u) *
        deriv (Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 + c / phiGen c))
          (-Real.exp (2 * u)) = F1MinusGen c u - FMinusGen c u := by
      simp only [F1MinusGen_apply, FMinusGen_apply, ← h32]; linear_combination 2 * hc1
    rw [hmul]
    calc Real.exp ((c / phiGen c) * u) *
          (c / phiGen c * FMinusGen c u + (F1MinusGen c u - FMinusGen c u))
        = Real.exp ((c / phiGen c) * u) *
            (F1MinusGen c u + (c / phiGen c - 1) * FMinusGen c u) := by ring
      _ = _ := by rw [hsub]; ring
  have hd2 : deriv (g2Gen c) u =
      Real.exp (phiGen c * u) * (2 * phiGen c * F1PlusGen c u - phiGen c * FPlusGen c u) := by
    rw [hg2'.deriv, hF2.deriv]
    have hmul : -2 * Real.exp (2 * u) *
        deriv (Real.ordinaryHypergeometricPfaff (1 / 2) (phiGen c) (1 / 2 + phiGen c))
          (-Real.exp (2 * u)) = 2 * phiGen c * (F1PlusGen c u - FPlusGen c u) := by
      simp only [F1PlusGen_apply, FPlusGen_apply, add_comm 1 (phiGen c)]
      linear_combination 2 * hc2
    rw [hmul]; simp only [← FPlusGen_apply]; ring
  have hexp_sum : Real.exp ((c / phiGen c) * u) * Real.exp (phiGen c * u) = Real.exp u := by
    rw [← Real.exp_add, ← add_mul, add_comm (c / phiGen c), phiGen_add_div hc, one_mul]
  rw [TauCeti.scalarWronskian_apply, wronskianGen_apply, g1Gen_apply, g2Gen_apply, hd1, hd2,
    ← hexp_sum]
  ring

/-- **Abel Wronskian evolution** $\mathcal{W}(u; c) = \mathcal{W}(0; c) / \cosh u$ for all
$u \in \mathbb{R}$. -/
theorem wronskianGen_eq_div_cosh {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (u : ℝ) :
    wronskianGen c u = wronskianGen c 0 / Real.cosh u := by
  have habel := TauCeti.scalarWronskian_eq_exp_neg_integral_mul ordConnected_univ
    (p := fun _ : ℝ ↦ (1 : ℝ)) (r := Real.tanh) (q := fun _ : ℝ ↦ c)
    (u := g1Gen c) (u₁ := deriv (g1Gen c)) (v := g2Gen c) (v₁ := deriv (g2Gen c))
    (fun _ _ ↦ one_ne_zero) (by simpa only [div_one] using continuous_tanh.continuousOn)
    (fun s _ ↦ by simpa only [div_one] using (g1Gen_hasDeriv hres s).1.hasDerivWithinAt)
    (fun s _ ↦ by
      have hode := g1Gen_homog_ode hc hres s
      convert (g1Gen_hasDeriv hres s).2.hasDerivWithinAt using 1
      rw [div_one]; linear_combination -hode)
    (fun s _ ↦ by simpa only [div_one] using (g2Gen_hasDeriv hc s).1.hasDerivWithinAt)
    (fun s _ ↦ by
      have hode := g2Gen_homog_ode hc s
      convert (g2Gen_hasDeriv hc s).2.hasDerivWithinAt using 1
      rw [div_one]; linear_combination -hode)
    (mem_univ 0) (mem_univ u)
  have htanh_int : (∫ s in (0 : ℝ)..u, Real.tanh s) = Real.log (Real.cosh u) := by
    have hd : ∀ s ∈ uIcc (0 : ℝ) u, HasDerivAt (fun x ↦ Real.log (Real.cosh x)) (Real.tanh s) s :=
      fun s _ ↦ by
        rw [Real.tanh_eq_sinh_div_cosh]; exact (Real.hasDerivAt_cosh s).log (Real.cosh_pos s).ne'
    rw [integral_eq_sub_of_hasDerivAt hd (continuous_tanh.intervalIntegrable 0 u),
      Real.cosh_zero, Real.log_one, sub_zero]
  rw [wronskianGen_eq_scalarWronskian hc hres u, wronskianGen_eq_scalarWronskian hc hres 0, habel]
  simp_rw [div_one]
  rw [htanh_int, Real.exp_neg, Real.exp_log (Real.cosh_pos u), div_eq_mul_inv]
  ring

/-! ### 3. Unconditional Non-Degeneracy of `g₂`, `𝒲`, and `f` -/

private lemma g2Gen_pos_of_phi_pos {c : ℝ} (hphi : 0 < phiGen c) (t : ℝ) : 0 < g2Gen c t := by
  rw [g2Gen_apply, FPlusGen_apply, Real.ordinaryHypergeometricPfaff_def]
  have he_pos : 0 < Real.exp (2 * t) := Real.exp_pos (2 * t)
  have h1e_pos : 0 < 1 + Real.exp (2 * t) := by positivity
  have h1x_eq : (1 : ℝ) - -Real.exp (2 * t) = 1 + Real.exp (2 * t) := by ring
  have hparam_eq : (1 / 2 + phiGen c) - phiGen c = 1 / 2 := by ring
  set z : ℝ := -Real.exp (2 * t) / (-Real.exp (2 * t) - 1)
  have hz_eq : z = Real.exp (2 * t) / (1 + Real.exp (2 * t)) := by
    dsimp only [z]
    have hne1 : -Real.exp (2 * t) - 1 ≠ 0 := by linarith
    field_simp [hne1, h1e_pos.ne']
    ring
  have hz_pos : 0 < z := by rw [hz_eq]; positivity
  have hz_lt : z < 1 := by rw [hz_eq, div_lt_one h1e_pos]; linarith
  have hz_norm : ‖z‖ < 1 := by rw [Real.norm_of_nonneg hz_pos.le]; exact hz_lt
  have hsumm : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 + phiGen c) n • z ^ n) :=
    (hasSum_ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGen c) hz_norm).summable
  have h0 : ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 + phiGen c) 0 • z ^ 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hle : 1 ≤ ordinaryHypergeometric (1 / 2) (1 / 2) (1 / 2 + phiGen c) z := by
    rw [ordinaryHypergeometric_eq_tsum]
    calc (1 : ℝ)
        = ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 + phiGen c) 0 • z ^ 0 :=
          h0.symm
      _ ≤ ∑' n : ℕ,
          ordinaryHypergeometricCoefficient (1 / 2) (1 / 2) (1 / 2 + phiGen c) n • z ^ n := by
          refine hsumm.le_tsum 0 fun k _ ↦ ?_
          simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
          have hp1 : 0 < (ascPochhammer ℝ k).eval (1 / 2) :=
            ascPochhammer_pos k (1 / 2) (by norm_num)
          have hp3 : 0 < (ascPochhammer ℝ k).eval (1 / 2 + phiGen c) :=
            ascPochhammer_pos k (1 / 2 + phiGen c) (by positivity)
          positivity
  rw [h1x_eq, hparam_eq]
  have hexp_pos : 0 < Real.exp (phiGen c * t) := Real.exp_pos (phiGen c * t)
  have hpow_pos : 0 < (1 + Real.exp (2 * t)) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_pos_of_pos h1e_pos _
  exact mul_pos hexp_pos (mul_pos hpow_pos (lt_of_lt_of_le zero_lt_one hle))

private lemma g2Gen_pos_all (c t : ℝ) : 0 < g2Gen c t :=
  g2Gen_pos_of_phi_pos (by rw [phiGen_def]; linarith [Real.sqrt_nonneg (1 - 4 * c)]) t

/-- Strict positivity $g_2(t; c) > 0$ for all $c < 1 / 4$ and $t \in \mathbb{R}$. -/
theorem g2Gen_pos {c : ℝ} (hc : c < 1 / 4) (t : ℝ) : 0 < g2Gen c t :=
  g2Gen_pos_of_phi_pos (phiGen_pos hc) t

/-- Exact evaluation $\mathcal{W}(0; c) = \sqrt{1 - 4c} / 2$ for $c < 1 / 4$ under
non-resonance $1/2 + c/\phi_c + n \neq 0$. -/
theorem wronskianGen_zero_eq {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) :
    wronskianGen c 0 = Real.sqrt (1 - 4 * c) / 2 := by
  have h2u : Tendsto (fun u : ℝ ↦ 2 * u) atBot atBot :=
    tendsto_id.const_mul_atBot (by norm_num : (0 : ℝ) < 2)
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (2 * u)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp h2u
  have hneg_exp : Tendsto (fun u : ℝ ↦ -Real.exp (2 * u)) atBot (𝓝 0) := by
    simpa only [neg_zero] using hexp.neg
  have hpfaff : ∀ a b γ : ℝ,
      Tendsto (fun u : ℝ ↦ Real.ordinaryHypergeometricPfaff a b γ (-Real.exp (2 * u)))
        atBot (𝓝 1) := fun a b γ ↦ by
    have hcont : ContinuousAt (Real.ordinaryHypergeometricPfaff a b γ) 0 :=
      (Real.contDiffOn_ordinaryHypergeometricPfaff a b γ (n := ⊤)).continuousOn.continuousAt
        (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    rw [← Real.ordinaryHypergeometricPfaff_zero a b γ]
    exact hcont.tendsto.comp hneg_exp
  have hFPlus : Tendsto (FPlusGen c) atBot (𝓝 1) := by
    simpa only [FPlusGen_def] using hpfaff (1 / 2) (phiGen c) (1 / 2 + phiGen c)
  have hFMinus : Tendsto (FMinusGen c) atBot (𝓝 1) := by
    simpa only [FMinusGen_def] using hpfaff (1 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
  have hF1Plus : Tendsto (F1PlusGen c) atBot (𝓝 1) := by
    simpa only [F1PlusGen_def] using hpfaff (1 / 2) (1 + phiGen c) (1 / 2 + phiGen c)
  have hF1Minus : Tendsto (F1MinusGen c) atBot (𝓝 1) := by
    simpa only [F1MinusGen_def] using hpfaff (3 / 2) (c / phiGen c) (1 / 2 + c / phiGen c)
  have hrhs : Tendsto
      (fun u : ℝ ↦ ((Real.exp (2 * u) + 1) / 2) *
        (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u))
      atBot (𝓝 (((0 + 1) / 2) * (2 * phiGen c * 1 * 1 - 1 * 1))) :=
    ((hexp.add tendsto_const_nhds).div_const 2).mul
      (((tendsto_const_nhds.mul hFMinus).mul hF1Plus).sub (hFPlus.mul hF1Minus))
  have heq : (fun _ : ℝ ↦ wronskianGen c 0) =
      fun u : ℝ ↦ ((Real.exp (2 * u) + 1) / 2) *
        (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u) := by
    ext u
    have hw : wronskianGen c 0 = Real.cosh u * wronskianGen c u := by
      rw [wronskianGen_eq_div_cosh hc hres u, mul_div_cancel₀ _ (Real.cosh_pos u).ne']
    rw [hw, wronskianGen_apply c u, Real.cosh_eq, show 2 * u = u + u by ring, Real.exp_add]
    have hexp_neg : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc (Real.exp u + Real.exp (-u)) / 2 *
            (Real.exp u *
              (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u))
        = ((Real.exp u * Real.exp u + Real.exp (-u) * Real.exp u) / 2) *
            (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u) := by
          ring
      _ = ((Real.exp u * Real.exp u + 1) / 2) *
            (2 * phiGen c * FMinusGen c u * F1PlusGen c u - FPlusGen c u * F1MinusGen c u) := by
          rw [hexp_neg]
  have hconst : Tendsto (fun _ : ℝ ↦ wronskianGen c 0) atBot (𝓝 (wronskianGen c 0)) :=
    tendsto_const_nhds
  rw [heq] at hconst
  have hlim : wronskianGen c 0 = ((0 + 1) / 2) * (2 * phiGen c * 1 * 1 - 1 * 1) :=
    tendsto_nhds_unique hconst hrhs
  rw [hlim, phiGen_def]
  ring

/-- Strict positivity $\mathcal{W}(u; c) > 0$ for all $u \in \mathbb{R}$, $c < 1 / 4$, and
non-resonant $1/2 + c/\phi_c$. -/
theorem wronskianGen_pos {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (u : ℝ) :
    0 < wronskianGen c u := by
  have h0 : 0 < wronskianGen c 0 := by
    rw [wronskianGen_zero_eq hc hres]
    have hsq : 0 < Real.sqrt (1 - 4 * c) := Real.sqrt_pos.mpr (by linarith)
    positivity
  rw [wronskianGen_eq_div_cosh hc hres u]
  exact div_pos h0 (Real.cosh_pos u)

/-! ### 4. General Variation-of-Parameters Solution and `(c, β) = (-1, 1)` Specialization -/

/-- Normalized homogeneous basis function $f(t; c) := g_1(t; c) - \frac{g_1(0; c)}{g_2(0; c)}
g_2(t; c)$ vanishing at $t = 0$ (L926). -/
def fGen (c t : ℝ) : ℝ := g1Gen c t - (g1Gen c 0 / g2Gen c 0) * g2Gen c t

theorem fGen_def (c : ℝ) :
    fGen c = fun t : ℝ ↦ g1Gen c t - (g1Gen c 0 / g2Gen c 0) * g2Gen c t := by
  unfold fGen; rfl

@[simp, grind =]
theorem fGen_apply (c t : ℝ) :
    fGen c t = g1Gen c t - (g1Gen c 0 / g2Gen c 0) * g2Gen c t := by
  unfold fGen; rfl

/-- Strict negativity $f(R; c) < 0$ for all $R > 0$, $c < 1 / 4$, and non-resonant
$1/2 + c/\phi_c$. -/
theorem fGen_R_neg {c R : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (hR : 0 < R) :
    fGen c R < 0 := by
  let q : ℝ → ℝ := fun t ↦ g1Gen c t / g2Gen c t
  have hq_deriv : ∀ t ∈ Icc (0 : ℝ) R, HasDerivAt q (-wronskianGen c t / (g2Gen c t) ^ 2) t :=
    fun t _ ↦ by
      refine (((g1Gen_hasDeriv hres t).1).div ((g2Gen_hasDeriv hc t).1)
        (g2Gen_pos hc t).ne').congr_deriv ?_
      rw [wronskianGen_eq_scalarWronskian hc hres t, TauCeti.scalarWronskian_apply]
      ring
  have hg1_cont : Continuous (g1Gen c) :=
    continuous_iff_continuousAt.mpr fun s ↦ (g1Gen_hasDeriv hres s).1.continuousAt
  have hg2_cont : Continuous (g2Gen c) :=
    continuous_iff_continuousAt.mpr fun s ↦ (g2Gen_hasDeriv hc s).1.continuousAt
  have hq_cont : ContinuousOn q (Icc 0 R) :=
    hg1_cont.continuousOn.div hg2_cont.continuousOn fun t _ ↦ (g2Gen_pos hc t).ne'
  have hq_anti : StrictAntiOn q (Icc 0 R) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 R) hq_cont fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hq_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (wronskianGen_pos hc hres t))
        (sq_pos_of_pos (g2Gen_pos hc t))
  have hlt : q R < q 0 := hq_anti ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  dsimp only [q] at hlt
  rw [fGen_apply, sub_lt_zero]
  exact (div_lt_iff₀ (g2Gen_pos hc R)).mp hlt

/-- Normalized homogeneous basis function $g_0(t; c) := \frac{1}{2} \frac{g_2(t; c)}{g_2(0; c)}$
with $g_0(0; c) = 1 / 2$ (L926). -/
def g0Gen (c t : ℝ) : ℝ := (1 / 2) * (g2Gen c t / g2Gen c 0)

theorem g0Gen_def (c : ℝ) : g0Gen c = fun t : ℝ ↦ (1 / 2) * (g2Gen c t / g2Gen c 0) := by
  unfold g0Gen; rfl

@[simp, grind =]
theorem g0Gen_apply (c t : ℝ) : g0Gen c t = (1 / 2) * (g2Gen c t / g2Gen c 0) := by
  unfold g0Gen; rfl

/-- First variation-of-parameters kernel $v_1(u; c) := \frac{g_2(u; c)}{\mathcal{W}(u; c)(1 +
e^{2u})}$ (L929). -/
def v1Gen (c u : ℝ) : ℝ := g2Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u)))

theorem v1Gen_def (c : ℝ) :
    v1Gen c = fun u : ℝ ↦ g2Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u))) := by
  unfold v1Gen; rfl

@[simp, grind =]
theorem v1Gen_apply (c u : ℝ) :
    v1Gen c u = g2Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u))) := by
  unfold v1Gen; rfl

/-- Second variation-of-parameters kernel $v_2(u; c) := -\frac{g_1(u; c)}{\mathcal{W}(u; c)(1 +
e^{2u})}$ (L929). -/
def v2Gen (c u : ℝ) : ℝ := -(g1Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u))))

theorem v2Gen_def (c : ℝ) :
    v2Gen c = fun u : ℝ ↦ -(g1Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u)))) := by
  unfold v2Gen; rfl

@[simp, grind =]
theorem v2Gen_apply (c u : ℝ) :
    v2Gen c u = -(g1Gen c u / (wronskianGen c u * (1 + Real.exp (2 * u)))) := by
  unfold v2Gen; rfl

/-- Cumulative variation integral $w_1(t; c) := \int_0^t v_1(u; c)\,du$ (L933, L937). -/
def w1Gen (c t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, v1Gen c u

theorem w1Gen_def (c : ℝ) : w1Gen c = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, v1Gen c u := by
  unfold w1Gen; rfl

@[simp, grind =]
theorem w1Gen_apply (c t : ℝ) : w1Gen c t = ∫ u in (0 : ℝ)..t, v1Gen c u := by
  unfold w1Gen; rfl

/-- Cumulative variation integral $w_2(t; c) := \int_0^t v_2(u; c)\,du$ (L933, L937). -/
def w2Gen (c t : ℝ) : ℝ := ∫ u in (0 : ℝ)..t, v2Gen c u

theorem w2Gen_def (c : ℝ) : w2Gen c = fun t : ℝ ↦ ∫ u in (0 : ℝ)..t, v2Gen c u := by
  unfold w2Gen; rfl

@[simp, grind =]
theorem w2Gen_apply (c t : ℝ) : w2Gen c t = ∫ u in (0 : ℝ)..t, v2Gen c u := by
  unfold w2Gen; rfl

/-- Boundary constant $C_1(R; c, \beta)$ enforcing $S_R(R; c, \beta) = \beta - 1$ (L937). -/
def C1Gen (R c β : ℝ) : ℝ :=
  (β - 1 - β * g0Gen c R + c * β * g1Gen c R * w1Gen c R + c * β * g2Gen c R * w2Gen c R) /
    fGen c R

theorem C1Gen_def (R c β : ℝ) : C1Gen R c β =
    (β - 1 - β * g0Gen c R + c * β * g1Gen c R * w1Gen c R + c * β * g2Gen c R * w2Gen c R) /
      fGen c R := by
  unfold C1Gen; rfl

@[simp, grind =]
theorem C1Gen_apply (R c β : ℝ) : C1Gen R c β =
    (β - 1 - β * g0Gen c R + c * β * g1Gen c R * w1Gen c R + c * β * g2Gen c R * w2Gen c R) /
      fGen c R := by
  unfold C1Gen; rfl

/-- General variation-of-parameters solution $S_R(t; c, \beta)$ on $[0, R]$, extended by
$S_R(-t; c, \beta) = \beta - S_R(t; c, \beta)$ for $t < 0$ (`\label{eqn: genoptSRt}`, L933,
Remark L888). -/
def SOptGen (R c β t : ℝ) : ℝ :=
  if 0 ≤ t then
    C1Gen R c β * fGen c t + β * g0Gen c t - c * β * g1Gen c t * w1Gen c t -
      c * β * g2Gen c t * w2Gen c t
  else
    β - (C1Gen R c β * fGen c (-t) + β * g0Gen c (-t) - c * β * g1Gen c (-t) * w1Gen c (-t) -
      c * β * g2Gen c (-t) * w2Gen c (-t))

theorem SOptGen_def (R c β : ℝ) : SOptGen R c β = fun t : ℝ ↦
    if 0 ≤ t then
      C1Gen R c β * fGen c t + β * g0Gen c t - c * β * g1Gen c t * w1Gen c t -
        c * β * g2Gen c t * w2Gen c t
    else
      β - (C1Gen R c β * fGen c (-t) + β * g0Gen c (-t) - c * β * g1Gen c (-t) * w1Gen c (-t) -
        c * β * g2Gen c (-t) * w2Gen c (-t)) := by
  unfold SOptGen; rfl

/-- Formula for `SOptGen R c β t` when `0 ≤ t`. -/
theorem SOptGen_of_nonneg {R c β t : ℝ} (ht : 0 ≤ t) : SOptGen R c β t =
    C1Gen R c β * fGen c t + β * g0Gen c t - c * β * g1Gen c t * w1Gen c t -
      c * β * g2Gen c t * w2Gen c t := by
  simp [SOptGen, ht]

/-- Formula for `SOptGen R c β t` when `t < 0`. -/
theorem SOptGen_of_neg {R c β t : ℝ} (ht : t < 0) : SOptGen R c β t = β - SOptGen R c β (-t) := by
  have hnt : 0 ≤ -t := by linarith
  simp [SOptGen, not_le.mpr ht, hnt]

/-- Reflection identity $S_R(t; c, \beta) + S_R(-t; c, \beta) = \beta$ for all
$R, c, \beta, t \in \mathbb{R}$. -/
theorem SOptGen_add_neg (R c β t : ℝ) : SOptGen R c β t + SOptGen R c β (-t) = β := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [SOptGen_of_neg hlt]
    ring
  · have hg2 : g2Gen c 0 ≠ 0 := (g2Gen_pos_all c 0).ne'
    rw [neg_zero, SOptGen_of_nonneg le_rfl, fGen_apply, g0Gen_apply, w1Gen_apply, w2Gen_apply]
    simp only [integral_same, mul_zero, sub_zero]
    field_simp [hg2]
    ring
  · have hnt : -t < 0 := by linarith
    rw [SOptGen_of_neg hnt, neg_neg]
    ring

private lemma soptGen_core_calculus {R c β : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) :
    let y : ℝ → ℝ := fun t ↦ C1Gen R c β * fGen c t + β * g0Gen c t -
      c * β * g1Gen c t * w1Gen c t - c * β * g2Gen c t * w2Gen c t
    let dy : ℝ → ℝ := fun t ↦
      C1Gen R c β * (deriv (g1Gen c) t - (g1Gen c 0 / g2Gen c 0) * deriv (g2Gen c) t) +
        β * ((1 / 2) * (deriv (g2Gen c) t / g2Gen c 0)) -
        c * β * (deriv (g1Gen c) t * w1Gen c t + deriv (g2Gen c) t * w2Gen c t)
    let ddy : ℝ → ℝ := fun t ↦
      C1Gen R c β *
        (deriv (deriv (g1Gen c)) t - (g1Gen c 0 / g2Gen c 0) * deriv (deriv (g2Gen c)) t) +
        β * ((1 / 2) * (deriv (deriv (g2Gen c)) t / g2Gen c 0)) -
        c * β * (deriv (deriv (g1Gen c)) t * w1Gen c t + deriv (deriv (g2Gen c)) t * w2Gen c t -
          1 / (1 + Real.exp (2 * t)))
    y 0 = β / 2 ∧
      (∀ t : ℝ, HasDerivAt y (dy t) t) ∧
      deriv y = dy ∧
      (∀ t : ℝ, HasDerivAt dy (ddy t) t) ∧
      (∀ t : ℝ, ddy t + Real.tanh t * dy t + c * y t = c * β / (1 + Real.exp (2 * t))) := by
  intro y dy ddy
  have hg2 : g2Gen c 0 ≠ 0 := (g2Gen_pos hc 0).ne'
  have hW : wronskianGen c 0 ≠ 0 := (wronskianGen_pos hc hres 0).ne'
  have hW_all : ∀ s : ℝ, wronskianGen c s ≠ 0 := fun s ↦ by
    rw [wronskianGen_eq_div_cosh hc hres s]
    exact div_ne_zero hW (Real.cosh_pos s).ne'
  have hg1_cont : Continuous (g1Gen c) :=
    continuous_iff_continuousAt.mpr fun s ↦ (g1Gen_hasDeriv hres s).1.continuousAt
  have hg2_cont : Continuous (g2Gen c) :=
    continuous_iff_continuousAt.mpr fun s ↦ (g2Gen_hasDeriv hc s).1.continuousAt
  have hden_cont : Continuous (fun s : ℝ ↦ wronskianGen c s * (1 + Real.exp (2 * s))) := by
    rw [show wronskianGen c = fun s ↦ wronskianGen c 0 / Real.cosh s from
      funext (wronskianGen_eq_div_cosh hc hres)]
    exact (continuous_const.div Real.continuous_cosh fun s ↦ (Real.cosh_pos s).ne').mul
      (continuous_const.add (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  have hden_ne : ∀ s : ℝ, wronskianGen c s * (1 + Real.exp (2 * s)) ≠ 0 := fun s ↦
    mul_ne_zero (hW_all s) (add_pos zero_lt_one (Real.exp_pos (2 * s))).ne'
  have hw1_deriv : ∀ t : ℝ, HasDerivAt (w1Gen c) (v1Gen c t) t := fun t ↦ by
    rw [w1Gen_def]
    exact ((hg2_cont.div hden_cont hden_ne).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hw2_deriv : ∀ t : ℝ, HasDerivAt (w2Gen c) (v2Gen c t) t := fun t ↦ by
    rw [w2Gen_def]
    exact (((hg1_cont.div hden_cont hden_ne).neg).integral_hasStrictDerivAt 0 t).hasDerivAt
  have hy0 : y 0 = β / 2 := by
    dsimp only [y]
    simp only [fGen_apply, g0Gen_apply, w1Gen_apply, w2Gen_apply, integral_same, mul_zero, sub_zero]
    field_simp [hg2]
    ring
  have hcancel1 : ∀ t : ℝ, g1Gen c t * v1Gen c t + g2Gen c t * v2Gen c t = 0 := fun t ↦ by
    rw [v1Gen_apply, v2Gen_apply]
    ring
  have hcancel2 : ∀ t : ℝ,
      deriv (g1Gen c) t * v1Gen c t + deriv (g2Gen c) t * v2Gen c t =
        -(1 / (1 + Real.exp (2 * t))) := fun t ↦ by
    have hW_eq := wronskianGen_eq_scalarWronskian hc hres t
    rw [TauCeti.scalarWronskian_apply] at hW_eq
    rw [v1Gen_apply, v2Gen_apply]
    have h1e : 1 + Real.exp (2 * t) ≠ 0 := by positivity
    calc deriv (g1Gen c) t * (g2Gen c t / (wronskianGen c t * (1 + Real.exp (2 * t)))) +
          deriv (g2Gen c) t * -(g1Gen c t / (wronskianGen c t * (1 + Real.exp (2 * t))))
        = (-(g1Gen c t * deriv (g2Gen c) t - deriv (g1Gen c) t * g2Gen c t)) /
            (wronskianGen c t * (1 + Real.exp (2 * t))) := by ring
      _ = -wronskianGen c t / (wronskianGen c t * (1 + Real.exp (2 * t))) := by rw [← hW_eq]
      _ = -(1 / (1 + Real.exp (2 * t))) := by
          field_simp [hW_all t, h1e]
          rw [div_self (hW_all t)]
  have hy_deriv1 : ∀ t : ℝ, HasDerivAt y (dy t) t := fun t ↦ by
    have ⟨hg1d, _⟩ := g1Gen_hasDeriv hres t
    have ⟨hg2d, _⟩ := g2Gen_hasDeriv hc t
    have hcomb :=
      (((hg1d.sub (hg2d.const_mul (g1Gen c 0 / g2Gen c 0))).const_mul (C1Gen R c β)).add
        (((hg2d.div_const (g2Gen c 0)).const_mul (1 / 2)).const_mul β)).sub
        ((hg1d.mul (hw1_deriv t)).const_mul (c * β)) |>.sub
        ((hg2d.mul (hw2_deriv t)).const_mul (c * β))
    refine (hcomb.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)).congr_deriv ?_
    · ext s; simp only [y, fGen_apply, g0Gen_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp only [dy]; linear_combination -(c * β) * hcancel1 t
  have hy'_eq : deriv y = dy := by ext t; exact (hy_deriv1 t).deriv
  have hy_deriv2 : ∀ t : ℝ, HasDerivAt dy (ddy t) t := fun t ↦ by
    have ⟨_, hg1dd⟩ := g1Gen_hasDeriv hres t
    have ⟨_, hg2dd⟩ := g2Gen_hasDeriv hc t
    have hcomb :=
      (((hg1dd.sub (hg2dd.const_mul (g1Gen c 0 / g2Gen c 0))).const_mul (C1Gen R c β)).add
        (((hg2dd.div_const (g2Gen c 0)).const_mul (1 / 2)).const_mul β)).sub
        ((hg1dd.mul (hw1_deriv t)).const_mul (c * β)) |>.sub
        ((hg2dd.mul (hw2_deriv t)).const_mul (c * β))
    refine (hcomb.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq ?_)).congr_deriv ?_
    · ext s; simp only [dy, Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · dsimp only [ddy]; linear_combination -(c * β) * hcancel2 t
  have hy_ode : ∀ t : ℝ, ddy t + Real.tanh t * dy t + c * y t = c * β / (1 + Real.exp (2 * t)) := by
    intro t; dsimp only [y, dy, ddy]; rw [fGen_apply, g0Gen_apply]
    calc (C1Gen R c β *
          (deriv (deriv (g1Gen c)) t - g1Gen c 0 / g2Gen c 0 * deriv (deriv (g2Gen c)) t) +
          β * (1 / 2 * (deriv (deriv (g2Gen c)) t / g2Gen c 0)) -
          c * β * (deriv (deriv (g1Gen c)) t * w1Gen c t + deriv (deriv (g2Gen c)) t * w2Gen c t -
            1 / (1 + Real.exp (2 * t)))) +
        Real.tanh t *
          (C1Gen R c β * (deriv (g1Gen c) t - g1Gen c 0 / g2Gen c 0 * deriv (g2Gen c) t) +
            β * (1 / 2 * (deriv (g2Gen c) t / g2Gen c 0)) -
            c * β * (deriv (g1Gen c) t * w1Gen c t + deriv (g2Gen c) t * w2Gen c t)) +
        c * (C1Gen R c β * (g1Gen c t - g1Gen c 0 / g2Gen c 0 * g2Gen c t) +
          β * (1 / 2 * (g2Gen c t / g2Gen c 0)) - c * β * g1Gen c t * w1Gen c t -
          c * β * g2Gen c t * w2Gen c t)
      = (C1Gen R c β - c * β * w1Gen c t) *
          (deriv (deriv (g1Gen c)) t + Real.tanh t * deriv (g1Gen c) t + c * g1Gen c t) +
        (β * (1 / 2) / g2Gen c 0 - C1Gen R c β * (g1Gen c 0 / g2Gen c 0) - c * β * w2Gen c t) *
          (deriv (deriv (g2Gen c)) t + Real.tanh t * deriv (g2Gen c) t + c * g2Gen c t) +
        c * β / (1 + Real.exp (2 * t)) := by ring
      _ = c * β / (1 + Real.exp (2 * t)) := by
          rw [g1Gen_homog_ode hc hres t, g2Gen_homog_ode hc t]
          ring
  exact ⟨hy0, hy_deriv1, hy'_eq, hy_deriv2, hy_ode⟩

private lemma ode_reflection_symm {c β : ℝ} {y dy ddy : ℝ → ℝ}
    (hy0 : y 0 = β / 2)
    (hy1 : ∀ t : ℝ, HasDerivAt y (dy t) t)
    (hy2 : ∀ t : ℝ, HasDerivAt dy (ddy t) t)
    (hode : ∀ t : ℝ, ddy t + Real.tanh t * dy t + c * y t = c * β / (1 + Real.exp (2 * t)))
    (t : ℝ) : y t = β - y (-t) := by
  let d : ℝ → ℝ := fun s ↦ y s - (β - y (-s))
  let d' : ℝ → ℝ := fun s ↦ dy s - dy (-s)
  have hd_deriv : ∀ s : ℝ, HasDerivAt d (d' s) s := fun s ↦ by
    have h2 : HasDerivAt (fun r : ℝ ↦ β - y (-r)) (dy (-s)) s := by
      have hc2 : HasDerivAt (fun r : ℝ ↦ y (-r)) (dy (-s) * -1) s :=
        (hy1 (-s)).comp s (hasDerivAt_neg s)
      exact (hc2.const_sub β).congr_deriv (by ring)
    exact (hy1 s).sub h2
  have hd'_deriv : ∀ s : ℝ, HasDerivAt d' (-c * d s - Real.tanh s * d' s) s := fun s ↦ by
    have h2 : HasDerivAt (fun r : ℝ ↦ dy (-r)) (-ddy (-s)) s := by
      have hc2 : HasDerivAt (fun r : ℝ ↦ dy (-r)) (ddy (-s) * -1) s :=
        (hy2 (-s)).comp s (hasDerivAt_neg s)
      exact hc2.congr_deriv (by ring)
    refine ((hy2 s).sub h2).congr_deriv ?_
    have hexp_sum : 1 / (1 + Real.exp (2 * s)) + 1 / (1 + Real.exp (2 * -s)) = 1 := by
      have he_pos : 0 < Real.exp (2 * s) := Real.exp_pos (2 * s)
      have h1e : 1 + Real.exp (2 * s) ≠ 0 := by positivity
      rw [show (2 : ℝ) * -s = -(2 * s) by ring, Real.exp_neg]
      field_simp [he_pos.ne', h1e]
      ring
    have hforcing : c * β / (1 + Real.exp (2 * s)) + c * β / (1 + Real.exp (2 * -s)) = c * β := by
      calc c * β / (1 + Real.exp (2 * s)) + c * β / (1 + Real.exp (2 * -s))
          = c * β * (1 / (1 + Real.exp (2 * s)) + 1 / (1 + Real.exp (2 * -s))) := by ring
        _ = c * β := by rw [hexp_sum, mul_one]
    dsimp only [d, d']
    linear_combination hode s + hode (-s) + hforcing - dy (-s) * Real.tanh_neg s
  let L0 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((-c) • ContinuousLinearMap.fst ℝ ℝ ℝ)
  let L1 : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
    (0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (-(ContinuousLinearMap.snd ℝ ℝ ℝ))
  let M : ℝ → (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) := fun s ↦ L0 + Real.tanh s • L1
  have hM_cont : Continuous M := continuous_const.add (continuous_tanh.smul continuous_const)
  let w : ℝ → ℝ × ℝ := fun s ↦ (d s, d' s)
  have hM_eq : ∀ s : ℝ, M s (w s) = (d' s, -c * d s - Real.tanh s * d' s) := fun s ↦ by
    ext <;> simp [M, L0, L1, w]; ring
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (M s (w s)) s := fun s ↦ by
    rw [hM_eq s]
    exact (hd_deriv s).prodMk (hd'_deriv s)
  have hw_eq := TauCeti.eq_linearPropagator_apply hM_cont hw_deriv t 0
  have hw0 : w 0 = 0 := by
    ext
    · simp only [w, d, neg_zero, Prod.fst_zero]; linarith
    · simp only [w, d', neg_zero, sub_self, Prod.snd_zero]
  rw [hw0, map_zero] at hw_eq
  exact sub_eq_zero.mp (congrArg Prod.fst hw_eq)

/-- Global variation-of-parameters representation of `SOptGen R c β t` on all of $\mathbb{R}$
for $c < 1 / 4$ under non-resonance $1/2 + c/\phi_c + n \neq 0$. -/
theorem SOptGen_eq_formula {R c β : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (t : ℝ) :
    SOptGen R c β t = C1Gen R c β * fGen c t + β * g0Gen c t - c * β * g1Gen c t * w1Gen c t -
      c * β * g2Gen c t * w2Gen c t := by
  obtain ⟨hy0, hy_deriv1, _, hy_deriv2, hy_ode⟩ :=
    soptGen_core_calculus (R := R) (β := β) hc hres
  rcases le_or_gt 0 t with ht | ht
  · exact SOptGen_of_nonneg ht
  · rw [SOptGen_of_neg ht, SOptGen_of_nonneg (by linarith)]
    exact (ode_reflection_symm hy0 hy_deriv1 hy_deriv2 hy_ode t).symm

/-- Global Euler–Lagrange ODE on all of $\mathbb{R}$ for $S_R(t; c, \beta)$ when $c < 1 / 4$
and $1/2 + c/\phi_c + n \neq 0$ (`\label{eqn: genoptSRt}`). -/
theorem SOptGen_ode_all {R c β : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (t : ℝ) :
    deriv (deriv (SOptGen R c β)) t + Real.tanh t * deriv (SOptGen R c β) t +
      c * SOptGen R c β t = c * β / (1 + Real.exp (2 * t)) := by
  obtain ⟨_, hy_deriv1, hy'_eq, hy_deriv2, hy_ode⟩ :=
    soptGen_core_calculus (R := R) (β := β) hc hres
  have hfun : SOptGen R c β = fun s ↦ C1Gen R c β * fGen c s + β * g0Gen c s -
      c * β * g1Gen c s * w1Gen c s - c * β * g2Gen c s * w2Gen c s :=
    funext (SOptGen_eq_formula hc hres)
  rw [hfun, hy'_eq, (hy_deriv2 t).deriv]
  exact hy_ode t

/-- **General Euler–Lagrange ODE and boundary conditions** (`\label{eqn: genoptSRt}`, L933):
for $c < 1/4$ and $R > 0$ under non-resonance $1/2 + c/\phi_c + n \neq 0$, $S_R(t; c, \beta)$
satisfies $S_R(0; c, \beta) = \beta / 2$, $S_R(R; c, \beta) = \beta - 1$, and
$S_R''(t) + (\tanh t) S_R'(t) + c S_R(t) = c \beta / (1 + e^{2t})$ for all $t \in [0, R]$. -/
theorem SOptGen_ode_and_bdry {R c β : ℝ} (hc : c < 1 / 4) (hR : 0 < R)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) :
    SOptGen R c β 0 = β / 2 ∧ SOptGen R c β R = β - 1 ∧
      ∀ t ∈ Icc (0 : ℝ) R,
        deriv (deriv (SOptGen R c β)) t + Real.tanh t * deriv (SOptGen R c β) t +
          c * SOptGen R c β t = c * β / (1 + Real.exp (2 * t)) := by
  obtain ⟨hy0, _, _, _, _⟩ := soptGen_core_calculus (R := R) (β := β) hc hres
  have hf : fGen c R ≠ 0 := (fGen_R_neg hc hres hR).ne
  refine ⟨?_, ?_, fun t _ ↦ SOptGen_ode_all hc hres t⟩
  · rw [SOptGen_eq_formula hc hres 0]
    exact hy0
  · rw [SOptGen_eq_formula hc hres R, C1Gen_def]
    field_simp [hf]
    ring

private lemma w1Gen_neg_one_eq_w1Fun (t : ℝ) : w1Gen (-1) t = w1Fun t := by
  rw [w1Gen_apply, w1Fun_apply]
  refine integral_congr fun u _ ↦ ?_
  simp only [v1Gen_apply, v1Fun_apply, (hypergeometricGen_neg_one u).2.2.2.2.2.1,
    (hypergeometricGen_neg_one u).2.2.2.2.2.2]

private lemma w2Gen_neg_one_eq_w2Fun (t : ℝ) : w2Gen (-1) t = w2Fun t := by
  rw [w2Gen_apply, w2Fun_apply]
  refine integral_congr fun u _ ↦ ?_
  simp only [v2Gen_apply, v2Fun_apply, (hypergeometricGen_neg_one u).2.2.2.2.1,
    (hypergeometricGen_neg_one u).2.2.2.2.2.2]

/-- Specialization of `C1Gen` at `(c, β) = (-1, 1)` recovers `C1Val` (Remark 4, L906). -/
theorem C1Gen_neg_one_one (R : ℝ) : C1Gen R (-1) 1 = C1Val R := by
  have hspec := hypergeometricGen_neg_one
  have hg1_0 : g1 0 = FMinus 0 := by simp [g1_apply]
  have hg2_0 : g2 0 = FPlus 0 := by simp [g2_apply]
  have hFP0 : FPlus 0 ≠ 0 := by rw [← hg2_0]; exact g2_zero_pos.ne'
  have hk : 2 * FPlus 0 * Real.exp (phiGold⁻¹ * R) ≠ 0 := by positivity
  have hexp_cancel : Real.exp (phiGold⁻¹ * R) * Real.exp (-phiGold⁻¹ * R) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hexp_sqrt5 : Real.exp (phiGold⁻¹ * R) * Real.exp (phiGold * R) =
      Real.exp (Real.sqrt 5 * R) := by
    rw [← Real.exp_add, ← add_mul, add_comm phiGold⁻¹, phiGold_def]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hne : (1 + Real.sqrt 5) / 2 ≠ 0 := by positivity
    rw [show (1 + Real.sqrt 5) / 2 + ((1 + Real.sqrt 5) / 2)⁻¹ = Real.sqrt 5 by
      field_simp [hne]; nlinarith]
  rw [C1Gen_def, C1Val_def, g0Gen_apply, fGen_apply, w1Gen_neg_one_eq_w1Fun, w2Gen_neg_one_eq_w2Fun,
    (hspec R).2.2.2.2.1, (hspec R).2.2.2.2.2.1, (hspec 0).2.2.2.2.1, (hspec 0).2.2.2.2.2.1,
    hg1_0, hg2_0, g1_apply, g2_apply, ← mul_div_mul_right _ _ hk]
  congr 1
  · calc (1 - 1 - 1 * (1 / 2 * (Real.exp (phiGold * R) * FPlus R / FPlus 0)) +
          -1 * 1 * (Real.exp (-phiGold⁻¹ * R) * FMinus R) * w1Fun R +
          -1 * 1 * (Real.exp (phiGold * R) * FPlus R) * w2Fun R) *
          (2 * FPlus 0 * Real.exp (phiGold⁻¹ * R))
        = -2 * FMinus R * FPlus 0 * w1Fun R *
            (Real.exp (phiGold⁻¹ * R) * Real.exp (-phiGold⁻¹ * R)) -
          (Real.exp (phiGold⁻¹ * R) * Real.exp (phiGold * R)) * FPlus R *
            (1 + 2 * FPlus 0 * w2Fun R) := by field_simp [hFP0]; ring
      _ = _ := by rw [hexp_cancel, hexp_sqrt5]; ring
  · calc (Real.exp (-phiGold⁻¹ * R) * FMinus R -
          FMinus 0 / FPlus 0 * (Real.exp (phiGold * R) * FPlus R)) *
          (2 * FPlus 0 * Real.exp (phiGold⁻¹ * R))
        = 2 * FMinus R * FPlus 0 * (Real.exp (phiGold⁻¹ * R) * Real.exp (-phiGold⁻¹ * R)) -
          2 * (Real.exp (phiGold⁻¹ * R) * Real.exp (phiGold * R)) * FMinus 0 * FPlus R := by
            field_simp [hFP0]
      _ = _ := by rw [hexp_cancel, hexp_sqrt5]; ring

/-- Specialization of `SOptGen` at `(c, β) = (-1, 1)` recovers `SOpt` (Remark 4, L906). -/
theorem SOptGen_neg_one_one_eq_SOpt (R t : ℝ) : SOptGen R (-1) 1 t = SOpt R t := by
  have hnonneg : ∀ u : ℝ, 0 ≤ u → SOptGen R (-1) 1 u = SOpt R u := fun u hu ↦ by
    have hs := hypergeometricGen_neg_one
    rw [SOptGen_of_nonneg hu, SOpt_of_nonneg hu, C1Gen_neg_one_one, fGen_apply, g0Gen_apply,
      fFun_apply, g0Fun_apply, w1Gen_neg_one_eq_w1Fun, w2Gen_neg_one_eq_w2Fun,
      (hs u).2.2.2.2.1, (hs u).2.2.2.2.2.1, (hs 0).2.2.2.2.1, (hs 0).2.2.2.2.2.1]
    norm_num
    ring
  rcases le_or_gt 0 t with ht | ht
  · exact hnonneg t ht
  · rw [SOptGen_of_neg ht, SOpt_of_neg ht, hnonneg (-t) (by linarith)]

/-! ### 5. Generalized Optimal Linear-Combination Profile, On-Shell Value, and Optimality -/

private lemma contDiff_pfaff_neg_exp_gen (a b γ : ℝ) :
    ContDiff ℝ ⊤ (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff a b γ (-Real.exp (2 * t))) := by
  rw [← contDiffOn_univ]
  exact (Real.contDiffOn_ordinaryHypergeometricPfaff a b γ (n := ⊤)).comp
    (((contDiff_const.mul contDiff_id).exp).neg.contDiffOn)
    fun t _ ↦ (by linarith [Real.exp_pos (2 * t)] : -Real.exp (2 * t) < 1 / 2)

private lemma contDiff_SOptGen {R c β : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) :
    ContDiff ℝ 2 (SOptGen R c β) := by
  have hFPlus : ContDiff ℝ ⊤ (FPlusGen c) := by
    rw [FPlusGen_def]; exact contDiff_pfaff_neg_exp_gen _ _ _
  have hFMinus : ContDiff ℝ ⊤ (FMinusGen c) := by
    rw [FMinusGen_def]; exact contDiff_pfaff_neg_exp_gen _ _ _
  have hg1 : ContDiff ℝ ⊤ (g1Gen c) := by
    rw [g1Gen_def]; exact ((contDiff_const.mul contDiff_id).exp).mul hFMinus
  have hg2 : ContDiff ℝ ⊤ (g2Gen c) := by
    rw [g2Gen_def]; exact ((contDiff_const.mul contDiff_id).exp).mul hFPlus
  have hf : ContDiff ℝ ⊤ (fGen c) := by
    rw [fGen_def]; exact hg1.sub (contDiff_const.mul hg2)
  have hg0 : ContDiff ℝ ⊤ (g0Gen c) := by
    rw [g0Gen_def]; exact contDiff_const.mul (hg2.div_const _)
  have hW : ContDiff ℝ ⊤ (wronskianGen c) := by
    rw [show wronskianGen c = fun u ↦ wronskianGen c 0 / Real.cosh u from
      funext (wronskianGen_eq_div_cosh hc hres)]
    exact contDiff_const.div Real.contDiff_cosh fun u ↦ (Real.cosh_pos u).ne'
  have hden : ContDiff ℝ ⊤ (fun u : ℝ ↦ wronskianGen c u * (1 + Real.exp (2 * u))) :=
    hW.mul (contDiff_const.add (contDiff_const.mul contDiff_id).exp)
  have hden_ne : ∀ u : ℝ, wronskianGen c u * (1 + Real.exp (2 * u)) ≠ 0 := fun u ↦
    mul_ne_zero (wronskianGen_pos hc hres u).ne' (add_pos zero_lt_one (Real.exp_pos (2 * u))).ne'
  have hv1 : ContDiff ℝ ⊤ (v1Gen c) := by
    rw [v1Gen_def]; exact hg2.div hden hden_ne
  have hv2 : ContDiff ℝ ⊤ (v2Gen c) := by
    rw [v2Gen_def]; exact (hg1.div hden hden_ne).neg
  have hw1_deriv : ∀ t : ℝ, HasDerivAt (w1Gen c) (v1Gen c t) t := fun t ↦ by
    rw [w1Gen_def]
    exact (hv1.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hw2_deriv : ∀ t : ℝ, HasDerivAt (w2Gen c) (v2Gen c t) t := fun t ↦ by
    rw [w2Gen_def]
    exact (hv2.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hw1 : ContDiff ℝ 2 (w1Gen c) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨fun t ↦ (hw1_deriv t).differentiableAt, fun h ↦ absurd h (by decide), by
        rw [show deriv (w1Gen c) = v1Gen c from funext fun t ↦ (hw1_deriv t).deriv]
        exact hv1.of_le le_top⟩
  have hw2 : ContDiff ℝ 2 (w2Gen c) :=
    (contDiff_succ_iff_deriv (n := (1 : ℕ))).mpr
      ⟨fun t ↦ (hw2_deriv t).differentiableAt, fun h ↦ absurd h (by decide), by
        rw [show deriv (w2Gen c) = v2Gen c from funext fun t ↦ (hw2_deriv t).deriv]
        exact hv2.of_le le_top⟩
  rw [funext (SOptGen_eq_formula hc hres)]
  exact (((contDiff_const.mul (hf.of_le le_top)).add
    (contDiff_const.mul (hg0.of_le le_top))).sub
    ((contDiff_const.mul (hg1.of_le le_top)).mul hw1)).sub
    ((contDiff_const.mul (hg2.of_le le_top)).mul hw2)

/-- Generalized optimal linear-combination function $Q_R(y; c, \beta) := S_R(2R(y - 1/2); c, \beta)$
(Remark L888). -/
def QOptGen (R θ β : ℝ) (P : ℝ → ℝ) (y : ℝ) : ℝ :=
  SOptGen R (cParamGen P R θ) β (2 * R * (y - 1 / 2))

theorem QOptGen_def (R θ β : ℝ) (P : ℝ → ℝ) :
    QOptGen R θ β P = fun y : ℝ ↦ SOptGen R (cParamGen P R θ) β (2 * R * (y - 1 / 2)) := by rfl

@[simp, grind =]
theorem QOptGen_apply (R θ β : ℝ) (P : ℝ → ℝ) (y : ℝ) :
    QOptGen R θ β P y = SOptGen R (cParamGen P R θ) β (2 * R * (y - 1 / 2)) := by rfl

/-- Admissibility of `QOptGen R θ β P` for $c(P, R, \theta) < 1 / 4$, $R > 0$, and non-resonant
$1/2 + c/\phi_c$. -/
theorem admissibleQGen_QOptGen {P : ℝ → ℝ} {R θ β : ℝ}
    (hc : cParamGen P R θ < 1 / 4) (hR : 0 < R)
    (hres : ∀ n : ℕ, (1 / 2 + cParamGen P R θ / phiGen (cParamGen P R θ)) + n ≠ 0) :
    AdmissibleQGen β (QOptGen R θ β P) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [QOptGen_def]
    exact (((contDiff_SOptGen hc hres).of_le (by norm_num)).comp
      (contDiff_const.mul (contDiff_id.sub contDiff_const))).contDiffOn
  · rw [QOptGen_apply, show 2 * R * ((0 : ℝ) - 1 / 2) = -R by ring,
      SOptGen_of_neg (by linarith : -R < 0), neg_neg,
      (SOptGen_ode_and_bdry hc hR hres).2.1]
    ring
  · intro y _
    rw [QOptGen_apply, QOptGen_apply,
      show 2 * R * ((1 - y) - 1 / 2) = -(2 * R * (y - 1 / 2)) by ring]
    exact SOptGen_add_neg R (cParamGen P R θ) β (2 * R * (y - 1 / 2))

/-- On-shell evaluation of `KGen` at `SOptGen R (cParamGen P R θ) β`
(`\label{eqn: generfinalK}`). -/
theorem KGen_on_shell_SOptGen {P : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hc : cParamGen P R θ < 1 / 4) (hc1 : c1Gen P R θ ≠ 0)
    (hres : ∀ n : ℕ, (1 / 2 + cParamGen P R θ / phiGen (cParamGen P R θ)) + n ≠ 0) :
    KGen P (SOptGen R (cParamGen P R θ) β) R θ β =
      c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) -
        c1Gen P R θ * β * deriv (SOptGen R (cParamGen P R θ) β) 0 +
        2 * (β - 1) * c1Gen P R θ * deriv (SOptGen R (cParamGen P R θ) β) R * Real.cosh R -
        c0Gen P R θ * β *
          ∫ t in (0 : ℝ)..R, Real.exp (-t) * SOptGen R (cParamGen P R θ) β t := by
  have hcd : ContDiff ℝ 2 (SOptGen R (cParamGen P R θ) β) := contDiff_SOptGen hc hres
  have hdiff : Differentiable ℝ (SOptGen R (cParamGen P R θ) β) := hcd.differentiable (by decide)
  obtain ⟨h0, hR_bdry, hODE⟩ := SOptGen_ode_and_bdry (β := β) hc hR hres
  exact KGen_on_shell hR hcd.contDiffOn (hdiff 0) (hdiff R) h0 hR_bdry hc1
    fun t ht ↦ hODE t (Ioo_subset_Icc_self ht)

/-- Global optimality of `SOptGen R (cParamGen P R θ) β` for `KGen` when `c(P, R, θ) < 1 / 4`
and `c₁(P, R, θ) > 0`. -/
theorem KGen_SOptGen_le {P S_comp : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hc : cParamGen P R θ < 1 / 4) (hc1 : 0 < c1Gen P R θ)
    (hres : ∀ n : ℕ, (1 / 2 + cParamGen P R θ / phiGen (cParamGen P R θ)) + n ≠ 0)
    (hComp : ContDiffOn ℝ 1 S_comp (Icc 0 R)) (hComp0 : S_comp 0 = β / 2)
    (hCompR : S_comp R = β - 1) :
    KGen P (SOptGen R (cParamGen P R θ) β) R θ β ≤ KGen P S_comp R θ β := by
  have hcd : ContDiff ℝ 2 (SOptGen R (cParamGen P R θ) β) := contDiff_SOptGen hc hres
  obtain ⟨h0, hR_bdry, hODE⟩ := SOptGen_ode_and_bdry (β := β) hc hR hres
  exact KGen_le_of_eulerLagrange hR hc hc1 hcd.contDiffOn h0 hR_bdry
    (fun t ht ↦ hODE t (Ioo_subset_Icc_self ht)) hComp hComp0 hCompR

/-- Unconditional non-degenerate Section 7 witness with Conrey's optimal mollifier
$P(x) = \sinh x / \sinh 1$, $R = 3$, $\theta = 1$, and $\beta = 2$. -/
theorem section7_generalization_witness :
    let P : ℝ → ℝ := optimalPMollifier 1
    let R : ℝ := 3
    let θ : ℝ := 1
    let β : ℝ := 2
    let c : ℝ := cParamGen P R θ
    let S : ℝ → ℝ := SOptGen R c β
    let Q : ℝ → ℝ := QOptGen R θ β P
    AdmissibleP P ∧ 0 < c ∧ c < 1 / 4 ∧
      (∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) ∧
      AdmissibleQGen β Q ∧
      (S 0 = β / 2 ∧ S R = β - 1 ∧
        ∀ t ∈ Icc (0 : ℝ) R,
          deriv (deriv S) t + Real.tanh t * deriv S t + c * S t =
            c * β / (1 + Real.exp (2 * t))) ∧
      (KGen P S R θ β =
        c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) - c1Gen P R θ * β * deriv S 0 +
          2 * (β - 1) * c1Gen P R θ * deriv S R * Real.cosh R -
          c0Gen P R θ * β * ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t) ∧
      KGen P S R θ β ≤ KGen P (fun _ : ℝ ↦ (1 : ℝ)) R θ β ∧
      (cVal P Q R θ =
        (1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
          c1Gen P R θ * (Real.exp R / (2 * R)) * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
          (Real.exp R / (2 * R)) * KGen P S R θ β ∧
        kappaVal P Q R θ = kappaGen P S R θ β) := by
  intro P R θ β c S Q
  have hP : AdmissibleP P := admissibleP_optimalPMollifier one_ne_zero
  have hB_pos : 0 < BGen P := BGen_pos hP
  have hC_pos : 0 < CGen P := CGen_pos hP
  have hc_lt : c < 1 / 4 :=
    cParamGen_lt_quarter hB_pos hC_pos one_ne_zero (by norm_num)
  have hc_pos : 0 < c := by
    have hB_eq : BGen P = (Real.cosh 1 / Real.sinh 1 - 1 * (Real.sinh 1)⁻¹ ^ 2) / (2 * 1) :=
      BGen_optimalPMollifier one_ne_zero
    have hC_eq : CGen P = (1 / 2) * (Real.sinh 1)⁻¹ * (Real.cosh 1 + 1 * (Real.sinh 1)⁻¹) :=
      CGen_optimalPMollifier one_ne_zero
    have hsinh_pos : 0 < Real.sinh 1 := Real.sinh_pos_iff.mpr zero_lt_one
    have hsinh_ne : Real.sinh 1 ≠ 0 := hsinh_pos.ne'
    have he_gt : (5 : ℝ) / 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have he_inv_lt : (Real.exp 1)⁻¹ < 2 / 5 :=
      (inv_lt_comm₀ (by norm_num : (0 : ℝ) < 2 / 5) he_pos).mp
        (by convert he_gt using 1; norm_num)
    have he_inv_pos : 0 < (Real.exp 1)⁻¹ := inv_pos.mpr he_pos
    have hprod_gt : (5 : ℝ) / 4 < Real.cosh 1 * Real.sinh 1 := by
      rw [Real.cosh_eq, Real.sinh_eq, Real.exp_neg]
      have hsq1 : (25 : ℝ) / 4 < Real.exp 1 ^ 2 := by nlinarith
      have hsq2 : (Real.exp 1)⁻¹ ^ 2 < 4 / 25 := by nlinarith
      linarith
    have hCB : CGen P < 9 * BGen P := by
      have hdiff : 9 * BGen P - CGen P =
          (8 * (Real.cosh 1 * Real.sinh 1) - 10) / (2 * Real.sinh 1 ^ 2) := by
        rw [hB_eq, hC_eq]
        field_simp [hsinh_ne]
        ring
      have hnum : 0 < 8 * (Real.cosh 1 * Real.sinh 1) - 10 := by linarith
      have hpos : 0 < 9 * BGen P - CGen P := by rw [hdiff]; positivity
      linarith
    dsimp only [c]
    rw [cParamGen_eq hB_pos.ne' one_ne_zero (by norm_num)]
    have hdiv : CGen P / (4 * BGen P * θ ^ 2 * R ^ 2) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity)]
      dsimp only [θ, R]
      linarith
    linarith
  have hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0 := fun n ↦ by
    have hphi := phiGen_pos hc_lt
    positivity
  have hQ : AdmissibleQGen β Q := admissibleQGen_QOptGen hc_lt (by norm_num) hres
  have hc1_pos : 0 < c1Gen P R θ := by
    rw [c1Gen_def]
    dsimp only [R, θ]
    positivity
  have hopt : KGen P S R θ β ≤ KGen P (fun _ : ℝ ↦ (1 : ℝ)) R θ β :=
    KGen_SOptGen_le (by norm_num) hc_lt hc1_pos hres contDiffOn_const
      (by dsimp only [β]; norm_num) (by dsimp only [β]; norm_num)
  have hS_eq : (fun t : ℝ ↦ Q (t / (2 * R) + 1 / 2)) = S := by
    ext t
    simp only [Q, S, QOptGen_apply, c]
    congr 1
    dsimp only [R]
    ring
  have hcVal := cVal_eq_of_AdmissibleQGen hP hQ.1 hQ.2.1 hQ.2.2
    (by norm_num : (0 : ℝ) < 3) (by norm_num : (0 : ℝ) < 1)
  rw [hS_eq] at hcVal
  exact ⟨hP, hc_pos, hc_lt, hres, hQ,
    SOptGen_ode_and_bdry hc_lt (by norm_num) hres,
    KGen_on_shell_SOptGen (by norm_num) hc_lt hc1_pos.ne' hres,
    hopt, hcVal⟩

end Papers.arxiv_2508_11108

end

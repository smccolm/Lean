module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Sheng Tan, "Optimal Cosine Polynomials
   for Riemann Zeta Zero-Free Region", arXiv:2411.01385v2, https://arxiv.org/abs/2411.01385v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01385.ArestovBounds
public import Papers.arxiv_2411_01385.DualCerts
public import Papers.arxiv_2411_01385.ExactV4V5

import Papers.arxiv_2411_01385.QuadratureV456
import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Primal Witness, Section 8 Reductions, Certified Enclosures, and Errata for $V_8$

This module formalizes Section 8 and Theorem 1.2 of `arXiv:2411.01385v2` (`T_1`, `T_2`,
`T_{2,1..4}`, KKT necessary conditions under LICQ, coercive quadratic penalty convergence,
interval reduction `VConst_eight_eq_sInf_Icc`, certified lower bound `VConst_eight_ge_lower`,
sharp 8-decimal enclosure `VConst_eight_bounds`, and relaxed infimum identity
`VConst_eight_eq_sInf_t2Val`), together with the primal rational Fejér witness `x8WitnessVec`
and the infeasibility refutation `sec8PaperT_not_feasible` for the 7-digit vector printed in
Section 8. All results are proved under standard Lean axioms.

## Main declarations

* Primal Fejér witness and upper bounds: `x8WitnessVec`, `fejerCosinePoly_x8WitnessVec_mem`,
  `vFunctional_fejerCosinePoly_x8WitnessVec_lt`, `VConst_eight_lt_upper`,
  `VConst_eight_lt_paper`.
* Section 8 ($n = 8$): `problemT2`, `problemT2_1`, `problemT2_2`, `problemT2_3`, `problemT2_4`,
  `t1Val`, `t2Val`, `t2_1Val`, `t2_2Val`, `t2_3Val`, `t2_4Val`, `chi_eight_eq_t1Val`,
  `t2Val_le_chi_eight`, `chi_eight_eq_t2Val_of_isMinOn`, `le_t2Val_of_forall_subproblems`,
  `exists_kkt_problemT2_of_isLocalMinOn_hasLICQ`,
  `tendsto_quadPenaltyVal_problemT2_subproblems`, `VConst_eight_eq_sInf_Icc`.
* Certified degree-8 lower bound, enclosure, and relaxed infimum: `chi_eight_ratio_ge_lower`,
  `VConst_eight_ge_lower`, `VConst_eight_bounds`, `VConst_eight_eq_sInf_t2Val`.
* Section 8 errata witness: `sec8PaperT`, `sec8PaperT_autocorr_zero_gt_one`,
  `sec8PaperT_autocorr_five_lt_zero`, `sec8PaperT_not_feasible`.

## Source correspondence

* `arXiv:2411.01385v2`, Theorem 1.2 and Section 8 (lines 194--197, 1862--2128):
  `x8WitnessVec`, `problemT2`, `problemT2_1..4`, `VConst_eight_eq_sInf_Icc`,
  `chi_eight_ratio_ge_lower`, `VConst_eight_bounds`, `VConst_eight_eq_sInf_t2Val`.

## Formalization Notes

* `arXiv:2411.01385v2`, Theorem 1.2 and Section 8 (lines 196, 1957, 2123): the paper reports exact
  equality `V_8 = 34.5399155`, whereas the true extremal value satisfies
  `34.53991545 ≤ V_8 < 34.53991549`, strictly below `34.5399155` (`VConst_eight_lt_paper`,
  `VConst_eight_bounds`).
* `arXiv:2411.01385v2`, Section 8 (lines 1961--1964, 2094--2097): the printed 7-digit vector
  `sec8PaperT` violates both the normalization `H_1(t) = 1` (`1 < fejerAutocorr 8 0 sec8PaperT`)
  and the inequality constraint `G_4(t) ≥ 0` (`fejerAutocorr 8 5 sec8PaperT < 0`), so
  `sec8PaperT ∉ (problemT2 a).feasibleSet` for every `a` (`sec8PaperT_not_feasible`).
-/

public section

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Polynomial

/-! ### Part 1: Degree-8 Autocorrelation Expansion, Primal Witness, and Upper Bounds -/

private lemma sum_univ_nine (f : Fin 9 → ℝ) :
    (∑ j : Fin 9, f j) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_eight]
  simp only [Fin.isValue, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h3 : (2 : Fin 8).succ = 3 := rfl
  have h4 : (3 : Fin 8).succ = 4 := rfl
  have h5 : (4 : Fin 8).succ = 5 := rfl
  have h6 : (5 : Fin 8).succ = 6 := rfl
  have h7 : (6 : Fin 8).succ = 7 := rfl
  have h8 : (7 : Fin 8).succ = 8 := rfl
  rw [h3, h4, h5, h6, h7, h8]
  ring

private lemma fejerAutocorr_eight_zero (x : EuclideanSpace ℝ (Fin 9)) :
    fejerAutocorr 8 0 x = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 +
      x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 := by
  rw [fejerAutocorr_zero, sum_univ_nine]

private lemma fejerAutocorr_eight_pos {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k ≤ 8)
    (x : EuclideanSpace ℝ (Fin 9)) :
    fejerAutocorr 8 k x = 2 * (
      (if h : 0 + k < 9 then x 0 * x ⟨0 + k, h⟩ else 0) +
      (if h : 1 + k < 9 then x 1 * x ⟨1 + k, h⟩ else 0) +
      (if h : 2 + k < 9 then x 2 * x ⟨2 + k, h⟩ else 0) +
      (if h : 3 + k < 9 then x 3 * x ⟨3 + k, h⟩ else 0) +
      (if h : 4 + k < 9 then x 4 * x ⟨4 + k, h⟩ else 0) +
      (if h : 5 + k < 9 then x 5 * x ⟨5 + k, h⟩ else 0) +
      (if h : 6 + k < 9 then x 6 * x ⟨6 + k, h⟩ else 0) +
      (if h : 7 + k < 9 then x 7 * x ⟨7 + k, h⟩ else 0)) := by
  rw [fejerAutocorr_pos 8 (by omega), sum_univ_nine]
  have h8 : ¬ (8 : Fin 9).val + k < 9 := by
    have : (8 : Fin 9).val = 8 := rfl
    omega
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 9).val = 3 from rfl, show (4 : Fin 9).val = 4 from rfl,
    show (5 : Fin 9).val = 5 from rfl, show (6 : Fin 9).val = 6 from rfl,
    show (7 : Fin 9).val = 7 from rfl, dite_eq_right h8, add_zero]

/-- Exact rational Fejér witness vector in `EuclideanSpace ℝ (Fin 9)` achieving
`vFunctional (fejerCosinePoly 8 x8WitnessVec) < 34.53991549`. -/
noncomputable def x8WitnessVec : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![249260841 / 2000000000, 3805251873 / 10000000000,
    1492103141 / 2500000000, 5888364777 / 10000000000, 712532941 / 2000000000,
    36506607 / 400000000, -157672793 / 5000000000, -7344301 / 500000000,
    9968677 / 625000000]

theorem x8WitnessVec_def :
    x8WitnessVec = WithLp.toLp 2 ![249260841 / 2000000000, 3805251873 / 10000000000,
      1492103141 / 2500000000, 5888364777 / 10000000000, 712532941 / 2000000000,
      36506607 / 400000000, -157672793 / 5000000000, -7344301 / 500000000,
      9968677 / 625000000] := by
  rfl

@[simp]
theorem x8WitnessVec_apply (i : Fin 9) :
    x8WitnessVec i = (![249260841 / 2000000000, 3805251873 / 10000000000,
      1492103141 / 2500000000, 5888364777 / 10000000000, 712532941 / 2000000000,
      36506607 / 400000000, -157672793 / 5000000000, -7344301 / 500000000,
      9968677 / 625000000] : Fin 9 → ℝ) i := by
  rfl

private lemma x8WitnessVec_autocorr0 :
    fejerAutocorr 8 0 x8WitnessVec =
      100000000010299009649 / 100000000000000000000 := by
  rw [fejerAutocorr_eight_zero]
  simp only [x8WitnessVec_apply]
  norm_num

private lemma x8WitnessVec_autocorr1 :
    fejerAutocorr 8 1 x8WitnessVec =
      17312576191498934451 / 10000000000000000000 := by
  rw [fejerAutocorr_eight_pos (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, Nat.reduceLT, dite_true, x8WitnessVec_apply]
  norm_num

private lemma x8WitnessVec_autocorr_nonneg {k : ℕ} (hk2 : 2 ≤ k) (hk8 : k ≤ 8) :
    0 ≤ fejerAutocorr 8 k x8WitnessVec := by
  rw [fejerAutocorr_eight_pos (by omega) hk8]
  rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, x8WitnessVec_apply];
      norm_num)

private lemma x8WitnessVec_eval_zero :
    fejerCosinePoly 8 x8WitnessVec 0 = (843237221 / 400000000 : ℝ) ^ 2 := by
  rw [fejerCosinePoly_zero, sum_univ_nine]
  simp only [x8WitnessVec_apply]
  norm_num

/-- The Fejér cosine polynomial generated by `x8WitnessVec` belongs to `cosinePolySet 8`. -/
theorem fejerCosinePoly_x8WitnessVec_mem :
    fejerCosinePoly 8 x8WitnessVec ∈ cosinePolySet 8 := by
  rw [mem_cosinePolySet_iff]
  refine ⟨isCosinePoly_fejerCosinePoly 8 x8WitnessVec, fun k hk ↦ ?_, ?_, ?_,
    fejerCosinePoly_nonneg 8 x8WitnessVec⟩
  · rw [cosineCoeff_fejerCosinePoly hk]
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · rw [x8WitnessVec_autocorr0]; norm_num
    · rw [x8WitnessVec_autocorr1]; norm_num
    · exact x8WitnessVec_autocorr_nonneg hk2 hk
  · rw [cosineCoeff_fejerCosinePoly (by omega), x8WitnessVec_autocorr0]
    norm_num
  · rw [cosineCoeff_fejerCosinePoly (by omega), cosineCoeff_fejerCosinePoly (by omega),
      x8WitnessVec_autocorr0, x8WitnessVec_autocorr1]
    norm_num

/-- Sharp upper bound `vFunctional (fejerCosinePoly 8 x8WitnessVec) < 34.53991549`. -/
theorem vFunctional_fejerCosinePoly_x8WitnessVec_lt :
    vFunctional (fejerCosinePoly 8 x8WitnessVec) < 3453991549 / 100000000 := by
  rw [vFunctional_def, cosineCoeff_fejerCosinePoly (by omega),
    cosineCoeff_fejerCosinePoly (by omega), x8WitnessVec_eval_zero, x8WitnessVec_autocorr0,
    x8WitnessVec_autocorr1]
  set a0 : ℝ := 100000000010299009649 / 100000000000000000000
  set a1 : ℝ := 17312576191498934451 / 10000000000000000000
  set num : ℝ := (843237221 / 400000000 : ℝ) ^ 2 - a0
  set U : ℝ := 3453991549 / 100000000
  have ha0 : 0 < a0 := by dsimp only [a0]; norm_num
  have ha1 : a0 < a1 := by dsimp only [a0, a1]; norm_num
  have hden : 0 < (Real.sqrt a1 - Real.sqrt a0) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0.le ha1))
  rw [div_lt_iff₀ hden]
  have hs0 : Real.sqrt a0 ^ 2 = a0 := Real.sq_sqrt ha0.le
  have hs1 : Real.sqrt a1 ^ 2 = a1 := Real.sq_sqrt (ha0.trans ha1).le
  have hlhs_pos : 0 < U * (a1 + a0) - num := by dsimp only [U, a0, a1, num]; norm_num
  have hsq_lt : 4 * U ^ 2 * a1 * a0 < (U * (a1 + a0) - num) ^ 2 := by
    dsimp only [U, a0, a1, num]; norm_num
  have hprod_lt : 2 * U * Real.sqrt a1 * Real.sqrt a0 < U * (a1 + a0) - num := by
    by_contra! hle
    have hsq := pow_le_pow_left₀ (by positivity) hle 2
    have hid : (2 * U * Real.sqrt a1 * Real.sqrt a0) ^ 2 = 4 * U ^ 2 * a1 * a0 := by
      calc (2 * U * Real.sqrt a1 * Real.sqrt a0) ^ 2
          = 4 * U ^ 2 * (Real.sqrt a1 ^ 2) * (Real.sqrt a0 ^ 2) := by ring
        _ = 4 * U ^ 2 * a1 * a0 := by rw [hs1, hs0]
    linarith
  have hsq_expand : (Real.sqrt a1 - Real.sqrt a0) ^ 2 =
      Real.sqrt a1 ^ 2 + Real.sqrt a0 ^ 2 - 2 * Real.sqrt a1 * Real.sqrt a0 := by ring
  rw [hsq_expand, hs1, hs0]
  linarith

/-- Strict upper bound `VConst 8 < 34.53991549`. -/
theorem VConst_eight_lt_upper : VConst 8 < 3453991549 / 100000000 :=
  (VConst_le_of_mem_cosinePolySet fejerCosinePoly_x8WitnessVec_mem).trans_lt
    vFunctional_fejerCosinePoly_x8WitnessVec_lt

/-- Strict refutation of the exact rational equality `V_8 = 34.5399155`. -/
theorem VConst_eight_lt_paper : VConst 8 < 345399155 / 10000000 :=
  VConst_eight_lt_upper.trans (by norm_num)

/-! ### Part 2: Section 8 Optimization Problems ($T_1$, $T_2$, $T_{2,1..4}$), KKT, and Penalty -/

/-- The relaxed degree-8 problem $T_2(a)$ retaining the inequalities $G_4, G_5 \ge 0$. -/
noncomputable def problemT2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 9))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} :=
  fejerSubproblem 8 a ∅ {5, 6}

theorem problemT2_def (a : ℝ) : problemT2 a = fejerSubproblem 8 a ∅ {5, 6} := by rfl

/-- Equality subproblem $T_{2,1}(a)$ with neither $G_4$ nor $G_5$ active. -/
noncomputable def problemT2_1 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 9))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 8 a ∅ ∅

theorem problemT2_1_def (a : ℝ) : problemT2_1 a = fejerSubproblem 8 a ∅ ∅ := by rfl

/-- Equality subproblem $T_{2,2}(a)$ imposing $G_4(\mathbf{x}) = 0$. -/
noncomputable def problemT2_2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 9))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 8 a {5} ∅

theorem problemT2_2_def (a : ℝ) : problemT2_2 a = fejerSubproblem 8 a {5} ∅ := by rfl

/-- Equality subproblem $T_{2,3}(a)$ imposing $G_5(\mathbf{x}) = 0$. -/
noncomputable def problemT2_3 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 9))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 8 a {6} ∅

theorem problemT2_3_def (a : ℝ) : problemT2_3 a = fejerSubproblem 8 a {6} ∅ := by rfl

/-- Equality subproblem $T_{2,4}(a)$ imposing $G_4(\mathbf{x}) = G_5(\mathbf{x}) = 0$. -/
noncomputable def problemT2_4 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 9))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5, 6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 8 a {5, 6} ∅

theorem problemT2_4_def (a : ℝ) : problemT2_4 a = fejerSubproblem 8 a {5, 6} ∅ := by rfl

/-- Optimal value $t_1(a)$ of `problemP1 8 a`. -/
noncomputable def t1Val (a : ℝ) : ℝ := (problemP1 8 a).optVal

theorem t1Val_def (a : ℝ) : t1Val a = (problemP1 8 a).optVal := by rfl

/-- Optimal value $t_2(a)$ of `problemT2 a`. -/
noncomputable def t2Val (a : ℝ) : ℝ := (problemT2 a).optVal

theorem t2Val_def (a : ℝ) : t2Val a = (problemT2 a).optVal := by rfl

/-- Optimal value $t_{2,1}(a)$ of `problemT2_1 a`. -/
noncomputable def t2_1Val (a : ℝ) : ℝ := (problemT2_1 a).optVal

theorem t2_1Val_def (a : ℝ) : t2_1Val a = (problemT2_1 a).optVal := by rfl

/-- Optimal value $t_{2,2}(a)$ of `problemT2_2 a`. -/
noncomputable def t2_2Val (a : ℝ) : ℝ := (problemT2_2 a).optVal

theorem t2_2Val_def (a : ℝ) : t2_2Val a = (problemT2_2 a).optVal := by rfl

/-- Optimal value $t_{2,3}(a)$ of `problemT2_3 a`. -/
noncomputable def t2_3Val (a : ℝ) : ℝ := (problemT2_3 a).optVal

theorem t2_3Val_def (a : ℝ) : t2_3Val a = (problemT2_3 a).optVal := by rfl

/-- Optimal value $t_{2,4}(a)$ of `problemT2_4 a`. -/
noncomputable def t2_4Val (a : ℝ) : ℝ := (problemT2_4 a).optVal

theorem t2_4Val_def (a : ℝ) : t2_4Val a = (problemT2_4 a).optVal := by rfl

/-- Equivalence `chi 8 a = t1Val a` with feasibility and attainment on `a ∈ (1, fejerBound 8]`. -/
theorem chi_eight_eq_t1Val {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 8)) :
    (problemP1 8 a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 8 a).feasibleSet, IsMinOn (fejerObj 8) (problemP1 8 a).feasibleSet x) ∧
      chi 8 a = t1Val a := by
  rw [t1Val_def]
  exact chi_eq_optVal_problemP1 (by norm_num) ha

/-- Relaxation inequality `t2Val a ≤ chi 8 a` and nonemptiness of `problemT2 a`. -/
theorem t2Val_le_chi_eight {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 8)) :
    (problemT2 a).feasibleSet.Nonempty ∧ t2Val a ≤ chi 8 a := by
  rw [problemT2_def, t2Val_def]
  exact optVal_fejerSubproblem_le_chi (by norm_num) ha (by decide)

/-- Exact match `t2Val a = chi 8 a` whenever a global minimizer of `problemT2 a` satisfies all
degree-8 autocorrelation nonnegativity constraints. -/
theorem chi_eight_eq_t2Val_of_isMinOn {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 8))
    {x : EuclideanSpace ℝ (Fin 9)} (hx : x ∈ (problemT2 a).feasibleSet)
    (hmin : IsMinOn (fejerObj 8) (problemT2 a).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 8, 0 ≤ fejerAutocorr 8 k x) :
    x ∈ (problemP1 8 a).feasibleSet ∧
      IsMinOn (fejerObj 8) (problemP1 8 a).feasibleSet x ∧
      t2Val a = chi 8 a ∧ chi 8 a = fejerObj 8 x := by
  rw [problemT2_def] at hx hmin
  rw [t2Val_def, problemT2_def]
  exact optVal_fejerSubproblem_eq_chi_of_isMinOn (by norm_num) ha (by decide) hx hmin hfull

/-- Four-way active-set lower bound for `t2Val a` from the equality subproblems
$T_{2,1}(a), \ldots, T_{2,4}(a)$. -/
theorem le_t2Val_of_forall_subproblems {a c : ℝ}
    (hfeas : (problemT2 a).feasibleSet.Nonempty)
    (h1 : (problemT2_1 a).feasibleSet.Nonempty → c ≤ t2_1Val a)
    (h2 : (problemT2_2 a).feasibleSet.Nonempty → c ≤ t2_2Val a)
    (h3 : (problemT2_3 a).feasibleSet.Nonempty → c ≤ t2_3Val a)
    (h4 : (problemT2_4 a).feasibleSet.Nonempty → c ≤ t2_4Val a) :
    c ≤ t2Val a := by
  rw [problemT2_def] at hfeas
  rw [t2Val_def, problemT2_def]
  refine le_optVal_fejerSubproblem_of_forall_powerset hfeas fun S hS hSne ↦ ?_
  have hsub : S ⊆ ({5, 6} : Finset ℕ) := Finset.mem_powerset.mp hS
  by_cases h5 : 5 ∈ S <;> by_cases h6 : 6 ∈ S
  · have hSeq : S = {5, 6} := by
      ext k; constructor
      · exact fun hk ↦ hsub hk
      · intro hk; rcases Finset.mem_insert.mp hk with rfl | hk6
        · exact h5
        · rwa [Finset.mem_singleton.mp hk6]
    subst hSeq; exact h4 hSne
  · have hSeq : S = {5} := by
      ext k; constructor
      · intro hk
        rcases Finset.mem_insert.mp (hsub hk) with rfl | hk6
        · exact Finset.mem_singleton_self 5
        · exact (h6 (Finset.mem_singleton.mp hk6 ▸ hk)).elim
      · intro hk; rwa [Finset.mem_singleton.mp hk]
    subst hSeq; exact h2 hSne
  · have hSeq : S = {6} := by
      ext k; constructor
      · intro hk
        rcases Finset.mem_insert.mp (hsub hk) with rfl | hk6
        · exact (h5 hk).elim
        · exact hk6
      · intro hk; rwa [Finset.mem_singleton.mp hk]
    subst hSeq; exact h3 hSne
  · have hSeq : S = ∅ := by
      ext k; simp only [Finset.notMem_empty, iff_false]
      intro hk
      rcases Finset.mem_insert.mp (hsub hk) with rfl | hk6
      · exact h5 hk
      · exact h6 (Finset.mem_singleton.mp hk6 ▸ hk)
    subst hSeq; exact h1 hSne

/-- KKT first-order necessary conditions for `problemT2 a` at a local minimizer satisfying LICQ. -/
theorem exists_kkt_problemT2_of_isLocalMinOn_hasLICQ {a : ℝ}
    {xBar : EuclideanSpace ℝ (Fin 9)}
    (hx : xBar ∈ (problemT2 a).feasibleSet)
    (hmin : IsLocalMinOn (fejerObj 8) (problemT2 a).feasibleSet xBar)
    (hlicq : (problemT2 a).HasLICQ xBar) :
    ∃ (lam₁ lam₂ u₁ u₂ : ℝ),
      ∇ (fejerObj 8) xBar + lam₁ • ∇ (fejerAutocorr 8 0) xBar +
          lam₂ • ∇ (fejerAutocorr 8 1) xBar - u₁ • ∇ (fejerAutocorr 8 5) xBar -
          u₂ • ∇ (fejerAutocorr 8 6) xBar = 0 ∧
        u₁ * fejerAutocorr 8 5 xBar = 0 ∧ u₂ * fejerAutocorr 8 6 xBar = 0 ∧
        0 ≤ u₁ ∧ 0 ≤ u₂ := by
  rw [problemT2_def] at hx hmin hlicq
  let P := fejerSubproblem 8 a ∅ {5, 6}
  have hobj_eq : P.obj = fejerObj 8 := fejerSubproblem_obj 8 a ∅ {5, 6}
  have heq0 : P.eqCon (Sum.inl 0) = fun x ↦ fejerAutocorr 8 0 x - 1 :=
    funext (fejerSubproblem_eqCon_inl_zero 8 a ∅ {5, 6})
  have heq1 : P.eqCon (Sum.inl 1) = fun x ↦ fejerAutocorr 8 1 x - a :=
    funext (fejerSubproblem_eqCon_inl_one 8 a ∅ {5, 6})
  have hineq_fn : ∀ j : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)},
      P.ineqCon j = fejerAutocorr 8 j.1 := fun j ↦
    funext (fejerSubproblem_ineqCon 8 a ∅ {5, 6} j)
  have hobj_diff : DifferentiableAt ℝ P.obj xBar :=
    hobj_eq ▸ (contDiff_fejerObj 8).contDiffAt.differentiableAt one_ne_zero
  have hineq_c1 : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) xBar := fun j ↦ by
    rw [hineq_fn j]; exact (contDiff_fejerAutocorr 8 j.1).contDiffAt
  have hmin' : IsLocalMinOn P.obj P.feasibleSet xBar := by rwa [hobj_eq]
  obtain ⟨μ, u, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    (P.mem_feasibleSet_iff.mp hx) hmin' hobj_diff
    (fun i ↦ contDiffAt_fejerSubproblem_eqCon 8 a {5, 6} i xBar) hineq_c1 hlicq
  obtain ⟨_, hu_nn, hu_cs, hstat⟩ := (P.isKKTPoint_iff_gradient xBar μ u).mp hkkt
  let j5 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨5, by simp⟩
  let j6 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨6, by simp⟩
  have hj56 : j5 ≠ j6 := by decide
  have hsum_eq : (∑ i, μ i • ∇ (P.eqCon i) xBar) =
      μ (Sum.inl 0) • ∇ (fejerAutocorr 8 0) xBar +
        μ (Sum.inl 1) • ∇ (fejerAutocorr 8 1) xBar := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hempty : (∑ k : {k : ℕ // k ∈ (∅ : Finset ℕ)},
        μ (Sum.inr k) • ∇ (P.eqCon (Sum.inr k)) xBar) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (Finset.notMem_empty k.1 k.2).elim
    rw [hempty, add_zero, heq0, heq1, gradient_sub_const_eq, gradient_sub_const_eq]
  have hsum_ineq : (∑ j, u j • ∇ (P.ineqCon j) xBar) =
      u j5 • ∇ (fejerAutocorr 8 5) xBar + u j6 • ∇ (fejerAutocorr 8 6) xBar := by
    have huniv : (Finset.univ : Finset {k : ℕ // k ∈ ({5, 6} : Finset ℕ)}) = {j5, j6} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      rcases Finset.mem_insert.mp j.2 with h5 | h6
      · exact Or.inl (Subtype.ext h5)
      · exact Or.inr (Subtype.ext (Finset.mem_singleton.mp h6))
    rw [huniv, Finset.sum_pair hj56, hineq_fn j5, hineq_fn j6]
  refine ⟨-μ (Sum.inl 0), -μ (Sum.inl 1), u j5, u j6, ?_, ?_, ?_, hu_nn j5, hu_nn j6⟩
  · rw [hobj_eq, hsum_eq, hsum_ineq] at hstat
    rw [← hstat]; simp only [neg_smul]; abel
  · have h5 := hu_cs j5
    rw [fejerSubproblem_ineqCon] at h5
    exact h5
  · have h6 := hu_cs j6
    rw [fejerSubproblem_ineqCon] at h6
    exact h6

/-- Coercive exterior quadratic penalty convergence for the four degree-8 equality subproblems
$T_{2,1}(a), \ldots, T_{2,4}(a)$. -/
theorem tendsto_quadPenaltyVal_problemT2_subproblems {a : ℝ} :
    ((problemT2_1 a).feasibleSet.Nonempty →
      Tendsto (problemT2_1 a).quadPenaltyVal atTop (𝓝 (t2_1Val a))) ∧
    ((problemT2_2 a).feasibleSet.Nonempty →
      Tendsto (problemT2_2 a).quadPenaltyVal atTop (𝓝 (t2_2Val a))) ∧
    ((problemT2_3 a).feasibleSet.Nonempty →
      Tendsto (problemT2_3 a).quadPenaltyVal atTop (𝓝 (t2_3Val a))) ∧
    ((problemT2_4 a).feasibleSet.Nonempty →
      Tendsto (problemT2_4 a).quadPenaltyVal atTop (𝓝 (t2_4Val a))) :=
  ⟨fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h⟩

/-- **Degree-8 interval reduction**:
`VConst 8 = sInf ((fun a ↦ chi 8 a / (√a - 1)^2) '' [1.6566924, 1.8191095])`. -/
theorem VConst_eight_eq_sInf_Icc :
    VConst 8 = sInf ((fun a : ℝ ↦ chi 8 a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16566924 / 10000000) (18191095 / 10000000)) := by
  rw [VConst_eq_sInf_chi (by norm_num)]
  refine csInf_image_Ioc_eq_Icc_of_pruning (M := 34649489 / 1000000)
    (by norm_num) (by norm_num) fejerBound_eight_gt.le
    (bddBelow_chi_ratio_image 8 _) ?_
    (fun a ha ↦ (chi_ratio_gt_eight_left ha).le)
    (fun a ha _ ↦ (chi_ratio_gt_eight_right ha).le)
  rw [← VConst_eq_sInf_chi (by norm_num)]
  exact VConst_eight_lt_upper.trans (by norm_num)

/-! ### Part 3: Certified Degree-8 Dual Chains, Sharp Enclosure, and Relaxed Infimum -/

private def dualChain_n8_outerL :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((402169, 312500), (3288029, 2500000),
    [(-523, 2500), (-34441, 50000), (-96859, 100000), (-1, 1), (0, 1)],
    [
     (131014455014801885605610392357157689273396289277343750000000,
      45824635330996043946734363150879070883675506878615311307251),
     (23104847933085631954846625321046958095325000000000000000000000,
      7158700386360791545590117067424199215958542865993116772775663),
     (3225600838999141918027127859083872556800000000000000000000000,
      749054014223865580452089523710950434615451989232383247664303),
     (362119966654559825868652135843686791806706436352761,
      783778828761352030751415864098012438962041730009682239),
     (2921146249110241514676819035727122903504265074933778,
      4962810624628358446389066386968302364076775824766515611)]),
  ((410747, 312500), (6578693, 5000000),
    [(-457, 2500), (-67267, 100000), (-3859, 4000), (-1, 1), (-1, 2)],
    [
     (16129232638152338172904998069101562500000000000000000000,
      5663702623279693205699758422022045907868138611883684733),
     (50775901359128434092611328125000000000000000000000000000,
      14879993700903856694148140254746392177138407347415300243),
     (258225782155930217633912606072000000000000000000000000,
      55877659164563704748211027227627933828504683443587051),
     (29770164105889090203802366013770114383487104403,
      43027127629717487107971638146083404038127829034801),
     (11720518721111049803598570954330738249331018292,
      82773329680152012328745875660902565684562332754573)])
]

private def dualChain_n8_inner :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((411087, 312500), (3289419, 2500000),
    [(-9093, 50000), (-1680417, 2500000), (-9646283, 10000000), (-1, 1), (-1, 2)],
    [
     (2013672250915519728651804844562124058052883566284179687500000000000000000000000000,
      706966460615062243681453293736116995767489695089840930395105362001788781888775273),
     (1860835716717865435640332010148206744107730865478515625000000000000000000000000000000,
      544144603942921384889657005281819266090215829922174784415269236149792251175327638733),
     (465911438194005971558886043610253876750000000000000000000000000000000000000000000000,
      100552526942542412937957779041620603712848110034113201016523056330538517139436025897),
     (82886311984261661069546029677691751401614763235887718480050653168741,
      25021516524226057302685311942683551889852954316924626806322826683551056247),
     (80732869437320551613681470435973270999185084687707741102248924875112764,
      68439795166980760103932472039629829036819763200891308499200900562231218778191)]),
  ((6578821, 5000000), (822363, 625000),
    [(-181609, 1000000), (-420021, 625000), (-482297, 500000), (-1, 1), (-1, 2)],
    [
     (37085105130230393088557511084108856551090587500000000000000000000000000000000000000,
      13019349711871223754430772221756707831112062847007243607418101379582311797132427223),
     (14398971532552528238998332748013615789103135466575622558593750000000000000000000000,
      4208160216026479225672867109297322465925443767638418698125231532646005502355694819),
     (1987174425577211448083762521361739984579443359375000000000000000000000000000000,
      428583450466695805322510465254170877419307933153019867315050733210728306692477),
     (1964128124806585987641069241629369348583453722251543041154427974809193,
      386419523349300584403798957734714052151580068438263680852888718142658269731),
     (198126647869894349024719457657295319844414796908701604753856278112332,
      716372345932663813123656392213240108579153063500384923464463688464069528083)]),
  ((6578897, 5000000), (822599, 625000),
    [(-1133, 6250), (-1679649, 2500000), (-9645491, 10000000), (-1, 1), (-1, 2)],
    [
     (8076260059976478122132624772806196759616658053314313292503356933593750000000000,
      2835127315867483349686535997923741349827890117220780603889539564990198253917463),
     (1806346853420856951050725381719499251027500152587890625000000000000000000000000000000,
      527521267542089448319287177143455176372722539562706307031210614668625433145243526669),
     (56817667930892210406782399553852768604750000000000000000000000000000000000000000000000,
      12243409502274547720399190110491131903340713798463653645475272578639502581762295024673),
     (21752475166825021911014418066649197195908400315697451342819258993758149,
      3102288752682069567468061659445613809643164764327324885804093439752997919383),
     (972515698820625990072952898626540020987015612078425151524220084903892,
      805823874616991959385768760924949006943393421584477633940394326367521225973)])
]

private def dualChain_n8_outerR :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((13160413, 10000000), (2661609, 2000000),
    [(-339, 2000), (-33299, 50000), (-12037, 12500), (-1, 1), (0, 1)],
    [
     (320426151879925789116630572182017430666048000000000000,
      112034413055750136156862308498794848612572228808343321),
     (1603055442089512513248035844971356640625000000000000000000,
      455565293014902889851863888322517032293928166407602651243),
     (838653246261332305583977526402331403160095214843750000000,
      175109914379524740600417873866287899648938027725848389291),
     (1583040951873954501832456858869215228389982427,
      1887146904681020216885921742132634336116911164573),
     (119810512310477795089612616615658787113326936606,
      219611179710607740761113514874499257058083350598197)]),
  ((13165881, 10000000), (3417173, 2500000),
    [(-29, 200), (-32791, 50000), (-95983, 100000), (-1, 1), (1, 2)],
    [
     (929192646385665105248094571531250000000000000000000,
      318146644943536148124095332060204810297699798668997),
     (231499655792016302222107885742187500000000000000000000000,
      61924885039649056590071800573310799216430857907699549277),
     (22123316504361655692506250000000000000000000000000000000,
      4314384331271834284216740301583991385688379611143596097),
     (20350039647928348908962828387353616144866843,
      245760143021769243635295168215583935848434600529),
     (5668815659831644753580321928248458984767863316,
      67878358798178143896356693656743196468261424102513)])
]

private def dualChain_n8 :
    List (RatPair × RatPair × List RatPair × List RatPair) :=
  dualChain_n8_outerL ++ dualChain_n8_inner ++ dualChain_n8_outerR

private def negCert_n8_2 : RatPair × RatPair × List RatPair × List RatPair :=
  ((1170783, 1000000), (955313, 500000),
    [(-13, 50), (-71, 100), (-24, 25), (-1, 1)],
    [
     (47042295071312002000000, 12062953386280269783437),
     (45265204276989132800000, 9454747248706157397829),
     (1730005425205791581250, 326025767196764048201),
     (564780887736093553362327, 349825648202127823719673)])

private def negCert_n8_3 : RatPair × RatPair × List RatPair × List RatPair :=
  ((1244051, 1000000), (730271, 500000),
    [(-13, 50), (-71, 100), (-24, 25), (-1, 1)],
    [
     (88708720214843750, 24271254991835881),
     (8222141200000000000, 2301833345036543417),
     (155959915429687500, 47886530119027549),
     (8612566969587483066192, 6217251864943703769317)])

private def negCert_n8_4 : RatPair × RatPair × List RatPair × List RatPair :=
  ((31511, 25000), (16949, 12500),
    [(-13, 50), (-71, 100), (-47, 50), (-1, 1)],
    [
     (660746128356250, 193922485792013),
     (25995526950400000, 9561381828174539),
     (5823088804968750, 2538836224655203),
     (12033912784442229339939, 5559267169247214429589)])

private def negCert_n8_7 : RatPair × RatPair × List RatPair × List RatPair :=
  ((1252697, 1000000), (1316217, 1000000),
    [(-13, 50), (-3, 4), (-24, 25), (-1, 1)],
    [
     (6419551562500, 2059279159093),
     (38594756608, 12843736959),
     (378434375000, 166968580467),
     (223222187307, 158406089161)])

private def negCert_n8_8 : RatPair × RatPair × List RatPair × List RatPair :=
  ((253893, 200000), (658787, 500000),
    [(-6, 25), (-3, 4), (-49, 50), (-1, 1)],
    [
     (1482522234375000, 477974705460529),
     (54031585709568, 15637863763289),
     (108888226562500, 34035350543629),
     (278561622087, 759896193101)])

private theorem checkDualChain_n8 :
    checkDualChain (3453991545, 100000000) [2, 3, 4, 7, 8] [5, 6]
      (16566924, 10000000) (18191095, 10000000) dualChain_n8 = true := by
  decide

private theorem checkDualChain_n8_outerL :
    checkDualChain (3453991549, 100000000) [2, 3, 4, 7, 8] [5, 6]
      (16566924, 10000000) (17305, 10000) dualChain_n8_outerL = true := by
  decide

private theorem checkDualChain_n8_outerR :
    checkDualChain (3453991549, 100000000) [2, 3, 4, 7, 8] [5, 6]
      (17320, 10000) (18191095, 10000000) dualChain_n8_outerR = true := by
  decide

private theorem checkNegCert_n8_2 :
    (checkDualCertNeg (3453991549, 100000000) [3, 4, 7, 8] [5, 6] [2] negCert_n8_2 &&
      rpLe (rpMul negCert_n8_2.1 negCert_n8_2.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul negCert_n8_2.2.1 negCert_n8_2.2.1)) = true := by
  decide

private theorem checkNegCert_n8_3 :
    (checkDualCertNeg (3453991549, 100000000) [2, 4, 7, 8] [5, 6] [3] negCert_n8_3 &&
      rpLe (rpMul negCert_n8_3.1 negCert_n8_3.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul negCert_n8_3.2.1 negCert_n8_3.2.1)) = true := by
  decide

private theorem checkNegCert_n8_4 :
    (checkDualCertNeg (3453991549, 100000000) [2, 3, 7, 8] [5, 6] [4] negCert_n8_4 &&
      rpLe (rpMul negCert_n8_4.1 negCert_n8_4.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul negCert_n8_4.2.1 negCert_n8_4.2.1)) = true := by
  decide

private theorem checkNegCert_n8_7 :
    (checkDualCertNeg (3453991549, 100000000) [2, 3, 4, 8] [5, 6] [7] negCert_n8_7 &&
      rpLe (rpMul negCert_n8_7.1 negCert_n8_7.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul negCert_n8_7.2.1 negCert_n8_7.2.1)) = true := by
  decide

private theorem checkNegCert_n8_8 :
    (checkDualCertNeg (3453991549, 100000000) [2, 3, 4, 7] [5, 6] [8] negCert_n8_8 &&
      rpLe (rpMul negCert_n8_8.1 negCert_n8_8.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul negCert_n8_8.2.1 negCert_n8_8.2.1)) = true := by
  decide

/-- Certified dual lower bound `34.53991545 ≤ chi 8 a / (√a - 1)^2` for all
`a ∈ [1.6566924, 1.8191095]`. -/
theorem chi_eight_ratio_ge_lower {a : ℝ}
    (ha : a ∈ Set.Icc (16566924 / 10000000 : ℝ) (18191095 / 10000000)) :
    (3453991545 / 100000000 : ℝ) ≤ chi 8 a / (Real.sqrt a - 1) ^ 2 := by
  have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 8) :=
    ⟨by linarith [ha.1], ha.2.trans fejerBound_eight_gt.le⟩
  have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos
      (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
  rw [le_div_iff₀ hden, chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty (by norm_num) ha_ioc).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hbound := normalizedCosinePolySet_cheb_ratio_ge (by norm_num) checkDualChain_n8
    (fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by simpa [ratPairVal_mk] using ha) hf
  rw [ratPairVal_mk] at hbound
  have hbound' : (3453991545 / 100000000 : ℝ) ≤ (f 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
    linarith [hbound]
  exact (le_div_iff₀ hden).mp hbound'

/-- Certified global lower bound `34.53991545 ≤ VConst 8`. -/
theorem VConst_eight_ge_lower : (3453991545 / 100000000 : ℝ) ≤ VConst 8 := by
  rw [VConst_eight_eq_sInf_Icc]
  refine le_csInf ⟨_, 16566924 / 10000000, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact chi_eight_ratio_ge_lower ha

/-- Sharp 8-decimal rational enclosure `34.53991545 ≤ VConst 8 < 34.53991549` validating
Theorem 1.2. -/
theorem VConst_eight_bounds :
    (3453991545 / 100000000 : ℝ) ≤ VConst 8 ∧ VConst 8 < 3453991549 / 100000000 :=
  ⟨VConst_eight_ge_lower, VConst_eight_lt_upper⟩

private lemma negCert_inner_bound {a : ℝ} {c : ℕ → ℝ} {k : ℕ} {dropped : List ℕ}
    {cert : RatPair × RatPair × List RatPair × List RatPair}
    (hchk : (checkDualCertNeg (3453991549, 100000000) dropped [5, 6] [k] cert &&
      rpLe (rpMul cert.1 cert.1) (17305, 10000) &&
      rpLe (17320, 10000) (rpMul cert.2.1 cert.2.1)) = true)
    (ha : a ∈ Set.Icc (17305 / 10000 : ℝ) (17320 / 10000))
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ j ∈ Finset.Icc 2 8,
      j ∈ dropped ∨ j ∈ ([5, 6] : List ℕ) ∨ j ∈ ([k] : List ℕ) ∨ c j = 0)
    (hkept : ∀ j ∈ ([5, 6] : List ℕ), 0 ≤ c j) (hneg : c k ≤ 0)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ j ∈ Finset.range 9, c j * (Polynomial.Chebyshev.T ℝ j).eval t) :
    (3453991549 / 100000000 : ℝ) ≤
      (∑ j ∈ Finset.Icc 1 8, c j) / (Real.sqrt a - 1) ^ 2 := by
  simp only [Bool.and_eq_true] at hchk
  have h := ratio_ge_of_checkDualCertNeg_Icc (n := 8) (by norm_num) hchk.1.1
    (by norm_num) (by norm_num) hchk.1.2 hchk.2
    (by simpa [ratPairVal_mk] using ha) hc0 hc1 hcov hkept
    (fun j hj ↦ by rcases List.mem_singleton.mp hj with rfl; exact hneg) hpoly
  rw [ratPairVal_mk] at h
  linarith [h]

private lemma VConst_eight_le_fejerObj_div_of_feasible {a : ℝ}
    (ha : a ∈ Set.Icc (16566924 / 10000000 : ℝ) (18191095 / 10000000))
    {x : EuclideanSpace ℝ (Fin 9)} (hx : x ∈ (problemT2 a).feasibleSet) :
    VConst 8 ≤ fejerObj 8 x / (Real.sqrt a - 1) ^ 2 := by
  rw [problemT2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  rcases hx with ⟨hx0, hx1, _, hx_ineq⟩
  have hx5 : 0 ≤ fejerAutocorr 8 5 x := hx_ineq 5 (by simp)
  have hx6 : 0 ≤ fejerAutocorr 8 6 x := hx_ineq 6 (by simp)
  let c : ℕ → ℝ := fun j ↦ cosineCoeff j (fejerCosinePoly 8 x)
  have hck : ∀ j ≤ 8, c j = fejerAutocorr 8 j x := fun j hj ↦ cosineCoeff_fejerCosinePoly hj x
  have hc0 : c 0 = 1 := by rw [hck 0 (by omega), hx0]
  have hc1 : c 1 = a := by rw [hck 1 (by omega), hx1]
  have hsum : ∑ j ∈ Finset.Icc 1 8, c j = fejerObj 8 x := by
    have hsub := (isCosinePoly_fejerCosinePoly 8 x).eval_zero_sub_cosineCoeff_zero
    rw [fejerObj_eq_fejerCosinePoly_zero_sub_one, ← hsub]
    change fejerCosinePoly 8 x 0 - c 0 = _
    rw [hc0]
  have hkept : ∀ j ∈ ([5, 6] : List ℕ), 0 ≤ c j := by
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj'
    · rw [hck 5 (by omega)]; exact hx5
    · rcases List.mem_singleton.mp hj' with rfl
      rw [hck 6 (by omega)]; exact hx6
  have hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ j ∈ Finset.range 9, c j * (Polynomial.Chebyshev.T ℝ j).eval t := fun t ht ↦ by
    have hval : (∑ j ∈ Finset.range 9, c j * (Polynomial.Chebyshev.T ℝ j).eval t) =
        fejerCosinePoly 8 x (Real.arccos t) := by
      rw [(isCosinePoly_fejerCosinePoly 8 x).eq_sum_cosineCoeff (Real.arccos t)]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos j ht]
    rw [hval]
    exact fejerCosinePoly_nonneg 8 x (Real.arccos t)
  rcases le_or_gt a (17305 / 10000 : ℝ) with haL | haL
  · have hbd := ratio_ge_of_chebyshevDualChain (n := 8) (by norm_num) checkDualChain_n8_outerL
      (by simpa [ratPairVal_mk] using And.intro ha.1 haL) hc0 hc1
      (fun j hj ↦ by
        have hj' := Finset.mem_Icc.mp hj
        rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
          rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
      hkept hpoly
    rw [ratPairVal_mk, hsum] at hbd
    exact VConst_eight_lt_upper.le.trans (by linarith)
  · rcases le_or_gt (17320 / 10000 : ℝ) a with haR | haR
    · have hbd := ratio_ge_of_chebyshevDualChain (n := 8) (by norm_num) checkDualChain_n8_outerR
        (by simpa [ratPairVal_mk] using And.intro haR ha.2) hc0 hc1
        (fun j hj ↦ by
          have hj' := Finset.mem_Icc.mp hj
          rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
            rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
        hkept hpoly
      rw [ratPairVal_mk, hsum] at hbd
      exact VConst_eight_lt_upper.le.trans (by linarith)
    · have ha_mid : a ∈ Set.Icc (17305 / 10000 : ℝ) (17320 / 10000) := ⟨haL.le, haR.le⟩
      by_cases hpos : ∀ k ∈ ({2, 3, 4, 7, 8} : Finset ℕ), 0 ≤ fejerAutocorr 8 k x
      · have hmem : fejerCosinePoly 8 x ∈ cosinePolySet 8 := by
          rw [mem_cosinePolySet_iff]
          refine ⟨isCosinePoly_fejerCosinePoly 8 x, fun k hk ↦ ?_, ?_, ?_,
            fejerCosinePoly_nonneg 8 x⟩
          · rw [cosineCoeff_fejerCosinePoly hk]
            rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨
                k = 6 ∨ k = 7 ∨ k = 8) with
                rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · linarith
            · linarith [ha.1]
            · exact hpos 2 (by simp)
            · exact hpos 3 (by simp)
            · exact hpos 4 (by simp)
            · exact hx5
            · exact hx6
            · exact hpos 7 (by simp)
            · exact hpos 8 (by simp)
          · rw [cosineCoeff_fejerCosinePoly (by omega), hx0]; norm_num
          · rw [cosineCoeff_fejerCosinePoly (by omega),
              cosineCoeff_fejerCosinePoly (by omega), hx0, hx1]
            linarith [ha.1]
        have hv := VConst_le_of_mem_cosinePolySet hmem
        rw [vFunctional_def, cosineCoeff_fejerCosinePoly (by omega),
          cosineCoeff_fejerCosinePoly (by omega), hx0, hx1, Real.sqrt_one,
          ← fejerObj_eq_fejerCosinePoly_zero_sub_one] at hv
        exact hv
      · push Not at hpos
        obtain ⟨k, hk_mem, hk_neg⟩ := hpos
        have hk_cases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 7 ∨ k = 8 := by
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hk_mem
        have hbd : (3453991549 / 100000000 : ℝ) ≤
            (∑ j ∈ Finset.Icc 1 8, c j) / (Real.sqrt a - 1) ^ 2 := by
          rcases hk_cases with rfl | rfl | rfl | rfl | rfl
          · exact negCert_inner_bound checkNegCert_n8_2 ha_mid hc0 hc1
              (fun j hj ↦ by
                have hj' := Finset.mem_Icc.mp hj
                rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              hkept (by rw [hck 2 (by omega)]; exact hk_neg.le) hpoly
          · exact negCert_inner_bound checkNegCert_n8_3 ha_mid hc0 hc1
              (fun j hj ↦ by
                have hj' := Finset.mem_Icc.mp hj
                rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              hkept (by rw [hck 3 (by omega)]; exact hk_neg.le) hpoly
          · exact negCert_inner_bound checkNegCert_n8_4 ha_mid hc0 hc1
              (fun j hj ↦ by
                have hj' := Finset.mem_Icc.mp hj
                rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              hkept (by rw [hck 4 (by omega)]; exact hk_neg.le) hpoly
          · exact negCert_inner_bound checkNegCert_n8_7 ha_mid hc0 hc1
              (fun j hj ↦ by
                have hj' := Finset.mem_Icc.mp hj
                rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              hkept (by rw [hck 7 (by omega)]; exact hk_neg.le) hpoly
          · exact negCert_inner_bound checkNegCert_n8_8 ha_mid hc0 hc1
              (fun j hj ↦ by
                have hj' := Finset.mem_Icc.mp hj
                rcases (by omega : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8) with
                  rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              hkept (by rw [hck 8 (by omega)]; exact hk_neg.le) hpoly
        rw [hsum] at hbd
        exact VConst_eight_lt_upper.le.trans hbd

/-- Exact relaxed infimum identity for $V_8$ over $T_2(a)$ (Section 8 theorem). -/
theorem VConst_eight_eq_sInf_t2Val :
    VConst 8 = sInf ((fun a : ℝ ↦ t2Val a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16566924 / 10000000) (18191095 / 10000000)) := by
  let I : Set ℝ := Set.Icc (16566924 / 10000000) (18191095 / 10000000)
  have hI_ne : I.Nonempty := ⟨16566924 / 10000000, le_rfl, by norm_num⟩
  have hV_le_t2 : ∀ a ∈ I, VConst 8 ≤ t2Val a / (Real.sqrt a - 1) ^ 2 := by
    intro a ha
    have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 8) :=
      ⟨by linarith [ha.1], ha.2.trans fejerBound_eight_gt.le⟩
    have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
      sq_pos_of_pos
        (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
    rw [le_div_iff₀ hden, t2Val_def, (problemT2 a).optVal_eq_sInf, problemT2_def,
      fejerSubproblem_obj]
    refine le_csInf (((t2Val_le_chi_eight ha_ioc).1).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (le_div_iff₀ hden).mp (VConst_eight_le_fejerObj_div_of_feasible ha hx)
  let S : Set ℝ := (fun a : ℝ ↦ t2Val a / (Real.sqrt a - 1) ^ 2) '' I
  have hS_bdd : BddBelow S := ⟨VConst 8, by rintro _ ⟨a, ha, rfl⟩; exact hV_le_t2 a ha⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hV_le_t2 a ha
  · rw [VConst_eight_eq_sInf_Icc]
    refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 8) :=
      ⟨by linarith [ha.1], ha.2.trans fejerBound_eight_gt.le⟩
    exact (csInf_le hS_bdd ⟨a, ha, rfl⟩).trans
      (div_le_div_of_nonneg_right (t2Val_le_chi_eight ha_ioc).2 (sq_nonneg _))

/-! ### Part 4: Section 8 Source Discrepancies -/

/-- The 7-digit rounded candidate vector `t` printed in Section 8 of `arXiv:2411.01385v2`. -/
noncomputable def sec8PaperT : EuclideanSpace ℝ (Fin 9) :=
  WithLp.toLp 2 ![1246536 / 10000000, 3805581 / 10000000, 5968565 / 10000000,
    5888198 / 10000000, 3562317 / 10000000, 912429 / 10000000,
    -315349 / 10000000, -146819 / 10000000, 159473 / 10000000]

theorem sec8PaperT_def :
    sec8PaperT = WithLp.toLp 2 ![1246536 / 10000000, 3805581 / 10000000, 5968565 / 10000000,
      5888198 / 10000000, 3562317 / 10000000, 912429 / 10000000,
      -315349 / 10000000, -146819 / 10000000, 159473 / 10000000] := by
  rfl

@[simp]
theorem sec8PaperT_apply (i : Fin 9) :
    sec8PaperT i = (![1246536 / 10000000, 3805581 / 10000000, 5968565 / 10000000,
      5888198 / 10000000, 3562317 / 10000000, 912429 / 10000000,
      -315349 / 10000000, -146819 / 10000000, 159473 / 10000000] : Fin 9 → ℝ) i := by
  rfl

/-- The rounded Section 8 vector `sec8PaperT` violates the unit-norm equality constraint
`H_1(t) = 1`: `fejerAutocorr 8 0 sec8PaperT > 1`. -/
theorem sec8PaperT_autocorr_zero_gt_one : 1 < fejerAutocorr 8 0 sec8PaperT := by
  rw [fejerAutocorr_eight_zero]
  simp only [sec8PaperT_apply]
  norm_num

/-- The rounded Section 8 vector `sec8PaperT` violates the nonnegativity constraint
`G_4(t) ≥ 0`: `fejerAutocorr 8 5 sec8PaperT < 0`. -/
theorem sec8PaperT_autocorr_five_lt_zero : fejerAutocorr 8 5 sec8PaperT < 0 := by
  rw [fejerAutocorr_eight_pos (by norm_num) (by norm_num)]
  simp only [Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, sec8PaperT_apply]
  norm_num

/-- For every `a : ℝ`, the rounded Section 8 vector `sec8PaperT` is infeasible for `problemT2 a`,
violating both `H_1 = 1` (`sec8PaperT_autocorr_zero_gt_one`) and `G_4 ≥ 0`
(`sec8PaperT_autocorr_five_lt_zero`). -/
theorem sec8PaperT_not_feasible (a : ℝ) : sec8PaperT ∉ (problemT2 a).feasibleSet := by
  intro hx
  rw [problemT2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have h5 : 0 ≤ fejerAutocorr 8 5 sec8PaperT := hx.2.2.2 5 (by simp)
  linarith [sec8PaperT_autocorr_five_lt_zero]

end Papers.arxiv_2411_01385

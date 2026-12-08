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
# Degree-7 Primal Witness, Section 7 Reductions, and Certified Bounds for $V_7$

This module formalizes the primal rational Fejér witness `x7WitnessVec` establishing
`VConst 7 < 34.64948739` (strictly refuting the exact equality `34.6494874` in Theorem 1.1 and
Section 7), together with the Section 7 interval reduction (`Theorem 7.1`), nonlinear programming
relaxations (`S_1`, `S_2`, `S_{2,1..4}`), KKT optimality under LICQ, coercive quadratic penalty
convergence, certified Chebyshev dual lower bounds `34.64948735 ≤ VConst 7`, exact relaxed
infimum identity `VConst 7 = sInf (s2Val a / (√a - 1)^2)` over `[1.6456659, 1.8231801]`, and
refutations of the Section 7 printed witness and proof value.

## Main declarations

* Primal Fejér witness and upper bounds: `x7WitnessVec`, `x7WitnessVec_def`,
  `x7WitnessVec_apply`, `fejerCosinePoly_x7WitnessVec_mem`,
  `vFunctional_fejerCosinePoly_x7WitnessVec_lt`, `VConst_seven_lt_upper`, `VConst_seven_lt_paper`.
* Section 7 ($n = 7$) optimization problems and reductions: `problemS2`, `problemS2_1`,
  `problemS2_2`, `problemS2_3`, `problemS2_4`, `s1Val`, `s2Val`, `s2_1Val`, `s2_2Val`, `s2_3Val`,
  `s2_4Val`, `chi_seven_eq_s1Val`, `s2Val_le_chi_seven`, `chi_seven_eq_s2Val_of_isMinOn`,
  `le_s2Val_of_forall_subproblems`, `exists_kkt_problemS2_of_isLocalMinOn_hasLICQ`,
  `tendsto_quadPenaltyVal_problemS2_subproblems`, `VConst_seven_eq_sInf_Icc`.
* Certified degree-7 lower bounds and relaxed equality: `chi_seven_ratio_ge_lower`,
  `VConst_seven_ge_lower`, `VConst_seven_bounds`, `VConst_seven_eq_sInf_s2Val`.
* Section 7 errata refutations: `sec7PaperS`, `sec7PaperS_def`, `sec7PaperS_apply`,
  `sec7PaperS_not_feasible`, `paper_v7_proof_val_lt_VConst_seven`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 1 (Theorem 1.1, lines 189--192) and Section 7 (`\label{th7.1}`,
  `S_1`, `S_2`, `S_{2,1..4}`, lines 1623--1855): `x7WitnessVec`, `problemS2`, `problemS2_1..4`,
  `VConst_seven_eq_sInf_Icc`, `VConst_seven_bounds`, `VConst_seven_eq_sInf_s2Val`.

## Formalization Notes

* `arXiv:2411.01385v2`, Section 1 (Theorem 1.1, lines 189--192) and Section 7 (lines 1696, 1852):
  the paper states exact equality `V_7 = 34.6494874`, whereas the true extremal value lies in
  `[34.64948735, 34.64948739)`, strictly below `34.6494874` (`VConst_seven_bounds`,
  `VConst_seven_lt_paper`).
* `arXiv:2411.01385v2`, Section 7 (lines 1699--1700, 1826--1827): the printed solution vector
  `sec7PaperS` reports `0.1055656` for the final coordinate (in place of `0.01055656...`), which
  gives `fejerAutocorr 7 0 sec7PaperS > 1` so `sec7PaperS ∉ (problemS2 a).feasibleSet` for every
  `a` (`sec7PaperS_not_feasible`).
* `arXiv:2411.01385v2`, Section 7 (line 1824): the proof reports the numerical infimum as
  `34.64948641`, which lies strictly below `VConst 7` (`paper_v7_proof_val_lt_VConst_seven`).
-/

public section

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Polynomial

/-! ### Part 1: Primal Rational Fejér Witness `x7WitnessVec` and Upper Bounds on `VConst 7` -/

/-- Exact rational Fejér witness vector in `EuclideanSpace ℝ (Fin 8)` achieving
`vFunctional (fejerCosinePoly 7 x7WitnessVec) < 34.64948739`. -/
noncomputable def x7WitnessVec : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![1685902627 / 10000000000, 901263321 / 2000000000,
    6267576663 / 10000000000, 5454191069 / 10000000000,
    1378267353 / 5000000000, 361770161 / 10000000000,
    -282170549 / 10000000000, 26391403 / 2500000000]

theorem x7WitnessVec_def :
    x7WitnessVec = WithLp.toLp 2 ![1685902627 / 10000000000, 901263321 / 2000000000,
      6267576663 / 10000000000, 5454191069 / 10000000000,
      1378267353 / 5000000000, 361770161 / 10000000000,
      -282170549 / 10000000000, 26391403 / 2500000000] := by
  rfl

@[simp]
theorem x7WitnessVec_apply (i : Fin 8) :
    x7WitnessVec i = (![1685902627 / 10000000000, 901263321 / 2000000000,
      6267576663 / 10000000000, 5454191069 / 10000000000,
      1378267353 / 5000000000, 361770161 / 10000000000,
      -282170549 / 10000000000, 26391403 / 2500000000] : Fin 8 → ℝ) i := by
  rfl

private lemma x7WitnessVec_autocorr0 :
    fejerAutocorr 7 0 x7WitnessVec = 50000000003949086893 / 50000000000000000000 := by
  rw [fejerAutocorr_zero, Fin.sum_univ_eight]
  simp only [x7WitnessVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma x7WitnessVec_autocorr1 :
    fejerAutocorr 7 1 x7WitnessVec = 429627435196343661 / 250000000000000000 := by
  rw [fejerAutocorr_pos 7 (by omega), Fin.sum_univ_eight]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
    show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
    show (7 : Fin 8).val = 7 from rfl, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false,
    x7WitnessVec_apply]
  norm_num

private lemma x7WitnessVec_autocorr_nonneg (k : ℕ) (hk : k ≤ 7) :
    0 ≤ fejerAutocorr 7 k x7WitnessVec := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [x7WitnessVec_autocorr0]; norm_num
  · rw [x7WitnessVec_autocorr1]; norm_num
  all_goals
    rw [fejerAutocorr_pos 7 (by omega), Fin.sum_univ_eight]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
      show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
      show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
      show (7 : Fin 8).val = 7 from rfl, Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false,
      x7WitnessVec_apply]
    norm_num

private lemma x7WitnessVec_eval_zero :
    fejerCosinePoly 7 x7WitnessVec 0 = (10427843447 / 5000000000 : ℝ) ^ 2 := by
  rw [fejerCosinePoly_zero, Fin.sum_univ_eight]
  simp only [x7WitnessVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The Fejér cosine polynomial generated by `x7WitnessVec` belongs to `cosinePolySet 7`. -/
theorem fejerCosinePoly_x7WitnessVec_mem :
    fejerCosinePoly 7 x7WitnessVec ∈ cosinePolySet 7 := by
  rw [mem_cosinePolySet_iff]
  refine ⟨isCosinePoly_fejerCosinePoly 7 x7WitnessVec, fun k hk ↦ ?_, ?_, ?_,
    fejerCosinePoly_nonneg 7 x7WitnessVec⟩
  · rw [cosineCoeff_fejerCosinePoly hk]
    exact x7WitnessVec_autocorr_nonneg k hk
  · rw [cosineCoeff_fejerCosinePoly (by omega), x7WitnessVec_autocorr0]
    norm_num
  · rw [cosineCoeff_fejerCosinePoly (by omega), cosineCoeff_fejerCosinePoly (by omega),
      x7WitnessVec_autocorr0, x7WitnessVec_autocorr1]
    norm_num

/-- Sharp upper bound `vFunctional (fejerCosinePoly 7 x7WitnessVec) < 34.64948739`. -/
theorem vFunctional_fejerCosinePoly_x7WitnessVec_lt :
    vFunctional (fejerCosinePoly 7 x7WitnessVec) < 3464948739 / 100000000 := by
  rw [vFunctional_def, cosineCoeff_fejerCosinePoly (by omega),
    cosineCoeff_fejerCosinePoly (by omega), x7WitnessVec_eval_zero, x7WitnessVec_autocorr0,
    x7WitnessVec_autocorr1]
  set a0 : ℝ := 50000000003949086893 / 50000000000000000000
  set a1 : ℝ := 429627435196343661 / 250000000000000000
  set num : ℝ := (10427843447 / 5000000000 : ℝ) ^ 2 - a0
  set U : ℝ := 3464948739 / 100000000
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

/-- Strict upper bound `VConst 7 < 34.64948739`. -/
theorem VConst_seven_lt_upper : VConst 7 < 3464948739 / 100000000 :=
  (VConst_le_of_mem_cosinePolySet fejerCosinePoly_x7WitnessVec_mem).trans_lt
    vFunctional_fejerCosinePoly_x7WitnessVec_lt

/-- Strict refutation of the exact rational equality `V_7 = 34.6494874` in Theorem 1.1 and
Section 7. -/
theorem VConst_seven_lt_paper : VConst 7 < 346494874 / 10000000 :=
  VConst_seven_lt_upper.trans (by norm_num)

/-! ### Part 2: Section 7 ($S_1$, $S_2$, $S_{2,1..4}$, KKT, Penalty, and `VConst 7`) -/

/-- The relaxed degree-7 problem $S_2(a)$ retaining the inequalities $G_4, G_5 \ge 0$. -/
noncomputable def problemS2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 8))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} :=
  fejerSubproblem 7 a ∅ {5, 6}

theorem problemS2_def (a : ℝ) : problemS2 a = fejerSubproblem 7 a ∅ {5, 6} := by rfl

/-- Equality subproblem $S_{2,1}(a)$ with neither $G_4$ nor $G_5$ active. -/
noncomputable def problemS2_1 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 8))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 7 a ∅ ∅

theorem problemS2_1_def (a : ℝ) : problemS2_1 a = fejerSubproblem 7 a ∅ ∅ := by rfl

/-- Equality subproblem $S_{2,2}(a)$ imposing $G_4(\mathbf{x}) = 0$. -/
noncomputable def problemS2_2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 8))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 7 a {5} ∅

theorem problemS2_2_def (a : ℝ) : problemS2_2 a = fejerSubproblem 7 a {5} ∅ := by rfl

/-- Equality subproblem $S_{2,3}(a)$ imposing $G_5(\mathbf{x}) = 0$. -/
noncomputable def problemS2_3 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 8))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 7 a {6} ∅

theorem problemS2_3_def (a : ℝ) : problemS2_3 a = fejerSubproblem 7 a {6} ∅ := by rfl

/-- Equality subproblem $S_{2,4}(a)$ imposing $G_4(\mathbf{x}) = G_5(\mathbf{x}) = 0$. -/
noncomputable def problemS2_4 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 8))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5, 6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 7 a {5, 6} ∅

theorem problemS2_4_def (a : ℝ) : problemS2_4 a = fejerSubproblem 7 a {5, 6} ∅ := by rfl

/-- Optimal value $s_1(a)$ of `problemP1 7 a`. -/
noncomputable def s1Val (a : ℝ) : ℝ := (problemP1 7 a).optVal

theorem s1Val_def (a : ℝ) : s1Val a = (problemP1 7 a).optVal := by rfl

/-- Optimal value $s_2(a)$ of `problemS2 a`. -/
noncomputable def s2Val (a : ℝ) : ℝ := (problemS2 a).optVal

theorem s2Val_def (a : ℝ) : s2Val a = (problemS2 a).optVal := by rfl

/-- Optimal value $s_{2,1}(a)$ of `problemS2_1 a`. -/
noncomputable def s2_1Val (a : ℝ) : ℝ := (problemS2_1 a).optVal

theorem s2_1Val_def (a : ℝ) : s2_1Val a = (problemS2_1 a).optVal := by rfl

/-- Optimal value $s_{2,2}(a)$ of `problemS2_2 a`. -/
noncomputable def s2_2Val (a : ℝ) : ℝ := (problemS2_2 a).optVal

theorem s2_2Val_def (a : ℝ) : s2_2Val a = (problemS2_2 a).optVal := by rfl

/-- Optimal value $s_{2,3}(a)$ of `problemS2_3 a`. -/
noncomputable def s2_3Val (a : ℝ) : ℝ := (problemS2_3 a).optVal

theorem s2_3Val_def (a : ℝ) : s2_3Val a = (problemS2_3 a).optVal := by rfl

/-- Optimal value $s_{2,4}(a)$ of `problemS2_4 a`. -/
noncomputable def s2_4Val (a : ℝ) : ℝ := (problemS2_4 a).optVal

theorem s2_4Val_def (a : ℝ) : s2_4Val a = (problemS2_4 a).optVal := by rfl

/-- Equivalence `chi 7 a = s1Val a` with feasibility and attainment on `a ∈ (1, fejerBound 7]`. -/
theorem chi_seven_eq_s1Val {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 7)) :
    (problemP1 7 a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 7 a).feasibleSet, IsMinOn (fejerObj 7) (problemP1 7 a).feasibleSet x) ∧
      chi 7 a = s1Val a := by
  rw [s1Val_def]
  exact chi_eq_optVal_problemP1 (by norm_num) ha

/-- Relaxation inequality `s2Val a ≤ chi 7 a` and nonemptiness of `problemS2 a`. -/
theorem s2Val_le_chi_seven {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 7)) :
    (problemS2 a).feasibleSet.Nonempty ∧ s2Val a ≤ chi 7 a := by
  rw [problemS2_def, s2Val_def]
  exact optVal_fejerSubproblem_le_chi (by norm_num) ha (by decide)

/-- Exact match `s2Val a = chi 7 a` whenever a global minimizer of `problemS2 a` satisfies all
degree-7 autocorrelation nonnegativity constraints. -/
theorem chi_seven_eq_s2Val_of_isMinOn {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 7))
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ (problemS2 a).feasibleSet)
    (hmin : IsMinOn (fejerObj 7) (problemS2 a).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 7, 0 ≤ fejerAutocorr 7 k x) :
    x ∈ (problemP1 7 a).feasibleSet ∧
      IsMinOn (fejerObj 7) (problemP1 7 a).feasibleSet x ∧
      s2Val a = chi 7 a ∧ chi 7 a = fejerObj 7 x := by
  rw [problemS2_def] at hx hmin
  rw [s2Val_def, problemS2_def]
  exact optVal_fejerSubproblem_eq_chi_of_isMinOn (by norm_num) ha (by decide) hx hmin hfull

/-- Four-way active-set lower bound for `s2Val a` from the equality subproblems
$S_{2,1}(a), \ldots, S_{2,4}(a)$. -/
theorem le_s2Val_of_forall_subproblems {a c : ℝ}
    (hfeas : (problemS2 a).feasibleSet.Nonempty)
    (h1 : (problemS2_1 a).feasibleSet.Nonempty → c ≤ s2_1Val a)
    (h2 : (problemS2_2 a).feasibleSet.Nonempty → c ≤ s2_2Val a)
    (h3 : (problemS2_3 a).feasibleSet.Nonempty → c ≤ s2_3Val a)
    (h4 : (problemS2_4 a).feasibleSet.Nonempty → c ≤ s2_4Val a) :
    c ≤ s2Val a := by
  rw [problemS2_def] at hfeas
  rw [s2Val_def, problemS2_def]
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

/-- KKT first-order necessary conditions for `problemS2 a` at a local minimizer
satisfying LICQ. -/
theorem exists_kkt_problemS2_of_isLocalMinOn_hasLICQ {a : ℝ}
    {xBar : EuclideanSpace ℝ (Fin 8)}
    (hx : xBar ∈ (problemS2 a).feasibleSet)
    (hmin : IsLocalMinOn (fejerObj 7) (problemS2 a).feasibleSet xBar)
    (hlicq : (problemS2 a).HasLICQ xBar) :
    ∃ (lam₁ lam₂ u₁ u₂ : ℝ),
      ∇ (fejerObj 7) xBar + lam₁ • ∇ (fejerAutocorr 7 0) xBar +
          lam₂ • ∇ (fejerAutocorr 7 1) xBar - u₁ • ∇ (fejerAutocorr 7 5) xBar -
          u₂ • ∇ (fejerAutocorr 7 6) xBar = 0 ∧
        u₁ * fejerAutocorr 7 5 xBar = 0 ∧ u₂ * fejerAutocorr 7 6 xBar = 0 ∧
        0 ≤ u₁ ∧ 0 ≤ u₂ := by
  rw [problemS2_def] at hx hmin hlicq
  let P := fejerSubproblem 7 a ∅ {5, 6}
  have hobj_eq : P.obj = fejerObj 7 := fejerSubproblem_obj 7 a ∅ {5, 6}
  have heq0 : P.eqCon (Sum.inl 0) = fun x ↦ fejerAutocorr 7 0 x - 1 :=
    funext (fejerSubproblem_eqCon_inl_zero 7 a ∅ {5, 6})
  have heq1 : P.eqCon (Sum.inl 1) = fun x ↦ fejerAutocorr 7 1 x - a :=
    funext (fejerSubproblem_eqCon_inl_one 7 a ∅ {5, 6})
  have hineq_fn : ∀ j : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)},
      P.ineqCon j = fejerAutocorr 7 j.1 := fun j ↦
    funext (fejerSubproblem_ineqCon 7 a ∅ {5, 6} j)
  have hobj_diff : DifferentiableAt ℝ P.obj xBar :=
    hobj_eq ▸ (contDiff_fejerObj 7).contDiffAt.differentiableAt one_ne_zero
  have hineq_c1 : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) xBar := fun j ↦ by
    rw [hineq_fn j]; exact (contDiff_fejerAutocorr 7 j.1).contDiffAt
  have hmin' : IsLocalMinOn P.obj P.feasibleSet xBar := by rwa [hobj_eq]
  obtain ⟨μ, u, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    (P.mem_feasibleSet_iff.mp hx) hmin' hobj_diff
    (fun i ↦ contDiffAt_fejerSubproblem_eqCon 7 a {5, 6} i xBar) hineq_c1 hlicq
  obtain ⟨_, hu_nn, hu_cs, hstat⟩ := (P.isKKTPoint_iff_gradient xBar μ u).mp hkkt
  let j5 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨5, by simp⟩
  let j6 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨6, by simp⟩
  have hj56 : j5 ≠ j6 := by decide
  have hsum_eq : (∑ i, μ i • ∇ (P.eqCon i) xBar) =
      μ (Sum.inl 0) • ∇ (fejerAutocorr 7 0) xBar +
        μ (Sum.inl 1) • ∇ (fejerAutocorr 7 1) xBar := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hempty : (∑ k : {k : ℕ // k ∈ (∅ : Finset ℕ)},
        μ (Sum.inr k) • ∇ (P.eqCon (Sum.inr k)) xBar) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (Finset.notMem_empty k.1 k.2).elim
    rw [hempty, add_zero, heq0, heq1, gradient_sub_const_eq, gradient_sub_const_eq]
  have hsum_ineq : (∑ j, u j • ∇ (P.ineqCon j) xBar) =
      u j5 • ∇ (fejerAutocorr 7 5) xBar + u j6 • ∇ (fejerAutocorr 7 6) xBar := by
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

/-- Coercive exterior quadratic penalty convergence for the four degree-7 equality subproblems
$S_{2,1}(a), \ldots, S_{2,4}(a)$. -/
theorem tendsto_quadPenaltyVal_problemS2_subproblems {a : ℝ} :
    ((problemS2_1 a).feasibleSet.Nonempty →
      Tendsto (problemS2_1 a).quadPenaltyVal atTop (𝓝 (s2_1Val a))) ∧
    ((problemS2_2 a).feasibleSet.Nonempty →
      Tendsto (problemS2_2 a).quadPenaltyVal atTop (𝓝 (s2_2Val a))) ∧
    ((problemS2_3 a).feasibleSet.Nonempty →
      Tendsto (problemS2_3 a).quadPenaltyVal atTop (𝓝 (s2_3Val a))) ∧
    ((problemS2_4 a).feasibleSet.Nonempty →
      Tendsto (problemS2_4 a).quadPenaltyVal atTop (𝓝 (s2_4Val a))) :=
  ⟨fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h⟩

/-- **Degree-7 interval reduction (Theorem 7.1)**:
`VConst 7 = sInf ((fun a ↦ chi 7 a / (√a - 1)^2) '' [1.6456659, 1.8231801])`. -/
theorem VConst_seven_eq_sInf_Icc :
    VConst 7 = sInf ((fun a : ℝ ↦ chi 7 a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (18231801 / 10000000)) := by
  rw [VConst_eq_sInf_chi (by norm_num)]
  refine csInf_image_Ioc_eq_Icc_of_pruning (M := 34899226 / 1000000)
    (by norm_num) (by norm_num) (fejerBound_ge_six_gt (n := 7) (by norm_num)).le
    (bddBelow_chi_ratio_image 7 _) ?_
    (fun a ha ↦ (chi_ratio_gt_five_left (by norm_num) ha).le)
    (fun a ha _ ↦ (chi_ratio_gt_six_right' (by norm_num) ha).le)
  rw [← VConst_eq_sInf_chi (by norm_num)]
  exact VConst_seven_lt_upper.trans (by norm_num)

/-! ### Part 3: Certified Degree-7 Dual Chains, Sharp Enclosures, and Relaxed Equality -/

private def dualChain_n7_outerL :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((3205997, 2500000), (6552271, 5000000),
    [(-2439, 10000), (-79371, 100000), (-1, 1), (-1, 2)],
    [
     (7251689262812500000000000000000000000000, 2210592177895717769205931811348284518897),
     (41309696875000000000000000000000000000000, 9881404587450196069664340663764084350809),
     (389174978692954616230819041611134191, 138799469583376509993606347203711397),
     (433113356822716881327087185060884, 468550865373012231095331771796265221)]),
  ((6541337, 5000000), (6554373, 5000000),
    [(-9, 40), (-79191, 100000), (-1, 1), (-1, 2)],
    [
     (63861695120000000000000000000, 19057896349441279370669634753),
     (153125000000000000000000000000000000, 33948513665897562740606167049058627),
     (5465794254295882426132061793, 1907834168653627475377353931),
     (68624246078408822136356, 949662691529019602205534089)])
]

private def dualChain_n7_inner :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((13106977, 10000000), (3277289, 2500000),
    [(-11169, 50000), (-3958987, 5000000), (-1, 1), (-1, 2)],
    [
     (4238230998498706054687500000000000000000000000000000,
      1261987517567230474724230855061919661417321710674747),
     (5401419826660156250000000000000000000000000000000000000,
      1189622647493486125493382984703324696675552119600412679),
     (95933968467725753881237325502457755742449135189,
      33421063285765897124624160584152585247483045063),
     (6205760197736296239546285575497475039916,
      5561209855678055183999450511571393874368759979)]),
  ((6554549, 5000000), (6554647, 5000000),
    [(-223233, 1000000), (-1979469, 2500000), (-1, 1), (-1, 2)],
    [
     (1822871254027343750000000000000000000000000000000000000,
      542672734940712063978161961521585394611142187981117199),
     (12271984756317138671875000000000000000000000000000000000,
      2701191517326228492662778136533539579170311661324902629),
     (281115777434565883345062084432891980093399074221,
      97916680610290440407189965644297326697799691407),
     (1156849947791891828393895409150833227920852,
      16672274133465481260731500067223852287708306980213)]),
  ((6554647, 5000000), (1311577, 1000000),
    [(-557, 2500), (-7917591, 10000000), (-1, 1), (-1, 2)],
    [
     (282534316703223876953125000000000000000000000000,
      84060443958331663096561225074561817818643187817),
     (5178749062500000000000000000000000000000000000000000000,
      1137882299097709472459729537201025158772184056744964231),
     (382576673763102933431835888500256177503711379,
      133187873081723360919257796166752059167903793),
     (12818611305163408671285724573277713276,
      22185143459775251403195917821431143319428319)])
]

private def dualChain_n7_outerR :
    List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((13110927, 10000000), (3306463, 2500000),
    [(-1079, 5000), (-2473, 3125), (-1, 1), (-1, 2)],
    [
     (328292541503906250000000000000000, 96667714542002595350272711513667),
     (168854533694684505462646484375000, 36048410583784467820305714021407),
     (15628128576877273281070006389, 5394390785772801624288960463),
     (415042867224244114216812, 3120067156151681549309804203)]),
  ((819839, 625000), (13690253, 10000000),
    [(-191, 1000), (-79077, 100000), (-1, 1), (0, 1)],
    [
     (12589359687941668541856500000000000, 3536764980914090362958038930766393),
     (65811977292350000000000000000000000000, 12623424824675588428056644611264251779),
     (19356632038673678209474692568923, 6459695561803535392246875137077),
     (6427654320193542587755979282, 1921329590267833157164530461359)])
]

private def dualChain_n7 :
    List (RatPair × RatPair × List RatPair × List RatPair) :=
  dualChain_n7_outerL ++ dualChain_n7_inner ++ dualChain_n7_outerR

private def negCert_n7_2 :
    RatPair × RatPair × List RatPair × List RatPair :=
  ((590337, 500000), (1761907, 1000000),
    [(-27, 100), (-4, 5), (-1, 1)],
    [
     (31600000000000, 7592011026869),
     (625764401250, 104000151053),
     (596145279767, 143245491073)])

private def negCert_n7_3 :
    RatPair × RatPair × List RatPair × List RatPair :=
  ((247493, 200000), (84177, 62500),
    [(-29, 100), (-4, 5), (-1, 1)],
    [
     (9375000000000, 2706999297073),
     (23515625000, 6274022261),
     (5860873910997, 2070058285997)])

private def negCert_n7_4 :
    RatPair × RatPair × List RatPair × List RatPair :=
  ((248979, 200000), (655829, 500000),
    [(-7, 25), (-4, 5), (-1, 1)],
    [
     (9765625, 3001921),
     (10906000, 3001921),
     (629432, 230917)])

private def negCert_n7_7 :
    RatPair × RatPair × List RatPair × List RatPair :=
  ((307687, 250000), (131413, 100000),
    [(-8, 25), (-89, 100), (-1, 1)],
    [
     (1185843750, 322721897),
     (82000000, 18983641),
     (23754213, 16985363)])

private theorem checkDualChain_n7 :
    checkDualChain (3464948735, 100000000) [2, 3, 4, 7] [5, 6]
      (16456659, 10000000) (18231801, 10000000) dualChain_n7 = true := by
  decide

private theorem checkDualChain_n7_outerL :
    checkDualChain (3464948739, 100000000) [2, 3, 4, 7] [5, 6]
      (16456659, 10000000) (1718, 1000) dualChain_n7_outerL = true := by
  decide

private theorem checkDualChain_n7_outerR :
    checkDualChain (3464948739, 100000000) [2, 3, 4, 7] [5, 6]
      (1719, 1000) (18231801, 10000000) dualChain_n7_outerR = true := by
  decide

private theorem checkNegCert_n7_2 :
    (checkDualCertNeg (3464948739, 100000000) [3, 4, 7] [5, 6] [2] negCert_n7_2 &&
      rpLe (rpMul negCert_n7_2.1 negCert_n7_2.1) (1718, 1000) &&
      rpLe (1719, 1000) (rpMul negCert_n7_2.2.1 negCert_n7_2.2.1)) = true := by
  decide

private theorem checkNegCert_n7_3 :
    (checkDualCertNeg (3464948739, 100000000) [2, 4, 7] [5, 6] [3] negCert_n7_3 &&
      rpLe (rpMul negCert_n7_3.1 negCert_n7_3.1) (1718, 1000) &&
      rpLe (1719, 1000) (rpMul negCert_n7_3.2.1 negCert_n7_3.2.1)) = true := by
  decide

private theorem checkNegCert_n7_4 :
    (checkDualCertNeg (3464948739, 100000000) [2, 3, 7] [5, 6] [4] negCert_n7_4 &&
      rpLe (rpMul negCert_n7_4.1 negCert_n7_4.1) (1718, 1000) &&
      rpLe (1719, 1000) (rpMul negCert_n7_4.2.1 negCert_n7_4.2.1)) = true := by
  decide

private theorem checkNegCert_n7_7 :
    (checkDualCertNeg (3464948739, 100000000) [2, 3, 4] [5, 6] [7] negCert_n7_7 &&
      rpLe (rpMul negCert_n7_7.1 negCert_n7_7.1) (1718, 1000) &&
      rpLe (1719, 1000) (rpMul negCert_n7_7.2.1 negCert_n7_7.2.1)) = true := by
  decide

/-- Certified dual lower bound `34.64948735 ≤ chi 7 a / (√a - 1)^2` for all
`a ∈ [1.6456659, 1.8231801]`. -/
theorem chi_seven_ratio_ge_lower :
    ∀ a ∈ Set.Icc (16456659 / 10000000 : ℝ) (18231801 / 10000000),
      (3464948735 / 100000000 : ℝ) ≤ chi 7 a / (Real.sqrt a - 1) ^ 2 := by
  intro a ha
  have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 7) :=
    ⟨by linarith [ha.1], ha.2.trans (fejerBound_ge_six_gt (n := 7) (by norm_num)).le⟩
  have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos
      (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
  rw [le_div_iff₀ hden, chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty (by norm_num) ha_ioc).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hbound := normalizedCosinePolySet_cheb_ratio_ge (by norm_num) checkDualChain_n7
    (fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
    (by simpa [ratPairVal_mk] using ha) hf
  rw [ratPairVal_mk] at hbound
  have hbound' : (3464948735 / 100000000 : ℝ) ≤ (f 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
    linarith [hbound]
  exact (le_div_iff₀ hden).mp hbound'

/-- Certified global lower bound `34.64948735 ≤ VConst 7`. -/
theorem VConst_seven_ge_lower : (3464948735 / 100000000 : ℝ) ≤ VConst 7 := by
  rw [VConst_seven_eq_sInf_Icc]
  refine le_csInf ⟨_, 16456659 / 10000000, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact chi_seven_ratio_ge_lower a ha

/-- Sharp 8-decimal rational enclosure `34.64948735 ≤ VConst 7 < 34.64948739` validating
Theorem 1.1 to 7 decimal places. -/
theorem VConst_seven_bounds :
    (3464948735 / 100000000 : ℝ) ≤ VConst 7 ∧ VConst 7 < 3464948739 / 100000000 :=
  ⟨VConst_seven_ge_lower, VConst_seven_lt_upper⟩

private lemma problemS2_neg_branch {a : ℝ} {x : EuclideanSpace ℝ (Fin 8)} {j : ℕ}
    (hj : j ≤ 7) {dropped : List ℕ} {cert : RatPair × RatPair × List RatPair × List RatPair}
    (hcov_j : ∀ k ∈ Finset.Icc 2 7, k ∈ dropped ∨ k ∈ ([5, 6] : List ℕ) ∨ k = j)
    (hchk : (checkDualCertNeg (3464948739, 100000000) dropped [5, 6] [j] cert &&
      rpLe (rpMul cert.1 cert.1) (1718, 1000) &&
      rpLe (1719, 1000) (rpMul cert.2.1 cert.2.1)) = true)
    (ha : a ∈ Set.Icc (ratPairVal (1718, 1000)) (ratPairVal (1719, 1000)))
    (hc0 : cosineCoeff 0 (fejerCosinePoly 7 x) = 1)
    (hc1 : cosineCoeff 1 (fejerCosinePoly 7 x) = a)
    (hkept : ∀ k ∈ ([5, 6] : List ℕ), 0 ≤ cosineCoeff k (fejerCosinePoly 7 x))
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range 8,
        cosineCoeff k (fejerCosinePoly 7 x) * (Polynomial.Chebyshev.T ℝ k).eval t)
    (hsum : ∑ k ∈ Finset.Icc 1 7, cosineCoeff k (fejerCosinePoly 7 x) = fejerObj 7 x)
    (hnegj : ¬ 0 ≤ fejerAutocorr 7 j x) :
    VConst 7 ≤ fejerObj 7 x / (Real.sqrt a - 1) ^ 2 := by
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨hcert_chk, hlo_chk⟩, hhi_chk⟩
  have hneg : ∀ k ∈ ([j] : List ℕ), cosineCoeff k (fejerCosinePoly 7 x) ≤ 0 := fun k hk ↦ by
    rw [List.mem_singleton.mp hk, cosineCoeff_fejerCosinePoly hj]
    exact le_of_not_ge hnegj
  have hcov : ∀ k ∈ Finset.Icc 2 7,
      k ∈ dropped ∨ k ∈ ([5, 6] : List ℕ) ∨ k ∈ ([j] : List ℕ) ∨
        cosineCoeff k (fejerCosinePoly 7 x) = 0 := fun k hk ↦ by
    rcases hcov_j k hk with h | h | rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl (List.mem_singleton_self k)))
  have hcert := ratio_ge_of_checkDualCertNeg_Icc (n := 7) (by norm_num) hcert_chk
    (by norm_num) (by norm_num) hlo_chk hhi_chk ha hc0 hc1 hcov hkept hneg hpoly
  rw [hsum] at hcert
  have hV_lt : VConst 7 < ratPairVal (3464948739, 100000000) := by
    rw [ratPairVal_mk]; norm_num; exact VConst_seven_lt_upper
  exact hV_lt.le.trans hcert

private lemma problemS2_feasible_ratio_ge {a : ℝ}
    (ha : a ∈ Set.Icc (16456659 / 10000000 : ℝ) (18231801 / 10000000))
    {x : EuclideanSpace ℝ (Fin 8)} (hx : x ∈ (problemS2 a).feasibleSet) :
    VConst 7 ≤ fejerObj 7 x / (Real.sqrt a - 1) ^ 2 := by
  rw [problemS2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  rcases hx with ⟨h0, h1, _, hineq⟩
  let g : ℝ → ℝ := fejerCosinePoly 7 x
  let c : ℕ → ℝ := fun k ↦ cosineCoeff k g
  have hg_poly : IsCosinePoly 7 g := isCosinePoly_fejerCosinePoly 7 x
  have hc0 : c 0 = 1 := by dsimp only [c, g]; rw [cosineCoeff_fejerCosinePoly (by omega), h0]
  have hc1 : c 1 = a := by dsimp only [c, g]; rw [cosineCoeff_fejerCosinePoly (by omega), h1]
  have hkept : ∀ k ∈ ([5, 6] : List ℕ), 0 ≤ c k := fun k hk ↦ by
    dsimp only [c, g]
    rcases List.mem_cons.mp hk with rfl | hk'
    · rw [cosineCoeff_fejerCosinePoly (by omega)]; exact hineq 5 (by simp)
    · rw [List.mem_singleton.mp hk', cosineCoeff_fejerCosinePoly (by omega)]
      exact hineq 6 (by simp)
  have hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range 8, c k * (Polynomial.Chebyshev.T ℝ k).eval t := by
    intro t ht
    have hval : (∑ k ∈ Finset.range 8, c k * (Polynomial.Chebyshev.T ℝ k).eval t) =
        g (Real.arccos t) := by
      dsimp only [c]
      rw [hg_poly.eq_sum_cosineCoeff (Real.arccos t)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht]
    rw [hval]
    exact fejerCosinePoly_nonneg 7 x (Real.arccos t)
  have hsum : ∑ k ∈ Finset.Icc 1 7, c k = fejerObj 7 x := by
    have hsub := hg_poly.eval_zero_sub_cosineCoeff_zero
    change g 0 - c 0 = ∑ k ∈ Finset.Icc 1 7, c k at hsub
    rw [hc0, ← fejerObj_eq_fejerCosinePoly_zero_sub_one 7 x] at hsub
    exact hsub.symm
  have hV_lt : VConst 7 < ratPairVal (3464948739, 100000000) := by
    rw [ratPairVal_mk]; norm_num; exact VConst_seven_lt_upper
  have hcov : ∀ k ∈ Finset.Icc 2 7, k ∈ ([2, 3, 4, 7] : List ℕ) ∨
      k ∈ ([5, 6] : List ℕ) ∨ c k = 0 := fun k hk ↦ by
    have := Finset.mem_Icc.mp hk
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  rcases le_or_gt a (1718 / 1000 : ℝ) with haL | haL
  · have hchain := ratio_ge_of_chebyshevDualChain (n := 7) (by norm_num)
      checkDualChain_n7_outerL
      ⟨by simpa [ratPairVal_mk] using ha.1, by simpa [ratPairVal_mk] using haL⟩
      hc0 hc1 hcov hkept hpoly
    rw [hsum] at hchain
    exact hV_lt.le.trans hchain
  · rcases le_or_gt (1719 / 1000 : ℝ) a with haR | haR
    · have hchain := ratio_ge_of_chebyshevDualChain (n := 7) (by norm_num)
        checkDualChain_n7_outerR
        ⟨by simpa [ratPairVal_mk] using haR, by simpa [ratPairVal_mk] using ha.2⟩
        hc0 hc1 hcov hkept hpoly
      rw [hsum] at hchain
      exact hV_lt.le.trans hchain
    · have ha_mid : a ∈ Set.Icc (ratPairVal (1718, 1000)) (ratPairVal (1719, 1000)) :=
        ⟨by simpa [ratPairVal_mk] using haL.le, by simpa [ratPairVal_mk] using haR.le⟩
      by_cases h2 : 0 ≤ fejerAutocorr 7 2 x
      · by_cases h3 : 0 ≤ fejerAutocorr 7 3 x
        · by_cases h4 : 0 ≤ fejerAutocorr 7 4 x
          · by_cases h7 : 0 ≤ fejerAutocorr 7 7 x
            · have hg_mem : g ∈ cosinePolySet 7 := by
                rw [mem_cosinePolySet_iff]
                refine ⟨hg_poly, fun k hk ↦ ?_, ?_, ?_, fejerCosinePoly_nonneg 7 x⟩
                · rcases (by omega :
                      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
                    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                  · change 0 ≤ c 0; linarith [hc0]
                  · change 0 ≤ c 1; linarith [hc1, ha.1]
                  · dsimp only [g]; rw [cosineCoeff_fejerCosinePoly (by omega)]; exact h2
                  · dsimp only [g]; rw [cosineCoeff_fejerCosinePoly (by omega)]; exact h3
                  · dsimp only [g]; rw [cosineCoeff_fejerCosinePoly (by omega)]; exact h4
                  · exact hkept 5 (by simp)
                  · exact hkept 6 (by simp)
                  · dsimp only [g]; rw [cosineCoeff_fejerCosinePoly (by omega)]; exact h7
                · change 0 < c 0; linarith [hc0]
                · change c 0 < c 1; linarith [hc0, hc1, ha.1]
              have hv := VConst_le_of_mem_cosinePolySet hg_mem
              have hveq : vFunctional g = fejerObj 7 x / (Real.sqrt a - 1) ^ 2 := by
                rw [vFunctional_def]
                change (g 0 - c 0) / (Real.sqrt (c 1) - Real.sqrt (c 0)) ^ 2 = _
                rw [hc0, hc1, Real.sqrt_one, ← fejerObj_eq_fejerCosinePoly_zero_sub_one 7 x]
              rwa [← hveq]
            · exact problemS2_neg_branch (by omega) (fun k hk ↦ by
                have := Finset.mem_Icc.mp hk
                rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
                  rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
                checkNegCert_n7_7 ha_mid hc0 hc1 hkept hpoly hsum h7
          · exact problemS2_neg_branch (by omega) (fun k hk ↦ by
              have := Finset.mem_Icc.mp hk
              rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
                rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
              checkNegCert_n7_4 ha_mid hc0 hc1 hkept hpoly hsum h4
        · exact problemS2_neg_branch (by omega) (fun k hk ↦ by
            have := Finset.mem_Icc.mp hk
            rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
              rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
            checkNegCert_n7_3 ha_mid hc0 hc1 hkept hpoly hsum h3
      · exact problemS2_neg_branch (by omega) (fun k hk ↦ by
          have := Finset.mem_Icc.mp hk
          rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7) with
            rfl | rfl | rfl | rfl | rfl | rfl <;> simp)
          checkNegCert_n7_2 ha_mid hc0 hc1 hkept hpoly hsum h2

/-- Exact relaxed infimum identity for $V_7$ over $S_2(a)$ (Section 7 theorem). -/
theorem VConst_seven_eq_sInf_s2Val :
    VConst 7 = sInf ((fun a : ℝ ↦ s2Val a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (18231801 / 10000000)) := by
  have hI_ne : (Set.Icc (16456659 / 10000000 : ℝ) (18231801 / 10000000)).Nonempty :=
    ⟨16456659 / 10000000, le_rfl, by norm_num⟩
  have hs2_ge : ∀ a ∈ Set.Icc (16456659 / 10000000 : ℝ) (18231801 / 10000000),
      VConst 7 ≤ s2Val a / (Real.sqrt a - 1) ^ 2 := by
    intro a ha
    have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 7) :=
      ⟨by linarith [ha.1], ha.2.trans (fejerBound_ge_six_gt (n := 7) (by norm_num)).le⟩
    have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
      sq_pos_of_pos
        (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
    rw [le_div_iff₀ hden, s2Val_def, problemS2_def,
      (fejerSubproblem 7 a ∅ {5, 6}).optVal_eq_sInf, fejerSubproblem_obj]
    have hne : (fejerSubproblem 7 a ∅ {5, 6}).feasibleSet.Nonempty := by
      rw [← problemS2_def]
      exact (s2Val_le_chi_seven ha_ioc).1
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [← problemS2_def] at hx
    exact (le_div_iff₀ hden).mp (problemS2_feasible_ratio_ge ha hx)
  refine le_antisymm ?_ ?_
  · refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact hs2_ge a ha
  · have hbdd : BddBelow ((fun a : ℝ ↦ s2Val a / (Real.sqrt a - 1) ^ 2) ''
        Set.Icc (16456659 / 10000000) (18231801 / 10000000)) :=
      ⟨VConst 7, by rintro _ ⟨a, ha, rfl⟩; exact hs2_ge a ha⟩
    rw [VConst_seven_eq_sInf_Icc]
    refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 7) :=
      ⟨by linarith [ha.1], ha.2.trans (fejerBound_ge_six_gt (n := 7) (by norm_num)).le⟩
    exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans
      (div_le_div_of_nonneg_right (s2Val_le_chi_seven ha_ioc).2 (sq_nonneg _))

/-! ### Part 4: Section 7 Source Discrepancies Refutations -/

/-- The printed solution vector `s` in Section 7 of `arXiv:2411.01385v2` (lines 1699--1700 and
1826--1827). -/
noncomputable def sec7PaperS : EuclideanSpace ℝ (Fin 8) :=
  WithLp.toLp 2 ![1685903 / 10000000, 4506317 / 10000000, 6267577 / 10000000,
    5454191 / 10000000, 2756348 / 10000000, 361770 / 10000000,
    -282171 / 10000000, 1055656 / 10000000]

theorem sec7PaperS_def :
    sec7PaperS = WithLp.toLp 2 ![1685903 / 10000000, 4506317 / 10000000, 6267577 / 10000000,
      5454191 / 10000000, 2756348 / 10000000, 361770 / 10000000,
      -282171 / 10000000, 1055656 / 10000000] := by
  rfl

@[simp]
theorem sec7PaperS_apply (i : Fin 8) :
    sec7PaperS i = (![1685903 / 10000000, 4506317 / 10000000, 6267577 / 10000000,
      5454191 / 10000000, 2756348 / 10000000, 361770 / 10000000,
      -282171 / 10000000, 1055656 / 10000000] : Fin 8 → ℝ) i := by
  rfl

/-- Refutation of Section 7 (lines 1699--1700, 1826--1827): `sec7PaperS` fails the unit-norm
constraint `fejerAutocorr 7 0 sec7PaperS = 1` (`1 < fejerAutocorr 7 0 sec7PaperS`), and hence
does not lie in `(problemS2 a).feasibleSet` for any `a : ℝ`. -/
theorem sec7PaperS_not_feasible (a : ℝ) : sec7PaperS ∉ (problemS2 a).feasibleSet := by
  intro hx
  rw [problemS2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hgt : 1 < fejerAutocorr 7 0 sec7PaperS := by
    rw [fejerAutocorr_zero, Fin.sum_univ_eight]
    simp only [sec7PaperS_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hgt]

/-- Refutation of the Section 7 proof value `34.64948641` (line 1824): it lies strictly below
`VConst 7`. -/
theorem paper_v7_proof_val_lt_VConst_seven : (3464948641 / 100000000 : ℝ) < VConst 7 :=
  (by norm_num : (3464948641 / 100000000 : ℝ) < 3464948735 / 100000000).trans_le
    VConst_seven_ge_lower

end Papers.arxiv_2411_01385

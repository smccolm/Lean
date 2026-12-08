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
public import Papers.arxiv_2411_01385.Methodology

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Primal Witness for $V_4$ and Sections 4.2 and 5 Optimization Reductions

This module formalizes the primal rational Fejér witness `x4WitnessVec` establishing
`VConst 4, VConst 5, VConst 6 < 34.89922589` (strictly refuting the rounded equality `34.8992259`),
together with the interval reductions, nonlinear programming relaxations (`P_1`/`P_2`,
`Q_1`/`Q_2`/`Q_{2,i}`), KKT optimality under LICQ, coercive quadratic penalty convergence, and
printed-vector / KKT-sign errata refutations for Sections 4.2 and 5 of `arXiv:2411.01385v2`.

## Main declarations

* Primal Fejér witness and upper bounds: `x4WitnessVec`, `fejerCosinePoly_x4WitnessVec_mem`,
  `vFunctional_fejerCosinePoly_x4WitnessVec_lt`, `VConst_four_lt_upper`, `VConst_five_lt_upper`,
  `VConst_six_lt_upper`, `VConst_four_lt_paper`, `VConst_five_lt_paper`, `VConst_six_lt_paper`.
* Section 4.2 ($n = 4$): `problemP2`, `p1Val`, `p2Val`, `chi_four_eq_p1Val`, `p2Val_le_chi_four`,
  `chi_four_eq_p2Val_of_isMinOn`, `tendsto_quadPenaltyVal_problemP2`, `VConst_four_eq_sInf_Icc`.
* Section 5 ($n = 5$): `problemQ2`, `problemQ2_1`, `problemQ2_2`, `q1Val`, `q2Val`, `q2_1Val`,
  `q2_2Val`, `chi_five_eq_q1Val`, `q2Val_le_chi_five`, `chi_five_eq_q2Val_of_isMinOn`,
  `le_q2Val_of_forall_subproblems`, `exists_kkt_problemQ2_of_isLocalMinOn_hasLICQ`,
  `tendsto_quadPenaltyVal_problemQ2_subproblems`, `VConst_five_eq_sInf_Icc`.
* Errata refutations: `exists_kkt_plus_sign_counterexample`, `sec4PaperP`, `sec4PaperP'`,
  `sec4PaperP_not_feasible`, `sec4PaperP'_not_feasible`, `sec5PaperQ`, `sec5PaperQ'`,
  `sec5PaperQ_not_feasible`, `sec5PaperQ'_not_feasible`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 4.1--4.2 (`\label{th4.3}`, `P_1`, `P_2`, lines 979--1116):
  `x4WitnessVec`, `problemP2`, `p1Val`, `p2Val`, `VConst_four_eq_sInf_Icc`.
* `arXiv:2411.01385v2`, Section 5 (`\label{th5.1}`, `Q_1`, `Q_2`, `Q_{2,1..2}`, lines 1141--1326):
  `problemQ2`, `problemQ2_1`, `problemQ2_2`, `VConst_five_eq_sInf_Icc`.

## Formalization Notes

* `arXiv:2411.01385v2`, Sections 4.2, 5, and 6 (lines 1057, 1218, 1466): the paper reports exact
  equality `V_4 = V_5 = V_6 = 34.8992259`, whereas the true shared extremal value lies strictly
  below `34.89922589` (`VConst_four_lt_paper`, `VConst_five_lt_paper`, `VConst_six_lt_paper`).
* `arXiv:2411.01385v2`, Sections 3.1, 5--8 (lines 802, 1239, 1489, 1724, 1988): the KKT
  stationarity equations write `+ u_i ∇ G = 0` (`u_i ≥ 0`) for nonnegativity constraints `G ≥ 0`,
  refuted by `exists_kkt_plus_sign_counterexample`.
* `arXiv:2411.01385v2`, Sections 4.2 and 5 (lines 1061, 1095, 1222, 1303): the printed 7-digit
  vectors `sec4PaperP`, `sec4PaperP'`, `sec5PaperQ`, `sec5PaperQ'` all violate `H_1(x) = 1`
  (`sec4PaperP_not_feasible`, `sec4PaperP'_not_feasible`, `sec5PaperQ_not_feasible`,
  `sec5PaperQ'_not_feasible`).
* `arXiv:2411.01385v2`, Section 5 (lines 1320--1321): the concluding display of the proof of
  the Section 5 theorem prints `[1.5597515, 2 cos(π/7)]` instead of the interval
  `[1.6456659, 2 cos(π/7)]` established in Theorem 5.1 (`VConst_five_eq_sInf_Icc`).
-/

public section

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Polynomial

/-! ### Part 1: Primal Rational Fejér Witness `x4WitnessVec` and Upper Bounds on `VConst 4..6` -/

/-- Exact rational Fejér witness vector in `EuclideanSpace ℝ (Fin 5)` achieving
`vFunctional (fejerCosinePoly 4 x4WitnessVec) < 34.89922589`. -/
noncomputable def x4WitnessVec : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![10570871 / 50000000, 50284517 / 100000000,
    3976979 / 6250000, 25142257 / 50000000, 21141739 / 100000000]

theorem x4WitnessVec_def :
    x4WitnessVec = WithLp.toLp 2 ![10570871 / 50000000, 50284517 / 100000000,
      3976979 / 6250000, 25142257 / 50000000, 21141739 / 100000000] := by
  rfl

@[simp]
theorem x4WitnessVec_apply (i : Fin 5) :
    x4WitnessVec i = (![10570871 / 50000000, 50284517 / 100000000,
      3976979 / 6250000, 25142257 / 50000000, 21141739 / 100000000] : Fin 5 → ℝ) i := by
  rfl

private lemma x4WitnessVec_nonneg (i : Fin 5) : 0 ≤ x4WitnessVec i := by
  fin_cases i <;> (simp only [x4WitnessVec_apply]; norm_num)

private lemma x4WitnessVec_autocorr0 :
    fejerAutocorr 4 0 x4WitnessVec = 5000000022143533 / 5000000000000000 := by
  rw [fejerAutocorr_zero, Fin.sum_univ_five]
  simp only [x4WitnessVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma x4WitnessVec_autocorr1 :
    fejerAutocorr 4 1 x4WitnessVec = 8525579145136044 / 5000000000000000 := by
  rw [fejerAutocorr_pos 4 (by omega), Fin.sum_univ_five]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
    Nat.reduceAdd, Nat.reduceLT, dite_true, dite_false, x4WitnessVec_apply]
  norm_num

private lemma x4WitnessVec_eval_zero :
    fejerCosinePoly 4 x4WitnessVec 0 = (12905261 / 6250000 : ℝ) ^ 2 := by
  rw [fejerCosinePoly_zero, Fin.sum_univ_five]
  simp only [x4WitnessVec_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The Fejér cosine polynomial generated by `x4WitnessVec` belongs to `cosinePolySet 4`. -/
theorem fejerCosinePoly_x4WitnessVec_mem :
    fejerCosinePoly 4 x4WitnessVec ∈ cosinePolySet 4 := by
  rw [mem_cosinePolySet_iff]
  refine ⟨isCosinePoly_fejerCosinePoly 4 x4WitnessVec, fun k hk ↦ ?_, ?_, ?_,
    fejerCosinePoly_nonneg 4 x4WitnessVec⟩
  · rw [cosineCoeff_fejerCosinePoly hk]
    exact fejerAutocorr_nonneg_of_nonneg k x4WitnessVec_nonneg
  · rw [cosineCoeff_fejerCosinePoly (by omega), x4WitnessVec_autocorr0]
    norm_num
  · rw [cosineCoeff_fejerCosinePoly (by omega), cosineCoeff_fejerCosinePoly (by omega),
      x4WitnessVec_autocorr0, x4WitnessVec_autocorr1]
    norm_num

/-- Sharp upper bound `vFunctional (fejerCosinePoly 4 x4WitnessVec) < 34.89922589`. -/
theorem vFunctional_fejerCosinePoly_x4WitnessVec_lt :
    vFunctional (fejerCosinePoly 4 x4WitnessVec) < 3489922589 / 100000000 := by
  rw [vFunctional_def, cosineCoeff_fejerCosinePoly (by omega),
    cosineCoeff_fejerCosinePoly (by omega), x4WitnessVec_eval_zero, x4WitnessVec_autocorr0,
    x4WitnessVec_autocorr1]
  set a0 : ℝ := 5000000022143533 / 5000000000000000
  set a1 : ℝ := 8525579145136044 / 5000000000000000
  set num : ℝ := (12905261 / 6250000 : ℝ) ^ 2 - a0
  set U : ℝ := 3489922589 / 100000000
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

/-- Strict upper bound `VConst 4 < 34.89922589`. -/
theorem VConst_four_lt_upper : VConst 4 < 3489922589 / 100000000 :=
  (VConst_le_of_mem_cosinePolySet fejerCosinePoly_x4WitnessVec_mem).trans_lt
    vFunctional_fejerCosinePoly_x4WitnessVec_lt

/-- Strict upper bound `VConst 5 < 34.89922589`. -/
theorem VConst_five_lt_upper : VConst 5 < 3489922589 / 100000000 :=
  (VConst_anti (by norm_num) (by norm_num)).trans_lt VConst_four_lt_upper

/-- Strict upper bound `VConst 6 < 34.89922589`. -/
theorem VConst_six_lt_upper : VConst 6 < 3489922589 / 100000000 :=
  (VConst_anti (by norm_num) (by norm_num)).trans_lt VConst_five_lt_upper

/-- Strict refutation of the exact rational equality `V_4 = 34.8992259`. -/
theorem VConst_four_lt_paper : VConst 4 < 348992259 / 10000000 :=
  VConst_four_lt_upper.trans (by norm_num)

/-- Strict refutation of the exact rational equality `V_5 = 34.8992259`. -/
theorem VConst_five_lt_paper : VConst 5 < 348992259 / 10000000 :=
  VConst_five_lt_upper.trans (by norm_num)

/-- Strict refutation of the exact rational equality `V_6 = 34.8992259`. -/
theorem VConst_six_lt_paper : VConst 6 < 348992259 / 10000000 :=
  VConst_six_lt_upper.trans (by norm_num)

/-! ### Part 2: Smoothness Helpers and Section 4.2 ($P_1$, $P_2$, and `VConst 4`) -/

private lemma contDiff_sum_finset {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) {F : ι → E → ℝ} (hF : ∀ i ∈ s, ContDiff ℝ 1 (F i)) :
    ContDiff ℝ 1 (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using contDiff_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Continuous differentiability of order `1` for `fejerObj n`. -/
theorem contDiff_fejerObj (n : ℕ) : ContDiff ℝ 1 (fejerObj n) := by
  rw [fejerObj_def]
  have hsum : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ ∑ j : Fin (n + 1), x j) :=
    contDiff_sum_finset _ fun j _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact (hsum.pow 2).sub contDiff_const

/-- Continuous differentiability of order `1` for `fejerAutocorr n k`. -/
theorem contDiff_fejerAutocorr (n k : ℕ) : ContDiff ℝ 1 (fejerAutocorr n k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [funext (fejerAutocorr_zero n)]
    exact contDiff_sum_finset _ fun j _ ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff).pow 2
  · rw [funext (fejerAutocorr_pos n (Nat.pos_of_ne_zero hk))]
    refine contDiff_const.mul (contDiff_sum_finset _ fun j _ ↦ ?_)
    by_cases h : j.val + k < n + 1
    · simp only [dite_eq_left h]
      let j' : Fin (n + 1) := ⟨j.val + k, h⟩
      exact (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.mul
        (EuclideanSpace.proj (𝕜 := ℝ) j').contDiff
    · simp only [dite_eq_right h]; exact contDiff_const

/-- Subtracting a constant preserves the Euclidean gradient. -/
theorem gradient_sub_const_eq {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y ↦ φ y - c) x = ∇ φ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  simp [toDual_gradient, fderiv_sub_const]

/-- Continuous differentiability of order `1` for the equality constraints of `fejerSubproblem`. -/
theorem contDiffAt_fejerSubproblem_eqCon (n : ℕ) (a : ℝ) (ineqIdx : Finset ℕ)
    (i : Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    ContDiffAt ℝ 1 ((fejerSubproblem n a ∅ ineqIdx).eqCon i) x := by
  rcases i with i₀ | k
  · fin_cases i₀
    · change ContDiffAt ℝ 1 ((fejerSubproblem n a ∅ ineqIdx).eqCon (Sum.inl 0)) x
      rw [show (fejerSubproblem n a ∅ ineqIdx).eqCon (Sum.inl 0) =
          fun y ↦ fejerAutocorr n 0 y - 1 from
        funext (fejerSubproblem_eqCon_inl_zero n a ∅ ineqIdx)]
      exact ((contDiff_fejerAutocorr n 0).sub contDiff_const).contDiffAt
    · change ContDiffAt ℝ 1 ((fejerSubproblem n a ∅ ineqIdx).eqCon (Sum.inl 1)) x
      rw [show (fejerSubproblem n a ∅ ineqIdx).eqCon (Sum.inl 1) =
          fun y ↦ fejerAutocorr n 1 y - a from
        funext (fejerSubproblem_eqCon_inl_one n a ∅ ineqIdx)]
      exact ((contDiff_fejerAutocorr n 1).sub contDiff_const).contDiffAt
  · exact (Finset.notMem_empty k.1 k.2).elim

/-- Lower boundedness of the image of `a ↦ chi n a / (√a - 1)^2` on any set `S`. -/
theorem bddBelow_chi_ratio_image (n : ℕ) (S : Set ℝ) :
    BddBelow ((fun a : ℝ ↦ chi n a / (Real.sqrt a - 1) ^ 2) '' S) :=
  ⟨0, by rintro _ ⟨a, _, rfl⟩; exact div_nonneg (chi_nonneg n a) (sq_nonneg _)⟩

/-- The relaxed degree-4 equality-only problem $P_2(a)$ dropping $G_1, G_2, G_3$. -/
noncomputable def problemP2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 5))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 4 a ∅ ∅

theorem problemP2_def (a : ℝ) : problemP2 a = fejerSubproblem 4 a ∅ ∅ := by rfl

/-- Optimal value $p_1(a)$ of `problemP1 4 a`. -/
noncomputable def p1Val (a : ℝ) : ℝ := (problemP1 4 a).optVal

theorem p1Val_def (a : ℝ) : p1Val a = (problemP1 4 a).optVal := by rfl

/-- Optimal value $p_2(a)$ of `problemP2 a`. -/
noncomputable def p2Val (a : ℝ) : ℝ := (problemP2 a).optVal

theorem p2Val_def (a : ℝ) : p2Val a = (problemP2 a).optVal := by rfl

/-- Equivalence `chi 4 a = p1Val a` with feasibility and Weierstrass attainment on
`a ∈ (1, fejerBound 4]`. -/
theorem chi_four_eq_p1Val {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 4)) :
    (problemP1 4 a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 4 a).feasibleSet, IsMinOn (fejerObj 4) (problemP1 4 a).feasibleSet x) ∧
      chi 4 a = p1Val a := by
  rw [p1Val_def]
  exact chi_eq_optVal_problemP1 (by norm_num) ha

/-- Relaxation inequality `p2Val a ≤ chi 4 a` and nonemptiness of `problemP2 a`. -/
theorem p2Val_le_chi_four {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 4)) :
    (problemP2 a).feasibleSet.Nonempty ∧ p2Val a ≤ chi 4 a := by
  rw [problemP2_def, p2Val_def]
  exact optVal_fejerSubproblem_le_chi (by norm_num) ha (Finset.empty_subset _)

/-- Exact match `p2Val a = chi 4 a` whenever a global minimizer of `problemP2 a` satisfies
`0 ≤ fejerAutocorr 4 k x` for `k ∈ {2, 3, 4}`. -/
theorem chi_four_eq_p2Val_of_isMinOn {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 4))
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ (problemP2 a).feasibleSet)
    (hmin : IsMinOn (fejerObj 4) (problemP2 a).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 4, 0 ≤ fejerAutocorr 4 k x) :
    x ∈ (problemP1 4 a).feasibleSet ∧
      IsMinOn (fejerObj 4) (problemP1 4 a).feasibleSet x ∧
      p2Val a = chi 4 a ∧ chi 4 a = fejerObj 4 x := by
  rw [problemP2_def] at hx hmin
  rw [p2Val_def, problemP2_def]
  exact optVal_fejerSubproblem_eq_chi_of_isMinOn (by norm_num) ha (Finset.empty_subset _)
    hx hmin hfull

/-- Coercive exterior quadratic penalty convergence for `problemP2 a`. -/
theorem tendsto_quadPenaltyVal_problemP2 {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 4)) :
    Tendsto (problemP2 a).quadPenaltyVal atTop (𝓝 (p2Val a)) := by
  rw [problemP2_def, p2Val_def, problemP2_def]
  exact tendsto_quadPenaltyVal_fejerSubproblem (p2Val_le_chi_four ha).1

/-- **Degree-4 interval reduction**:
`VConst 4 = sInf ((fun a ↦ chi 4 a / (√a - 1)^2) '' [1.5597515, fejerBound 4])`. -/
theorem VConst_four_eq_sInf_Icc :
    VConst 4 = sInf ((fun a : ℝ ↦ chi 4 a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (15597515 / 10000000) (fejerBound 4)) := by
  rw [VConst_eq_sInf_chi (by norm_num)]
  refine csInf_image_Ioc_eq_Icc_of_pruning (M := 36919992 / 1000000)
    (by norm_num) (by linarith [fejerBound_four_bounds.1]) le_rfl
    (bddBelow_chi_ratio_image 4 _) ?_
    (fun a ha ↦ (chi_ratio_gt_four_left ha).le) (fun _ _ hlt ↦ (lt_irrefl _ hlt).elim)
  rw [← VConst_eq_sInf_chi (by norm_num)]
  exact VConst_four_lt_upper.trans (by norm_num)

/-! ### Part 3: Section 5 ($Q_1$, $Q_2$, $Q_{2,1..2}$, KKT, Penalty, and `VConst 5`) -/

/-- The relaxed degree-5 problem $Q_2(a)$ retaining only the inequality $G_4(\mathbf{x}) \ge 0$. -/
noncomputable def problemQ2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 6))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ ({5} : Finset ℕ)} :=
  fejerSubproblem 5 a ∅ {5}

theorem problemQ2_def (a : ℝ) : problemQ2 a = fejerSubproblem 5 a ∅ {5} := by rfl

/-- Inactive-constraint equality subproblem $Q_{2,1}(a)$ for $Q_2(a)$. -/
noncomputable def problemQ2_1 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 6))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 5 a ∅ ∅

theorem problemQ2_1_def (a : ℝ) : problemQ2_1 a = fejerSubproblem 5 a ∅ ∅ := by rfl

/-- Active-constraint equality subproblem $Q_{2,2}(a)$ imposing $G_4(\mathbf{x}) = 0$. -/
noncomputable def problemQ2_2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 6))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 5 a {5} ∅

theorem problemQ2_2_def (a : ℝ) : problemQ2_2 a = fejerSubproblem 5 a {5} ∅ := by rfl

/-- Optimal value $q_1(a)$ of `problemP1 5 a`. -/
noncomputable def q1Val (a : ℝ) : ℝ := (problemP1 5 a).optVal

theorem q1Val_def (a : ℝ) : q1Val a = (problemP1 5 a).optVal := by rfl

/-- Optimal value $q_2(a)$ of `problemQ2 a`. -/
noncomputable def q2Val (a : ℝ) : ℝ := (problemQ2 a).optVal

theorem q2Val_def (a : ℝ) : q2Val a = (problemQ2 a).optVal := by rfl

/-- Optimal value $q_{2,1}(a)$ of `problemQ2_1 a`. -/
noncomputable def q2_1Val (a : ℝ) : ℝ := (problemQ2_1 a).optVal

theorem q2_1Val_def (a : ℝ) : q2_1Val a = (problemQ2_1 a).optVal := by rfl

/-- Optimal value $q_{2,2}(a)$ of `problemQ2_2 a`. -/
noncomputable def q2_2Val (a : ℝ) : ℝ := (problemQ2_2 a).optVal

theorem q2_2Val_def (a : ℝ) : q2_2Val a = (problemQ2_2 a).optVal := by rfl

/-- Equivalence `chi 5 a = q1Val a` with feasibility and attainment on `a ∈ (1, fejerBound 5]`. -/
theorem chi_five_eq_q1Val {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 5)) :
    (problemP1 5 a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 5 a).feasibleSet, IsMinOn (fejerObj 5) (problemP1 5 a).feasibleSet x) ∧
      chi 5 a = q1Val a := by
  rw [q1Val_def]
  exact chi_eq_optVal_problemP1 (by norm_num) ha

/-- Relaxation inequality `q2Val a ≤ chi 5 a` and nonemptiness of `problemQ2 a`. -/
theorem q2Val_le_chi_five {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 5)) :
    (problemQ2 a).feasibleSet.Nonempty ∧ q2Val a ≤ chi 5 a := by
  rw [problemQ2_def, q2Val_def]
  exact optVal_fejerSubproblem_le_chi (by norm_num) ha (by decide)

/-- Exact match `q2Val a = chi 5 a` whenever a global minimizer of `problemQ2 a` satisfies all
degree-5 autocorrelation nonnegativity constraints. -/
theorem chi_five_eq_q2Val_of_isMinOn {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 5))
    {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ (problemQ2 a).feasibleSet)
    (hmin : IsMinOn (fejerObj 5) (problemQ2 a).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 5, 0 ≤ fejerAutocorr 5 k x) :
    x ∈ (problemP1 5 a).feasibleSet ∧
      IsMinOn (fejerObj 5) (problemP1 5 a).feasibleSet x ∧
      q2Val a = chi 5 a ∧ chi 5 a = fejerObj 5 x := by
  rw [problemQ2_def] at hx hmin
  rw [q2Val_def, problemQ2_def]
  exact optVal_fejerSubproblem_eq_chi_of_isMinOn (by norm_num) ha (by decide) hx hmin hfull

/-- Two-case active-set lower bound for `q2Val a` from the equality subproblems $Q_{2,1}(a)$ and
$Q_{2,2}(a)$. -/
theorem le_q2Val_of_forall_subproblems {a c : ℝ}
    (hfeas : (problemQ2 a).feasibleSet.Nonempty)
    (h1 : (problemQ2_1 a).feasibleSet.Nonempty → c ≤ q2_1Val a)
    (h2 : (problemQ2_2 a).feasibleSet.Nonempty → c ≤ q2_2Val a) :
    c ≤ q2Val a := by
  rw [problemQ2_def] at hfeas
  rw [q2Val_def, problemQ2_def]
  refine le_optVal_fejerSubproblem_of_forall_powerset hfeas fun S hS hSne ↦ ?_
  rcases Finset.subset_singleton_iff.mp (Finset.mem_powerset.mp hS) with rfl | rfl
  · exact h1 hSne
  · exact h2 hSne

/-- KKT first-order necessary conditions for `problemQ2 a` at a local minimizer satisfying LICQ. -/
theorem exists_kkt_problemQ2_of_isLocalMinOn_hasLICQ {a : ℝ}
    {xBar : EuclideanSpace ℝ (Fin 6)}
    (hx : xBar ∈ (problemQ2 a).feasibleSet)
    (hmin : IsLocalMinOn (fejerObj 5) (problemQ2 a).feasibleSet xBar)
    (hlicq : (problemQ2 a).HasLICQ xBar) :
    ∃ (lam₁ lam₂ u₁ : ℝ),
      ∇ (fejerObj 5) xBar + lam₁ • ∇ (fejerAutocorr 5 0) xBar +
          lam₂ • ∇ (fejerAutocorr 5 1) xBar - u₁ • ∇ (fejerAutocorr 5 5) xBar = 0 ∧
        u₁ * fejerAutocorr 5 5 xBar = 0 ∧ 0 ≤ u₁ := by
  rw [problemQ2_def] at hx hmin hlicq
  let P := fejerSubproblem 5 a ∅ {5}
  have hobj_eq : P.obj = fejerObj 5 := fejerSubproblem_obj 5 a ∅ {5}
  have heq0 : P.eqCon (Sum.inl 0) = fun x ↦ fejerAutocorr 5 0 x - 1 :=
    funext (fejerSubproblem_eqCon_inl_zero 5 a ∅ {5})
  have heq1 : P.eqCon (Sum.inl 1) = fun x ↦ fejerAutocorr 5 1 x - a :=
    funext (fejerSubproblem_eqCon_inl_one 5 a ∅ {5})
  have hineq_fn : ∀ j : {k : ℕ // k ∈ ({5} : Finset ℕ)},
      P.ineqCon j = fejerAutocorr 5 j.1 := fun j ↦
    funext (fejerSubproblem_ineqCon 5 a ∅ {5} j)
  have hobj_diff : DifferentiableAt ℝ P.obj xBar :=
    hobj_eq ▸ (contDiff_fejerObj 5).contDiffAt.differentiableAt one_ne_zero
  have hineq_c1 : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) xBar := fun j ↦ by
    rw [hineq_fn j]; exact (contDiff_fejerAutocorr 5 j.1).contDiffAt
  have hmin' : IsLocalMinOn P.obj P.feasibleSet xBar := by rwa [hobj_eq]
  obtain ⟨μ, u, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    (P.mem_feasibleSet_iff.mp hx) hmin' hobj_diff
    (fun i ↦ contDiffAt_fejerSubproblem_eqCon 5 a {5} i xBar) hineq_c1 hlicq
  obtain ⟨_, hu_nn, hu_cs, hstat⟩ := (P.isKKTPoint_iff_gradient xBar μ u).mp hkkt
  let j5 : {k : ℕ // k ∈ ({5} : Finset ℕ)} := ⟨5, Finset.mem_singleton_self 5⟩
  have hsum_eq : (∑ i, μ i • ∇ (P.eqCon i) xBar) =
      μ (Sum.inl 0) • ∇ (fejerAutocorr 5 0) xBar +
        μ (Sum.inl 1) • ∇ (fejerAutocorr 5 1) xBar := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hempty : (∑ k : {k : ℕ // k ∈ (∅ : Finset ℕ)},
        μ (Sum.inr k) • ∇ (P.eqCon (Sum.inr k)) xBar) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (Finset.notMem_empty k.1 k.2).elim
    rw [hempty, add_zero, heq0, heq1, gradient_sub_const_eq, gradient_sub_const_eq]
  have hsum_ineq : (∑ j, u j • ∇ (P.ineqCon j) xBar) = u j5 • ∇ (fejerAutocorr 5 5) xBar := by
    rw [Finset.sum_eq_single j5]
    · rw [hineq_fn j5]
    · intro j _ hj; exact (hj (Subtype.ext (Finset.mem_singleton.mp j.2))).elim
    · intro h; exact (h (Finset.mem_univ j5)).elim
  refine ⟨-μ (Sum.inl 0), -μ (Sum.inl 1), u j5, ?_, ?_, hu_nn j5⟩
  · rw [hobj_eq, hsum_eq, hsum_ineq] at hstat
    rw [← hstat]; simp only [neg_smul]; abel
  · have h5 := hu_cs j5
    rw [fejerSubproblem_ineqCon] at h5
    exact h5

/-- Coercive exterior quadratic penalty convergence for the degree-5 subproblems $Q_{2,1}(a)$ and
$Q_{2,2}(a)$. -/
theorem tendsto_quadPenaltyVal_problemQ2_subproblems {a : ℝ} :
    ((problemQ2_1 a).feasibleSet.Nonempty →
      Tendsto (problemQ2_1 a).quadPenaltyVal atTop (𝓝 (q2_1Val a))) ∧
    ((problemQ2_2 a).feasibleSet.Nonempty →
      Tendsto (problemQ2_2 a).quadPenaltyVal atTop (𝓝 (q2_2Val a))) :=
  ⟨fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h⟩

/-- **Degree-5 interval reduction**:
`VConst 5 = sInf ((fun a ↦ chi 5 a / (√a - 1)^2) '' [1.6456659, fejerBound 5])`. -/
theorem VConst_five_eq_sInf_Icc :
    VConst 5 = sInf ((fun a : ℝ ↦ chi 5 a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (fejerBound 5)) := by
  rw [VConst_eq_sInf_chi (by norm_num)]
  refine csInf_image_Ioc_eq_Icc_of_pruning (M := 34899226 / 1000000)
    (by norm_num) (by linarith [fejerBound_five_mem_Ioo.1]) le_rfl
    (bddBelow_chi_ratio_image 5 _) ?_
    (fun a ha ↦ (chi_ratio_gt_five_left (by norm_num) ha).le)
    (fun _ _ hlt ↦ (lt_irrefl _ hlt).elim)
  rw [← VConst_eq_sInf_chi (by norm_num)]
  exact VConst_five_lt_upper.trans (by norm_num)

/-! ### Part 4: KKT Sign and Sections 4.2–5 Printed-Vector Errata Refutations -/

/-- Counterexample refuting the paper's `+ u • ∇ G = 0` (`0 ≤ u`) KKT sign convention for
nonnegativity constraints `G(x) ≥ 0`: minimizing `F(x) = x_0` subject to `G(x) = x_0 ≥ 0` on
`EuclideanSpace ℝ (Fin 1)` attains its global minimum at `xBar = 0` with `∇ G 0 ≠ 0` (LICQ), yet
no `u ≥ 0` satisfies `∇ F 0 + u • ∇ G 0 = 0` (whereas the corrected sign `- u • ∇ G 0 = 0` holds
at `u = 1`). -/
theorem exists_kkt_plus_sign_counterexample :
    ∃ (F G : EuclideanSpace ℝ (Fin 1) → ℝ) (xBar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ G ∧ 0 ≤ G xBar ∧
      IsMinOn F {x | 0 ≤ G x} xBar ∧ ∇ G xBar ≠ 0 ∧
      (¬ ∃ u : ℝ, 0 ≤ u ∧ ∇ F xBar + u • ∇ G xBar = 0 ∧ u * G xBar = 0) ∧
      (∃ u : ℝ, 0 ≤ u ∧ ∇ F xBar - u • ∇ G xBar = 0 ∧ u * G xBar = 0) := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 = p0 := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, e0, p0]
  have hp0_grad : HasGradientAt p0 e0 0 :=
    hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ p0.hasFDerivAt)
  have he0_ne : e0 ≠ 0 := fun h ↦ by
    have : e0 0 = 0 := by rw [h]; rfl
    simp [e0] at this
  refine ⟨p0, p0, 0, p0.contDiff, p0.contDiff, by simp [p0], fun x hx ↦ ?_, ?_, ?_, ?_⟩
  · simpa [p0] using hx
  · rw [hp0_grad.gradient]; exact he0_ne
  · rintro ⟨u, hu, hstat, _⟩
    rw [hp0_grad.gradient, show e0 + u • e0 = (1 + u) • e0 by rw [add_smul, one_smul]] at hstat
    rcases smul_eq_zero.mp hstat with h1u | he0
    · linarith
    · exact he0_ne he0
  · refine ⟨1, by norm_num, ?_, by simp [p0]⟩
    rw [hp0_grad.gradient, one_smul, sub_self]

/-- Printed candidate vector `p` in Section 4.2 theorem of `arXiv:2411.01385v2` (line 1061). -/
noncomputable def sec4PaperP : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![2114174 / 10000000, 5028452 / 10000000,
    6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000]

theorem sec4PaperP_def :
    sec4PaperP = WithLp.toLp 2 ![2114174 / 10000000, 5028452 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000] := by rfl

@[simp]
theorem sec4PaperP_apply (i : Fin 5) :
    sec4PaperP i = (![2114174 / 10000000, 5028452 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000] : Fin 5 → ℝ) i := by rfl

/-- Printed candidate vector `p` in Section 4.2 proof of `arXiv:2411.01385v2` (line 1095). -/
noncomputable def sec4PaperP' : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
    6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000]

theorem sec4PaperP'_def :
    sec4PaperP' = WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000] := by rfl

@[simp]
theorem sec4PaperP'_apply (i : Fin 5) :
    sec4PaperP' i = (![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000] : Fin 5 → ℝ) i := by rfl

/-- Printed candidate vector `q` in Section 5 theorem of `arXiv:2411.01385v2` (line 1222). -/
noncomputable def sec5PaperQ : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
    6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000, 0]

theorem sec5PaperQ_def :
    sec5PaperQ = WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000, 0] := by rfl

@[simp]
theorem sec5PaperQ_apply (i : Fin 6) :
    sec5PaperQ i = (![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028451 / 10000000, 2114174 / 10000000, 0] : Fin 6 → ℝ) i := by rfl

/-- Printed candidate vector `q` in Section 5 proof of `arXiv:2411.01385v2` (line 1303). -/
noncomputable def sec5PaperQ' : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
    6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0]

theorem sec5PaperQ'_def :
    sec5PaperQ' = WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0] := by rfl

@[simp]
theorem sec5PaperQ'_apply (i : Fin 6) :
    sec5PaperQ' i = (![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0] : Fin 6 → ℝ) i := by rfl

/-- Refutation of Section 4.2 (line 1061): `1 < fejerAutocorr 4 0 sec4PaperP`, so `sec4PaperP` is
infeasible for `problemP2 a` for every `a : ℝ`. -/
theorem sec4PaperP_not_feasible (a : ℝ) : sec4PaperP ∉ (problemP2 a).feasibleSet := by
  intro hx
  rw [problemP2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hgt : 1 < fejerAutocorr 4 0 sec4PaperP := by
    rw [fejerAutocorr_zero, Fin.sum_univ_five]
    simp only [sec4PaperP_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hgt]

/-- Refutation of Section 4.2 (line 1095): `fejerAutocorr 4 0 sec4PaperP' < 1`, so `sec4PaperP'` is
infeasible for `problemP2 a` for every `a : ℝ`. -/
theorem sec4PaperP'_not_feasible (a : ℝ) : sec4PaperP' ∉ (problemP2 a).feasibleSet := by
  intro hx
  rw [problemP2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hlt : fejerAutocorr 4 0 sec4PaperP' < 1 := by
    rw [fejerAutocorr_zero, Fin.sum_univ_five]
    simp only [sec4PaperP'_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hlt]

/-- Refutation of Section 5 (line 1222): `fejerAutocorr 5 0 sec5PaperQ < 1`, so `sec5PaperQ` is
infeasible for `problemQ2 a` for every `a : ℝ`. -/
theorem sec5PaperQ_not_feasible (a : ℝ) : sec5PaperQ ∉ (problemQ2 a).feasibleSet := by
  intro hx
  rw [problemQ2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hlt : fejerAutocorr 5 0 sec5PaperQ < 1 := by
    rw [fejerAutocorr_zero, Fin.sum_univ_six]
    simp only [sec5PaperQ_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hlt]

/-- Refutation of Section 5 (line 1303): `1 < fejerAutocorr 5 0 sec5PaperQ'`, so `sec5PaperQ'` is
infeasible for `problemQ2 a` for every `a : ℝ`. -/
theorem sec5PaperQ'_not_feasible (a : ℝ) : sec5PaperQ' ∉ (problemQ2 a).feasibleSet := by
  intro hx
  rw [problemQ2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hgt : 1 < fejerAutocorr 5 0 sec5PaperQ' := by
    rw [fejerAutocorr_zero, Fin.sum_univ_six]
    simp only [sec5PaperQ'_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hgt]

end Papers.arxiv_2411_01385

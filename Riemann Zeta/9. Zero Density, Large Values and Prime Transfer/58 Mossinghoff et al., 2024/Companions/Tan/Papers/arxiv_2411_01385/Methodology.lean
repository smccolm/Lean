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

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.QuadraticPenalty
public import Papers.arxiv_2411_01385.Defs

import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# Fejér–Riesz Autocorrelation Reduction, KKT Optimality, and Coercive Penalty Methodology

This module formalizes the optimization methodology converting the extremal cosine-polynomial
problem for the Riemann zeta zero-free region into finite-dimensional nonlinear programming on
`EuclideanSpace ℝ (Fin (n + 1))`.

## Main declarations

* Fejér–Riesz autocorrelation and cosine factorization: `fejerAutocorr`, `fejerCosinePoly`,
  `normSq_sum_exp_eq_trigCosinePoly`, `fejerCosinePoly_eq_trigCosinePoly`,
  `isCosinePoly_fejerCosinePoly`, `cosineCoeff_fejerCosinePoly`, `fejerCosinePoly_zero`,
  `exists_fejerRiesz_cosine_factorization`, `not_fejerRiesz_unscaled_autocorr`.
* Fejér's first-coefficient bound and Arestov's slice reduction:
  `cosineCoeff_one_le_fejerBound_mul`, `exists_nonneg_fejerAutocorr_eq`,
  `normalizedCosinePolySet_nonempty`, `VConst_eq_sInf_chi`.
* Nonlinear program $P_1(a)$, relaxations, active-set decomposition, and Weierstrass attainment:
  `fejerObj`, `fejerSubproblem`, `problemP1`, `exists_isMinOn_of_isCompact_nonempty`,
  `isCompact_feasibleSet_fejerSubproblem`, `exists_isMinOn_fejerSubproblem`,
  `fejerCosinePoly_mem_normalizedCosinePolySet`,
  `exists_mem_problemP1_of_mem_normalizedCosinePolySet`, `chi_eq_optVal_problemP1`,
  `optVal_fejerSubproblem_le_chi`, `optVal_fejerSubproblem_eq_chi_of_isMinOn`,
  `mem_feasibleSet_active_fejerSubproblem`, `optVal_fejerSubproblem_eq_sInf_activeSet`,
  `le_optVal_fejerSubproblem_of_forall_powerset`.
* General nonlinear programming bridge, Slater condition, KKT necessity, and exterior quadratic
  penalty convergence: `paperProgram`, `HasPaperSlater`, `HasPaperSlaterInequalities`,
  `hasLICQ_paperProgram_iff_gradient`, `exists_paper_kkt_of_isLocalMinOn_hasLICQ`,
  `exists_paper_kkt_of_isLocalMinOn_contDiffAt`, `exists_kkt_counterexample_dependent_eqCon`,
  `quadViolation_paperProgram`, `tendsto_paperPenaltyValOn_of_isCompact`,
  `tendsto_paperPenalty_of_isCompact`, `exists_paperPenalty_noncompact_counterexample`,
  `exists_isMinOn_quadPenaltyObj_fejerSubproblem`, `tendsto_quadPenaltyVal_fejerSubproblem`,
  `stationarity_of_tendsto_penalty_multipliers`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 1 (`\label{eq1.1}`, lines 153--165):
  `cosineCoeff_one_le_fejerBound_mul`, `normalizedCosinePolySet_nonempty`, `VConst_eq_sInf_chi`.
* `arXiv:2411.01385v2`, Section 3 (`\label{th3.1}`,
  lines 707--765):
  `fejerAutocorr`, `fejerCosinePoly`, `exists_fejerRiesz_cosine_factorization`,
  `not_fejerRiesz_unscaled_autocorr`, `fejerObj`, `fejerSubproblem`, `problemP1`,
  `exists_isMinOn_of_isCompact_nonempty`, `isCompact_feasibleSet_fejerSubproblem`,
  `chi_eq_optVal_problemP1`, `optVal_fejerSubproblem_le_chi`,
  `optVal_fejerSubproblem_eq_chi_of_isMinOn`.
* `arXiv:2411.01385v2`, Section 3.1 (`\label{p3.2}`, lines 767--806):
  `paperProgram`, `HasPaperSlater`, `HasPaperSlaterInequalities`,
  `hasLICQ_paperProgram_iff_gradient`, `exists_paper_kkt_of_isLocalMinOn_hasLICQ`,
  `exists_paper_kkt_of_isLocalMinOn_contDiffAt`, `exists_kkt_counterexample_dependent_eqCon`.
* `arXiv:2411.01385v2`, Section 3.2 (`\label{th3.4}`, lines 807--853):
  `quadViolation_paperProgram`, `tendsto_paperPenaltyValOn_of_isCompact`,
  `tendsto_paperPenalty_of_isCompact`, `exists_paperPenalty_noncompact_counterexample`,
  `tendsto_quadPenaltyVal_fejerSubproblem`.
* `arXiv:2411.01385v2`, Section 3.3 (General Procedure, lines 855--904):
  `mem_feasibleSet_active_fejerSubproblem`, `optVal_fejerSubproblem_eq_sInf_activeSet`,
  `le_optVal_fejerSubproblem_of_forall_powerset`, `stationarity_of_tendsto_penalty_multipliers`.

## Formalization Notes

* Section 3, `\label{th3.1}` (`arXiv:2411.01385v2`, lines 716--719): the displayed autocorrelation
  formula $b_j = \sum_{k=0}^{n-j} \alpha_k \alpha_{k+j}$ for $1 \le j \le n$ omits the factor of
  $2$ (used with the factor of $2$ on lines 733--735). Refuted at $n = 1$ by
  `not_fejerRiesz_unscaled_autocorr` and repaired in `exists_fejerRiesz_cosine_factorization`.
* Section 3.1, `\label{th3.3}` (`arXiv:2411.01385v2`, lines 788--797): linear independence is stated
  only on $\nabla g_i(\overline{\mathbf{x}})$ rather than jointly on equality and active inequality
  constraint gradients (LICQ). Refuted on `ℝ¹` by `exists_kkt_counterexample_dependent_eqCon` and
  repaired under LICQ in `exists_paper_kkt_of_isLocalMinOn_hasLICQ`.
* Section 3.2, `\label{th3.4}` (`arXiv:2411.01385v2`, lines 835--853): global penalty convergence
  over $\mathbb{R}^n$ is asserted assuming only penalty-subproblem attainment without compactness
  or coercivity. Refuted on `ℝ¹` by `exists_paperPenalty_noncompact_counterexample` and repaired on
  compact domains (`tendsto_paperPenalty_of_isCompact`) and unconditionally on $\mathbb{R}^{n+1}$
  for coercive Fejér subproblems (`tendsto_quadPenaltyVal_fejerSubproblem`).
-/

public section

namespace Optimization.NonlinearProgram
export PaperLib.Optimization (
  feasibleSetOn feasibleSetOn_def mem_feasibleSetOn_iff feasibleSetOn_univ
  isClosed_feasibleSetOn isCompact_feasibleSetOn
  quadViolation quadViolation_def quadViolation_apply
  optValOn optValOn_def optVal optVal_def optVal_eq_sInf isMinOn_optValOn_eq
  quadPenaltyObj quadPenaltyObj_def quadPenaltyObj_apply
  quadPenaltyValOn quadPenaltyValOn_def quadPenaltyVal quadPenaltyVal_def
  isMinOn_quadPenaltyValOn_eq
  hasFDerivAt_quadPenaltyObj fderiv_quadPenaltyObj
  isMinOn_feasibleSetOn_of_mapClusterPt
  tendsto_quadPenaltyValOn_of_isCompact
  tendsto_quadPenalty_seq_of_isCompact
  tendsto_quadPenaltyValOn_of_isCompact_sublevel
)
end Optimization.NonlinearProgram

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff Polynomial

/-! ### Part 1: Fejér–Riesz Autocorrelation and Cosine Factorization -/

@[fun_prop]
private lemma continuous_euclid_coord {d : ℕ} (j : Fin d) :
    Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ x j) :=
  (EuclideanSpace.proj (𝕜 := ℝ) j).continuous

private lemma euclid_norm_sq {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ∑ j : Fin d, (x j) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- The `k`-th Fejér autocorrelation of `x : EuclideanSpace ℝ (Fin (n + 1))`, equal to
`∑_{j = 0}^n x_j^2` for `k = 0` and `2 * ∑_{j + k ≤ n} x_j x_{j + k}` for `k ≥ 1`. -/
noncomputable def fejerAutocorr (n k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  if k = 0 then ∑ j : Fin (n + 1), (x j) ^ 2
  else 2 * ∑ j : Fin (n + 1), if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ else 0

theorem fejerAutocorr_def (n k : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerAutocorr n k x =
      if k = 0 then ∑ j : Fin (n + 1), (x j) ^ 2
      else 2 * ∑ j : Fin (n + 1), if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ else 0 := by
  rfl

@[simp]
theorem fejerAutocorr_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerAutocorr n 0 x = ∑ j : Fin (n + 1), (x j) ^ 2 := by simp [fejerAutocorr_def]

theorem fejerAutocorr_pos (n : ℕ) {k : ℕ} (hk : 0 < k) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerAutocorr n k x =
      2 * ∑ j : Fin (n + 1), if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ else 0 := by
  rw [fejerAutocorr_def, ite_eq_right hk.ne']

/-- The zeroth Fejér autocorrelation of `x` equals its squared Euclidean norm `‖x‖ ^ 2`. -/
theorem fejerAutocorr_zero_eq_norm_sq (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerAutocorr n 0 x = ‖x‖ ^ 2 := by rw [fejerAutocorr_zero, euclid_norm_sq]

/-- Scaling `x` by `c` scales `fejerAutocorr n k x` by `c ^ 2`. -/
theorem fejerAutocorr_smul (n k : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerAutocorr n k (c • x) = c ^ 2 * fejerAutocorr n k x := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp only [fejerAutocorr_zero, PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  · rw [fejerAutocorr_pos n (Nat.pos_of_ne_zero hk), fejerAutocorr_pos n (Nat.pos_of_ne_zero hk),
      ← mul_assoc, mul_comm (c ^ 2) 2, mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h <;> simp [PiLp.smul_apply, smul_eq_mul]; ring

private lemma continuous_sum_finset {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {F : ι → X → ℝ} (hF : ∀ i ∈ s, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- Continuity of `fejerAutocorr n k` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem continuous_fejerAutocorr (n k : ℕ) : Continuous (fejerAutocorr n k) := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [funext (fejerAutocorr_zero n)]
    exact continuous_sum_finset _ fun j _ ↦ (continuous_euclid_coord j).pow 2
  · rw [funext (fejerAutocorr_pos n (Nat.pos_of_ne_zero hk))]
    refine continuous_const.mul (continuous_sum_finset _ fun j _ ↦ ?_)
    by_cases h : j.val + k < n + 1
    · simp only [dite_eq_left h]
      exact (continuous_euclid_coord j).mul (continuous_euclid_coord ⟨j.val + k, h⟩)
    · simp only [dite_eq_right h]; exact continuous_const

/-- If every coordinate of `x` is nonnegative, then `0 ≤ fejerAutocorr n k x` for all `k`. -/
theorem fejerAutocorr_nonneg_of_nonneg {n : ℕ} (k : ℕ) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : ∀ j : Fin (n + 1), 0 ≤ x j) : 0 ≤ fejerAutocorr n k x := by
  rcases eq_or_ne k 0 with rfl | hk
  · rw [fejerAutocorr_zero]; exact Finset.sum_nonneg fun j _ ↦ sq_nonneg (x j)
  · rw [fejerAutocorr_pos n (Nat.pos_of_ne_zero hk)]
    refine mul_nonneg zero_le_two (Finset.sum_nonneg fun j _ ↦ ?_)
    split_ifs with h
    · exact mul_nonneg (hx j) (hx ⟨j.val + k, h⟩)
    · exact le_rfl

/-- The nonnegative trigonometric polynomial `φ ↦ ‖∑_{j = 0}^n x_j exp(i j φ)‖^2` associated
with `x : EuclideanSpace ℝ (Fin (n + 1))`. -/
noncomputable def fejerCosinePoly (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ) : ℝ :=
  ‖∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2

theorem fejerCosinePoly_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerCosinePoly n x = fun φ : ℝ ↦
      ‖∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 := by
  rfl

@[simp]
theorem fejerCosinePoly_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ) :
    fejerCosinePoly n x φ =
      ‖∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 := by
  rfl

/-- Exact trigonometric expansion of `‖∑_{j=0}^n x_j exp(i j φ)‖^2` in terms of `fejerAutocorr`. -/
theorem normSq_sum_exp_eq_trigCosinePoly (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ) :
    ‖∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2 =
      ∑ k ∈ Finset.range (n + 1), fejerAutocorr n k x * Real.cos ((k : ℝ) * φ) := by
  let z : Fin (n + 1) → ℂ := fun j ↦ (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)
  have harg : ∀ j : Fin (n + 1),
      (j : ℂ) * (φ : ℂ) * Complex.I = (((j : ℝ) * φ : ℝ) : ℂ) * Complex.I :=
    fun j ↦ by push_cast; ring
  have hz_re : ∀ j, (z j).re = x j * Real.cos ((j : ℝ) * φ) := fun j ↦ by
    dsimp only [z]; rw [harg j, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hz_im : ∀ j, (z j).im = x j * Real.sin ((j : ℝ) * φ) := fun j ↦ by
    dsimp only [z]; rw [harg j, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  let f : Fin (n + 1) → Fin (n + 1) → ℝ :=
    fun j m ↦ x j * x m * Real.cos (((m : ℝ) - (j : ℝ)) * φ)
  have hf_symm : ∀ j m, f j m = f m j := fun j m ↦ by
    dsimp only [f]; rw [show ((j : ℝ) - (m : ℝ)) * φ = -(((m : ℝ) - (j : ℝ)) * φ) by ring,
      Real.cos_neg]; ring
  have hnorm : ‖∑ j : Fin (n + 1), z j‖ ^ 2 = ∑ j, ∑ m, f j m := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp_rw [hz_re, hz_im, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [f]; rw [show ((m : ℝ) - (j : ℝ)) * φ = (m : ℝ) * φ - (j : ℝ) * φ by ring,
      Real.cos_sub]; ring
  rw [show (∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * (φ : ℂ) * Complex.I)) =
      ∑ j, z j from rfl, hnorm]
  have htri : ∀ j : Fin (n + 1), (∑ m, f j m) = f j j +
      (∑ m, if j < m then f j m else 0) + (∑ m, if m < j then f j m else 0) := fun j ↦ by
    rw [show f j j = ∑ m : Fin (n + 1), if m = j then f j m else 0 by simp,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rcases lt_trichotomy m j with h | rfl | h
    · simp [h.ne, h, not_lt_of_gt h]
    · simp
    · simp [h.ne', h, not_lt_of_gt h]
  simp_rw [htri, Finset.sum_add_distrib]
  have hlower : (∑ j, ∑ m, if m < j then f j m else 0) = ∑ j, ∑ m, if j < m then f j m else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with h <;> [exact hf_symm j m; rfl]
  have hupper : ∀ j : Fin (n + 1), (∑ m, if j < m then f j m else 0) =
      ∑ k ∈ Finset.Icc 1 n,
        if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ * Real.cos ((k : ℝ) * φ) else 0 :=
    fun j ↦ by
      rw [← Finset.sum_filter]
      let t := (Finset.Icc 1 n).filter (fun k : ℕ ↦ j.val + k < n + 1)
      have hL : (∑ m ∈ Finset.univ.filter (j < ·), f j m) = ∑ k ∈ t,
          if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ * Real.cos ((k : ℝ) * φ) else 0 := by
        refine Finset.sum_bij' (fun m _ ↦ m.val - j.val)
          (fun k _ ↦ if h : j.val + k < n + 1 then ⟨j.val + k, h⟩ else j) ?_ ?_ ?_ ?_ ?_
        · intro m hm; have := (Finset.mem_filter.mp hm).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; obtain ⟨hkI, hjk⟩ := Finset.mem_filter.mp hk
          have := (Finset.mem_Icc.mp hkI).1; rw [dite_eq_left hjk]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, show j.val < j.val + k by omega⟩
        · intro m hm; have := (Finset.mem_filter.mp hm).2
          rw [dite_eq_left (by omega : j.val + (m.val - j.val) < n + 1)]
          exact Fin.ext (by dsimp only; omega)
        · intro k hk; rw [dite_eq_left (Finset.mem_filter.mp hk).2]; dsimp only; omega
        · intro m hm; have hjm : j.val < m.val := (Finset.mem_filter.mp hm).2
          have hlt : j.val + (m.val - j.val) < n + 1 := by omega
          rw [dite_eq_left hlt, show (⟨j.val + (m.val - j.val), hlt⟩ : Fin (n + 1)) = m from
            Fin.ext (by dsimp only; omega)]; dsimp only [f]; rw [Nat.cast_sub hjm.le]
      refine hL.trans (Finset.sum_subset (Finset.filter_subset _ _) fun k hkI hkt ↦ ?_)
      exact dite_eq_right fun hlt ↦ hkt (Finset.mem_filter.mpr ⟨hkI, hlt⟩)
  rw [hlower, show (∑ j, f j j) = fejerAutocorr n 0 x * Real.cos (((0 : ℕ) : ℝ) * φ) by
    simp [f, fejerAutocorr_zero, sq]]
  simp_rw [hupper]
  rw [show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp)]
  have htail : 2 * (∑ j : Fin (n + 1), ∑ k ∈ Finset.Icc 1 n,
      if h : j.val + k < n + 1 then x j * x ⟨j.val + k, h⟩ * Real.cos ((k : ℝ) * φ) else 0) =
      ∑ k ∈ Finset.Icc 1 n, fejerAutocorr n k x * Real.cos ((k : ℝ) * φ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fejerAutocorr_pos n (by have := (Finset.mem_Icc.mp hk).1; omega), mul_assoc, Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> ring
  linarith

/-- Pointwise identity between `fejerCosinePoly n x` and `trigCosinePoly n` with autocorrelation
coefficients. -/
theorem fejerCosinePoly_eq_trigCosinePoly (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ) :
    fejerCosinePoly n x φ = trigCosinePoly n (fun k ↦ fejerAutocorr n k.val x) φ := by
  rw [fejerCosinePoly_apply, normSq_sum_exp_eq_trigCosinePoly, trigCosinePoly_apply]
  exact (Fin.sum_univ_eq_sum_range _ (n + 1)).symm

/-- Every `fejerCosinePoly n x` is a cosine polynomial of degree at most `n`. -/
theorem isCosinePoly_fejerCosinePoly (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    IsCosinePoly n (fejerCosinePoly n x) :=
  isCosinePoly_iff.mpr ⟨fun k ↦ fejerAutocorr n k.val x, fejerCosinePoly_eq_trigCosinePoly n x⟩

/-- Pointwise nonnegativity of `fejerCosinePoly n x`. -/
theorem fejerCosinePoly_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (φ : ℝ) :
    0 ≤ fejerCosinePoly n x φ := by rw [fejerCosinePoly_apply]; exact sq_nonneg _

/-- For `k ≤ n`, `cosineCoeff k (fejerCosinePoly n x) = fejerAutocorr n k x`. -/
@[simp]
theorem cosineCoeff_fejerCosinePoly {n k : ℕ} (hk : k ≤ n) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    cosineCoeff k (fejerCosinePoly n x) = fejerAutocorr n k x := by
  rw [funext (fejerCosinePoly_eq_trigCosinePoly n x),
    cosineCoeff_trigCosinePoly_lt (Nat.lt_succ_of_le hk)]

/-- Evaluating `fejerCosinePoly n x` at `0` yields `(∑_{j = 0}^n x_j) ^ 2`. -/
theorem fejerCosinePoly_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerCosinePoly n x 0 = (∑ j : Fin (n + 1), x j) ^ 2 := by
  rw [fejerCosinePoly_apply]
  have hsum : (∑ j : Fin (n + 1), (x j : ℂ) * Complex.exp ((j : ℂ) * ((0 : ℝ) : ℂ) * Complex.I)) =
      ((∑ j : Fin (n + 1), x j : ℝ) : ℂ) := by simp
  rw [hsum, Complex.norm_real, Real.norm_eq_abs, sq_abs]

/-- **Fejér–Riesz factorization for nonnegative cosine polynomials**: every cosine polynomial `g`
of degree at most `n` satisfying `0 ≤ g φ` for all `φ : ℝ` admits `α : EuclideanSpace ℝ (Fin (n+1))`
such that `g φ = ‖∑_{k=0}^n α_k exp(i k φ)‖^2` with `cosineCoeff 0 g = ∑_{k=0}^n α_k^2` and
`cosineCoeff j g = 2 * ∑_{k + j ≤ n} α_k α_{k + j}` for `1 ≤ j ≤ n`. -/
theorem exists_fejerRiesz_cosine_factorization {n : ℕ} {g : ℝ → ℝ}
    (hg : IsCosinePoly n g) (hnonneg : ∀ φ : ℝ, 0 ≤ g φ) :
    ∃ α : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ φ : ℝ,
        g φ = ‖∑ k : Fin (n + 1), (α k : ℂ) * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2) ∧
      cosineCoeff 0 g = ∑ k : Fin (n + 1), (α k) ^ 2 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ n →
        cosineCoeff j g =
          2 * ∑ k : Fin (n + 1), if h : k.val + j < n + 1 then α k * α ⟨k.val + j, h⟩ else 0) := by
  let P : ℝ[X] := ∑ k ∈ Finset.range (n + 1), Polynomial.C (cosineCoeff k g) * Polynomial.X ^ k
  have hP_deg : P.natDegree ≤ n := Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
    (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hre : ∀ θ : ℝ,
      (Polynomial.aeval (Complex.exp ((θ : ℂ) * Complex.I)) P *
        star (Polynomial.aeval (Complex.exp ((θ : ℂ) * Complex.I)) (1 : ℝ[X]))).re = g θ := by
    intro θ
    simp only [P, map_one, star_one, mul_one, map_sum, map_mul, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, map_pow, Polynomial.aeval_X,
      Complex.re_sum, hg.eq_sum_cosineCoeff θ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Complex.exp_nat_mul,
      show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h1_deg : (1 : ℝ[X]).natDegree ≤ n := by rw [Polynomial.natDegree_one]; exact Nat.zero_le n
  obtain ⟨δ, hδ_deg, hδ_eq⟩ := Polynomial.exists_real_fejerRiesz_factorization hP_deg h1_deg
    fun θ ↦ by rw [hre θ]; exact hnonneg θ
  let α : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 (fun k : Fin (n + 1) ↦ δ.coeff k.val)
  have hδ_eval : ∀ φ : ℝ, Polynomial.aeval (Complex.exp ((φ : ℂ) * Complex.I)) δ =
      ∑ k : Fin (n + 1), (α k : ℂ) * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I) := fun φ ↦ by
    conv_lhs => rw [show δ = ∑ k ∈ Finset.range (n + 1), Polynomial.C (δ.coeff k) * Polynomial.X ^ k
      by simpa [Polynomial.C_mul_X_pow_eq_monomial] using
        Polynomial.as_sum_range' δ (n + 1) (Nat.lt_succ_of_le hδ_deg)]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
      Complex.real_smul, mul_one, map_pow, Polynomial.aeval_X, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Complex.exp_nat_mul]; simp [α, mul_assoc]
  have hg_eq : ∀ φ : ℝ, g φ = fejerCosinePoly n α φ := fun φ ↦ by
    rw [← hre φ, hδ_eq φ, hδ_eval φ, fejerCosinePoly_apply]
  have hg_fun : g = fejerCosinePoly n α := funext hg_eq
  refine ⟨α, fun φ ↦ by simpa [fejerCosinePoly_apply] using hg_eq φ, ?_, fun j hj1 hjn ↦ ?_⟩
  · rw [hg_fun, cosineCoeff_fejerCosinePoly (Nat.zero_le n), fejerAutocorr_zero]
  · rw [hg_fun, cosineCoeff_fejerCosinePoly hjn, fejerAutocorr_pos n (by omega)]

/-- Counterexample showing that the factor of `2` in higher Fejér–Riesz autocorrelation formulas
cannot be omitted: `g(φ) = 2 + 2 cos φ` (`n = 1`) is a nonnegative cosine polynomial with
`cosineCoeff 0 g = 2` and `cosineCoeff 1 g = 2`, yet no `α : Fin 2 → ℝ` satisfies
`α 0 ^ 2 + α 1 ^ 2 = 2` together with the unscaled identity `α 0 * α 1 = 2`. -/
theorem not_fejerRiesz_unscaled_autocorr :
    let g : ℝ → ℝ := fun φ ↦ 2 + 2 * Real.cos φ
    IsCosinePoly 1 g ∧ (∀ φ : ℝ, 0 ≤ g φ) ∧ cosineCoeff 0 g = 2 ∧ cosineCoeff 1 g = 2 ∧
      ¬ ∃ α : Fin 2 → ℝ,
        (∀ φ : ℝ,
          g φ = ‖∑ k : Fin 2, (α k : ℂ) * Complex.exp ((k : ℂ) * (φ : ℂ) * Complex.I)‖ ^ 2) ∧
        cosineCoeff 0 g = (∑ k : Fin 2, (α k) ^ 2) ∧
        cosineCoeff 1 g = α 0 * α 1 := by
  intro g
  have htrig : g = trigCosinePoly 1 ![2, 2] := by ext φ; simp [g, trigCosinePoly_apply]
  have hc0 : cosineCoeff 0 g = 2 := by
    rw [htrig, cosineCoeff_trigCosinePoly_lt (by omega : 0 < 2)]; rfl
  have hc1 : cosineCoeff 1 g = 2 := by
    rw [htrig, cosineCoeff_trigCosinePoly_lt (by omega : 1 < 2)]; rfl
  refine ⟨htrig ▸ isCosinePoly_trigCosinePoly 1 ![2, 2],
    fun φ ↦ by linarith [Real.neg_one_le_cos φ], hc0, hc1, ?_⟩
  rintro ⟨α, _, h0, h1⟩
  rw [hc0, Fin.sum_univ_two] at h0; rw [hc1] at h1
  nlinarith [sq_nonneg (α 0 - α 1)]

/-! ### Part 2: Fejér's Inequality, Nonempty Normalized Slices, and Arestov's Reduction -/

private lemma fejerSine_pos (n : ℕ) {m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n + 1) :
    0 < Real.sin ((m : ℝ) * (Real.pi / ((n : ℝ) + 2))) := by
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hm_lt : (m : ℝ) < (n : ℝ) + 2 := by
    have : (m : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hmn
    linarith
  refine Real.sin_pos_of_pos_of_lt_pi (mul_pos (by exact_mod_cast hm1) (div_pos Real.pi_pos hn2)) ?_
  exact (mul_lt_mul_of_pos_right hm_lt (div_pos Real.pi_pos hn2)).trans_eq
    (mul_div_cancel₀ Real.pi hn2.ne')

private lemma fejerSine_recurrence (n m : ℕ) :
    Real.sin ((m : ℝ) * (Real.pi / ((n : ℝ) + 2))) +
        Real.sin (((m + 2 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) =
      fejerBound n * Real.sin (((m + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) := by
  let θ : ℝ := Real.pi / ((n : ℝ) + 2)
  change Real.sin ((m : ℝ) * θ) + Real.sin (((m + 2 : ℕ) : ℝ) * θ) =
    fejerBound n * Real.sin (((m + 1 : ℕ) : ℝ) * θ)
  rw [add_comm, Real.sin_add_sin, fejerBound_def,
    show (((m + 2 : ℕ) : ℝ) * θ + (m : ℝ) * θ) / 2 = ((m + 1 : ℕ) : ℝ) * θ by push_cast; ring,
    show (((m + 2 : ℕ) : ℝ) * θ - (m : ℝ) * θ) / 2 = θ by push_cast; ring]
  dsimp only [θ]; ring

private lemma fejerAutocorr_sos_identity (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    let u : ℕ → ℝ := fun m ↦ Real.sin ((m : ℝ) * (Real.pi / ((n : ℝ) + 2)))
    let xNat : ℕ → ℝ := fun j ↦ if h : j < n + 1 then x ⟨j, h⟩ else 0
    fejerBound n * fejerAutocorr n 0 x - fejerAutocorr n 1 x =
      ∑ j ∈ Finset.range n,
        u (j + 1) * u (j + 2) * (xNat j / u (j + 1) - xNat (j + 1) / u (j + 2)) ^ 2 := by
  intro u xNat
  have hu_pos : ∀ j ≤ n, 0 < u (j + 1) := fun j _ ↦ fejerSine_pos n (by omega) (by omega)
  have hun2 : u (n + 2) = 0 := by
    dsimp only [u]; rw [show ((n + 2 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2)) = Real.pi by
      push_cast; exact mul_div_cancel₀ Real.pi (by positivity), Real.sin_pi]
  have hx0_sum : (∑ j : Fin (n + 1), (x j) ^ 2) = ∑ j ∈ Finset.range (n + 1), (xNat j) ^ 2 := by
    rw [← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [xNat]; rw [dite_eq_left j.isLt]
  have ha0 : fejerBound n * fejerAutocorr n 0 x =
      ∑ j ∈ Finset.range (n + 1), (u j / u (j + 1) + u (j + 2) / u (j + 1)) * (xNat j) ^ 2 := by
    rw [fejerAutocorr_zero, hx0_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hne : u (j + 1) ≠ 0 := (hu_pos j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).ne'
    have hrec : u j + u (j + 2) = fejerBound n * u (j + 1) := fejerSine_recurrence n j
    rw [← add_div, hrec, mul_div_cancel_right₀ _ hne]
  have hu0 : u 0 = 0 := by simp [u]
  have hsum1 : (∑ j ∈ Finset.range (n + 1), (u j / u (j + 1)) * (xNat j) ^ 2) =
      ∑ j ∈ Finset.range n, (u (j + 1) / u (j + 2)) * (xNat (j + 1)) ^ 2 := by
    rw [Finset.sum_range_succ', hu0, zero_div, zero_mul, add_zero]
  have hsum2 : (∑ j ∈ Finset.range (n + 1), (u (j + 2) / u (j + 1)) * (xNat j) ^ 2) =
      ∑ j ∈ Finset.range n, (u (j + 2) / u (j + 1)) * (xNat j) ^ 2 := by
    rw [Finset.sum_range_succ]; simp [hun2]
  have ha1 : fejerAutocorr n 1 x = 2 * ∑ j ∈ Finset.range n, xNat j * xNat (j + 1) := by
    rw [fejerAutocorr_pos n Nat.one_pos]; congr 1
    let g : ℕ → ℝ := fun j ↦ xNat j * xNat (j + 1)
    have hL : (∑ j : Fin (n + 1), if h : j.val + 1 < n + 1 then x j * x ⟨j.val + 1, h⟩ else 0) =
        ∑ j : Fin (n + 1), g j.val := Finset.sum_congr rfl fun j _ ↦ by
      dsimp only [g, xNat]; rw [dite_eq_left j.isLt]
      split_ifs with h1 <;> [rfl; exact (mul_zero _).symm]
    rw [hL, Fin.sum_univ_eq_sum_range, Finset.sum_range_succ]
    have hg_n : g n = 0 := by simp [g, xNat]
    rw [hg_n, add_zero]
  rw [ha0]; simp_rw [add_mul]
  rw [Finset.sum_add_distrib, hsum1, hsum2, ha1, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := Finset.mem_range.mp hj
  have hu1 : u (j + 1) ≠ 0 := (hu_pos j hjn.le).ne'
  have hu2 : u (j + 2) ≠ 0 := (hu_pos (j + 1) (by omega)).ne'
  field_simp [hu1, hu2]; ring

/-- **Fejér's first-coefficient inequality**: for every `n ≥ 1` and every nonnegative cosine
polynomial `g` of degree at most `n`, `cosineCoeff 1 g ≤ fejerBound n * cosineCoeff 0 g`. -/
theorem cosineCoeff_one_le_fejerBound_mul {n : ℕ} (hn : 1 ≤ n) {g : ℝ → ℝ}
    (hg : IsCosinePoly n g) (hnonneg : ∀ φ : ℝ, 0 ≤ g φ) :
    cosineCoeff 1 g ≤ fejerBound n * cosineCoeff 0 g := by
  obtain ⟨x, hx_eq, _, _⟩ := exists_fejerRiesz_cosine_factorization hg hnonneg
  have hg_eq : g = fejerCosinePoly n x := funext fun φ ↦ by simpa using hx_eq φ
  rw [hg_eq, cosineCoeff_fejerCosinePoly hn, cosineCoeff_fejerCosinePoly (Nat.zero_le n)]
  have hsos := fejerAutocorr_sos_identity n x
  have hnn : 0 ≤ fejerBound n * fejerAutocorr n 0 x - fejerAutocorr n 1 x := by
    rw [hsos]; refine Finset.sum_nonneg fun j hj ↦ ?_
    have := Finset.mem_range.mp hj
    exact mul_nonneg (mul_nonneg (fejerSine_pos n (by omega) (by omega)).le
      (fejerSine_pos n (by omega) (by omega)).le) (sq_nonneg _)
  linarith

/-- Existence of a unit-norm nonnegative vector `x : EuclideanSpace ℝ (Fin (n + 1))` realizing any
prescribed first autocorrelation `a ∈ [0, fejerBound n]`. -/
theorem exists_nonneg_fejerAutocorr_eq {n : ℕ} {a : ℝ} (ha : a ∈ Set.Icc 0 (fejerBound n)) :
    ∃ x : EuclideanSpace ℝ (Fin (n + 1)),
      (∀ j : Fin (n + 1), 0 ≤ x j) ∧ fejerAutocorr n 0 x = 1 ∧ fejerAutocorr n 1 x = a := by
  let x₀ : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun j : Fin (n + 1) ↦ if j.val = 0 then (1 : ℝ) else 0)
  let v : EuclideanSpace ℝ (Fin (n + 1)) :=
    WithLp.toLp 2 (fun j : Fin (n + 1) ↦
      Real.sin (((j.val + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))))
  have hv_pos : ∀ j : Fin (n + 1), 0 < v j := fun j ↦ fejerSine_pos n (by omega) (by omega)
  have hx₀_nn : ∀ j : Fin (n + 1), 0 ≤ x₀ j := fun j ↦ by
    dsimp only [x₀]; split_ifs <;> norm_num
  have hx₀_0 : fejerAutocorr n 0 x₀ = 1 := by
    rw [fejerAutocorr_zero, Finset.sum_eq_single 0]
    · simp [x₀]
    · intro j _ hj0; simp [x₀, show j.val ≠ 0 from fun h ↦ hj0 (Fin.ext h)]
    · simp
  have hx₀_1 : fejerAutocorr n 1 x₀ = 0 := by
    rw [fejerAutocorr_pos n Nat.one_pos]
    suffices h0 : (∑ j : Fin (n + 1),
        if h : j.val + 1 < n + 1 then x₀ j * x₀ ⟨j.val + 1, h⟩ else 0) = 0 by rw [h0, mul_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · simp [x₀]
    · rfl
  have hv_1 : fejerAutocorr n 1 v = fejerBound n * fejerAutocorr n 0 v := by
    have hsos := fejerAutocorr_sos_identity n v
    have hzero : (∑ j ∈ Finset.range n,
        Real.sin (((j + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) *
          Real.sin (((j + 2 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) *
          ((if h : j < n + 1 then v ⟨j, h⟩ else 0) /
              Real.sin (((j + 1 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2))) -
            (if h : j + 1 < n + 1 then v ⟨j + 1, h⟩ else 0) /
              Real.sin (((j + 2 : ℕ) : ℝ) * (Real.pi / ((n : ℝ) + 2)))) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjn : j < n := Finset.mem_range.mp hj
      have hj1 : j < n + 1 := by omega
      have hj2 : j + 1 < n + 1 := by omega
      have hs1 := (fejerSine_pos n (m := j + 1) (by omega) (by omega)).ne'
      have hs2 := (fejerSine_pos n (m := j + 2) (by omega) (by omega)).ne'
      rw [dite_eq_left hj1, dite_eq_left hj2]
      change _ * _ * (Real.sin _ / Real.sin _ - Real.sin _ / Real.sin _) ^ 2 = 0
      rw [div_self hs1, div_self hs2, sub_self, sq, zero_mul, mul_zero]
    linarith
  let w : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ (1 - t) • x₀ + t • v
  have hw_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < ‖w t‖ := fun t ht ↦ by
    have hw0_pos : 0 < w t 0 := by
      have hv0 : 0 < v 0 := hv_pos 0
      simp only [w, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, show x₀ 0 = 1 by simp [x₀],
        mul_one]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · linarith
      · exact add_pos_of_pos_of_nonneg (by linarith) (mul_nonneg ht.1 hv0.le)
    have hsq_pos : 0 < ‖w t‖ ^ 2 := by
      rw [euclid_norm_sq]
      exact lt_of_lt_of_le (sq_pos_of_pos hw0_pos)
        (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w t j)) (Finset.mem_univ 0))
    nlinarith [norm_nonneg (w t)]
  let γ : ℝ → EuclideanSpace ℝ (Fin (n + 1)) := fun t ↦ (‖w t‖)⁻¹ • w t
  have hγ_cont : ContinuousOn (fun t ↦ fejerAutocorr n 1 (γ t)) (Set.Icc 0 1) := by
    have hw_cont : Continuous w :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    exact (continuous_fejerAutocorr n 1).comp_continuousOn
      ((hw_cont.norm.continuousOn.inv₀ fun t ht ↦ (hw_pos t ht).ne').smul hw_cont.continuousOn)
  have hγ0 : fejerAutocorr n 1 (γ 0) = 0 := by
    have hnorm0 : ‖x₀‖ = 1 := by
      have hsq : ‖x₀‖ ^ 2 = 1 := by rw [← fejerAutocorr_zero_eq_norm_sq, hx₀_0]
      nlinarith [norm_nonneg x₀]
    simp [γ, w, hnorm0, hx₀_1]
  have hγ1 : fejerAutocorr n 1 (γ 1) = fejerBound n := by
    have hw1 : w 1 = v := by simp [w]
    have hv_norm : ‖v‖ ≠ 0 := by
      have h := (hw_pos 1 ⟨zero_le_one, le_rfl⟩).ne'; rwa [hw1] at h
    have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 hv_norm
    dsimp only [γ]
    rw [hw1, fejerAutocorr_smul, hv_1, fejerAutocorr_zero_eq_norm_sq, inv_pow]
    field_simp [hv_sq]
  obtain ⟨t, ht, hta⟩ := intermediate_value_Icc zero_le_one hγ_cont (by rwa [hγ0, hγ1])
  refine ⟨γ t, fun j ↦ ?_, ?_, hta⟩
  · simp only [γ, w, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hx₀_nn j)) (mul_nonneg ht.1 (hv_pos j).le))
  · dsimp only [γ]
    rw [fejerAutocorr_smul, fejerAutocorr_zero_eq_norm_sq, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (hw_pos t ht).ne')]

/-- For every `n ≥ 2` and `a ∈ (1, fejerBound n]`, `normalizedCosinePolySet n a` is nonempty. -/
theorem normalizedCosinePolySet_nonempty {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    (normalizedCosinePolySet n a).Nonempty := by
  obtain ⟨x, hx_nn, hx0, hx1⟩ := exists_nonneg_fejerAutocorr_eq (n := n) ⟨by linarith [ha.1], ha.2⟩
  refine ⟨fejerCosinePoly n x, ?_⟩
  rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff]
  have hc0 : cosineCoeff 0 (fejerCosinePoly n x) = 1 := by
    rw [cosineCoeff_fejerCosinePoly (Nat.zero_le n), hx0]
  have hc1 : cosineCoeff 1 (fejerCosinePoly n x) = a := by
    rw [cosineCoeff_fejerCosinePoly (by omega), hx1]
  refine ⟨⟨isCosinePoly_fejerCosinePoly n x, fun k hk ↦ ?_, by linarith, ?_,
    fejerCosinePoly_nonneg n x⟩, hc0, hc1⟩
  · rw [cosineCoeff_fejerCosinePoly hk]; exact fejerAutocorr_nonneg_of_nonneg k hx_nn
  · rw [hc0, hc1]; exact ha.1

/-- **Arestov's slice reduction for `VConst n`**: for every `n ≥ 2`,
`VConst n = inf_{a ∈ (1, A(n)]} χ_n(a) / (√a - 1)^2`. -/
theorem VConst_eq_sInf_chi {n : ℕ} (hn : 2 ≤ n) :
    VConst n = sInf ((fun a : ℝ ↦ chi n a / (Real.sqrt a - 1) ^ 2) ''
      Set.Ioc 1 (fejerBound n)) := by
  let S := (fun a : ℝ ↦ chi n a / (Real.sqrt a - 1) ^ 2) '' Set.Ioc 1 (fejerBound n)
  have hIoc_ne : (Set.Ioc 1 (fejerBound n)).Nonempty :=
    ⟨fejerBound n, one_lt_fejerBound hn, le_rfl⟩
  have hS_ne : S.Nonempty := hIoc_ne.image _
  have hS_bdd : BddBelow S :=
    ⟨0, by rintro _ ⟨a, _, rfl⟩; exact div_nonneg (chi_nonneg n a) (sq_nonneg _)⟩
  refine le_antisymm (le_csInf hS_ne ?_) ?_
  · rintro _ ⟨a, ha, rfl⟩
    have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt zero_le_one ha.1))
    rw [le_div_iff₀ hden, chi_def]
    refine le_csInf ((normalizedCosinePolySet_nonempty hn ha).image _) ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨hg_set, hg0, hg1⟩ := mem_normalizedCosinePolySet_iff.mp hg
    have hv := VConst_le_of_mem_cosinePolySet hg_set
    rw [vFunctional_def, hg0, hg1, Real.sqrt_one] at hv
    exact (le_div_iff₀ hden).mp hv
  · rw [VConst_def]
    refine le_csInf ((cosinePolySet_nonempty hn).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    obtain ⟨hpoly, _, ha0, ha01, hnn⟩ := mem_cosinePolySet_iff.mp hf
    let a : ℝ := cosineCoeff 1 f / cosineCoeff 0 f
    have ha_mem : a ∈ Set.Ioc 1 (fejerBound n) := ⟨(one_lt_div ha0).mpr ha01,
      (div_le_iff₀ ha0).mpr (cosineCoeff_one_le_fejerBound_mul (by omega) hpoly hnn)⟩
    let g : ℝ → ℝ := fun φ ↦ (cosineCoeff 0 f)⁻¹ * f φ
    have hg_norm : g ∈ normalizedCosinePolySet n a := mem_normalizedCosinePolySet_iff.mpr
      ⟨mem_cosinePolySet_smul (inv_pos.mpr ha0) hf,
        by rw [cosineCoeff_smul, inv_mul_cancel₀ ha0.ne'],
        by dsimp only [a]; rw [cosineCoeff_smul, div_eq_inv_mul]⟩
    have hchi_le : chi n a ≤ g 0 - 1 := by
      rw [chi_def]; exact csInf_le (bddBelow_chi_set n a) ⟨g, hg_norm, rfl⟩
    have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
      sq_pos_of_pos (sub_pos.mpr (by simpa using Real.sqrt_lt_sqrt zero_le_one ha_mem.1))
    obtain ⟨_, hg0, hg1⟩ := mem_normalizedCosinePolySet_iff.mp hg_norm
    have hv_eq : vFunctional f = (g 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
      rw [← vFunctional_smul (inv_pos.mpr ha0) f]
      change vFunctional g = _
      rw [vFunctional_def, hg0, hg1, Real.sqrt_one]
    exact (csInf_le hS_bdd ⟨a, ha_mem, rfl⟩).trans
      (hv_eq ▸ div_le_div_of_nonneg_right hchi_le hden.le)

/-! ### Part 3: Problem `P_1(a)`, Active-Set Subproblems, and Weierstrass Attainment -/

/-- The objective functional `F(x) = (∑_{j = 0}^n x_j)^2 - 1` on `EuclideanSpace ℝ (Fin (n+1))`. -/
noncomputable def fejerObj (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (∑ j : Fin (n + 1), x j) ^ 2 - 1

theorem fejerObj_def (n : ℕ) :
    fejerObj n = fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ (∑ j : Fin (n + 1), x j) ^ 2 - 1 := by
  rfl

@[simp, grind =]
theorem fejerObj_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerObj n x = (∑ j : Fin (n + 1), x j) ^ 2 - 1 := by rfl

/-- Continuity of `fejerObj n` on `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem continuous_fejerObj (n : ℕ) : Continuous (fejerObj n) := by rw [fejerObj_def]; fun_prop

/-- Global lower bound `-1 ≤ fejerObj n x`. -/
theorem neg_one_le_fejerObj (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    -1 ≤ fejerObj n x := by rw [fejerObj_apply]; linarith [sq_nonneg (∑ j : Fin (n + 1), x j)]

/-- Relation between `fejerObj n x` and `fejerCosinePoly n x 0 - 1`. -/
theorem fejerObj_eq_fejerCosinePoly_zero_sub_one (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    fejerObj n x = fejerCosinePoly n x 0 - 1 := by rw [fejerCosinePoly_zero, fejerObj_apply]

/-- Canonical nonlinear program on `EuclideanSpace ℝ (Fin (n + 1))` minimizing `fejerObj n` subject
to `fejerAutocorr n 0 x - 1 = 0`, `fejerAutocorr n 1 x - a = 0`, active autocorrelation equalities
`fejerAutocorr n k x = 0` (`k ∈ eqIdx`), and autocorrelation inequalities
`0 ≤ fejerAutocorr n k x` (`k ∈ ineqIdx`). -/
noncomputable def fejerSubproblem (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin 2 ⊕ {k : ℕ // k ∈ eqIdx}) {k : ℕ // k ∈ ineqIdx} where
  obj := fejerObj n
  eqCon i x := match i with
    | Sum.inl i₀ => if i₀ = 0 then fejerAutocorr n 0 x - 1 else fejerAutocorr n 1 x - a
    | Sum.inr k => fejerAutocorr n k.1 x
  ineqCon k x := fejerAutocorr n k.1 x

@[simp]
theorem fejerSubproblem_obj (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ) :
    (fejerSubproblem n a eqIdx ineqIdx).obj = fejerObj n := by rfl

@[simp]
theorem fejerSubproblem_eqCon_inl_zero (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fejerSubproblem n a eqIdx ineqIdx).eqCon (Sum.inl 0) x = fejerAutocorr n 0 x - 1 := by rfl

@[simp]
theorem fejerSubproblem_eqCon_inl_one (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fejerSubproblem n a eqIdx ineqIdx).eqCon (Sum.inl 1) x = fejerAutocorr n 1 x - a := by rfl

@[simp]
theorem fejerSubproblem_eqCon_inr (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (k : {k : ℕ // k ∈ eqIdx}) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fejerSubproblem n a eqIdx ineqIdx).eqCon (Sum.inr k) x = fejerAutocorr n k.1 x := by rfl

@[simp]
theorem fejerSubproblem_ineqCon (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (k : {k : ℕ // k ∈ ineqIdx}) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    (fejerSubproblem n a eqIdx ineqIdx).ineqCon k x = fejerAutocorr n k.1 x := by rfl

private lemma continuous_fejerSubproblem_eqCon (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (i : Fin 2 ⊕ {k : ℕ // k ∈ eqIdx}) :
    Continuous ((fejerSubproblem n a eqIdx ineqIdx).eqCon i) := by
  rcases i with i₀ | k
  · fin_cases i₀ <;>
      exact (continuous_fejerAutocorr n _).sub continuous_const
  · exact continuous_fejerAutocorr n k.1

private lemma continuous_fejerSubproblem_ineqCon (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ)
    (k : {k : ℕ // k ∈ ineqIdx}) :
    Continuous ((fejerSubproblem n a eqIdx ineqIdx).ineqCon k) :=
  continuous_fejerAutocorr n k.1

/-- Explicit coordinate characterization of `(fejerSubproblem n a eqIdx ineqIdx).feasibleSet`. -/
theorem mem_feasibleSet_fejerSubproblem_iff {n : ℕ} {a : ℝ} {eqIdx ineqIdx : Finset ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ (fejerSubproblem n a eqIdx ineqIdx).feasibleSet ↔
      fejerAutocorr n 0 x = 1 ∧ fejerAutocorr n 1 x = a ∧
        (∀ k ∈ eqIdx, fejerAutocorr n k x = 0) ∧
        (∀ k ∈ ineqIdx, 0 ≤ fejerAutocorr n k x) := by
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff]
  refine ⟨fun ⟨heq, hineq⟩ ↦ ⟨sub_eq_zero.mp (heq (Sum.inl 0)), sub_eq_zero.mp (heq (Sum.inl 1)),
    fun k hk ↦ heq (Sum.inr ⟨k, hk⟩), fun k hk ↦ hineq ⟨k, hk⟩⟩, ?_⟩
  rintro ⟨h0, h1, heq, hineq⟩
  refine ⟨?_, fun k ↦ hineq k.1 k.2⟩
  rintro (i₀ | k)
  · fin_cases i₀ <;> simp [h0, h1]
  · exact heq k.1 k.2

/-- The primary Fejér autocorrelation nonlinear program `problemP1 n a`: minimize `fejerObj n`
over `ℝ^{n+1}` subject to `fejerAutocorr n 0 x = 1`, `fejerAutocorr n 1 x = a`, and
`0 ≤ fejerAutocorr n k x` for `2 ≤ k ≤ n`. -/
noncomputable def problemP1 (n : ℕ) (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin (n + 1)))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ Finset.Icc 2 n} :=
  fejerSubproblem n a ∅ (Finset.Icc 2 n)

theorem problemP1_def (n : ℕ) (a : ℝ) :
    problemP1 n a = fejerSubproblem n a ∅ (Finset.Icc 2 n) := by rfl

@[simp]
theorem problemP1_obj (n : ℕ) (a : ℝ) : (problemP1 n a).obj = fejerObj n := by rfl

/-- Feasibility characterization for `problemP1 n a`. -/
theorem mem_feasibleSet_problemP1_iff {n : ℕ} {a : ℝ} {x : EuclideanSpace ℝ (Fin (n + 1))} :
    x ∈ (problemP1 n a).feasibleSet ↔
      fejerAutocorr n 0 x = 1 ∧ fejerAutocorr n 1 x = a ∧
        ∀ k ∈ Finset.Icc 2 n, 0 ≤ fejerAutocorr n k x := by
  rw [problemP1_def, mem_feasibleSet_fejerSubproblem_iff]; simp

/-- **Weierstrass extreme value theorem**: every continuous real-valued function on a nonempty
compact set attains both its global minimum and its global maximum on that set. -/
theorem exists_isMinOn_of_isCompact_nonempty {X : Type*} [TopologicalSpace X] {S : Set X}
    {f : X → ℝ} (hS : IsCompact S) (hne : S.Nonempty) (hf : ContinuousOn f S) :
    (∃ x ∈ S, IsMinOn f S x) ∧ (∃ y ∈ S, IsMaxOn f S y) :=
  ⟨hS.exists_isMinOn hne hf, hS.exists_isMaxOn hne hf⟩

/-- Every `fejerSubproblem` feasible set is compact in `EuclideanSpace ℝ (Fin (n + 1))`. -/
theorem isCompact_feasibleSet_fejerSubproblem (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ) :
    IsCompact (fejerSubproblem n a eqIdx ineqIdx).feasibleSet := by
  let P := fejerSubproblem n a eqIdx ineqIdx
  have hsub : P.feasibleSet = P.feasibleSetOn (Metric.closedBall 0 1) := by
    ext x; rw [P.mem_feasibleSetOn_iff]
    refine ⟨fun hx ↦ ⟨hx, ?_⟩, fun hx ↦ hx.1⟩
    have hx0 : ‖x‖ ^ 2 = 1 := by
      rw [← fejerAutocorr_zero_eq_norm_sq n]
      exact (mem_feasibleSet_fejerSubproblem_iff.mp (P.mem_feasibleSet_iff.mpr hx)).1
    rw [Metric.mem_closedBall, dist_zero_right]; nlinarith [norm_nonneg x]
  rw [hsub]
  exact P.isCompact_feasibleSetOn (isCompact_closedBall 0 1)
    (fun i ↦ (continuous_fejerSubproblem_eqCon n a eqIdx ineqIdx i).continuousOn)
    (fun k ↦ (continuous_fejerSubproblem_ineqCon n a eqIdx ineqIdx k).continuousOn)

/-- Whenever `(fejerSubproblem n a eqIdx ineqIdx).feasibleSet` is nonempty, `fejerObj n` attains
its constrained optimal value `optVal` on the feasible set. -/
theorem exists_isMinOn_fejerSubproblem {n : ℕ} {a : ℝ} {eqIdx ineqIdx : Finset ℕ}
    (hfeas : (fejerSubproblem n a eqIdx ineqIdx).feasibleSet.Nonempty) :
    ∃ xStar ∈ (fejerSubproblem n a eqIdx ineqIdx).feasibleSet,
      IsMinOn (fejerObj n) (fejerSubproblem n a eqIdx ineqIdx).feasibleSet xStar ∧
        (fejerSubproblem n a eqIdx ineqIdx).optVal = fejerObj n xStar := by
  let P := fejerSubproblem n a eqIdx ineqIdx
  obtain ⟨⟨xStar, hxStar, hmin⟩, _⟩ := exists_isMinOn_of_isCompact_nonempty
    (isCompact_feasibleSet_fejerSubproblem n a eqIdx ineqIdx) hfeas
    (continuous_fejerObj n).continuousOn
  refine ⟨xStar, hxStar, hmin, ?_⟩
  rw [P.optVal_def]
  exact P.isMinOn_optValOn_eq (by rwa [P.feasibleSetOn_univ])
    (by rwa [P.feasibleSetOn_univ, fejerSubproblem_obj])

/-- Every feasible point `x` of `problemP1 n a` with `1 ≤ n` and `1 < a` generates
`fejerCosinePoly n x ∈ normalizedCosinePolySet n a`. -/
theorem fejerCosinePoly_mem_normalizedCosinePolySet {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 1 < a)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ (problemP1 n a).feasibleSet) :
    fejerCosinePoly n x ∈ normalizedCosinePolySet n a := by
  obtain ⟨h0, h1, hge⟩ := mem_feasibleSet_problemP1_iff.mp hx
  rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff]
  have hc0 : cosineCoeff 0 (fejerCosinePoly n x) = 1 := by
    rw [cosineCoeff_fejerCosinePoly (Nat.zero_le n), h0]
  have hc1 : cosineCoeff 1 (fejerCosinePoly n x) = a := by
    rw [cosineCoeff_fejerCosinePoly hn, h1]
  refine ⟨⟨isCosinePoly_fejerCosinePoly n x, fun k hk ↦ ?_, by linarith, by linarith,
    fejerCosinePoly_nonneg n x⟩, hc0, hc1⟩
  rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
  · linarith
  · linarith
  · rw [cosineCoeff_fejerCosinePoly hk]; exact hge k (Finset.mem_Icc.mpr ⟨hk2, hk⟩)

/-- Every `f ∈ normalizedCosinePolySet n a` comes from some `x ∈ (problemP1 n a).feasibleSet` with
`f = fejerCosinePoly n x` and `fejerObj n x = f 0 - 1`. -/
theorem exists_mem_problemP1_of_mem_normalizedCosinePolySet {n : ℕ} {a : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ normalizedCosinePolySet n a) :
    ∃ x ∈ (problemP1 n a).feasibleSet, f = fejerCosinePoly n x ∧ fejerObj n x = f 0 - 1 := by
  obtain ⟨hf_set, hf0, hf1⟩ := mem_normalizedCosinePolySet_iff.mp hf
  have hn1 : 1 ≤ n := one_le_of_mem_cosinePolySet hf_set
  obtain ⟨hpoly, hcoeff, _, _, hnn⟩ := mem_cosinePolySet_iff.mp hf_set
  obtain ⟨x, hx_eq, _, _⟩ := exists_fejerRiesz_cosine_factorization hpoly hnn
  have hfeq : f = fejerCosinePoly n x := funext fun φ ↦ by simpa using hx_eq φ
  refine ⟨x, mem_feasibleSet_problemP1_iff.mpr ⟨?_, ?_, ?_⟩, hfeq, ?_⟩
  · rw [← cosineCoeff_fejerCosinePoly (Nat.zero_le n), ← hfeq, hf0]
  · rw [← cosineCoeff_fejerCosinePoly hn1, ← hfeq, hf1]
  · intro k hk; have hkn := (Finset.mem_Icc.mp hk).2
    rw [← cosineCoeff_fejerCosinePoly hkn, ← hfeq]; exact hcoeff k hkn
  · rw [fejerObj_eq_fejerCosinePoly_zero_sub_one, ← hfeq]

/-- Equivalence between `chi n a` and `(problemP1 n a).optVal` together with nonemptiness and
Weierstrass attainment for `n ≥ 2` and `a ∈ (1, fejerBound n]`. -/
theorem chi_eq_optVal_problemP1 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    (problemP1 n a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 n a).feasibleSet, IsMinOn (fejerObj n) (problemP1 n a).feasibleSet x) ∧
      chi n a = (problemP1 n a).optVal := by
  obtain ⟨f₀, hf₀⟩ := normalizedCosinePolySet_nonempty hn ha
  obtain ⟨x₀, hx₀, _, _⟩ := exists_mem_problemP1_of_mem_normalizedCosinePolySet hf₀
  have hfeas : (problemP1 n a).feasibleSet.Nonempty := ⟨x₀, hx₀⟩
  obtain ⟨xStar, hxStar, hminStar, _⟩ := exists_isMinOn_fejerSubproblem hfeas
  have himg : (fun f : ℝ → ℝ ↦ f 0 - 1) '' normalizedCosinePolySet n a =
      fejerObj n '' (problemP1 n a).feasibleSet := by
    ext y; constructor
    · rintro ⟨f, hf, rfl⟩
      obtain ⟨x, hx, _, hobj⟩ := exists_mem_problemP1_of_mem_normalizedCosinePolySet hf
      exact ⟨x, hx, hobj⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨fejerCosinePoly n x, fejerCosinePoly_mem_normalizedCosinePolySet (by omega) ha.1 hx,
        (fejerObj_eq_fejerCosinePoly_zero_sub_one n x).symm⟩
  refine ⟨hfeas, ⟨xStar, hxStar, hminStar⟩, ?_⟩
  rw [chi_def, (problemP1 n a).optVal_eq_sInf, problemP1_obj, himg]

private lemma bddBelow_fejerSubproblem (n : ℕ) (a : ℝ) (eqIdx ineqIdx : Finset ℕ) :
    BddBelow ((fejerSubproblem n a eqIdx ineqIdx).obj ''
      (fejerSubproblem n a eqIdx ineqIdx).feasibleSet) :=
  ⟨-1, by rintro _ ⟨x, _, rfl⟩; exact neg_one_le_fejerObj n x⟩

private lemma feasibleSet_fejerSubproblem_anti {n : ℕ} {a : ℝ}
    {eqIdx₁ eqIdx₂ ineqIdx₁ ineqIdx₂ : Finset ℕ} (heq : eqIdx₁ ⊆ eqIdx₂)
    (hineq : ineqIdx₁ ⊆ ineqIdx₂) :
    (fejerSubproblem n a eqIdx₂ ineqIdx₂).feasibleSet ⊆
      (fejerSubproblem n a eqIdx₁ ineqIdx₁).feasibleSet := fun _ hx ↦ by
  obtain ⟨h0, h1, hx_eq, hx_ineq⟩ := mem_feasibleSet_fejerSubproblem_iff.mp hx
  exact mem_feasibleSet_fejerSubproblem_iff.mpr
    ⟨h0, h1, fun k hk ↦ hx_eq k (heq hk), fun k hk ↦ hx_ineq k (hineq hk)⟩

/-- **Relaxation lower bound**: dropping any subset of the autocorrelation inequalities
`Finset.Icc 2 n` yields a nonempty relaxed program whose optimal value is at most `chi n a`. -/
theorem optVal_fejerSubproblem_le_chi {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) {ineqIdx : Finset ℕ}
    (hsub : ineqIdx ⊆ Finset.Icc 2 n) :
    (fejerSubproblem n a ∅ ineqIdx).feasibleSet.Nonempty ∧
      (fejerSubproblem n a ∅ ineqIdx).optVal ≤ chi n a := by
  obtain ⟨hfeasP1, _, hchi⟩ := chi_eq_optVal_problemP1 hn ha
  have hinc : (problemP1 n a).feasibleSet ⊆ (fejerSubproblem n a ∅ ineqIdx).feasibleSet := by
    rw [problemP1_def]; exact feasibleSet_fejerSubproblem_anti Finset.Subset.rfl hsub
  refine ⟨hfeasP1.mono hinc, ?_⟩
  rw [hchi, (fejerSubproblem n a ∅ ineqIdx).optVal_eq_sInf, (problemP1 n a).optVal_eq_sInf,
    fejerSubproblem_obj, problemP1_obj]
  exact csInf_le_csInf (bddBelow_fejerSubproblem n a ∅ ineqIdx) (hfeasP1.image _)
    (Set.image_mono hinc)

/-- **Relaxation exact match**: if a global minimizer `x` of `fejerSubproblem n a ∅ ineqIdx`
(`ineqIdx ⊆ Finset.Icc 2 n`) satisfies `0 ≤ fejerAutocorr n k x` for all `k ∈ Finset.Icc 2 n`, then
`x` globally solves `problemP1 n a` and `(fejerSubproblem n a ∅ ineqIdx).optVal = chi n a`. -/
theorem optVal_fejerSubproblem_eq_chi_of_isMinOn {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) {ineqIdx : Finset ℕ}
    (hsub : ineqIdx ⊆ Finset.Icc 2 n) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (fejerSubproblem n a ∅ ineqIdx).feasibleSet)
    (hmin : IsMinOn (fejerObj n) (fejerSubproblem n a ∅ ineqIdx).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 n, 0 ≤ fejerAutocorr n k x) :
    x ∈ (problemP1 n a).feasibleSet ∧
      IsMinOn (fejerObj n) (problemP1 n a).feasibleSet x ∧
      (fejerSubproblem n a ∅ ineqIdx).optVal = chi n a ∧
      chi n a = fejerObj n x := by
  obtain ⟨h0, h1, _, _⟩ := mem_feasibleSet_fejerSubproblem_iff.mp hx
  have hxP1 : x ∈ (problemP1 n a).feasibleSet := mem_feasibleSet_problemP1_iff.mpr ⟨h0, h1, hfull⟩
  have hinc : (problemP1 n a).feasibleSet ⊆ (fejerSubproblem n a ∅ ineqIdx).feasibleSet := by
    rw [problemP1_def]; exact feasibleSet_fejerSubproblem_anti Finset.Subset.rfl hsub
  have hminP1 : IsMinOn (fejerObj n) (problemP1 n a).feasibleSet x := fun y hy ↦ hmin (hinc hy)
  have hopt_rel : (fejerSubproblem n a ∅ ineqIdx).optVal = fejerObj n x := by
    let P := fejerSubproblem n a ∅ ineqIdx
    rw [P.optVal_def]
    exact P.isMinOn_optValOn_eq (by rwa [P.feasibleSetOn_univ])
      (by rwa [P.feasibleSetOn_univ, fejerSubproblem_obj])
  have hopt_P1 : (problemP1 n a).optVal = fejerObj n x := by
    let P₁ := problemP1 n a
    rw [P₁.optVal_def]
    exact P₁.isMinOn_optValOn_eq (by rwa [P₁.feasibleSetOn_univ])
      (by rwa [P₁.feasibleSetOn_univ, show P₁.obj = fejerObj n from problemP1_obj n a])
  obtain ⟨_, _, hchi⟩ := chi_eq_optVal_problemP1 hn ha
  exact ⟨hxP1, hminP1, hopt_rel.trans (hopt_P1.symm.trans hchi.symm), hchi.trans hopt_P1⟩

/-- **Active-set membership**: for any feasible point `x` of `fejerSubproblem n a ∅ ineqIdx`,
setting `act := ineqIdx.filter (fun k ↦ fejerAutocorr n k x = 0)` places `x` into both
`fejerSubproblem n a act ineqIdx` and `fejerSubproblem n a act ∅`. -/
theorem mem_feasibleSet_active_fejerSubproblem {n : ℕ} {a : ℝ} {ineqIdx : Finset ℕ}
    {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (fejerSubproblem n a ∅ ineqIdx).feasibleSet) :
    let act := ineqIdx.filter (fun k ↦ fejerAutocorr n k x = 0)
    act ∈ ineqIdx.powerset ∧
      x ∈ (fejerSubproblem n a act ineqIdx).feasibleSet ∧
      x ∈ (fejerSubproblem n a act ∅).feasibleSet := by
  intro act
  obtain ⟨h0, h1, _, hineq⟩ := mem_feasibleSet_fejerSubproblem_iff.mp hx
  have hact_eq : ∀ k ∈ act, fejerAutocorr n k x = 0 := fun k hk ↦ (Finset.mem_filter.mp hk).2
  exact ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
    mem_feasibleSet_fejerSubproblem_iff.mpr ⟨h0, h1, hact_eq, hineq⟩,
    mem_feasibleSet_fejerSubproblem_iff.mpr ⟨h0, h1, hact_eq, fun _ hk ↦ by simp at hk⟩⟩

/-- **Active-set decomposition of `optVal`**: whenever `fejerSubproblem n a ∅ ineqIdx` is feasible,
its optimal value is attained by a feasible active-set subproblem `S ∈ ineqIdx.powerset` and equals
the infimum over all feasible active-set subsets `S ∈ ineqIdx.powerset`. -/
theorem optVal_fejerSubproblem_eq_sInf_activeSet {n : ℕ} {a : ℝ} {ineqIdx : Finset ℕ}
    (hfeas : (fejerSubproblem n a ∅ ineqIdx).feasibleSet.Nonempty) :
    (∃ S ∈ ineqIdx.powerset,
      (fejerSubproblem n a S ineqIdx).feasibleSet.Nonempty ∧
        (fejerSubproblem n a ∅ ineqIdx).optVal = (fejerSubproblem n a S ineqIdx).optVal) ∧
    (fejerSubproblem n a ∅ ineqIdx).optVal =
      sInf ((fun S : Finset ℕ ↦ (fejerSubproblem n a S ineqIdx).optVal) ''
        {S ∈ (ineqIdx.powerset : Set (Finset ℕ)) |
          (fejerSubproblem n a S ineqIdx).feasibleSet.Nonempty}) := by
  obtain ⟨xStar, hxStar, _, hoptStar⟩ := exists_isMinOn_fejerSubproblem hfeas
  obtain ⟨hact_pow, hx_act, _⟩ := mem_feasibleSet_active_fejerSubproblem hxStar
  let act := ineqIdx.filter (fun k ↦ fejerAutocorr n k xStar = 0)
  have hle_all : ∀ S : Finset ℕ, (fejerSubproblem n a S ineqIdx).feasibleSet.Nonempty →
      (fejerSubproblem n a ∅ ineqIdx).optVal ≤ (fejerSubproblem n a S ineqIdx).optVal :=
    fun S hS_ne ↦ by
      rw [(fejerSubproblem n a ∅ ineqIdx).optVal_eq_sInf,
        (fejerSubproblem n a S ineqIdx).optVal_eq_sInf, fejerSubproblem_obj, fejerSubproblem_obj]
      exact csInf_le_csInf (bddBelow_fejerSubproblem n a ∅ ineqIdx) (hS_ne.image _)
        (Set.image_mono (feasibleSet_fejerSubproblem_anti (Finset.empty_subset S)
          Finset.Subset.rfl))
  have hact_eq : (fejerSubproblem n a ∅ ineqIdx).optVal =
      (fejerSubproblem n a act ineqIdx).optVal := by
    refine le_antisymm (hle_all act ⟨xStar, hx_act⟩) ?_
    rw [hoptStar, (fejerSubproblem n a act ineqIdx).optVal_eq_sInf, fejerSubproblem_obj]
    exact csInf_le (bddBelow_fejerSubproblem n a act ineqIdx) ⟨xStar, hx_act, rfl⟩
  let A := {S ∈ (ineqIdx.powerset : Set (Finset ℕ)) |
    (fejerSubproblem n a S ineqIdx).feasibleSet.Nonempty}
  have hactA : act ∈ A := ⟨hact_pow, ⟨xStar, hx_act⟩⟩
  have hA_ne : A.Nonempty := ⟨act, hactA⟩
  have hB_bdd : BddBelow ((fun S : Finset ℕ ↦ (fejerSubproblem n a S ineqIdx).optVal) '' A) :=
    ⟨(fejerSubproblem n a ∅ ineqIdx).optVal,
      by rintro _ ⟨S, ⟨_, hS_ne⟩, rfl⟩; exact hle_all S hS_ne⟩
  refine ⟨⟨act, hact_pow, ⟨xStar, hx_act⟩, hact_eq⟩, le_antisymm ?_ ?_⟩
  · refine le_csInf (hA_ne.image _) ?_
    rintro _ ⟨S, ⟨_, hS_ne⟩, rfl⟩; exact hle_all S hS_ne
  · exact (csInf_le hB_bdd ⟨act, hactA, rfl⟩).trans hact_eq.symm.le

/-- **Equality-subproblem lower-bound transfer**: if every feasible pure-equality active-set
subproblem `fejerSubproblem n a S ∅` (`S ∈ ineqIdx.powerset`) has optimal value at least `c`, then
`c ≤ (fejerSubproblem n a ∅ ineqIdx).optVal`. -/
theorem le_optVal_fejerSubproblem_of_forall_powerset {n : ℕ} {a c : ℝ} {ineqIdx : Finset ℕ}
    (hfeas : (fejerSubproblem n a ∅ ineqIdx).feasibleSet.Nonempty)
    (hbound : ∀ S ∈ ineqIdx.powerset,
      (fejerSubproblem n a S ∅).feasibleSet.Nonempty →
        c ≤ (fejerSubproblem n a S ∅).optVal) :
    c ≤ (fejerSubproblem n a ∅ ineqIdx).optVal := by
  obtain ⟨xStar, hxStar, _, hoptStar⟩ := exists_isMinOn_fejerSubproblem hfeas
  obtain ⟨hact_pow, _, hx_eq_only⟩ := mem_feasibleSet_active_fejerSubproblem hxStar
  let act := ineqIdx.filter (fun k ↦ fejerAutocorr n k xStar = 0)
  have hopt_le : (fejerSubproblem n a act ∅).optVal ≤ fejerObj n xStar := by
    rw [(fejerSubproblem n a act ∅).optVal_eq_sInf, fejerSubproblem_obj]
    exact csInf_le (bddBelow_fejerSubproblem n a act ∅) ⟨xStar, hx_eq_only, rfl⟩
  exact (hbound act hact_pow ⟨xStar, hx_eq_only⟩).trans (hopt_le.trans_eq hoptStar.symm)

/-! ### Part 4: General Nonlinear Programs, Slater Condition, KKT, and Penalty Convergence -/

/-- Canonical `Optimization.NonlinearProgram` representation of a general constrained problem on
`EuclideanSpace ℝ (Fin d)`: minimize `f x` subject to `h r x = 0` (`r : Fin l`) and `g i x ≤ 0`
(`i : Fin m`, encoded via `0 ≤ -g i x`). -/
def paperProgram {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin d)) (Fin l) (Fin m) where
  obj := f
  eqCon := h
  ineqCon i x := -g i x

theorem paperProgram_def {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    paperProgram f g h = { obj := f, eqCon := h, ineqCon := fun i x ↦ -g i x } := by rfl

@[simp]
theorem paperProgram_obj {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    (paperProgram f g h).obj = f := by rfl

@[simp]
theorem paperProgram_eqCon {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (r : Fin l) :
    (paperProgram f g h).eqCon r = h r := by rfl

@[simp]
theorem paperProgram_ineqCon {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin m) (x : EuclideanSpace ℝ (Fin d)) :
    (paperProgram f g h).ineqCon i x = -g i x := by rfl

/-- Feasibility characterization for `paperProgram f g h`. -/
theorem mem_feasibleSet_paperProgram_iff {d l m : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ (paperProgram f g h).feasibleSet ↔
      (∀ r : Fin l, h r x = 0) ∧ (∀ i : Fin m, g i x ≤ 0) := by
  rw [Optimization.NonlinearProgram.mem_feasibleSet_iff,
    Optimization.NonlinearProgram.isFeasible_iff]; simp

/-- Strict inequality Slater condition `∃ x, ∀ i, g i x < 0` on inequality constraints. -/
def HasPaperSlaterInequalities {d m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, g i x < 0

theorem hasPaperSlaterInequalities_def {d m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPaperSlaterInequalities g = (∃ x : EuclideanSpace ℝ (Fin d), ∀ i : Fin m, g i x < 0) := by
  rfl

/-- Full Slater feasibility condition `∃ x, (∀ r, h r x = 0) ∧ (∀ i, g i x < 0)`. -/
def HasPaperSlater {d l m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ x : EuclideanSpace ℝ (Fin d), (∀ r : Fin l, h r x = 0) ∧ (∀ i : Fin m, g i x < 0)

theorem hasPaperSlater_def {d l m : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)
    (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ) :
    HasPaperSlater g h =
      (∃ x : EuclideanSpace ℝ (Fin d), (∀ r : Fin l, h r x = 0) ∧ (∀ i : Fin m, g i x < 0)) := by
  rfl

/-- `HasPaperSlater g h` implies `HasPaperSlaterInequalities g` and nonemptiness of
`(paperProgram f g h).feasibleSet`. -/
theorem HasPaperSlater.feasibleSet_nonempty {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsl : HasPaperSlater g h) :
    HasPaperSlaterInequalities g ∧ (paperProgram f g h).feasibleSet.Nonempty := by
  obtain ⟨x, hh, hg⟩ := hsl
  exact ⟨⟨x, hg⟩, ⟨x, mem_feasibleSet_paperProgram_iff.mpr ⟨hh, fun i ↦ (hg i).le⟩⟩⟩

private lemma gradient_neg_apply {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ∇ (fun y ↦ -φ y) x = -∇ φ x := by
  apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
  simp

/-- Gradient characterization of LICQ on `paperProgram f g h`: linear independence of equality
gradients `∇ (h r) xBar` and active inequality gradients `∇ (g i) xBar` (`g i xBar = 0`). -/
theorem hasLICQ_paperProgram_iff_gradient {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (xBar : EuclideanSpace ℝ (Fin d)) :
    (paperProgram f g h).HasLICQ xBar ↔
      LinearIndependent ℝ (Sum.elim (fun r : Fin l ↦ ∇ (h r) xBar)
        (fun i : {i : Fin m // g i xBar = 0} ↦ ∇ (g i.1) xBar)) := by
  classical
  let P := paperProgram f g h
  rw [P.hasLICQ_iff_gradient, Fintype.linearIndependent_iff, Fintype.linearIndependent_iff]
  let e : {j : Fin m // P.ineqCon j xBar = 0} ≃ {i : Fin m // g i xBar = 0} :=
    { toFun := fun j ↦ ⟨j.1, neg_eq_zero.mp ((paperProgram_ineqCon f g h j.1 xBar) ▸ j.2)⟩
      invFun := fun i ↦ ⟨i.1, by simp [P, i.2]⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ Subtype.ext rfl }
  have hineq_grad : ∀ i : Fin m, ∇ (P.ineqCon i) xBar = -∇ (g i) xBar := fun i ↦ by
    rw [show P.ineqCon i = fun y ↦ -g i y from funext (paperProgram_ineqCon f g h i),
      gradient_neg_apply]
  constructor
  · intro hli c hc
    let c' : Fin l ⊕ {j : Fin m // P.ineqCon j xBar = 0} → ℝ :=
      Sum.elim (fun r ↦ c (Sum.inl r)) (fun j ↦ -c (Sum.inr (e j)))
    have hzero := hli c' <| by
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [c', Sum.elim_inl, Sum.elim_inr, P, paperProgram_eqCon]
      have hsum : (∑ j : {j : Fin m // (paperProgram f g h).ineqCon j xBar = 0},
          (-c (Sum.inr (e j))) • ∇ ((paperProgram f g h).ineqCon j.1) xBar) =
          ∑ i : {i : Fin m // g i xBar = 0}, c (Sum.inr i) • ∇ (g i.1) xBar :=
        Fintype.sum_equiv e _ _ fun j ↦ by rw [hineq_grad j.1, neg_smul_neg]; rfl
      rwa [hsum]
    rintro (r | i)
    · exact hzero (Sum.inl r)
    · have hi := hzero (Sum.inr (e.symm i))
      simp only [c', Sum.elim_inr, e.apply_symm_apply, neg_eq_zero] at hi; exact hi
  · intro hli c hc
    let c' : Fin l ⊕ {i : Fin m // g i xBar = 0} → ℝ :=
      Sum.elim (fun r ↦ c (Sum.inl r)) (fun i ↦ -c (Sum.inr (e.symm i)))
    have hzero := hli c' <| by
      rw [Fintype.sum_sum_type] at hc ⊢
      simp only [c', Sum.elim_inl, Sum.elim_inr]
      have hsum : (∑ i : {i : Fin m // g i xBar = 0}, (-c (Sum.inr (e.symm i))) • ∇ (g i.1) xBar) =
          ∑ j : {j : Fin m // P.ineqCon j xBar = 0}, c (Sum.inr j) • ∇ (P.ineqCon j.1) xBar :=
        Fintype.sum_equiv e.symm _ _ fun i ↦ by
          change (-c (Sum.inr (e.symm i))) • ∇ (g i.1) xBar =
            c (Sum.inr (e.symm i)) • ∇ (P.ineqCon i.1) xBar
          rw [hineq_grad i.1, smul_neg, neg_smul]
      rw [hsum]; simpa [P] using hc
    rintro (r | j)
    · exact hzero (Sum.inl r)
    · have hj := hzero (Sum.inr (e j))
      simp only [c', Sum.elim_inr, e.symm_apply_apply, neg_eq_zero] at hj; exact hj

/-- **Karush–Kuhn–Tucker first-order necessary conditions under LICQ**: at a local minimizer `xBar`
of `paperProgram f g h` with differentiable `f`, strictly differentiable `g i`, `h r`, and
`(paperProgram f g h).HasLICQ xBar`, there exist `lam : Fin l → ℝ` and `u : Fin m → ℝ` satisfying
`∇ f xBar + ∑ r, lam r • ∇ (h r) xBar + ∑ i, u i • ∇ (g i) xBar = 0`, `u i * g i xBar = 0`, and
`0 ≤ u i`. -/
theorem exists_paper_kkt_of_isLocalMinOn_hasLICQ {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hx : xBar ∈ (paperProgram f g h).feasibleSet)
    (hmin : IsLocalMinOn f (paperProgram f g h).feasibleSet xBar)
    (hf : DifferentiableAt ℝ f xBar)
    (hg : ∀ i : Fin m, HasStrictFDerivAt (g i) (fderiv ℝ (g i) xBar) xBar)
    (hh : ∀ r : Fin l, HasStrictFDerivAt (h r) (fderiv ℝ (h r) xBar) xBar)
    (hlicq : (paperProgram f g h).HasLICQ xBar) :
    ∃ (lam : Fin l → ℝ) (u : Fin m → ℝ),
      ∇ f xBar + (∑ r : Fin l, lam r • ∇ (h r) xBar) +
          (∑ i : Fin m, u i • ∇ (g i) xBar) = 0 ∧
        (∀ i : Fin m, u i * g i xBar = 0) ∧
        (∀ i : Fin m, 0 ≤ u i) := by
  let P := paperProgram f g h
  have hg' : ∀ i : Fin m, HasStrictFDerivAt (P.ineqCon i) (fderiv ℝ (P.ineqCon i) xBar) xBar :=
    fun i ↦ by
      have hneg : HasStrictFDerivAt (P.ineqCon i) (-fderiv ℝ (g i) xBar) xBar := by
        rw [show P.ineqCon i = fun y ↦ -g i y from funext (paperProgram_ineqCon f g h i)]
        exact (hg i).neg
      rwa [← hneg.hasFDerivAt.fderiv] at hneg
  obtain ⟨μ, u, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_hasLICQ
    (P.mem_feasibleSet_iff.mp hx) hmin hf hh hg' hlicq
  obtain ⟨_, hu_nn, hu_cs, hstat⟩ := (P.isKKTPoint_iff_gradient xBar μ u).mp hkkt
  refine ⟨fun r ↦ -μ r, u, ?_, fun i ↦ by simpa [P] using hu_cs i, hu_nn⟩
  have hsum_eq : (∑ r : Fin l, (-μ r) • ∇ (h r) xBar) = -(∑ r : Fin l, μ r • ∇ (P.eqCon r) xBar) :=
    by rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun r _ ↦ neg_smul _ _
  have hsum_ineq : (∑ i : Fin m, u i • ∇ (g i) xBar) =
      -(∑ i : Fin m, u i • ∇ (P.ineqCon i) xBar) := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show P.ineqCon i = fun y ↦ -g i y from funext (paperProgram_ineqCon f g h i),
      gradient_neg_apply, smul_neg, neg_neg]
  rw [hsum_eq, hsum_ineq]; simpa [P, sub_eq_add_neg, add_assoc] using hstat

/-- `$C^1$` specialization of `exists_paper_kkt_of_isLocalMinOn_hasLICQ`. -/
theorem exists_paper_kkt_of_isLocalMinOn_contDiffAt {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin d)}
    (hx : xBar ∈ (paperProgram f g h).feasibleSet)
    (hmin : IsLocalMinOn f (paperProgram f g h).feasibleSet xBar)
    (hf : DifferentiableAt ℝ f xBar)
    (hg : ∀ i : Fin m, ContDiffAt ℝ 1 (g i) xBar)
    (hh : ∀ r : Fin l, ContDiffAt ℝ 1 (h r) xBar)
    (hlicq : (paperProgram f g h).HasLICQ xBar) :
    ∃ (lam : Fin l → ℝ) (u : Fin m → ℝ),
      ∇ f xBar + (∑ r : Fin l, lam r • ∇ (h r) xBar) +
          (∑ i : Fin m, u i • ∇ (g i) xBar) = 0 ∧
        (∀ i : Fin m, u i * g i xBar = 0) ∧
        (∀ i : Fin m, 0 ≤ u i) :=
  exists_paper_kkt_of_isLocalMinOn_hasLICQ hx hmin hf
    (fun i ↦ (hg i).hasStrictFDerivAt_fderiv one_ne_zero)
    (fun r ↦ (hh r).hasStrictFDerivAt_fderiv one_ne_zero) hlicq

/-- Counterexample showing that linear independence of `{∇ g_i(xBar)}` alone does not imply KKT
stationarity when an equality constraint has a singular gradient: on `EuclideanSpace ℝ (Fin 1)` with
`f(x) = x_0`, `g_0(x) = x_0 - 1 ≤ 0`, `h_0(x) = x_0^3 = 0`, `xBar = 0` is the unique feasible point
(hence global minimizer), all data are `ContDiff ℝ ⊤`, and `{∇ g_0(xBar)}` is linearly independent,
yet no multipliers `(lam, u)` satisfy KKT stationarity and complementary slackness at `xBar = 0`. -/
theorem exists_kkt_counterexample_dependent_eqCon :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ f ∧ (∀ i, ContDiff ℝ ⊤ (g i)) ∧ (∀ r, ContDiff ℝ ⊤ (h r)) ∧
      xBar ∈ (paperProgram f g h).feasibleSet ∧
      IsMinOn f (paperProgram f g h).feasibleSet xBar ∧
      LinearIndependent ℝ (fun i : Fin 1 ↦ ∇ (g i) xBar) ∧
      ¬ ∃ (lam : Fin 1 → ℝ) (u : Fin 1 → ℝ),
        ∇ f xBar + (∑ r : Fin 1, lam r • ∇ (h r) xBar) +
            (∑ i : Fin 1, u i • ∇ (g i) xBar) = 0 ∧
          (∀ i : Fin 1, u i * g i xBar = 0) ∧
          (∀ i : Fin 1, 0 ≤ u i) := by
  let p0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) := EuclideanSpace.proj (𝕜 := ℝ) 0
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ p0 x
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ p0 x - 1
  let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ (p0 x) ^ 3
  have hdual : InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 = p0 := by
    ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, e0, p0]
  have hf_grad : HasGradientAt f e0 0 := hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ p0.hasFDerivAt)
  have hg_grad : HasGradientAt (g 0) e0 0 :=
    hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ p0.hasFDerivAt.sub_const (1 : ℝ))
  have hh_grad : HasGradientAt (h 0) 0 0 := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    refine ((hasDerivAt_pow 3 (p0 0)).hasFDerivAt.comp 0 p0.hasFDerivAt).congr_fderiv ?_
    ext v; simp [map_zero p0]
  have he0_ne : e0 ≠ 0 := fun heq ↦ by have : e0 0 = 0 := by rw [heq]; rfl
                                       simp [e0] at this
  refine ⟨f, g, h, 0, p0.contDiff, fun _ ↦ p0.contDiff.sub contDiff_const,
    fun _ ↦ p0.contDiff.pow 3, by simp [g, h, p0], fun x hx ↦ ?_,
    by rw [linearIndependent_unique_iff, hg_grad.gradient]; exact he0_ne, ?_⟩
  · have hx0 : p0 x = 0 := pow_eq_zero_iff (n := 3) (by omega) |>.mp
      ((mem_feasibleSet_paperProgram_iff.mp hx).1 0)
    simp [f, hx0]
  · rintro ⟨lam, u, hstat, hcs, _⟩
    have hu0 : u 0 = 0 := by
      have h0 := hcs 0
      simp only [g, p0, map_zero, zero_sub, mul_neg, mul_one, neg_eq_zero] at h0
      exact h0
    rw [Fin.sum_univ_one, Fin.sum_univ_one, hf_grad.gradient, hg_grad.gradient,
      hh_grad.gradient, hu0, smul_zero, zero_smul, add_zero, add_zero] at hstat
    exact he0_ne hstat

/-- The quadratic constraint-violation functional of `paperProgram f g h` matches
`∑ r, (h r x)^2 + ∑ i, (max (g i x) 0)^2`. -/
theorem quadViolation_paperProgram {d l m : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (paperProgram f g h).quadViolation x =
      (∑ r : Fin l, (h r x) ^ 2) + ∑ i : Fin m, (max (g i x) 0) ^ 2 := by
  simp [Optimization.NonlinearProgram.quadViolation_apply]

/-- **Compact-domain penalty value convergence**: on any compact set `X` where `paperProgram f g h`
is feasible and `f`, `g i`, `h r` are continuous on `X`, `quadPenaltyValOn X μ → optValOn X`. -/
theorem tendsto_paperPenaltyValOn_of_isCompact {d l m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) (hfeas : ((paperProgram f g h).feasibleSetOn X).Nonempty)
    (hf : ContinuousOn f X) (hg : ∀ i : Fin m, ContinuousOn (g i) X)
    (hh : ∀ r : Fin l, ContinuousOn (h r) X) :
    Tendsto ((paperProgram f g h).quadPenaltyValOn X) atTop
      (𝓝 ((paperProgram f g h).optValOn X)) :=
  (paperProgram f g h).tendsto_quadPenaltyValOn_of_isCompact hX hfeas hf hh fun i ↦
    (show (paperProgram f g h).ineqCon i = fun x ↦ -g i x from
      funext (paperProgram_ineqCon f g h i)) ▸ (hg i).neg

/-- **Compact-domain penalty sequence and cluster-point convergence**: along any sequence
`μseq → +∞` with minimizers `xseq k ∈ X` on compact `X`, penalized and primal objective values
converge to `optValOn X`, `μseq k * quadViolation (xseq k) → 0`, and every cluster point of `xseq`
globally minimizes `f` on `feasibleSetOn X`. -/
theorem tendsto_paperPenalty_of_isCompact {d l m : ℕ} {κ : Type*} [Preorder κ]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))}
    (hX : IsCompact X) (hfeas : ((paperProgram f g h).feasibleSetOn X).Nonempty)
    (hf : ContinuousOn f X) (hg : ∀ i : Fin m, ContinuousOn (g i) X)
    (hh : ∀ r : Fin l, ContinuousOn (h r) X)
    {μseq : κ → ℝ} {xseq : κ → EuclideanSpace ℝ (Fin d)}
    (hμ : Tendsto μseq atTop atTop) (hxseq : ∀ k, xseq k ∈ X)
    (hmin : ∀ k, IsMinOn ((paperProgram f g h).quadPenaltyObj (μseq k)) X (xseq k)) :
    Tendsto ((paperProgram f g h).quadPenaltyValOn X) atTop
        (𝓝 ((paperProgram f g h).optValOn X)) ∧
      Tendsto (fun k ↦ (paperProgram f g h).quadPenaltyObj (μseq k) (xseq k)) atTop
        (𝓝 ((paperProgram f g h).optValOn X)) ∧
      Tendsto (fun k ↦ f (xseq k)) atTop (𝓝 ((paperProgram f g h).optValOn X)) ∧
      Tendsto (fun k ↦ μseq k * (paperProgram f g h).quadViolation (xseq k)) atTop (𝓝 0) ∧
      (∀ xBar, MapClusterPt xBar atTop xseq →
        xBar ∈ (paperProgram f g h).feasibleSetOn X ∧
          IsMinOn f ((paperProgram f g h).feasibleSetOn X) xBar) := by
  let P := paperProgram f g h
  have hg' : ∀ i : Fin m, ContinuousOn (P.ineqCon i) X := fun i ↦
    (show P.ineqCon i = fun x ↦ -g i x from funext (paperProgram_ineqCon f g h i)) ▸ (hg i).neg
  have hf' : ContinuousOn P.obj X := hf
  have hh' : ∀ r : Fin l, ContinuousOn (P.eqCon r) X := hh
  obtain ⟨hpen, hobj, hprod⟩ :=
    P.tendsto_quadPenalty_seq_of_isCompact hX hfeas hf' hh' hg' hμ hxseq hmin
  exact ⟨P.tendsto_quadPenaltyValOn_of_isCompact hX hfeas hf' hh' hg', hpen, hobj, hprod,
    fun _ hclus ↦
      P.isMinOn_feasibleSetOn_of_mapClusterPt hX.isClosed hfeas hf' hh' hg' hμ hxseq hmin hclus⟩

/-- Counterexample showing that without compactness or coercivity on `EuclideanSpace ℝ (Fin 1)`,
continuous data, nonempty feasible set, and global penalty minimizer attainment for every `μ ≥ 0`
do not imply `quadPenaltyVal μ → optVal` as `μ → +∞`. -/
theorem exists_paperPenalty_noncompact_counterexample :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ)
      (h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ),
      Continuous f ∧ (∀ i, Continuous (g i)) ∧ (∀ r, Continuous (h r)) ∧
      (paperProgram f g h).feasibleSet.Nonempty ∧
      (paperProgram f g h).optVal = 0 ∧
      (∀ μ ≥ 0,
        (∃ xMu : EuclideanSpace ℝ (Fin 1),
          IsMinOn ((paperProgram f g h).quadPenaltyObj μ) Set.univ xMu) ∧
        (paperProgram f g h).quadPenaltyVal μ ≤ -1) ∧
      ¬ Tendsto (paperProgram f g h).quadPenaltyVal atTop
          (𝓝 (paperProgram f g h).optVal) := by
  obtain ⟨P₀, hcontObj, hcontEq, hfeas₀, hopt₀, hgap₀, hnot_tend₀⟩ :=
    PaperLib.Optimization.exists_noncompact_quadPenaltyVal_lt_optVal_real
  let ι : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ t)
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ P₀.obj (x 0)
  let g : Fin 0 → EuclideanSpace ℝ (Fin 1) → ℝ := Fin.elim0
  let h : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun r x ↦ P₀.eqCon r (x 0)
  let P := paperProgram f g h
  have hpen_eq : ∀ (μ : ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      P.quadPenaltyObj μ x = P₀.quadPenaltyObj μ (x 0) := fun μ x ↦ by
    simp [P, f, g, h, Optimization.NonlinearProgram.quadPenaltyObj_apply,
      Optimization.NonlinearProgram.quadViolation_apply]
  have hval_eq : ∀ μ : ℝ, P.quadPenaltyVal μ = P₀.quadPenaltyValOn Set.univ μ := fun μ ↦ by
    rw [P.quadPenaltyVal_def, P.quadPenaltyValOn_def, P₀.quadPenaltyValOn_def]; congr 1; ext y
    exact ⟨by rintro ⟨x, _, rfl⟩; exact ⟨x 0, Set.mem_univ _, (hpen_eq μ x).symm⟩,
      by rintro ⟨t, _, rfl⟩; exact ⟨ι t, Set.mem_univ _, hpen_eq μ (ι t)⟩⟩
  have hopt_eq : P.optVal = P₀.optValOn Set.univ := by
    rw [P.optVal_eq_sInf, P₀.optValOn_def]; congr 1; ext y; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x 0, P₀.mem_feasibleSetOn_iff.mpr ⟨(P₀.isFeasible_iff (x 0)).mpr
        ⟨(mem_feasibleSet_paperProgram_iff.mp hx).1, fun j ↦ Fin.elim0 j⟩, Set.mem_univ _⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ι t, mem_feasibleSet_paperProgram_iff.mpr
        ⟨((P₀.isFeasible_iff t).mp (P₀.mem_feasibleSetOn_iff.mp ht).1).1, fun i ↦ Fin.elim0 i⟩,
        rfl⟩
  obtain ⟨t₀, ht₀⟩ := hfeas₀
  refine ⟨f, g, h, hcontObj.comp (continuous_euclid_coord 0), fun i ↦ Fin.elim0 i,
    fun r ↦ (hcontEq r).comp (continuous_euclid_coord 0),
    ⟨ι t₀, mem_feasibleSet_paperProgram_iff.mpr
      ⟨((P₀.isFeasible_iff t₀).mp (P₀.mem_feasibleSetOn_iff.mp ht₀).1).1, fun i ↦ Fin.elim0 i⟩⟩,
    hopt_eq.trans hopt₀, fun μ hμ ↦ ?_, ?_⟩
  · obtain ⟨⟨tMu, hminMu⟩, hleMu⟩ := hgap₀ μ hμ
    refine ⟨⟨ι tMu, fun x _ ↦ ?_⟩, (hval_eq μ).trans_le hleMu⟩
    change P.quadPenaltyObj μ (ι tMu) ≤ P.quadPenaltyObj μ x
    rw [hpen_eq, hpen_eq]; exact hminMu (Set.mem_univ (x 0))
  · rw [funext hval_eq, hopt_eq]; exact hnot_tend₀

/-- For every feasible `fejerSubproblem n a eqIdx ineqIdx` and every `μ ≥ 1`, `quadPenaltyObj μ`
attains a global minimum on `EuclideanSpace ℝ (Fin (n + 1))` and `quadPenaltyVal μ → optVal`. -/
theorem exists_isMinOn_quadPenaltyObj_fejerSubproblem {n : ℕ} {a : ℝ} {eqIdx ineqIdx : Finset ℕ}
    (hfeas : (fejerSubproblem n a eqIdx ineqIdx).feasibleSet.Nonempty) :
    (∀ μ ≥ 1, ∃ xMu : EuclideanSpace ℝ (Fin (n + 1)),
      IsMinOn ((fejerSubproblem n a eqIdx ineqIdx).quadPenaltyObj μ) Set.univ xMu) ∧
      Tendsto (fejerSubproblem n a eqIdx ineqIdx).quadPenaltyVal atTop
        (𝓝 (fejerSubproblem n a eqIdx ineqIdx).optVal) := by
  let P := fejerSubproblem n a eqIdx ineqIdx
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hx₀_univ : x₀ ∈ P.feasibleSetOn Set.univ := by rwa [P.feasibleSetOn_univ]
  have hx₀_norm : ‖x₀‖ = 1 := by
    have h0 : ‖x₀‖ ^ 2 = 1 := by
      rw [← fejerAutocorr_zero_eq_norm_sq n]; exact (mem_feasibleSet_fejerSubproblem_iff.mp hx₀).1
    nlinarith [norm_nonneg x₀]
  let M : ℝ := |fejerObj n x₀| + 2
  let R : ℝ := Real.sqrt (Real.sqrt M + 1) + 1
  let K : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.closedBall 0 R
  have hx₀K : x₀ ∈ K := by
    rw [Metric.mem_closedBall, dist_zero_right, hx₀_norm]
    dsimp only [R]; linarith [Real.sqrt_nonneg (Real.sqrt M + 1)]
  have hcoerc : ∀ x ∈ Set.univ \ K, P.obj x₀ < P.quadPenaltyObj 1 x := by
    rintro x ⟨_, hxK⟩
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hxK
    have hlt : Real.sqrt (Real.sqrt M + 1) < ‖x‖ := by dsimp only [R] at hxK; linarith
    have hsq_gt : Real.sqrt M + 1 < ‖x‖ ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt M + 1)]
      nlinarith [Real.sqrt_nonneg (Real.sqrt M + 1)]
    have heq0_gt : Real.sqrt M < P.eqCon (Sum.inl 0) x := by
      rw [fejerSubproblem_eqCon_inl_zero, fejerAutocorr_zero_eq_norm_sq]; linarith
    have hsq_eq0 : M < (P.eqCon (Sum.inl 0) x) ^ 2 := by
      rw [← Real.sq_sqrt (by positivity : 0 ≤ M)]; nlinarith [Real.sqrt_nonneg M]
    have hviol_gt : M < P.quadViolation x := by
      rw [P.quadViolation_apply]
      have h1 := Finset.single_le_sum (fun i _ ↦ sq_nonneg (P.eqCon i x))
        (Finset.mem_univ (Sum.inl 0))
      have h2 : 0 ≤ ∑ j, (max (-P.ineqCon j x) 0) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    have hobj_ge : -1 ≤ P.obj x := by rw [fejerSubproblem_obj]; exact neg_one_le_fejerObj n x
    have hx₀_le : P.obj x₀ ≤ |fejerObj n x₀| := by
      rw [fejerSubproblem_obj]; exact le_abs_self (fejerObj n x₀)
    rw [P.quadPenaltyObj_apply, one_mul]; dsimp only [M] at hviol_gt; linarith
  obtain ⟨_, hsub, htend⟩ := P.tendsto_quadPenaltyValOn_of_isCompact_sublevel hx₀_univ
    (Set.subset_univ K) (isCompact_closedBall 0 R) hx₀K
    (by rw [fejerSubproblem_obj]; exact (continuous_fejerObj n).continuousOn)
    (fun i ↦ (continuous_fejerSubproblem_eqCon n a eqIdx ineqIdx i).continuousOn)
    (fun k ↦ (continuous_fejerSubproblem_ineqCon n a eqIdx ineqIdx k).continuousOn) hcoerc
  refine ⟨fun μ hμ ↦ let ⟨⟨xMu, _, hminMu⟩, _⟩ := hsub μ hμ; ⟨xMu, hminMu⟩, ?_⟩
  change Tendsto P.quadPenaltyVal atTop (𝓝 P.optVal)
  rwa [funext P.quadPenaltyVal_def, P.optVal_def]

/-- **Unconditional global coercive penalty convergence for `fejerSubproblem` on `ℝ^{n+1}`**:
whenever `(fejerSubproblem n a eqIdx ineqIdx).feasibleSet` is nonempty, `quadPenaltyVal μ → optVal`
as `μ → +∞`. -/
theorem tendsto_quadPenaltyVal_fejerSubproblem {n : ℕ} {a : ℝ} {eqIdx ineqIdx : Finset ℕ}
    (hfeas : (fejerSubproblem n a eqIdx ineqIdx).feasibleSet.Nonempty) :
    Tendsto (fejerSubproblem n a eqIdx ineqIdx).quadPenaltyVal atTop
      (𝓝 (fejerSubproblem n a eqIdx ineqIdx).optVal) :=
  (exists_isMinOn_quadPenaltyObj_fejerSubproblem hfeas).2

private lemma tendsto_sum_finset {α β ι : Type*} [AddCommMonoid β] [TopologicalSpace β]
    [ContinuousAdd β] {l : Filter α} {s : Finset ι} {F : ι → α → β} {b : ι → β}
    (hF : ∀ i ∈ s, Tendsto (F i) l (𝓝 (b i))) :
    Tendsto (fun a ↦ ∑ i ∈ s, F i a) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert j s hjs ih =>
    simp_rw [Finset.sum_insert hjs]
    exact (hF j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

/-- **Multiplier-limit stationarity for active-set penalty subproblems**: if `xseq k` locally
minimizes `f x + μseq k * ((∑ r, (h r x)^2) + (∑ i ∈ act, (g i x)^2))`, `xseq k → xStar`,
`f, g i, h r` are `C^1` at `xStar`, and `2 * μseq k * h r (xseq k) → lam r` and
`2 * μseq k * g i (xseq k) → u i` (`i ∈ act`, `u i = 0` for `i ∉ act`) converge, then `(lam, u)`
satisfies the KKT stationarity equation at `xStar`. -/
theorem stationarity_of_tendsto_penalty_multipliers {d l m : ℕ} {κ : Type*} [Preorder κ]
    [Nonempty κ] [IsDirected κ (· ≤ ·)]
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {g : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
    {h : Fin l → EuclideanSpace ℝ (Fin d) → ℝ}
    {act : Finset (Fin m)} {μseq : κ → ℝ} {xseq : κ → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {lam : Fin l → ℝ} {u : Fin m → ℝ}
    (hx : Tendsto xseq atTop (𝓝 xStar))
    (hf : ContDiffAt ℝ 1 f xStar)
    (hg : ∀ i ∈ act, ContDiffAt ℝ 1 (g i) xStar)
    (hh : ∀ r : Fin l, ContDiffAt ℝ 1 (h r) xStar)
    (hmin : ∀ᶠ k in atTop, IsLocalMin
      (fun x ↦ f x + μseq k * ((∑ r : Fin l, (h r x) ^ 2) + ∑ i ∈ act, (g i x) ^ 2)) (xseq k))
    (hlam : ∀ r : Fin l, Tendsto (fun k ↦ 2 * μseq k * h r (xseq k)) atTop (𝓝 (lam r)))
    (hu_act : ∀ i ∈ act, Tendsto (fun k ↦ 2 * μseq k * g i (xseq k)) atTop (𝓝 (u i)))
    (hu_inact : ∀ i : Fin m, i ∉ act → u i = 0) :
    ∇ f xStar + (∑ r : Fin l, lam r • ∇ (h r) xStar) +
      (∑ i : Fin m, u i • ∇ (g i) xStar) = 0 := by
  have h1_ne_inf : (1 : WithTop ℕ∞) ≠ ∞ := by decide
  have hgrad_cont : ∀ {φ : EuclideanSpace ℝ (Fin d) → ℝ}, ContDiffAt ℝ 1 φ xStar →
      ContinuousAt (∇ φ) xStar := fun {φ} hφ ↦ by
    have heq : ∇ φ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm ∘ fderiv ℝ φ :=
      funext fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective (by simp)
    rw [heq]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.continuousAt.comp
      (hφ.continuousAt_fderiv one_ne_zero)
  have hf_diff : ∀ᶠ k in atTop, DifferentiableAt ℝ f (xseq k) :=
    hx.eventually ((hf.eventually h1_ne_inf).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hh_diff : ∀ᶠ k in atTop, ∀ r : Fin l, DifferentiableAt ℝ (h r) (xseq k) :=
    Filter.eventually_all.mpr fun r ↦ hx.eventually
      (((hh r).eventually h1_ne_inf).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  have hg_diff : ∀ᶠ k in atTop, ∀ i ∈ act, DifferentiableAt ℝ (g i) (xseq k) :=
    (Filter.eventually_all_finset act).mpr fun i hi ↦ hx.eventually
      (((hg i hi).eventually h1_ne_inf).mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
  let P_sub : Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin d))
      (Fin l ⊕ {i : Fin m // i ∈ act}) Empty :=
    { obj := f, eqCon := Sum.elim h (fun i ↦ g i.1), ineqCon := Empty.elim }
  have hP_obj : ∀ μ x, P_sub.quadPenaltyObj μ x =
      f x + μ * ((∑ r : Fin l, (h r x) ^ 2) + ∑ i ∈ act, (g i x) ^ 2) := fun μ x ↦ by
    simp only [P_sub, Optimization.NonlinearProgram.quadPenaltyObj_apply,
      Optimization.NonlinearProgram.quadViolation_apply, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Fintype.sum_empty, add_zero]
    rw [Finset.sum_coe_sort act (fun i ↦ (g i x) ^ 2)]
  have hstat_ev : ∀ᶠ k in atTop,
      ∇ f (xseq k) + (∑ r : Fin l, (2 * μseq k * h r (xseq k)) • ∇ (h r) (xseq k)) +
        (∑ i ∈ act, (2 * μseq k * g i (xseq k)) • ∇ (g i) (xseq k)) = 0 := by
    filter_upwards [hmin, hf_diff, hh_diff, hg_diff] with k hk hfk hhk hgk
    have hloc : IsLocalMin (P_sub.quadPenaltyObj (μseq k)) (xseq k) := by
      simpa only [funext (hP_obj (μseq k))] using hk
    have hfd := P_sub.fderiv_quadPenaltyObj (μseq k) hfk
      (fun j ↦ match j with | Sum.inl r => hhk r | Sum.inr i => hgk i.1 i.2) (fun j ↦ j.elim)
    rw [hloc.fderiv_eq_zero] at hfd
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [map_zero, map_add, map_add, map_sum, map_sum]
    simp only [map_smul, toDual_gradient]
    simp only [P_sub, Fintype.sum_empty, smul_zero, sub_zero, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr] at hfd
    rw [Finset.sum_coe_sort act (fun i ↦ g i (xseq k) • fderiv ℝ (g i) (xseq k)),
      smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum, Finset.smul_sum] at hfd
    simpa [smul_smul, mul_assoc, mul_left_comm (μseq k) 2, add_assoc] using hfd.symm
  have htend_lhs : Tendsto
      (fun k ↦ ∇ f (xseq k) + (∑ r : Fin l, (2 * μseq k * h r (xseq k)) • ∇ (h r) (xseq k)) +
        (∑ i ∈ act, (2 * μseq k * g i (xseq k)) • ∇ (g i) (xseq k)))
      atTop (𝓝 (∇ f xStar + (∑ r : Fin l, lam r • ∇ (h r) xStar) +
        (∑ i ∈ act, u i • ∇ (g i) xStar))) :=
    (((hgrad_cont hf).tendsto.comp hx).add
      (tendsto_sum_finset fun r _ ↦ (hlam r).smul ((hgrad_cont (hh r)).tendsto.comp hx))).add
      (tendsto_sum_finset fun i hi ↦ (hu_act i hi).smul ((hgrad_cont (hg i hi)).tendsto.comp hx))
  have hlim_eq : ∇ f xStar + (∑ r : Fin l, lam r • ∇ (h r) xStar) +
      (∑ i ∈ act, u i • ∇ (g i) xStar) = 0 :=
    tendsto_nhds_unique htend_lhs
      (tendsto_const_nhds.congr' (hstat_ev.mono fun _ hk ↦ hk.symm))
  have hact_full : (∑ i : Fin m, u i • ∇ (g i) xStar) = ∑ i ∈ act, u i • ∇ (g i) xStar :=
    (Finset.sum_subset (Finset.subset_univ act) fun i _ hi ↦ by rw [hu_inact i hi, zero_smul]).symm
  rw [hact_full, hlim_eq]

end Papers.arxiv_2411_01385

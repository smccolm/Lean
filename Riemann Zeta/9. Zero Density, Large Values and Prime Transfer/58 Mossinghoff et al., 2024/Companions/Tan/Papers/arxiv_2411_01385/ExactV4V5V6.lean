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

public import Papers.arxiv_2411_01385.ExactV4V5
public import Papers.arxiv_2411_01385.QuadratureV456

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Section 6 Reductions, Exact Equality $V_4 = V_5 = V_6$, and Sharp Enclosures

This module formalizes Section 6 of `arXiv:2411.01385v2` (`R_1`, `R_2`, `R_{2,1..4}`, KKT
necessary conditions under LICQ, coercive quadratic penalty convergence, and `VConst_six_ge_lower`)
and combines `ExactV4V5` with `QuadratureV456` to prove exact equality
`VConst 4 = VConst 5 = VConst 6`, the exact relaxed infimum identities over $P_2, Q_2, R_2$,
sharp 8-decimal enclosures for $V_4, V_5, V_6$, and Section 6 errata refutations.

## Main declarations

* Section 6 ($n = 6$): `problemR2`, `problemR2_1`, `problemR2_2`, `problemR2_3`, `problemR2_4`,
  `r1Val`, `r2Val`, `r2_1Val`, `r2_2Val`, `r2_3Val`, `r2_4Val`, `chi_six_eq_r1Val`,
  `r2Val_le_chi_six`, `chi_six_eq_r2Val_of_isMinOn`, `le_r2Val_of_forall_subproblems`,
  `exists_kkt_problemR2_of_isLocalMinOn_hasLICQ`, `tendsto_quadPenaltyVal_problemR2_subproblems`,
  `VConst_six_eq_sInf_Icc`.
* Certified degree-6 lower bound and exact equality $V_4 = V_5 = V_6$:
  `chi_six_ratio_ge_lower`, `VConst_six_ge_lower`, `VConst_four_eq_five_eq_six`,
  `VConst_four_eq_sInf_p2Val`, `VConst_five_eq_sInf_q2Val`, `VConst_six_eq_sInf_r2Val`,
  `VConst_four_bounds`, `VConst_five_bounds`, `VConst_six_bounds`.
* Section 6 errata refutations: `VConst_six_lt_proof_val`, `sec6PaperR`,
  `sec6PaperR_not_feasible`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 6 (`\label{th6.1}`, `R_1`, `R_2`, `R_{2,1..4}`, lines 1356--1617):
  `problemR2`, `problemR2_1..4`, `VConst_six_eq_sInf_Icc`, `VConst_six_eq_sInf_r2Val`,
  `VConst_six_ge_lower`, `VConst_four_eq_five_eq_six`, `VConst_six_bounds`.
* `arXiv:2411.01385v2`, Sections 4.2 and 5 (lines 1053--1116, 1214--1326):
  `VConst_four_eq_sInf_p2Val`, `VConst_five_eq_sInf_q2Val`, `VConst_four_bounds`,
  `VConst_five_bounds`.

## Formalization Notes

* `arXiv:2411.01385v2`, Sections 4.2, 5, and 6 (lines 1057, 1218, 1466, 1592): the paper reports
  exact equalities `V_4 = V_5 = V_6 = 34.8992259` and proof value `34.899226`, whereas the true
  shared extremal value lies in `[34.89922585, 34.89922589)` (`VConst_four_bounds`,
  `VConst_five_bounds`, `VConst_six_bounds`, `VConst_six_lt_proof_val`).
* `arXiv:2411.01385v2`, Section 6 (lines 1470, 1593): the printed 7-digit vector `sec6PaperR`
  violates `H_1(r) = 1` (`1 < fejerAutocorr 6 0 sec6PaperR`), so `sec6PaperR` is infeasible for
  `problemR2 a` for every `a : ℝ` (`sec6PaperR_not_feasible`).
-/

public section

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Gradient InnerProductSpace Polynomial

/-! ### Part 1: Section 6 ($R_1$, $R_2$, $R_{2,1..4}$, KKT, Penalty, and `VConst 6`) -/

/-- The relaxed degree-6 problem $R_2(a)$ retaining the inequalities $G_4, G_5 \ge 0$. -/
noncomputable def problemR2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} :=
  fejerSubproblem 6 a ∅ {5, 6}

theorem problemR2_def (a : ℝ) : problemR2 a = fejerSubproblem 6 a ∅ {5, 6} := by rfl

/-- Equality subproblem $R_{2,1}(a)$ with neither $G_4$ nor $G_5$ active. -/
noncomputable def problemR2_1 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      (Fin 2 ⊕ {k : ℕ // k ∈ (∅ : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 6 a ∅ ∅

theorem problemR2_1_def (a : ℝ) : problemR2_1 a = fejerSubproblem 6 a ∅ ∅ := by rfl

/-- Equality subproblem $R_{2,2}(a)$ imposing $G_4(\mathbf{x}) = 0$. -/
noncomputable def problemR2_2 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 6 a {5} ∅

theorem problemR2_2_def (a : ℝ) : problemR2_2 a = fejerSubproblem 6 a {5} ∅ := by rfl

/-- Equality subproblem $R_{2,3}(a)$ imposing $G_5(\mathbf{x}) = 0$. -/
noncomputable def problemR2_3 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 6 a {6} ∅

theorem problemR2_3_def (a : ℝ) : problemR2_3 a = fejerSubproblem 6 a {6} ∅ := by rfl

/-- Equality subproblem $R_{2,4}(a)$ imposing $G_4(\mathbf{x}) = G_5(\mathbf{x}) = 0$. -/
noncomputable def problemR2_4 (a : ℝ) :
    Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin 7))
      (Fin 2 ⊕ {k : ℕ // k ∈ ({5, 6} : Finset ℕ)}) {k : ℕ // k ∈ (∅ : Finset ℕ)} :=
  fejerSubproblem 6 a {5, 6} ∅

theorem problemR2_4_def (a : ℝ) : problemR2_4 a = fejerSubproblem 6 a {5, 6} ∅ := by rfl

/-- Optimal value $r_1(a)$ of `problemP1 6 a`. -/
noncomputable def r1Val (a : ℝ) : ℝ := (problemP1 6 a).optVal

theorem r1Val_def (a : ℝ) : r1Val a = (problemP1 6 a).optVal := by rfl

/-- Optimal value $r_2(a)$ of `problemR2 a`. -/
noncomputable def r2Val (a : ℝ) : ℝ := (problemR2 a).optVal

theorem r2Val_def (a : ℝ) : r2Val a = (problemR2 a).optVal := by rfl

/-- Optimal value $r_{2,1}(a)$ of `problemR2_1 a`. -/
noncomputable def r2_1Val (a : ℝ) : ℝ := (problemR2_1 a).optVal

theorem r2_1Val_def (a : ℝ) : r2_1Val a = (problemR2_1 a).optVal := by rfl

/-- Optimal value $r_{2,2}(a)$ of `problemR2_2 a`. -/
noncomputable def r2_2Val (a : ℝ) : ℝ := (problemR2_2 a).optVal

theorem r2_2Val_def (a : ℝ) : r2_2Val a = (problemR2_2 a).optVal := by rfl

/-- Optimal value $r_{2,3}(a)$ of `problemR2_3 a`. -/
noncomputable def r2_3Val (a : ℝ) : ℝ := (problemR2_3 a).optVal

theorem r2_3Val_def (a : ℝ) : r2_3Val a = (problemR2_3 a).optVal := by rfl

/-- Optimal value $r_{2,4}(a)$ of `problemR2_4 a`. -/
noncomputable def r2_4Val (a : ℝ) : ℝ := (problemR2_4 a).optVal

theorem r2_4Val_def (a : ℝ) : r2_4Val a = (problemR2_4 a).optVal := by rfl

/-- Equivalence `chi 6 a = r1Val a` with feasibility and attainment on `a ∈ (1, fejerBound 6]`. -/
theorem chi_six_eq_r1Val {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 6)) :
    (problemP1 6 a).feasibleSet.Nonempty ∧
      (∃ x ∈ (problemP1 6 a).feasibleSet, IsMinOn (fejerObj 6) (problemP1 6 a).feasibleSet x) ∧
      chi 6 a = r1Val a := by
  rw [r1Val_def]
  exact chi_eq_optVal_problemP1 (by norm_num) ha

/-- Relaxation inequality `r2Val a ≤ chi 6 a` and nonemptiness of `problemR2 a`. -/
theorem r2Val_le_chi_six {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 6)) :
    (problemR2 a).feasibleSet.Nonempty ∧ r2Val a ≤ chi 6 a := by
  rw [problemR2_def, r2Val_def]
  exact optVal_fejerSubproblem_le_chi (by norm_num) ha (by decide)

/-- Exact match `r2Val a = chi 6 a` whenever a global minimizer of `problemR2 a` satisfies all
degree-6 autocorrelation nonnegativity constraints. -/
theorem chi_six_eq_r2Val_of_isMinOn {a : ℝ} (ha : a ∈ Set.Ioc 1 (fejerBound 6))
    {x : EuclideanSpace ℝ (Fin 7)} (hx : x ∈ (problemR2 a).feasibleSet)
    (hmin : IsMinOn (fejerObj 6) (problemR2 a).feasibleSet x)
    (hfull : ∀ k ∈ Finset.Icc 2 6, 0 ≤ fejerAutocorr 6 k x) :
    x ∈ (problemP1 6 a).feasibleSet ∧
      IsMinOn (fejerObj 6) (problemP1 6 a).feasibleSet x ∧
      r2Val a = chi 6 a ∧ chi 6 a = fejerObj 6 x := by
  rw [problemR2_def] at hx hmin
  rw [r2Val_def, problemR2_def]
  exact optVal_fejerSubproblem_eq_chi_of_isMinOn (by norm_num) ha (by decide) hx hmin hfull

/-- Four-way active-set lower bound for `r2Val a` from the equality subproblems
$R_{2,1}(a), \ldots, R_{2,4}(a)$. -/
theorem le_r2Val_of_forall_subproblems {a c : ℝ}
    (hfeas : (problemR2 a).feasibleSet.Nonempty)
    (h1 : (problemR2_1 a).feasibleSet.Nonempty → c ≤ r2_1Val a)
    (h2 : (problemR2_2 a).feasibleSet.Nonempty → c ≤ r2_2Val a)
    (h3 : (problemR2_3 a).feasibleSet.Nonempty → c ≤ r2_3Val a)
    (h4 : (problemR2_4 a).feasibleSet.Nonempty → c ≤ r2_4Val a) :
    c ≤ r2Val a := by
  rw [problemR2_def] at hfeas
  rw [r2Val_def, problemR2_def]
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

/-- KKT first-order necessary conditions for `problemR2 a` at a local minimizer satisfying LICQ. -/
theorem exists_kkt_problemR2_of_isLocalMinOn_hasLICQ {a : ℝ}
    {xBar : EuclideanSpace ℝ (Fin 7)}
    (hx : xBar ∈ (problemR2 a).feasibleSet)
    (hmin : IsLocalMinOn (fejerObj 6) (problemR2 a).feasibleSet xBar)
    (hlicq : (problemR2 a).HasLICQ xBar) :
    ∃ (lam₁ lam₂ u₁ u₂ : ℝ),
      ∇ (fejerObj 6) xBar + lam₁ • ∇ (fejerAutocorr 6 0) xBar +
          lam₂ • ∇ (fejerAutocorr 6 1) xBar - u₁ • ∇ (fejerAutocorr 6 5) xBar -
          u₂ • ∇ (fejerAutocorr 6 6) xBar = 0 ∧
        u₁ * fejerAutocorr 6 5 xBar = 0 ∧ u₂ * fejerAutocorr 6 6 xBar = 0 ∧
        0 ≤ u₁ ∧ 0 ≤ u₂ := by
  rw [problemR2_def] at hx hmin hlicq
  let P := fejerSubproblem 6 a ∅ {5, 6}
  have hobj_eq : P.obj = fejerObj 6 := fejerSubproblem_obj 6 a ∅ {5, 6}
  have heq0 : P.eqCon (Sum.inl 0) = fun x ↦ fejerAutocorr 6 0 x - 1 :=
    funext (fejerSubproblem_eqCon_inl_zero 6 a ∅ {5, 6})
  have heq1 : P.eqCon (Sum.inl 1) = fun x ↦ fejerAutocorr 6 1 x - a :=
    funext (fejerSubproblem_eqCon_inl_one 6 a ∅ {5, 6})
  have hineq_fn : ∀ j : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)},
      P.ineqCon j = fejerAutocorr 6 j.1 := fun j ↦
    funext (fejerSubproblem_ineqCon 6 a ∅ {5, 6} j)
  have hobj_diff : DifferentiableAt ℝ P.obj xBar :=
    hobj_eq ▸ (contDiff_fejerObj 6).contDiffAt.differentiableAt one_ne_zero
  have hineq_c1 : ∀ j, ContDiffAt ℝ 1 (P.ineqCon j) xBar := fun j ↦ by
    rw [hineq_fn j]; exact (contDiff_fejerAutocorr 6 j.1).contDiffAt
  have hmin' : IsLocalMinOn P.obj P.feasibleSet xBar := by rwa [hobj_eq]
  obtain ⟨μ, u, hkkt⟩ := P.exists_isKKTPoint_of_isLocalMinOn_contDiffAt_hasLICQ
    (P.mem_feasibleSet_iff.mp hx) hmin' hobj_diff
    (fun i ↦ contDiffAt_fejerSubproblem_eqCon 6 a {5, 6} i xBar) hineq_c1 hlicq
  obtain ⟨_, hu_nn, hu_cs, hstat⟩ := (P.isKKTPoint_iff_gradient xBar μ u).mp hkkt
  let j5 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨5, by simp⟩
  let j6 : {k : ℕ // k ∈ ({5, 6} : Finset ℕ)} := ⟨6, by simp⟩
  have hj56 : j5 ≠ j6 := by decide
  have hsum_eq : (∑ i, μ i • ∇ (P.eqCon i) xBar) =
      μ (Sum.inl 0) • ∇ (fejerAutocorr 6 0) xBar +
        μ (Sum.inl 1) • ∇ (fejerAutocorr 6 1) xBar := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hempty : (∑ k : {k : ℕ // k ∈ (∅ : Finset ℕ)},
        μ (Sum.inr k) • ∇ (P.eqCon (Sum.inr k)) xBar) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ (Finset.notMem_empty k.1 k.2).elim
    rw [hempty, add_zero, heq0, heq1, gradient_sub_const_eq, gradient_sub_const_eq]
  have hsum_ineq : (∑ j, u j • ∇ (P.ineqCon j) xBar) =
      u j5 • ∇ (fejerAutocorr 6 5) xBar + u j6 • ∇ (fejerAutocorr 6 6) xBar := by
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

/-- Coercive exterior quadratic penalty convergence for the four degree-6 equality subproblems
$R_{2,1}(a), \ldots, R_{2,4}(a)$. -/
theorem tendsto_quadPenaltyVal_problemR2_subproblems {a : ℝ} :
    ((problemR2_1 a).feasibleSet.Nonempty →
      Tendsto (problemR2_1 a).quadPenaltyVal atTop (𝓝 (r2_1Val a))) ∧
    ((problemR2_2 a).feasibleSet.Nonempty →
      Tendsto (problemR2_2 a).quadPenaltyVal atTop (𝓝 (r2_2Val a))) ∧
    ((problemR2_3 a).feasibleSet.Nonempty →
      Tendsto (problemR2_3 a).quadPenaltyVal atTop (𝓝 (r2_3Val a))) ∧
    ((problemR2_4 a).feasibleSet.Nonempty →
      Tendsto (problemR2_4 a).quadPenaltyVal atTop (𝓝 (r2_4Val a))) :=
  ⟨fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h,
    fun h ↦ tendsto_quadPenaltyVal_fejerSubproblem h⟩

/-- **Degree-6 interval reduction**:
`VConst 6 = sInf ((fun a ↦ chi 6 a / (√a - 1)^2) '' [1.6456659, 1.8231801])`. -/
theorem VConst_six_eq_sInf_Icc :
    VConst 6 = sInf ((fun a : ℝ ↦ chi 6 a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (18231801 / 10000000)) := by
  rw [VConst_eq_sInf_chi (by norm_num)]
  refine csInf_image_Ioc_eq_Icc_of_pruning (M := 34899226 / 1000000)
    (by norm_num) (by norm_num) fejerBound_six_gt.le
    (bddBelow_chi_ratio_image 6 _) ?_
    (fun a ha ↦ (chi_ratio_gt_five_left (by norm_num) ha).le)
    (fun a ha _ ↦ (chi_ratio_gt_six_right' (by norm_num) ha).le)
  rw [← VConst_eq_sInf_chi (by norm_num)]
  exact VConst_six_lt_upper.trans (by norm_num)

/-! ### Part 2: Certified Degree-6 Lower Bound, Exact Equality $V_4 = V_5 = V_6$, and Enclosures -/

/-- Certified dual lower bound `34.89922585 ≤ chi 6 a / (√a - 1)^2` for all
`a ∈ [1.5597515, 1.8231801]`. -/
theorem chi_six_ratio_ge_lower {a : ℝ}
    (ha : a ∈ Set.Icc (15597515 / 10000000 : ℝ) (18231801 / 10000000)) :
    (3489922585 / 100000000 : ℝ) ≤ chi 6 a / (Real.sqrt a - 1) ^ 2 := by
  have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 6) :=
    ⟨by linarith [ha.1], ha.2.trans fejerBound_six_gt.le⟩
  have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos
      (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
  rw [le_div_iff₀ hden, chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty (by norm_num) ha_ioc).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  have hbound := normalizedCosinePolySet_cheb_ratio_ge (by norm_num) checkDualChain_n6
    (fun k hk ↦ by
      have hk' := Finset.mem_Icc.mp hk
      rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
        rfl | rfl | rfl | rfl | rfl <;> simp)
    (by simpa [ratPairVal_mk] using ha) hf
  rw [ratPairVal_mk] at hbound
  have hbound' : (3489922585 / 100000000 : ℝ) ≤ (f 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
    linarith [hbound]
  exact (le_div_iff₀ hden).mp hbound'

/-- Certified global lower bound `34.89922585 ≤ VConst 6`. -/
theorem VConst_six_ge_lower : (3489922585 / 100000000 : ℝ) ≤ VConst 6 := by
  rw [VConst_six_eq_sInf_Icc]
  refine le_csInf ⟨_, 16456659 / 10000000, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  exact chi_six_ratio_ge_lower ⟨by linarith [ha.1], ha.2⟩

private lemma le_VConst_six_of_dual {LStar : ℝ}
    (hdual : ∀ (a : ℝ) (g : ℝ → ℝ),
      a ∈ Set.Icc (15597515 / 10000000 : ℝ) (18231801 / 10000000) →
      IsCosinePoly 6 g → (∀ φ : ℝ, 0 ≤ g φ) →
      cosineCoeff 0 g = 1 → cosineCoeff 1 g = a →
      0 ≤ cosineCoeff 5 g → 0 ≤ cosineCoeff 6 g →
      LStar ≤ (g 0 - 1) / (Real.sqrt a - 1) ^ 2) :
    LStar ≤ VConst 6 := by
  rw [VConst_six_eq_sInf_Icc]
  refine le_csInf ⟨_, 16456659 / 10000000, ⟨le_rfl, by norm_num⟩, rfl⟩ ?_
  rintro _ ⟨a, ha, rfl⟩
  have ha_ioc : a ∈ Set.Ioc 1 (fejerBound 6) :=
    ⟨by linarith [ha.1], ha.2.trans fejerBound_six_gt.le⟩
  have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos
      (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
  rw [le_div_iff₀ hden, chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty (by norm_num) ha_ioc).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨hf_set, hc0, hc1⟩ := mem_normalizedCosinePolySet_iff.mp hf
  obtain ⟨hpoly, hcoeff, _, _, hnn⟩ := mem_cosinePolySet_iff.mp hf_set
  exact (le_div_iff₀ hden).mp (hdual a f ⟨by linarith [ha.1], ha.2⟩ hpoly hnn hc0 hc1
    (hcoeff 5 (by norm_num)) (hcoeff 6 (by norm_num)))

/-- **Exact equality $V_4 = V_5 = V_6$**: proved directly via the 2-node Gauss–Chebyshev
quadrature primal-dual extremal pair constructed in `exists_exact_quadrature_extremal`. -/
theorem VConst_four_eq_five_eq_six : VConst 4 = VConst 5 ∧ VConst 5 = VConst 6 := by
  obtain ⟨fStar, LStar, _, hfStar_mem, _, _, hvStar, hdual⟩ := exists_exact_quadrature_extremal
  have hV4_le : VConst 4 ≤ LStar := hvStar ▸ VConst_le_of_mem_cosinePolySet hfStar_mem
  have hL_le_V6 : LStar ≤ VConst 6 := le_VConst_six_of_dual hdual
  have hV5_le_V4 : VConst 5 ≤ VConst 4 := VConst_anti (by norm_num) (by norm_num)
  have hV6_le_V5 : VConst 6 ≤ VConst 5 := VConst_anti (by norm_num) (by norm_num)
  exact ⟨by linarith, by linarith⟩

private lemma VConst_eq_sInf_relaxed_of_dual {n : ℕ} (hn2 : 2 ≤ n) (hn6 : n ≤ 6)
    {ineqIdx : Finset ℕ} (hsub : ineqIdx ⊆ Finset.Icc 2 n)
    (h5 : 5 ≤ n → 5 ∈ ineqIdx) (h6 : 6 ≤ n → 6 ∈ ineqIdx)
    {L U : ℝ} (h1L : 1 < L) (hL0 : 15597515 / 10000000 ≤ L)
    (hUB : U ≤ fejerBound n) (hU0 : U ≤ 18231801 / 10000000) (hLU : L ≤ U)
    (hIcc : VConst n = sInf ((fun a : ℝ ↦ chi n a / (Real.sqrt a - 1) ^ 2) '' Set.Icc L U))
    (hVeq : VConst n = VConst 4) :
    VConst n = sInf ((fun a : ℝ ↦ (fejerSubproblem n a ∅ ineqIdx).optVal /
      (Real.sqrt a - 1) ^ 2) '' Set.Icc L U) := by
  obtain ⟨fStar, LStar, _, hfStar_mem, _, _, hvStar, hdual⟩ := exists_exact_quadrature_extremal
  have hV4_le_L : VConst 4 ≤ LStar := hvStar ▸ VConst_le_of_mem_cosinePolySet hfStar_mem
  have hL_le_V4 : LStar ≤ VConst 4 := by
    rw [VConst_four_eq_five_eq_six.1, VConst_four_eq_five_eq_six.2]
    exact le_VConst_six_of_dual hdual
  have hVn_eq_L : VConst n = LStar := hVeq.trans (le_antisymm hV4_le_L hL_le_V4)
  have hI_ne : (Set.Icc L U).Nonempty := ⟨L, le_rfl, hLU⟩
  have hle_all : ∀ a ∈ Set.Icc L U,
      LStar ≤ (fejerSubproblem n a ∅ ineqIdx).optVal / (Real.sqrt a - 1) ^ 2 := by
    intro a ha
    have ha_ioc : a ∈ Set.Ioc 1 (fejerBound n) := ⟨h1L.trans_le ha.1, ha.2.trans hUB⟩
    have hden : 0 < (Real.sqrt a - 1) ^ 2 :=
      sq_pos_of_pos
        (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha_ioc.1))
    rw [le_div_iff₀ hden, (fejerSubproblem n a ∅ ineqIdx).optVal_eq_sInf, fejerSubproblem_obj]
    refine le_csInf ((optVal_fejerSubproblem_le_chi hn2 ha_ioc hsub).1.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h0, h1, _, hineq⟩ := mem_feasibleSet_fejerSubproblem_iff.mp hx
    let g := fejerCosinePoly n x
    have hg_poly : IsCosinePoly n g := isCosinePoly_fejerCosinePoly n x
    have hg0 : cosineCoeff 0 g = 1 := by rw [cosineCoeff_fejerCosinePoly (by omega), h0]
    have hg1 : cosineCoeff 1 g = a := by rw [cosineCoeff_fejerCosinePoly (by omega), h1]
    have hg5 : 0 ≤ cosineCoeff 5 g := by
      by_cases h5n : 5 ≤ n
      · rw [cosineCoeff_fejerCosinePoly h5n]; exact hineq 5 (h5 h5n)
      · rw [hg_poly.cosineCoeff_eq_zero_of_gt (by omega)]
    have hg6 : 0 ≤ cosineCoeff 6 g := by
      by_cases h6n : 6 ≤ n
      · rw [cosineCoeff_fejerCosinePoly h6n]; exact hineq 6 (h6 h6n)
      · rw [hg_poly.cosineCoeff_eq_zero_of_gt (by omega)]
    have hbound := hdual a g ⟨hL0.trans ha.1, ha.2.trans hU0⟩
      (hg_poly.mono hn6) (fejerCosinePoly_nonneg n x) hg0 hg1 hg5 hg6
    rw [fejerObj_eq_fejerCosinePoly_zero_sub_one]
    exact (le_div_iff₀ hden).mp hbound
  refine le_antisymm ?_ ?_
  · rw [hVn_eq_L]
    refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩; exact hle_all a ha
  · have hbdd : BddBelow ((fun a : ℝ ↦ (fejerSubproblem n a ∅ ineqIdx).optVal /
        (Real.sqrt a - 1) ^ 2) '' Set.Icc L U) :=
      ⟨LStar, by rintro _ ⟨a, ha, rfl⟩; exact hle_all a ha⟩
    rw [hIcc]
    refine le_csInf (hI_ne.image _) ?_
    rintro _ ⟨a, ha, rfl⟩
    exact (csInf_le hbdd ⟨a, ha, rfl⟩).trans
      (div_le_div_of_nonneg_right
        (optVal_fejerSubproblem_le_chi hn2 ⟨h1L.trans_le ha.1, ha.2.trans hUB⟩ hsub).2
        (sq_nonneg _))

/-- Exact relaxed infimum identity for $V_4$ over $P_2(a)$ (Section 4.2 theorem). -/
theorem VConst_four_eq_sInf_p2Val :
    VConst 4 = sInf ((fun a : ℝ ↦ p2Val a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (15597515 / 10000000) (fejerBound 4)) := by
  simp_rw [p2Val_def, problemP2_def]
  exact VConst_eq_sInf_relaxed_of_dual (by norm_num) (by norm_num) (Finset.empty_subset _)
    (fun h ↦ by omega) (fun h ↦ by omega) (by norm_num) le_rfl le_rfl
    (fejerBound_four_bounds.2.le.trans (by norm_num))
    (by linarith [fejerBound_four_bounds.1]) VConst_four_eq_sInf_Icc rfl

/-- Exact relaxed infimum identity for $V_5$ over $Q_2(a)$ (Section 5 theorem). -/
theorem VConst_five_eq_sInf_q2Val :
    VConst 5 = sInf ((fun a : ℝ ↦ q2Val a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (fejerBound 5)) := by
  simp_rw [q2Val_def, problemQ2_def]
  exact VConst_eq_sInf_relaxed_of_dual (by norm_num) (by norm_num) (by decide)
    (fun _ ↦ by simp) (fun h ↦ by omega) (by norm_num) (by norm_num) le_rfl
    (fejerBound_five_mem_Ioo.2.le.trans (by norm_num))
    (by linarith [fejerBound_five_mem_Ioo.1]) VConst_five_eq_sInf_Icc
    VConst_four_eq_five_eq_six.1.symm

/-- Exact relaxed infimum identity for $V_6$ over $R_2(a)$ (Section 6 theorem). -/
theorem VConst_six_eq_sInf_r2Val :
    VConst 6 = sInf ((fun a : ℝ ↦ r2Val a / (Real.sqrt a - 1) ^ 2) ''
      Set.Icc (16456659 / 10000000) (18231801 / 10000000)) := by
  simp_rw [r2Val_def, problemR2_def]
  exact VConst_eq_sInf_relaxed_of_dual (by norm_num) (by norm_num) (by decide)
    (fun _ ↦ by simp) (fun _ ↦ by simp) (by norm_num) (by norm_num) fejerBound_six_gt.le le_rfl
    (by norm_num) VConst_six_eq_sInf_Icc
    (VConst_four_eq_five_eq_six.2.symm.trans VConst_four_eq_five_eq_six.1.symm)

/-- Sharp 8-decimal rational enclosure `34.89922585 ≤ VConst 4 < 34.89922589`. -/
theorem VConst_four_bounds :
    (3489922585 / 100000000 : ℝ) ≤ VConst 4 ∧ VConst 4 < 3489922589 / 100000000 :=
  ⟨VConst_six_ge_lower.trans (by linarith [VConst_four_eq_five_eq_six.1,
    VConst_four_eq_five_eq_six.2]), VConst_four_lt_upper⟩

/-- Sharp 8-decimal rational enclosure `34.89922585 ≤ VConst 5 < 34.89922589`. -/
theorem VConst_five_bounds :
    (3489922585 / 100000000 : ℝ) ≤ VConst 5 ∧ VConst 5 < 3489922589 / 100000000 :=
  ⟨VConst_six_ge_lower.trans VConst_four_eq_five_eq_six.2.ge, VConst_five_lt_upper⟩

/-- Sharp 8-decimal rational enclosure `34.89922585 ≤ VConst 6 < 34.89922589`. -/
theorem VConst_six_bounds :
    (3489922585 / 100000000 : ℝ) ≤ VConst 6 ∧ VConst 6 < 3489922589 / 100000000 :=
  ⟨VConst_six_ge_lower, VConst_six_lt_upper⟩

/-- Strict refutation of the Section 6 proof value `34.899226` (line 1592). -/
theorem VConst_six_lt_proof_val : VConst 6 < 34899226 / 1000000 :=
  VConst_six_lt_upper.trans (by norm_num)

/-- Printed 7-digit candidate vector `r` in Section 6 of `arXiv:2411.01385v2` (lines 1470, 1593). -/
noncomputable def sec6PaperR : EuclideanSpace ℝ (Fin 7) :=
  WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
    6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0, 0]

theorem sec6PaperR_def :
    sec6PaperR = WithLp.toLp 2 ![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0, 0] := by rfl

@[simp]
theorem sec6PaperR_apply (i : Fin 7) :
    sec6PaperR i = (![2114174 / 10000000, 5028451 / 10000000,
      6363167 / 10000000, 5028452 / 10000000, 2114174 / 10000000, 0, 0] : Fin 7 → ℝ) i := by rfl

/-- Refutation of Section 6 (lines 1470, 1593): `1 < fejerAutocorr 6 0 sec6PaperR`, so
`sec6PaperR` is infeasible for `problemR2 a` for every `a : ℝ`. -/
theorem sec6PaperR_not_feasible (a : ℝ) : sec6PaperR ∉ (problemR2 a).feasibleSet := by
  intro hx
  rw [problemR2_def, mem_feasibleSet_fejerSubproblem_iff] at hx
  have hgt : 1 < fejerAutocorr 6 0 sec6PaperR := by
    rw [fejerAutocorr_zero, Fin.sum_univ_seven]
    simp only [sec6PaperR_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  linarith [hx.1, hgt]

end Papers.arxiv_2411_01385

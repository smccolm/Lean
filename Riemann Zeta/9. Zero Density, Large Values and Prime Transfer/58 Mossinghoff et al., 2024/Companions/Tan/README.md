# Formalization of *Optimal Cosine Polynomials for Riemann Zeta Zero-Free Region*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The following discrepancies were identified while formalizing the compiled source `Optimal_Cosine_Polynomials_for_Riemann_Zeta_Zero-Free_Region.tex` (`arXiv:2411.01385v2`, 2024-11-02 preprint). Each entry includes a compiling Lean witness or refutation and, where applicable, the amended statement in `namespace Papers.arxiv_2411_01385`.

### 1. Section 2.2 (`\label{th2.6}`, lines 391–417): Boundary Exclusion at $\alpha = 1$ and Trigonometric Expansion

- **Source claim**: Theorem 2.6 states that for $-1 \le \alpha \le 1$, $f(\phi) = (\cos \phi + \alpha)^2 \in C_2^0$ if and only if $1 - 1/\sqrt{2} < \alpha < 1$ (line 396), excluding the endpoint $\alpha = 1$. Additionally, line 402 writes $\cos^2 \phi + 2\alpha \cos \phi + \alpha^2 = \cos 2\phi + 2\alpha \cos \phi + \alpha^2 + 1$, omitting the factor $1/2$ on $\cos 2\phi$ and on the constant term $1$ (written correctly on line 437).
- **Counterexample and formalization**: At $\alpha = 1$, $f(\phi) = (\cos \phi + 1)^2 = \frac{3}{2} + 2\cos\phi + \frac{1}{2}\cos 2\phi$ has $a_0 = 3/2 > 0$, $a_1 = 2 > a_0$, $a_2 = 1/2 > 0$, $f(\phi) \ge 0$, and double root at $\cos \phi = -1$, so $f \in C_2^0$.
  - `ExactV2V3.quadDoubleCosine_one_mem_cosinePolyZeroSet`: `quadDoubleCosine 1 ∈ cosinePolyZeroSet 2`
  - `ExactV2V3.quadDoubleCosine_mem_cosinePolyZeroSet_iff`: proves the sharp range $1 - 1/\sqrt{2} < \alpha \le 1$
  - `ExactV2V3.quadDoubleCosine_eq_trigCosinePoly`: proves $(\cos\phi + \alpha)^2 = (\alpha^2 + \frac{1}{2}) + 2\alpha \cos\phi + \frac{1}{2}\cos 2\phi$

### 2. Section 3 (`\label{th3.1}`, lines 716–719): Missing Factor of $2$ in Fejér–Riesz Autocorrelation Formula

- **Source claim**: Theorem 3.1 states $b_0 = \sum_{k=0}^n \alpha_k^2$ and $b_j = \sum_{k=0}^{n-j} \alpha_k \alpha_{k+j}$ for $1 \le j \le n$, omitting the factor of $2$ on $b_j$ (which the paper subsequently restores on lines 733–735).
- **Counterexample and formalization**:
  - `Methodology.not_fejerRiesz_unscaled_autocorr`: at $n = 1$, $g(\phi) = 2 + 2\cos\phi$ is nonnegative with $b_0 = b_1 = 2$, yet no $\alpha \in \mathbb{R}^2$ satisfies $\alpha_0^2 + \alpha_1^2 = 2$ and $\alpha_0 \alpha_1 = 2$.
  - `Methodology.exists_fejerRiesz_cosine_factorization`: establishes the true formula $b_j = 2 \sum_{k=0}^{n-j} \alpha_k \alpha_{k+j}$ for $1 \le j \le n$.

### 3. Sections 3.1, 3.3, 5–8 (`\label{th3.3}`, lines 783–806, 863–866, 898, 1239, 1489, 1724, 1988): Slater, LICQ, and KKT Sign Conventions

- **Slater's condition (line 785)**: Defines Slater's condition for Problem $P$ (`\label{p3.2}`, lines 770–779) solely as $g_1(\mathbf{x}) < 0, \dots, g_m(\mathbf{x}) < 0$, omitting the equality feasibility condition $h_r(\mathbf{x}) = 0$ (and replacing index count $j$ by $m$). Formalized side-by-side in `Methodology.HasPaperSlaterInequalities` and the repaired `Methodology.HasPaperSlater` (`HasPaperSlater.feasibleSet_nonempty`).
- **Incomplete constraint qualification & indexing in Theorem 3.3 (lines 788–797, 802–804)**: Assumes linear independence only of $\nabla g_i(\overline{\mathbf{x}})$ rather than joint LICQ on equality and active inequality gradients (while mixing $(j, k, m, I)$ and writing $\nabla h_i(\mathbf{x})$ instead of $\nabla h_i(\overline{\mathbf{x}})$, and on lines 802–804 writing $\nabla H_i(\mathbf{x})$ and $i = 1, \dots, n$ instead of $n - 1$).
  - `Methodology.exists_kkt_counterexample_dependent_eqCon`: constructs a smooth ($C^\infty$) optimization program on $\mathbb{R}^1$ with $f(x) = x_0$, inequality constraint $g_0(x) = x_0 - 1 \le 0$ ($\nabla g_0(0) = e_0 \ne 0$, hence linearly independent), and equality constraint $h_0(x) = x_0^3 = 0$; $x = 0$ is the unique feasible global minimizer, yet no multipliers $(\lambda, u)$ satisfy KKT stationarity and complementary slackness.
  - `Methodology.exists_paper_kkt_of_isLocalMinOn_hasLICQ`: proves KKT necessity under joint linear independence constraint qualification (`Optimization.HasLICQ`).
- **Sign discrepancy `+ u_i ∇ G = 0` for nonnegativity constraints $G_k \ge 0$ (lines 802, 1239, 1489, 1724, 1988)**: For $P_1, Q_2, R_2, S_2, T_2$, the paper poses inequality constraints as $G_k(\mathbf{x}) \ge 0$ (i.e. $g_k = -G_k \le 0$), yet writes stationarity with $+ u_i \nabla G = \mathbf{0}$ and $u_i \ge 0$ rather than $- u_i \nabla G = \mathbf{0}$.
  - `ExactV4V5.exists_kkt_plus_sign_counterexample`: exhibits a smooth 1D program minimizing $F(x) = x_0$ subject to $G(x) = x_0 \ge 0$ attaining its global minimum at $x = 0$ with $\nabla G(0) \ne 0$ (LICQ), for which no $u \ge 0$ satisfies $\nabla F(0) + u \nabla G(0) = 0$, whereas $\nabla F(0) - u \nabla G(0) = 0$ holds at $u = 1 \ge 0$.
  - Repaired with $- u_i \bullet \nabla G = 0$ in `ExactV4V5.exists_kkt_problemQ2_of_isLocalMinOn_hasLICQ`, `ExactV4V5V6.exists_kkt_problemR2_of_isLocalMinOn_hasLICQ`, `ExactV7.exists_kkt_problemS2_of_isLocalMinOn_hasLICQ`, and `ExactV8.exists_kkt_problemT2_of_isLocalMinOn_hasLICQ`.
- **Penalty multiplier limit sign in Section 3.3 (line 898)**: The active-set penalty objective on line 879 penalizes active constraints via $\mu \sum_{i \in \mathcal{I}} g_i(\mathbf{x})^2$, giving stationarity with $u_i = \lim_{\mu \to \infty} 2\mu g_i(\mathbf{x}_\mu)$ (`Methodology.stationarity_of_tendsto_penalty_multipliers`); however, because $g_i(\mathbf{x}_\mu)$ is not forced nonnegative by a symmetric quadratic penalty, $u_i \ge 0$ does not follow automatically without sign filtering (and for $G_k \ge 0$ written via $g_k = -G_k \le 0$, the multiplier of $\nabla G_k$ carries a minus sign).

### 4. Section 3.2 (`\label{th3.4}`, lines 835–853): Missing Compactness or Coercivity Hypothesis in Exterior Penalty Convergence

- **Source claim**: Theorem 3.4 asserts $\inf \{ f(\mathbf{x}) \mid \mathbf{g}(\mathbf{x}) \le \mathbf{0},\ \mathbf{h}(\mathbf{x}) = \mathbf{0},\ \mathbf{x} \in \mathbb{R}^n \} = \lim_{\mu \to \infty} \theta(\mu)$ assuming only continuity of $f, g_i, h_i$, feasibility, and attainment of penalty minimizers $\mathbf{x}_\mu \in \mathbb{R}^n$ for each $\mu$, without compactness or coercivity.
- **Counterexample and formalization**:
  - `Methodology.exists_paperPenalty_noncompact_counterexample`: exhibits a continuous program on $\mathbb{R}^1$ whose feasible set is $\{0\}$ (so $\inf f = 0$), where every penalty subproblem attains a global minimum on $\mathbb{R}^1$ yet $\theta(\mu) \le -1 < 0$ for every $\mu \ge 0$.
  - `Methodology.tendsto_paperPenalty_of_isCompact`: proves full penalty convergence on any compact domain $X$.
  - `Methodology.tendsto_quadPenaltyVal_fejerSubproblem`: proves unconditional convergence on $\mathbb{R}^{n+1}$ for every feasible `fejerSubproblem` by compact sublevel coercivity (via $H_1(\mathbf{x}) = \|\mathbf{x}\|_2^2 = 1$).

### 5. Sections 1, 2.2, 2.3, 4.2, 5, 6, 7, 8: Rounded Floating-Point Approximations Stated as Exact Equalities

Several theorem and proof displays write rounded decimal approximations with `=`:

- **Section 2.2 (`\label{th2.7}`, line 422)**: States $V_2 = 53.1390720$, whereas $V_2 \in [53.13907198, 53.139071987)$ (`ExactV2V3.VConst_two_bounds`, `ExactV2V3.VConst_two_lt_paper`: `VConst 2 < 53.1390720`).
- **Section 2.3 (lines 641, 661)**: Line 641 writes $22 + \frac{44\sqrt{6}}{5} = 43.5555097$ and line 661 writes $V_3 = 36.9199911$, whereas `43.5555097 < 22 + 44√6 / 5` (`ExactV2V3.paper_cubic_max_lt_exact`) and $V_3 \in [36.91999114, 36.91999115)$ (`ExactV2V3.VConst_three_bounds`, `ExactV2V3.paper_V3_lt_VConst_three`: `36.9199911 < VConst 3`).
- **Sections 4.2, 5, 6 (lines 1057, 1218, 1466, 1592)**: State $V_4 = V_5 = V_6 = 34.8992259$ (and Section 6 proof line 1592 writes `34.899226`), whereas $V_4 = V_5 = V_6 \in [34.89922585, 34.89922589)$ (`ExactV4V5V6.VConst_four_eq_five_eq_six`, `VConst_four_bounds`, `VConst_five_bounds`, `VConst_six_bounds`, `ExactV4V5.VConst_{four,five,six}_lt_paper`: `VConst k < 34.8992259`, and `ExactV4V5V6.VConst_six_lt_proof_val`: `VConst 6 < 34.899226`).
- **Section 1 (Theorem 1.1, line 191) and Section 7 (lines 1696, 1824, 1852)**: State $V_7 = 34.6494874$ (and line 1824 writes `34.64948641` in the proof text), whereas $V_7 \in [34.64948735, 34.64948739)$ (`ExactV7.VConst_seven_bounds`, `ExactV7.VConst_seven_lt_paper`: `VConst 7 < 34.6494874`, `ExactV7.paper_v7_proof_val_lt_VConst_seven`: `34.64948641 < VConst 7`).
- **Section 1 (Theorem 1.2, line 196) and Section 8 (lines 1957, 2123)**: State $V_8 = 34.5399155$, whereas $V_8 \in [34.53991545, 34.53991549)$ (`ExactV8.VConst_eight_bounds`, `ExactV8.VConst_eight_lt_paper`: `VConst 8 < 34.5399155`).

### 6. Section 5 (lines 1320–1321): Printed Optimization Interval Endpoint Typo

- **Source display**: The concluding display of the Section 5 proof writes $a \in [1.5597515, 2\cos(\pi/7)]$ instead of the pruned interval $[1.6456659, 2\cos(\pi/7)]$ established in Theorem 5.1 (`\label{th5.1}`, line 1143).
- **Formalization & repair**: `ExactV4V5.VConst_five_eq_sInf_Icc` proves the sharp pruned identity over $[1.6456659, 2\cos(\pi/7)]$, using `ArestovBounds.chi_ratio_gt_five_left` on $(1, 1.6456659]$.

### 7. Sections 4.2, 5, 6, 7, 8: Infeasible Printed Candidate Vectors

Due to 7-digit decimal rounding (and in Section 7 a decimal-shift typo), each of the printed candidate vectors fails the unit-norm constraint $H_1(\mathbf{x}) = 1$ (and in Section 8 also fails $G_4 \ge 0$), so none lies in the corresponding feasible set:

- **Section 4.2 (lines 1061, 1095)**: `ExactV4V5.sec4PaperP` (L1061, `1 < fejerAutocorr 4 0`) and `ExactV4V5.sec4PaperP'` (L1095, `fejerAutocorr 4 0 < 1`) satisfy `ExactV4V5.sec4PaperP_not_feasible` and `ExactV4V5.sec4PaperP'_not_feasible` (`∉ (problemP2 a).feasibleSet` for all `a`).
- **Section 5 (lines 1222, 1303)**: `ExactV4V5.sec5PaperQ` (L1222, `fejerAutocorr 5 0 < 1`) and `ExactV4V5.sec5PaperQ'` (L1303, `1 < fejerAutocorr 5 0`) satisfy `ExactV4V5.sec5PaperQ_not_feasible` and `ExactV4V5.sec5PaperQ'_not_feasible` (`∉ (problemQ2 a).feasibleSet` for all `a`).
- **Section 6 (lines 1470, 1593)**: `ExactV4V5V6.sec6PaperR` (`1 < fejerAutocorr 6 0`) satisfies `ExactV4V5V6.sec6PaperR_not_feasible` (`∉ (problemR2 a).feasibleSet` for all `a`).
- **Section 7 (lines 1699–1700, 1826–1827, 1831)**: `ExactV7.sec7PaperS` has `0.1055656` instead of `0.01055656...` in its last coordinate, yielding $H_1(s) > 1$ (`ExactV7.sec7PaperS_not_feasible`). Additionally, line 1831 omits the $+ a_7 \cos 7\phi$ term while listing $a_7 = 0.003559468$ on line 1841.
- **Section 8 (lines 1961–1964, 2094–2097)**: `ExactV8.sec8PaperT` violates both $H_1(t) = 1$ (`ExactV8.sec8PaperT_autocorr_zero_gt_one`) and $G_4(t) \ge 0$ (`ExactV8.sec8PaperT_autocorr_five_lt_zero`), yielding `ExactV8.sec8PaperT_not_feasible`.

## Source & Attribution

- **Title**: *Optimal Cosine Polynomials for Riemann Zeta Zero-Free Region*
- **Author(s)**: Hong Sheng Tan
- **Copyright**: Copyright © 2024 Hong Sheng Tan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01385 (`arXiv:2411.01385v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the compiled LaTeX source `Optimal_Cosine_Polynomials_for_Riemann_Zeta_Zero-Free_Region.tex` (`arXiv:2411.01385v2`, 2024-11-02 preprint) inside `namespace Papers.arxiv_2411_01385`. Every declaration, definition, lemma, optimization problem, theorem, and proof in the formalization is verified entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms or external axiomatized theorems.

All mathematical objects are built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, including:
- `PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis` (Chebyshev polynomial multiplication and cosine–arccos identities)
- `PaperLib.NumericalAnalysis.TimeIntegration.Multistep.FejerRiesz` (real Fejér–Riesz trigonometric factorization)
- `PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker` (nonlinear programs, `HasLICQ`, and KKT necessary conditions)
- `PaperLib.Optimization.NonlinearProgramming.QuadraticPenalty` (exterior quadratic penalty method, compact and coercive sublevel convergence, and non-compact sharpness)

### Coverage & Scope Notes

- **Sections 1–8 and Appendix A**: Every formalizable definition ($C_n, C_n^0, v(f), V_n, V, A(n), \chi_n(a)$), structural theorem (Theorems 2.1–2.12, exact $V_2$ and $V_3$, Fejér–Riesz reduction $P_1$, Slater's condition, KKT necessity under LICQ, exterior penalty convergence, Arestov–Kondrat'ev bounds, interval pruning, exact equality $V_4 = V_5 = V_6$, and optimization relaxations $P_2, Q_2, R_2, S_2, T_2$ with active-set decompositions), and Appendix A inequality (Lemmas 2.9–2.11) is formalized and proved.
- **Contextual Background & Appendix B**: Section 1's classical motivation (analytic continuation of $\zeta(s)$, zero-free regions of de la Vallée Poussin, Landau's prime-number error term, and historical summary tables) and Appendix B's MATLAB script / diagnostic figures provide historical and numerical context rather than new mathematical theorems of the paper.
- **Exact Values vs. Certified Rational Enclosures**: Where the paper states 7-decimal floating-point approximations as exact equalities (for $V_2, V_3, V_4 = V_5 = V_6, V_7, V_8$), the formalization proves the exact algebraic and optimization reductions alongside certified rational enclosures and explicit refutations of the rounded equalities and printed candidate vectors; see `## Formalization Notes`.

## Key Formalized Results

| Paper Result | Lean Declaration | Summary |
|:--- |:--- |:--- |
| Sec 1, Eq. `(1.1)` | `cosineCoeff_one_le_fejerBound_mul` | Fejér first-coefficient bound $a_1 \le 2\cos(\frac{\pi}{n+2}) a_0$ |
| Sec 1, Eq. `(1.2)` | `VConst_eq_sInf_chi` | $V_n = \inf_{a \in (1, A(n)]} \chi_n(a) / (\sqrt{a} - 1)^2$ |
| Sec 2.1, Thms 2.1–2.5 | `VConst_eq_sInf_cosinePolyZeroSet` | Reduction of $V_n$ from $C_n$ to double-root polynomials $C_n^0$ |
| Sec 2.2, Thms 2.6–2.7 | `VConst_two_bounds` | $53.13907198 \le V_2 < 53.139071987$ |
| Sec 2.3, Thms 2.8, 2.12–2.13 | `VConst_three_bounds` | $36.91999114 \le V_3 < 36.91999115$ |
| Sec 3, Thm 3.1 | `exists_fejerRiesz_cosine_factorization` | Fejér–Riesz autocorrelation representation of $C_n$ |
| Sec 3.1–3.2, Thms 3.3–3.4 | `exists_paper_kkt_of_isLocalMinOn_hasLICQ`, `tendsto_quadPenaltyVal_fejerSubproblem` | KKT necessity under LICQ and global coercive penalty convergence |
| Sec 4.1, Thms 4.1–4.3 | `chi_ge_arestov_c1`, `chi_ge_arestov_c2`, `VConst_four_eq_sInf_Icc` | Arestov–Kondrat'ev bounds and interval pruning for $V_4$ |
| Sec 4.2–6 | `VConst_four_eq_five_eq_six`, `VConst_four_bounds`, `VConst_five_bounds`, `VConst_six_bounds` | Exact $V_4 = V_5 = V_6 \in [34.89922585, 34.89922589)$ |
| Sec 1 Thm 1.1 & Sec 7 | `VConst_seven_bounds`, `VConst_seven_eq_sInf_s2Val` | $34.64948735 \le V_7 < 34.64948739$ and $S_2$ relaxation identity |
| Sec 1 Thm 1.2 & Sec 8 | `VConst_eight_bounds`, `VConst_eight_eq_sInf_t2Val` | $34.53991545 \le V_8 < 34.53991549$ and $T_2$ relaxation identity |
| Appendix A, Lemmas 2.9–2.11 | `div_lt_add_div_add`, `lt_add_div_add_of_lt_div`, `sqrt_mul_add_sqrt_mul_le` | Positive-number ratio and radical inequalities |

## Module Structure

| Module | Contents |
|:--- |:--- |
| [Defs.lean](Papers/arxiv_2411_01385/Defs.lean) | Cosine polynomials, Fourier coefficients, Chebyshev representations, $C_n$, $C_n^0$, $v$, $V_n$, $V$, $A(n)$, $\chi_n(a)$ |
| [FunctionalProps.lean](Papers/arxiv_2411_01385/FunctionalProps.lean) | Section 2.1 functional properties, root multiplicity, double-root reduction, and Appendix A inequalities |
| [ExactV2V3.lean](Papers/arxiv_2411_01385/ExactV2V3.lean) | Sections 2.2 and 2.3 characterizations, reductions, and rational enclosures for $V_2$ and $V_3$ |
| [Methodology.lean](Papers/arxiv_2411_01385/Methodology.lean) | Section 3 Fejér–Riesz reduction, Weierstrass attainment, KKT under LICQ, penalty convergence, and counterexamples |
| [DualCerts.lean](Papers/arxiv_2411_01385/DualCerts.lean) | Computable rational pairs (`RatPair`) and sound Chebyshev dual certificate verification |
| [ArestovBounds.lean](Papers/arxiv_2411_01385/ArestovBounds.lean) | Section 4.1 Arestov–Kondrat'ev linear bounds, ratio monotonicity, and interval pruning for $4 \le n \le 8$ |
| [ExactV4V5.lean](Papers/arxiv_2411_01385/ExactV4V5.lean) | Primal witness `x4WitnessVec`, Sections 4.2–5 reductions (`P_1`, `P_2`, `Q_1`, `Q_2`, `Q_{2,1..2}`), and KKT/`p`/`q` formalization notes |
| [QuadratureV456.lean](Papers/arxiv_2411_01385/QuadratureV456.lean) | Certified degree-6 dual certificate chains and 2-node Gauss–Chebyshev extremal family |
| [ExactV4V5V6.lean](Papers/arxiv_2411_01385/ExactV4V5V6.lean) | Section 6 reductions (`R_1`, `R_2`, `R_{2,1..4}`), exact equality $V_4 = V_5 = V_6$, enclosures, and `r` formalization notes |
| [ExactV7.lean](Papers/arxiv_2411_01385/ExactV7.lean) | Primal witness `x7WitnessVec`, Section 7 (`S_1`, `S_2`, `S_{2,1..4}`), Theorem 1.1 bounds, and Section 7 formalization notes |
| [ExactV8.lean](Papers/arxiv_2411_01385/ExactV8.lean) | Primal witness `x8WitnessVec`, Section 8 (`T_1`, `T_2`, `T_{2,1..4}`), Theorem 1.2 bounds, and Section 8 formalization notes |
| [../arxiv-2411.01385.lean](Papers/arxiv_2411_01385/) | Top-level umbrella module re-exporting all 11 modules |

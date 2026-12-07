# Short mollifiers of the Riemann zeta-function (`arXiv:2508.11108`)

## Source & Attribution

- **Title**: *Short mollifiers of the Riemann zeta-function*
- **Author(s)**: J. Brian Conrey, David W. Farmer, Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh
- **Copyright**: Copyright © 2025 J. Brian Conrey, David W. Farmer, Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.11108v2 (`arXiv:2508.11108v2`); arXiv math.NT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository formalizes all mathematical definitions, variational reductions, hypergeometric ordinary differential equations, asymptotic expansions, main critical-zero proportion bounds, and general-parameter extensions from `arXiv:2508.11108` (`1_Latest_9_Aug.tex`, compiled through `\end{document}` at line 1176) unconditionally.

Specifically:
- **Theorem 1 (Section 2.1 & Section 5)**: Proved unconditionally (`thm_precimain`), showing that there exists $\theta_0 > 0$ such that for every $\theta \in (0, \theta_0)$, the explicit $C^1[0, 1]$ function $Q_\theta(y) = S_R(2R(y - 1/2))$ ($R = \theta^{-1}\sqrt{3/5}$) satisfies $Q_\theta(0) = 1$, $Q_\theta(y) + Q_\theta(1 - y) = 1$, and $\kappa(x, Q_\theta, R) > \frac{2}{3}\theta > 0$, together with the polynomial approximation corollary `exists_polynomial_admissibleQ_kappa_gt`.
- **Proposition 1 (Section 1.3 & Section 4)**: Proved unconditionally (`prop_appSige`), establishing pointwise convergence $\lim_{\theta \to 0^+} Q_\theta(y) = Q_\infty(y)$ for all $y \in [0, 1]$ to Siegel's step function $Q_\infty$.
- **Problem 1 (Section 2.2 & Section 3)**: Solved completely via the Euler–Lagrange first variation (`first_variation_KStar`), explicit variation-of-parameters hypergeometric solution `SOpt R` (`SOpt_ode`, `SOpt_zero`, `SOpt_right`), strict-convexity global minimality (`KStar_SOpt_le`, `cVal_QOpt_le`, `kappaVal_QOpt_ge`), uniqueness (`SOpt_unique_minimizer`), and on-shell minimum value (`KStar_SOpt_eq`).
- **Generalizations (Section 7)**: Formalized for general $P \in C^1[0, 1]$, general parameters $(c, \beta)$ with $c < 1/4$ (`SOptGen_ode_and_bdry`, `KGen_SOptGen_le`), specialization to $(c, \beta) = (-1, 1)$ (`SOptGen_neg_one_one_eq_SOpt`), and closed-form integrals for Conrey's optimal mollifier $P_r(x) = \sinh(rx) / \sinh(r)$ (`BGen_optimalPMollifier`, `CGen_optimalPMollifier`).
- External arithmetic background from Conrey (1989) relating $c(P, Q, R)$ to critical-line zeros of $\zeta(s)$ is taken as the paper's defining formula `kappaVal` (Section 2.1). Numerical Mathematica tables and plots in Section 6 and Appendix A are descriptive illustrations rather than formal theorem statements.

## Formalization Notes

All notes below refer to the compiled LaTeX source `1_Latest_9_Aug.tex` (`arXiv:2508.11108v2`, prior to `\end{document}` at line 1176), with compiling witnesses and sharp repairs in `Papers/arxiv_2508_11108/Errata.lean`:

1. **Section 7, line 912 (Third hypergeometric parameter sign in $g_1(t; c)$)**:
   In line 912, $g_1(t; c)$ is printed with third parameter $1/2 - c/\phi_c$, whereas line 917 prints $F^-(t; c)$ with $1/2 + c/\phi_c$. At $c = -1 < 1/4$, the sign $-c/\phi_c = +\phi^{-1}$ fails to solve $y'' + (\tanh t)y' + c y = 0$ at $t = 0$ (`Papers.arxiv_2508_11108.g1GenMisprint_neg_one_ode_residual_ne_zero`). Replacing $1/2 - c/\phi_c$ by $1/2 + c/\phi_c$ restores the homogeneous ODE for all $c < 1/4$ and $t \in \mathbb{R}$ (`Papers.arxiv_2508_11108.g1Gen_repaired_homog_ode`). In addition, the Section 7 hypergeometric formulas $F^-(t; c)$ and $F_1^-(u; c)$ require the standard non-resonance condition $1/2 + c/\phi_c \notin -\mathbb{N}$ (which holds for all $c \ge 0$ and for $c = -1$, excluding only the discrete resonant values $c = -(n+1/2)(n+3/2)$ for $n \in \mathbb{N}$).
2. **Section 3.2, line 651 (Asymptotic order of $\lim_{R \to \infty} S_R(t)$)**:
   Line 651 remarks that $\lim_{R \to \infty} S_R(t)$ is of the order $e^{\frac{\sqrt{5}-1}{2}t}$, matching the individual basis terms $f, g_0, g_1, g_2$. In fact, the leading $e^{\frac{\sqrt{5}-1}{2}t}$ terms cancel identically in the limit (`Papers.arxiv_2508_11108.SInfty_exponential_cancellation`), and the ODE maximum-principle barrier $0 \le S_R(t) \le e^{-t/2}$ implies $0 \le S_\infty(t) \le e^{-t/2}$ and $\lim_{t \to \infty} S_\infty(t) = 0$ (`Papers.arxiv_2508_11108.SInfty_not_order_exp_phiGold_inv`, `Papers.arxiv_2508_11108.SInfty_repaired_exponential_decay`).
3. **Section 4, line 688 (Value of $Q_R(1/2)$ in the proof of Proposition 1)**:
   The proof states that the boundary condition $S_R(0) = 1/2$ in Section 3.1 implies $Q_R(1/2) = 0$. Since $Q_R(y) = S_R(2R(y - 1/2))$ and $S_R(0) = 1/2$, we have $Q_R(1/2) = 1/2 \neq 0$ for every $R > 0$ (`Papers.arxiv_2508_11108.QOpt_half_ne_zero`), matching $Q_\infty(1/2) = 1/2$ (`Papers.arxiv_2508_11108.QOpt_half_eq_QInfty`).
4. **Section 4, lines 695–698 (Deduction of $\lim_{R \to \infty} Q_R(y_0) = 0$ from weighted asymptotics)**:
   For $y_0 \in (1/2, 1]$, vanishing of $S_R(t) e^{-\frac{\sqrt{5}-1}{2}t}$ at $t = 2R(y_0 - 1/2)$ does not by itself imply $\lim_{R \to \infty} Q_R(y_0) = 0$ (`Papers.arxiv_2508_11108.weighted_decay_not_tendsto_zero_counterexample`). The formalized proof (`Papers.arxiv_2508_11108.prop_appSige_repaired`) establishes $\lim_{\theta \to 0^+} Q_\theta(y) = Q_\infty(y)$ directly via the maximum-principle barrier $0 \le S_R(t) \le e^{-t/2}$ (`Papers.arxiv_2508_11108.SOpt_nonneg_and_le_exp_neg_half`).

## Module Map

| Paper Section | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Sections 1–3 (Core definitions) | `Papers/arxiv_2508_11108/Defs.lean` | `QInfty`, `AdmissibleP`, `AdmissibleQ`, `AdmissibleQDeriv`, `AdmissibleS`, `cVal`, `kappaVal`, `JVal`, `KVal`, `KStar`, `phiGold`, `FPlus`, `FMinus`, `F1Plus`, `F1Minus`, `g1`, `g2`, `fFun`, `g0Fun`, `wronskianW`, `v1Fun`, `v2Fun`, `w1Fun`, `w2Fun`, `C1Val`, `SOpt`, `QOpt`, `QTheta` |
| Section 2.1 (`C¹`-polynomial approximation) | `Papers/arxiv_2508_11108/PolynomialApprox.lean` | `exists_polynomial_admissibleQ_approx` |
| Section 2.2 & Section 3 (Variational calculus) | `Papers/arxiv_2508_11108/Variational.lean` | `cVal_linearP_eq`, `JVal_change_of_vars`, `JVal_eq_KVal`, `KVal_eq_Ioo_zero_R`, `KVal_eq_KStar`, `first_variation_KStar`, `eulerLagrange_iff_ode`, `KStar_on_shell`, `cVal_on_shell`, `KStar_le_of_eulerLagrange`, `kappaVal_ge_of_eulerLagrange` |
| Section 3.1 (Hypergeometric ODE & Wronskian) | `Papers/arxiv_2508_11108/HypergeometricODE.lean` | `g1_homog_ode`, `g2_homog_ode`, `wronskianW_eq_scalarWronskian`, `wronskianW_eq_div_cosh`, `wronskianW_zero_eq`, `wronskianW_pos`, `fFun_R_neg`, `C1Val_denom_ne_zero` |
| Section 3.1 & Problem 1 (Optimal profile & uniqueness) | `Papers/arxiv_2508_11108/OptimalProfile.lean` | `SOpt_zero`, `SOpt_right`, `SOpt_left`, `contDiff_SOpt`, `SOpt_ode`, `admissibleS_SOpt`, `admissibleQ_QOpt`, `admissibleQ_QTheta`, `KStar_SOpt_eq`, `KStar_SOpt_le`, `SOpt_unique_minimizer`, `cVal_QOpt_le`, `kappaVal_QOpt_ge`, `problem_mainprob_witness` |
| Section 3.2 & Section 4 (Asymptotics & Proposition 1) | `Papers/arxiv_2508_11108/Asymptotics.lean` | `DLMF_inversion_neg_exp`, `fullasymp_series`, `constAPlus_eq_remark1`, `constAMinus_eq_gamma`, `tendsto_exp_mul_FPlus_atTop`, `tendsto_exp_mul_FMinus_atTop`, `tendsto_w1Fun_atTop`, `tendsto_w2Fun_atTop`, `SOpt_nonneg_and_le_exp_neg_half`, `SInfty`, `tendsto_SOpt_atTop`, `tendsto_SInfty_atTop`, `tendsto_QOpt_atTop`, `prop_appSige` |
| Section 5 & Section 2.1 (Theorem 1 & polynomial corollary) | `Papers/arxiv_2508_11108/MainTheorem.lean` | `STrial`, `QTrial`, `tendsto_integral_STrialInfty`, `rat_sqrt15_lt_exp_neg_two_div_sqrt15`, `thm_precimain`, `exists_polynomial_admissibleQ_kappa_gt` |
| Section 7 (General variational framework & optimal `P_r`) | `Papers/arxiv_2508_11108/Generalization.lean` | `BGen`, `CGen`, `cParamGen_eq`, `cVal_eq_of_AdmissibleQGen`, `KGen_on_shell`, `KGen_le_of_eulerLagrange`, `optimalPMollifier`, `BGen_optimalPMollifier`, `CGen_optimalPMollifier` |
| Section 7 (General hypergeometric ODE & `SOptGen`) | `Papers/arxiv_2508_11108/GeneralHypergeometric.lean` | `g1Gen_homog_ode`, `g2Gen_homog_ode`, `wronskianGen_eq_div_cosh`, `wronskianGen_pos`, `fGen_R_neg`, `SOptGen_ode_and_bdry`, `SOptGen_neg_one_one_eq_SOpt`, `KGen_SOptGen_le`, `section7_generalization_witness` |
| Section 3.2, Section 4 & Section 7 (Counterexamples & repairs) | `Papers/arxiv_2508_11108/Errata.lean` | `g1GenMisprint_neg_one_ode_residual_ne_zero`, `g1Gen_repaired_homog_ode`, `QOpt_half_ne_zero`, `QOpt_half_eq_QInfty`, `weighted_decay_not_tendsto_zero_counterexample`, `prop_appSige_repaired`, `SInfty_not_order_exp_phiGold_inv`, `SInfty_repaired_exponential_decay` |
| Root umbrella | `Papers/arxiv_2508_11108.lean` | Re-exports all modules in `Papers.arxiv_2508_11108` |

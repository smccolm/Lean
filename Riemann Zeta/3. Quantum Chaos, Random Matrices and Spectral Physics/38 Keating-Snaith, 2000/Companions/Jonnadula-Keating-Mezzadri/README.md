# On the Moments of Characteristic Polynomials (`arXiv:2106.11743v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *On the moments of characteristic polynomials* by Bhargavi Jonnadula, Jonathan P. Keating, and Francesco Mezzadri (`arXiv:2106.11743v1`), proving every definition, lemma, proposition, asymptotic expansion, and secular-coefficient correlation across Sections 2–5 and Appendices A–B on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers.

## Scope & Formalization Overview

- **Axiomatic basis**: Every declaration in `Papers.arxiv_2106_11743` and its supporting `PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.*` library modules is proved solely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Completeness**: All compiled definitions, lemmas, propositions, exact finite-`N` formulas, asymptotic expansions (including Appendix A through `O(N⁻⁷)` and `p = 1` through `O(N⁻¹⁰)`, and Appendix B through `O(t¹²)`), and GUE/LUE/JUE secular-coefficient correlations are formalized in `namespace Papers.arxiv_2106_11743`.
- **Source discrepancies**: Five discrepancies in `moments_v7.tex` (Eqs. (2.18), (3.6), (4.27), Propositions 5.1–5.2, and Appendix B Eq. (B.8)) are documented under [`## Formalization Notes`](#formalization-notes) below, with concrete counterexamples proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2106_11743/Errata.lean). Four are localized indexing, prefactor, Kostka-order, or indicator slips repaired directly in the formalization; in Eq. (4.27) (Section 4.2.2), the exact `O(t^4)` factorization carries a nonzero `N^0 t^4` term `p^2(p^2 - 1) t^4 / 192` for all `p ≥ 2`, refuting the accompanying prose claim that the iterated limit agrees with the Dyson-limit formula up to `O(t^4)` for general `p`.

## Source & Attribution

- **Title**: *On the moments of characteristic polynomials*
- **Author(s)**: Bhargavi Jonnadula, Jon Keating, Francesco Mezzadri
- **Copyright**: Copyright © 2021 Bhargavi Jonnadula, Jon Keating, Francesco Mezzadri (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2106.11743 (`arXiv:2106.11743v1`); DOI: https://doi.org/10.1017/S0017089522000258; Glasgow Math. J. 65 (2023), pp. s102-s122
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following five discrepancies were observed in the compiled LaTeX source (`moments_v7.tex`, `arXiv:2106.11743v1`). Four (Notes 1, 2, 4, and 5) are localized indexing, prefactor, Kostka-order, or indicator slips that admit direct repairs used throughout the formalization; Note 3 records a genuine `O(t^4)` discrepancy in Eq. (4.27) (`p^2(p^2 - 1) t^4 / 192 ≠ 0` for all `p ≥ 2`), where the accompanying Section 4.2.2 prose claim of `O(t^4)` agreement with the Dyson-limit formula holds only at `p = 1`. Every literal printed expression is checked against a concrete counterexample proved under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2106_11743/Errata.lean), and the formalization proves the exact corrected formulas throughout.

1. **JUE multivariate orthogonality RHS indexing — Eq. (2.18) (`moments_v7.tex:256–259`, `arXiv:2106.11743v1`)**:
   - *Printed statement*: The right-hand side of the normalized multivariate Jacobi orthogonality integral writes upper product limit `N`, argument `2\lambda_j` in the Gamma denominators, and Kronecker delta `\delta_{\lambda\mu}`, whereas the left-hand side integrates `\mathscr{J}^{(\gamma_1,\gamma_2)}_\mu \mathscr{J}^{(\gamma_1,\gamma_2)}_\nu` over `[0,1]^n`.
   - *Counterexample*: `Papers.arxiv_2106_11743.erratum_jue_ortho_rhs_counterexample` (`n = 1`, `\gamma_1 = \gamma_2 = 0`, `\mu = \nu = (1)`, `\lambda = \emptyset`). The true normalized integral equals `1/12`, whereas the literal RHS with `\delta_{\lambda\mu}` evaluates to `0`, and even after replacing `\delta_{\lambda\mu}` by `\delta_{\mu\nu}`, retaining `2\lambda_j` evaluates to `1 ≠ 1/12`.
   - *Sharp repair*: Replace `N ↦ n`, `2\lambda_j ↦ 2\mu_j`, and `\delta_{\lambda\mu} ↦ \delta_{\mu\nu}` (proved in `Papers.arxiv_2106_11743.integral_multivariateJacobi_mul_opeEigenMeasure_eq_gamma_prod` under `\gamma_1, \gamma_2 > -1` and `1 ≤ n → \gamma_1 + \gamma_2 + 1 ≠ 0`, with the pole-free form proved unconditionally for `\gamma_1, \gamma_2 > -1` in `Papers.arxiv_2106_11743.integral_multivariateJacobi_mul_opeEigenMeasure`).

2. **Confluent Wronskian prefactor — Eq. (3.6) (`moments_v7.tex:335–343`, `arXiv:2106.11743v1`)**:
   - *Printed statement*: Taking `t_j → t` in Proposition 3.1 is written with prefactor `(-1)^{p(p-1)/2} / ∏_{j=1}^{p-1} (j - 1)!` in front of `\det[\varphi^{(r)}_{N+c}(t)]_{0 ≤ r, c < p}`.
   - *Counterexamples*:
     - Sign at `p = 2`: `Papers.arxiv_2106_11743.erratum_wronskian_prefactor_sign_counterexample` (`N = 1`, `p = 2`, `t = 0` for the GUE). The true moment equals `1`, the Wronskian determinant equals `1`, and the printed prefactor gives `-1 ≠ 1`.
     - Sign and magnitude at `p = 3`: `Papers.arxiv_2106_11743.erratum_wronskian_prefactor_magnitude_counterexample` (`N = 1`, `p = 3`, `t = 1` for the GUE). The true moment equals `4`, the Wronskian determinant equals `8`, and the printed prefactor `(-1)^3 / (0! 1!) = -1` produces `-8` (`|-8| = 8 ≠ 4`).
   - *Sharp repair*: Because the columns are ordered by ascending degree `N, N+1, ..., N+p-1` (which absorbs the `(-1)^{p(p-1)/2}` reversal sign) and the `k`-th Taylor row contributes `1/k!` for `k = 0, ..., p-1`, the exact prefactor is `1 / ∏_{j=0}^{p-1} j!` (proved for GUE, LUE, and JUE in [`Moments.lean`](Papers/arxiv_2106_11743/Moments.lean)).

3. **Higher-moment sub-leading factorization — Eq. (4.27) (`moments_v7.tex:620–626`, `arXiv:2106.11743v1`)**:
   - *Printed statement*: Factorizing the formal average of the even-`N` and odd-`N` expansions in Eq. (4.26) through `O(t^4)` against `(1 + Npt^2/2 + N^2p^2t^4/8)(1 - p^2t^2/8 + p^2(p^2-2)t^4/128)` is written with third factor `1 + N^{-1}(p(8p^2-1)/12 + p t^2(13p^2-1)/96 + O(t^4)) + N^{-2}(p^2(32p^4-56p^2+17)/144 + O(t^2))`, and the text states that the iterated limit `t → 0` then `N → ∞` agrees with the Dyson limit up to `O(t^4)`.
   - *Counterexample*: `Papers.arxiv_2106_11743.erratum_higher_moment_factorization_counterexample` (`p = 2`) and `Papers.arxiv_2106_11743.gueFactorThree_repaired_vs_source` (all `p ≥ 2`). Matching the `N^{-1} t^2` term of the formal average uniquely forces the `N^{-1} t^2` coefficient of the third factor to be `p^3 / 8` (rather than `p(13p^2 - 1)/96`, which equals `17/16 ≠ 1` at `p = 2`), which leaves a nonzero `N^0 t^4` term `p^2(p^2 - 1)/192` (`= 1/16 ≠ 0` at `p = 2`).
   - *Exact factorization*: The exact third factor through `O(t^4)` is `1 + p^2(p^2-1) t^4 / 192 + N^{-1}(p(8p^2-1)/12 + p^3 t^2 / 8) + N^{-2} p^2(32p^4-56p^2+17)/144` (proved in `Papers.arxiv_2106_11743.gueHigherAvg_eq_order_four_factorization` and `Papers.arxiv_2106_11743.gueFactorThree_coeff_uniqueness`). The expressions agree at `p = 1`, while for all `p ≥ 2` the nonzero `N^0 t^4` discrepancy `p^2(p^2-1) t^4 / 192` refutes the Section 4.2.2 claim of `O(t^4)` agreement with Eq. (4.1).

4. **Kostka index ordering in secular coefficient correlations — Propositions 5.1 & 5.2 (`moments_v7.tex:699–709, 716–728, 757–767`, `arXiv:2106.11743v1`)**:
   - *Printed statement*: Under Footnote 1 (`K_{\alpha\beta}` = number of semistandard Young tableaux of shape `\alpha` and weight `\beta`), Eqs. (5.13), (5.15)–(5.17), and (5.23)–(5.24) write `e_\lambda = ∑_\mu K_{\lambda'\mu} S_\mu` and carry `K_{\lambda'\mu}` into Propositions 5.1 (GUE) and 5.2 (LUE).
   - *Counterexamples*:
     - `Papers.arxiv_2106_11743.erratum_kostka_index_order_counterexample`: at `w = 3`, `\lambda = (1,1,1)`, `\mu = (2,1)`, `K_{\mu'\lambda} = 2 ≠ 1 = K_{\lambda'\mu}`.
     - `Papers.arxiv_2106_11743.erratum_prop5_2_lue_kostka_counterexample`: for the LUE at `n = 2`, `N = 2`, `\gamma = 0`, `\lambda = (1,1,1)`, the true expectation equals `15/8`, whereas substituting `K_{\lambda'\mu}` gives `27/16 ≠ 15/8`.
   - *Sharp repair*: Replace `K_{\lambda'\mu}` by `K_{\mu'\lambda}` (Macdonald's dual Kostka identity `e_\lambda = ∑_\mu K_{\mu'\lambda} S_\mu`), proved for both GUE (`Papers.arxiv_2106_11743.integral_prod_parts_secularCoeff_gaussianEnsemble_two`) and LUE (`Papers.arxiv_2106_11743.integral_prod_parts_esymm_opeEigenMeasure_lue`). (Note also the minor typographical notation `(2N)^{\mu/2}` for `(2N)^{|\mu|/2}` in Eqs. (5.13) and (5.18).)

5. **Odd-`N` second-moment diagonal indicator — Appendix B, Eq. (B.8) (`moments_v7.tex:916–923`, `arXiv:2106.11743v1`)**:
   - *Printed statement*: The diagonal term of the odd-`N` exact second-moment formula carries indicator `\mathbbm{1}_{k = 0 \bmod 1}` (identically `1` for all `k`), rather than selecting odd `k`.
   - *Counterexample*: `Papers.arxiv_2106_11743.erratum_second_moment_odd_indicator_counterexample` (`N = 3`, i.e. `m = 1`, and `k = 0`). The true normalized `t^0` coefficient equals `1`, whereas including the diagonal term under `\mathbbm{1}_{k = 0 \bmod 1} = 1` strictly alters the value under both the real Gamma interpretation (`1 - 32/(9\pi) ≠ 1`) and integer division (`1 - 2 = -1 ≠ 1`).
   - *Sharp repair*: Replace `\mathbbm{1}_{k = 0 \bmod 1}` by `\mathbbm{1}_{k ≡ 1 \bmod 2}` (`Odd k`), with range guards `k ≤ m + j`, `k ≤ m + 1 + j`, `k ≤ m` preventing factorial underflow when `k > N/2` (proved for all `m ∈ ℕ` and `t ∈ ℂ` in `Papers.arxiv_2106_11743.integral_det_sq_gaussianEnsemble_two_odd`).

## Reusable Library Modules (`PaperLib/`)

General, universe-polymorphic theory of multivariate monic orthogonal polynomials extracted into `PaperLib/Combinatorics/SymmetricFunction/MultivariateMonic/`:

| Module | Contents |
|---|---|
| `Basic.lean` | Multivariate monic orthogonal polynomials `MvPolynomial.multivariateMonicPoly`, determinantal ratio formula, triangularity, and Schur-basis change-of-basis identities. |
| `Univariate.lean` | Rescaled monic Hermite (`Polynomial.monicScaledHermite`) and Laguerre (`Polynomial.monicScaledLaguerre`) polynomials, orthogonality relations, and explicit expansions. |
| `UnivariateJacobi.lean` | Monic unit-interval Jacobi polynomials (`Polynomial.monicUnitJacobi`), orthogonality on `[0, 1]`, and Gamma-function norm formulas. |
| `Classical.lean` | Multivariate Hermite, Laguerre, and Jacobi polynomials (`multivariateHermite`, `multivariateLaguerre`, `multivariateJacobi`), Schur expansion coefficients `\Psi` and `\Upsilon`, and transition determinants `D^{(H)}`, `D^{(L)}`, `\mathcal{D}^{(J)}`, `\tilde{\mathcal{D}}^{(J)}`. |
| `DualCauchy.lean` | Generalized dual Cauchy identity for arbitrary monic polynomial families (`multivariateMonicPoly_dual_cauchy`). |
| `BottomEval.lean` | Bottom-partition (`\nu = \emptyset`) evaluation formulas `\Psi^{(H)}_{\mu 0}` (via symmetric group characters `\chi^\mu_{(2^{|\mu|/2})}`) and `\Psi^{(L)}_{\mu 0}` (via `\chi^\mu_{(1^{|\mu|})}`). |

## Paper Module Map (`Papers/arxiv_2106_11743/`)

| Module | Paper Sections & Key Results |
|---|---|
| [`Defs.lean`](Papers/arxiv_2106_11743/Defs.lean) | Sec. 2 & 5.1: secular coefficients (`secularCoeff`), Vandermonde products, orthogonal polynomial ensemble measures (`opeEigenMeasure`), partition functions (`opePartition`), Andréief orthogonality, and `r`-point correlation functions (`opeCorrelationFun`). |
| [`ClassicalEnsembles.lean`](Papers/arxiv_2106_11743/ClassicalEnsembles.lean) | Sec. 2 (Eqs. (2.4)–(2.17)): GUE and LUE weights, partition functions `\mathscr{Z}_N^{(H)}, \mathscr{Z}_N^{(L)}`, identification with `TauCeti.Probability.gbeMeasure`, and multivariate Hermite/Laguerre orthogonality. |
| [`JacobiEnsemble.lean`](Papers/arxiv_2106_11743/JacobiEnsemble.lean) | Sec. 2 (Eqs. (2.4), (2.7), (2.8c), (2.12), (2.15), repaired (2.18)): JUE weight, Selberg-type partition function `\mathscr{Z}_N^{(J)}`, and multivariate Jacobi orthogonality. |
| [`EnsembleMatrixBridges.lean`](Papers/arxiv_2106_11743/EnsembleMatrixBridges.lean) | Sec. 2–5: Weyl integration bridges linking `TauCeti.Probability.gaussianEnsemble 2 N` (under `gaussianMatrixMeasure N`) and ordered-eigenvalue matrix laws to `opeEigenMeasure` expectations of characteristic polynomials and secular coefficients. |
| [`Moments.lean`](Papers/arxiv_2106_11743/Moments.lean) | Sec. 3 (Lemmas 3.1–3.2, Props. 3.1–3.2, repaired Eq. (3.6), Eq. (4.23)): dual Cauchy and generalized dual Cauchy identities, GUE/LUE/JUE characteristic polynomial correlations, confluent Wronskian limits, and exact finite-`N` moment expansions. |
| [`RectHermiteDet.lean`](Papers/arxiv_2106_11743/RectHermiteDet.lean) | Sec. 4.1 (Prop. 4.1, Eqs. (4.5)–(4.10)): rectangular Hermite transition determinants `rectHermiteBoxDet`, parity block decomposition, `D_e(N)`, `D_o(N)`, and exact evaluations for even and odd `N`. |
| [`LowWeightDet.lean`](Papers/arxiv_2106_11743/LowWeightDet.lean) | Sec. 4.2 (Table 1) & App. B (Eqs. (B.2)–(B.5)): all weight-2 and weight-4 rectangular Hermite determinants and two-row (`p = 1`) determinants. |
| [`WeightSixDet.lean`](Papers/arxiv_2106_11743/WeightSixDet.lean) | Sec. 4.2 (Eq. (4.16), `t^6` term): prefix-shift block determinant formulas (`prefixShiftFactor`), all 11 weight-6 determinants, and exact weight-6 weighted sums for even and odd `N`. |
| [`WeightEightDet.lean`](Papers/arxiv_2106_11743/WeightEightDet.lean) | Sec. 4.2 (Eq. (4.16), `t^0, t^2, t^4, t^8` terms): all 22 weight-8 determinants and exact weighted sums over subdiagrams of weight `0, 2, 4, 8` for all `m, p`. |
| [`FactorialCoefficients.lean`](Papers/arxiv_2106_11743/FactorialCoefficients.lean) | App. A: Bernoulli-polynomial Stirling series coefficients and explicit polynomial formulas for `gueEvenAsympCoeff` and `gueOddAsympCoeff` through `N⁻⁶` (and `p = 1` through `N⁻⁹`). |
| [`FactorialAsymptotics.lean`](Papers/arxiv_2106_11743/FactorialAsymptotics.lean) | Sec. 4.1 (Eq. (4.12)) & App. A (Eqs. (A.1)–(A.11)) & App. B (Eq. (B.10)): duplication formula, exact factorial-ratio identities, and quantitative `O(N⁻⁷)` (general `p`) and `O(N⁻¹⁰)` (`p = 1`) asymptotic expansions for `C_\lambda D_e` and `C_\lambda D_o`. |
| [`MomentsExpansion.lean`](Papers/arxiv_2106_11743/MomentsExpansion.lean) | Sec. 4.1 (Eqs. (4.3), (4.13)) & Sec. 4.2 (Eq. (4.16)): leading-order and sub-leading center asymptotics (`N → ∞` limit matching Brezin–Hikami at `t = 0`), exact finite-`N` polynomial expansion in `t²`, closed-form coefficients through `t⁸`, and `O(t¹⁰)` remainder bounds. |
| [`SecondMoment.lean`](Papers/arxiv_2106_11743/SecondMoment.lean) | Sec. 4.2.1 (Eq. (4.18)) & App. B (Eqs. (B.1)–(B.8)): one-point correlation function identity, two-row Specht dimension ratio, exact even-`N` and repaired odd-`N` second-moment formulas, and exact finite-`N` polynomials through `t¹⁰`. |
| [`SecondMomentAsymptotics.lean`](Papers/arxiv_2106_11743/SecondMomentAsymptotics.lean) | Sec. 4.2.1 (Eqs. (4.19)–(4.21)) & App. B (Eqs. (B.9)–(B.12)): power-series expansion of `e^{-Nt²/2} 𝔼_N^{(H)}[\det(t - M)²]`, large-`N` even/odd coefficient asymptotics, even/odd formal average cancelling all `N`-dependent terms through `t¹⁰`, and quantitative Taylor bounds against `\pi \rho_{\mathrm{sc}}(t)`. |
| [`HigherMoments.lean`](Papers/arxiv_2106_11743/HigherMoments.lean) | Sec. 4.2.2 (Eqs. (4.22), (4.24)–(4.26), repaired Eq. (4.27)): `p`-point correlation function identity, large-`N` asymptotics of `t^0, t^2, t^4` coefficients, formal even/odd average and factorization into `F_1 F_2 F_3`, uniqueness of repaired `F_3` coefficients, and Taylor bounds for `(\pi \rho_{\mathrm{sc}}(t))^{p^2}`. |
| [`SecularCoefficients.lean`](Papers/arxiv_2106_11743/SecularCoefficients.lean) | Sec. 5 (Eqs. (5.4)–(5.18), repaired Prop. 5.1): single-column transitions, GUE secular-coefficient expectations, first-moment recovery of `h_N(t)`, second-moment correlations, and general product expectations via `K_{\mu'\lambda}` and `\chi^\mu_{(2^{|\mu|/2})}`. |
| [`SecularCoefficientsClassical.lean`](Papers/arxiv_2106_11743/SecularCoefficientsClassical.lean) | Sec. 5 (Eqs. (5.19)–(5.27), repaired Prop. 5.2): LUE secular-coefficient expectations, first-moment recovery of `l_N^{(\gamma)}(t)`, general LUE product expectations via `K_{\mu'\lambda}` and `\chi^\mu_{(1^{|\mu|})}`, and JUE secular-coefficient expansions and first-moment recovery of `j_N^{(\gamma_1,\gamma_2)}(t)`. |
| [`Errata.lean`](Papers/arxiv_2106_11743/Errata.lean) | Concrete counterexamples proved under standard Lean axioms for all five source discrepancies noted in [`## Formalization Notes`](#formalization-notes). |

# Formalization of arXiv:2201.10676 — *On the Montgomery–Odlyzko method regarding gaps between zeros of the zeta-function*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: Daniel A. Goldston, Timothy S. Trudgian, and Caroline L. Turnage-Butterbaugh, *On the Montgomery–Odlyzko method regarding gaps between zeros of the zeta-function* ([arXiv:2201.10676](https://arxiv.org/abs/2201.10676), *J. Math. Anal. Appl.* 2023)
- **Source**: `main.tex`
- **Entry module**: `Papers/arxiv-2201.10676.lean` (`Papers.arxiv_2201_10676`)
- **Foundational `PaperLib` modules reused**:
  - `PaperLib.Analysis.SpecialFunctions.Sinc` (`Real.sinc` monotonicity & derivatives)
  - `PaperLib.Analysis.SpecialFunctions.SineIntegral` (`Real.sineIntegral` & Dirichlet limit $\pi/2$)
  - `PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates` (`Complex.zetaZeroPosOrd` & `Complex.tendsto_zetaZeroPosOrd_div`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, unconditional under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`; zero extra axioms or open-conjecture assumptions).

## Formalization Notes

Intermediate statement discrepancies found in `main.tex` (*On the
Montgomery–Odlyzko method regarding gaps between zeros of the zeta-function*, Daniel A. Goldston,
Timothy S. Trudgian, and Caroline L. Turnage-Butterbaugh, `arXiv:2201.10676`) are documented below.
Each entry records (1) the exact source location, (2) a mathematical explanation of the
counterexample, (3) a compiling Lean 4 counterexample satisfying the remaining assumptions of the
source, and (4) the amended theorem(s).

---

### 1. Over-strong remainder $O\!\left(\frac{\log^2 x}{(\log T)^3}\right)$ for $H(x)$ (Section 2, line 137)

1. **Source location**: `main.tex` (`arXiv:2201.10676`), Section 2,
   unnumbered display at line 137 (following the unnumbered $H(x)$ partial-summation display at
   lines 126–131 and the derivative bound at line 135).
2. **Counterexample explanation**: Integration by parts on $H(x) = \sum_{n \le x} g(n) \frac{\Lambda(n)}{n}$ yields (line 131)
   $$H(x) = \int_1^x \frac{g(u)}{u}\,du + O(g(x)) + O\!\left(\int_1^x |g'(u)|\,du\right).$$
   Line 135 correctly bounds $\int_1^x |g'(u)|\,du \ll \frac{(\log x)^2}{(\log T)^3}$, and line 137 concludes
   $$H(x) = \int_1^x \frac{g(u)}{u}\,du + O\!\left(\frac{\log^2 x}{(\log T)^3}\right),$$
   omitting the boundary term $O(g(x)) = O(1 / \log T)$ from $L(x) = \log x + O(1)$. While
   $g(x) = O(1 / \log T)$ is absorbed into the coarser $O(1 / \log T)$ estimate on lines 139–140
   (since $(\log(y/k))^2 / (\log T)^3 \le 1 / \log T$ for $1 \le y/k \le T$), the intermediate bound
   at line 137 does not hold when $x$ is small relative to $T$: at fixed $x = 2$ and $c = 1/2$, as
   $T \to \infty$ we have $H(2) = g(2)\frac{\log 2}{2} \le \frac{\log 2}{2 \log T}$ whereas
   $\int_1^2 \frac{g(u)}{u}\,du \ge \frac{3 \log 2}{4 \log T}$, so
   $$\left|H(2) - \int_1^2 \frac{g(u)}{u}\,du\right| \ge \frac{\log 2}{4 \log T},$$
   which cannot be bounded by $C (\log 2)^2 / (\log T)^3$ for arbitrarily large $T$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.10676/AbelSummation.lean`):
   - `Papers.arxiv_2201_10676.erratum_H_sub_integral_not_O_log_sq_div_log_cube`
4. **Amended theorems** (`Papers/arxiv-2201.10676/AbelSummation.lean`):
   - `Papers.arxiv_2201_10676.abs_moH_sub_integral_le` (restoring the explicit
     `2 * |c| / Real.log T` boundary term alongside the `(log x)^2 / (log T)^3` derivative integral term)
   - `Papers.arxiv_2201_10676.abs_moH_sub_sineIntegral_le`
   - `Papers.arxiv_2201_10676.abs_moH_sub_sineIntegral_le_of_le` (recovering the uniform
     $O_c(1 / \log T)$ bound on $1 \le x \le T$ used in lines 139–140)

---

### 2. Monotonicity claim for $G'(w)$ in Case 2 (Section 2, line 165)

1. **Source location**: `main.tex` (`arXiv:2201.10676`), Section 2,
   Case 2 ($\beta < \alpha$), line 165 (*"we see $w G'(w)$ decreases through the interval and therefore $G'(w)$ also decreases"*).
2. **Counterexample explanation**: Because $w G'(w) = \frac{2c}{\log T}\bigl(\beta - \alpha\,\mathrm{sinc}(\frac{\pi c \log(y/w)}{\log T})\bigr)$
   is strictly decreasing on $[1, y]$ and becomes strictly negative near $w = y$ (where $G'(y) = \frac{2c(\beta - \alpha)}{y \log T} < 0$),
   dividing the negative decreasing function $w G'(w)$ by the positive increasing factor $w$ can cause
   $G'(w)$ to *increase* rather than decrease. Concretely, taking $c = 2/3$, $\alpha = 5/8$,
   $\beta = 2/5$ ($4\alpha\beta = 1$, $\beta < \alpha$), $T = 16$, and $\delta = 1/4$ (so $y = 8$,
   and $G'(1) > 0$ so an interior critical point exists), we have
   $G'(4) < G'(8) < 0$ on $4 < 8$ in $[1, 8]$.
   (The subsequent conclusion of line 165—that $G$ has at most one critical point $w_0 \in [1, y]$ and
   attains its global maximum on $[1, y]$ at $w_0$—remains true because $w G'(w)$ itself is
   strictly decreasing and shares the sign of $G'(w)$ for $w > 0$.)
3. **Compiling Lean counterexample** (`Papers/arxiv-2201.10676/EnvelopeBounds.lean`):
   - `Papers.arxiv_2201_10676.erratum_G_deriv_not_antitoneOn`
4. **Amended theorems** (`Papers/arxiv-2201.10676/EnvelopeBounds.lean`):
   - `Papers.arxiv_2201_10676.strictAntiOn_mul_moGDeriv` (establishing strict antitonicity
     of $w \mapsto w G'(w)$ on $[1, y]$ directly)
   - `Papers.arxiv_2201_10676.moG_le_at_critical_point` (deducing global maximality of
     $G(w_0)$ on $[1, y]$ from `strictAntiOn_mul_moGDeriv` without assuming $G'$ is antitone)
   - `Papers.arxiv_2201_10676.existsUnique_moG_critical_point`

---

### Formalization Notes on Asymptotic Notation and Truncated Decimal Thresholds

* **Suppressed $o(1)$ terms in $h(c)$ (`main.tex:90, 94–96, 100, 104, 172`)**: Throughout Section 1
  and line 172, the authors write $h(c) < 1$ and $h(c) \ge \dots$ omitting the $O_c(1 / \log T)$ (or
  $O_c(1 / \sqrt{\log T})$) error terms as $T \to \infty$, consistent with the Montgomery–Odlyzko
  method convention (`main.tex:89`, *"for all sufficiently large $T$"*). Our Lean statements formalize
  the exact finite-$T$ inequalities with explicit error terms and deduce the asymptotic
  `∃ T₀ ≥ 2, ∀ T ≥ T₀, ...` theorems.
* **Truncated decimal thresholds (`main.tex:102, 106`)**: The source writes $5.5602\ldots$ and
  $3.6747\ldots$ with ellipses for the roots $5.5602215\ldots$ and $3.6747379\ldots$ of the
  Conrey–Ghosh–Gonek lower-bound equations `(100)` and `(104)` equaling $1$. At the exact truncated
  rational values $5.5602$ and $3.6747$ themselves, the lower-bound expressions are strictly below
  $1$ (`cgg_abs_sinc_rhs_lt_one_at_55602`, `cgg_sinc_sq_rhs_lt_one_at_36747`), while for all
  $c \ge 5.5603$ and $c \ge 3.6748$ respectively they strictly exceed $1$ (`cgg_abs_sinc_rhs_gt_one`,
  `cgg_sinc_sq_rhs_gt_one`).

## Source & Attribution

- **Title**: *On the Montgomery–Odlyzko method regarding gaps between zeros of the zeta-function*
- **Author(s)**: Daniel A. Goldston, Timothy S. Trudgian, Caroline L. Turnage-Butterbaugh
- **Copyright**: Copyright © 2023 Daniel A. Goldston, Timothy S. Trudgian, Caroline L. Turnage-Butterbaugh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.10676 (`arXiv:2201.10676v2`); DOI: https://doi.org/10.1016/j.jmaa.2023.127548; Journal of Mathematical Analysis and Applications
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **Normalized Consecutive Zeta-Zero Gaps (`ZetaZeroGaps.lean`)**:
   - Formalizes `zetaZeroNormalizedGap`, `zetaZeroGapLiminf` ($\mu$), and `zetaZeroGapLimsup` ($\lambda$) in `EReal` on top of the canonical enumeration `Complex.zetaZeroPosOrd`.
   - Proves unconditionally from the Riemann–von Mangoldt asymptotic `Complex.tendsto_zetaZeroPosOrd_div` that `0 ≤ μ ≤ 1 ≤ λ` (`zetaZeroGapLiminf_nonneg`, `zetaZeroGapLiminf_le_one`, `one_le_zetaZeroGapLimsup`).
2. **Montgomery–Odlyzko Functional, AM-GM Splitting, and Chebyshev Sums (`Defs.lean`, `AbelSummation.lean`)**:
   - Formalizes `gKernel` (unnumbered $g(n)$ display), `moCutoff` ($y = T^{1 - \delta}$), `moDenominator`, `moFunctional` (Eq. (1)), `moMajorantSum` (Eq. (5)), `moS1`, `moS2` (Eq. (6)), `moH` (Eq. (8)), and `vonMangoldtRecipSum` (Eq. (9)) with exact elementary Chebyshev estimate `|L(x) - log x| ≤ log 4 + 4`.
   - Proves general Abel summation against `vonMangoldtRecipSum`, the unnumbered $H(x)$ partial-summation identity, the sharp amended estimate `abs_moH_sub_integral_le`, and the reduction to `Real.sineIntegral` with uniform $O_c(1 / \log T)$ error (`abs_moH_sub_sineIntegral_le_of_le`), plus the compiling Lean counterexample for `main.tex:137` (`erratum_H_sub_integral_not_O_log_sq_div_log_cube`).
3. **Envelope Functions, Case Analysis, and Section 3 Comparison (`EnvelopeBounds.lean`)**:
   - Formalizes `moG` (unnumbered $G(w)$ definition), `moGDeriv` (Eq. (12)), and the scale-normalized concave envelope `normalizedBound` with its global tangent inequality `normalizedBound_le_tangent`.
   - Formalizes Case 1 ($\beta \ge \alpha$) recovering the Conrey–Ghosh–Gonek barrier `h(c) < 1` for $c < 1/2$ (Eq. (2) via `eq_CGG_half_via_section2`), Case 2 ($\beta < \alpha$) critical-point uniqueness and global maximality (`strictAntiOn_mul_moGDeriv`, `moG_le_at_critical_point`, Eqs. (13)–(15), plus the compiling counterexample `erratum_G_deriv_not_antitoneOn` at `main.tex:165`), and the Section 3 CGG comparison (`eq_CGG_half_via_section3`).
4. **Main Theorem (Theorem 1) & Numerical Certification (`TaylorBounds.lean`, `MainTheorem.lean`)**:
   - Establishes rigorous alternating Taylor inequalities on $[0, \infty)$ for `cos`, `sin`, and `sineIntegral`, together with the `x * sincTaylor n x = sinTaylor n x` bridge (`TaylorBounds.lean`).
   - Certifies the critical exponent $\varphi_0 \in (0.48025375, 0.48025376)$ at $c_0 = 0.5042$, $\beta_0 = 0.476$, $\alpha_0 = 1/(4\beta_0)$ (`existsUnique_phi0Cert`), proves the global tangent-certified bound $c + B(c, \alpha_0, \beta_0, \varphi) \le 0.99999351$ for all $c \in [0, 0.5042]$ and $\varphi \in [0, 1]$, and deduces `moFunctional_lt_one_of_lt` (Theorem 1: for every $c < 0.5042$, `moFunctional c T δ a < 1` for all large $T \ge T_0(c)$, all $\delta \in [0, 1]$, and all sequences $a$ with positive denominator), together with the uniform bound `moFunctional_lt_one_of_nonneg_of_le` on $[0, 0.5042]$ and the joint non-vacuity witness `thm_duck_intended_domain_witness`.
5. **Conrey–Ghosh–Gonek Large-Gap Bounds (`LargeGaps.lean`)**:
   - Proves both asymptotic large-gap lower bounds from `main.tex:100, 104`: via piecewise Abel summation (`moFunctional_ge_cgg_abs_sinc`) and via Cauchy–Schwarz (`moFunctional_ge_cgg_sinc_sq`).
   - Proves the exact identity `∫_0^X sinc(v)^2 dv = Si(2X) - X sinc(X)^2 ≤ π/2` giving the proof-stage threshold $c > 2 + \sqrt{3}$ (`3.74`), proves strict monotonicity of the margin functions on $[2, \infty)$, and certifies `1 < moFunctional c T δ a` for all $c \ge 5.5603$ (incl. $6.2$) and all $c \ge 3.6748$ (with $< 1$ witnesses at the truncated prefixes $5.5602$ and $3.6747$).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, $\mu, \lambda$ and $\mu \le 1 \le \lambda$ (lines 69–74) | `ZetaZeroGaps.lean` | `zetaZeroNormalizedGap`, `zetaZeroGapLiminf`, `zetaZeroGapLimsup`, `zetaZeroGapLiminf_le_one`, `one_le_zetaZeroGapLimsup` |
| Sec. 1, Eq. (1), unnumbered $g(n)$ display, $y = T^{1-\delta}$ (lines 81–88, 89) | `Defs.lean` | `gKernel`, `gKernel_eq_raw`, `moCutoff`, `moDenominator`, `moFunctional`, `moFunctional_eq_raw` |
| Sec. 1, Eq. (2) (line 90) | `EnvelopeBounds.lean` | `eq_CGG_half_via_section2`, `eq_CGG_half_via_section3` |
| Sec. 1, Theorem 1 (lines 94–96) & Sec. 2 numerical certification (lines 172–173) | `TaylorBounds.lean`, `MainTheorem.lean` | `existsUnique_phi0Cert`, `c0Cert_add_normalizedBound_le`, `moFunctional_lt_one_of_nonneg_of_le`, `moFunctional_lt_one_of_lt`, `thm_duck_intended_domain_witness` |
| Sec. 1, Large-gap CGG bounds & thresholds `6.2`, `3.74`, `5.5602...`, `3.6747...` (lines 98–107) | `TaylorBounds.lean`, `LargeGaps.lean` | `moFunctional_ge_cgg_abs_sinc`, `moFunctional_ge_cgg_sinc_sq`, `integral_sinc_sq_le_pi_div_two`, `cgg_sinc_sq_rhs_gt_one_of_ge_374`, `cgg_abs_sinc_rhs_gt_one`, `cgg_sinc_sq_rhs_gt_one`, `moFunctional_gt_one_of_cgg_abs_sinc`, `moFunctional_gt_one_of_cgg_sinc_sq` |
| Sec. 2, Eqs. (5)–(9), unnumbered $S_2$ estimate (lines 110–146) | `Defs.lean` | `moWeightSeq`, `moMajorantSum`, `moFunctional_le_add_moMajorantSum_div`, `moMajorantSum_le_add`, `gKernel_le`, `abs_gKernelDeriv_le_cube`, `moS1_eq_sum_moH`, `abs_vonMangoldtRecipSum_sub_log_le`, `moS2_le` |
| Sec. 2, unnumbered $H(x)$ partial-summation display & line 137 repair (lines 126–141) | `AbelSummation.lean` | `moH_eq_integral_add_err`, `erratum_H_sub_integral_not_O_log_sq_div_log_cube`, `abs_moH_sub_integral_le`, `abs_moH_sub_sineIntegral_le_of_le` |
| Sec. 2, Eqs. (10)–(15) & Cases 1–2 (lines 148–171) | `EnvelopeBounds.lean` | `moG`, `moMajorantSum_le_weighted_moG`, `normalizedBound_le_tangent`, `moFunctional_le_add_normalizedBound`, `strictAntiOn_mul_moGDeriv`, `erratum_G_deriv_not_antitoneOn`, `moG_le_at_critical_point`, `existsUnique_criticalExponent`, `existsUnique_moG_critical_point`, `moFunctional_le_at_criticalExponent` |
| Sec. 3, Eq. (16) & unnumbered Section 3 bounds (lines 175–186) | `EnvelopeBounds.lean` | `moS1_le_section3`, `moMajorantSum_le_section3`, `abs_CGG_section3_bound`, `eq_CGG_half_via_section3` |

### Background Literature Context

The following remarks in Section 1 of `main.tex` are unproved external background citations (cited for motivation rather than proved or used in the paper's arguments):
- `main.tex:74`: conjectured values $\mu = 0, \lambda = \infty$ and conditional records of Preobrazhenskiĭ ([Pre], $\mu \le 0.515396$) and Bui–Milinovich ([BM18], $\lambda \ge 3.18$).
- `main.tex:89`: the cited Montgomery–Odlyzko ([MO]) conditional gap criteria linking `moFunctional` (`h(c)`) to `zetaZeroGapLiminf` ($\mu$) under `RiemannHypothesis` (`h(c) > 1` $\implies \mu \le c$) and `zetaZeroGapLimsup` (`h(c) < 1` $\implies \lambda \ge c$); the cutoff $y = T^{1 - \delta}$ (`moCutoff`) on line 89 is formalized directly.
- `main.tex:108`: attribution of [BM18] to Hall's method ([Hall]).

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2201.10676/Defs.lean` | 1,020 |
| `Papers/arxiv-2201.10676/TaylorBounds.lean` | 287 |
| `Papers/arxiv-2201.10676/AbelSummation.lean` | 491 |
| `Papers/arxiv-2201.10676/EnvelopeBounds.lean` | 1,114 |
| `Papers/arxiv-2201.10676/ZetaZeroGaps.lean` | 598 |
| `Papers/arxiv-2201.10676/MainTheorem.lean` | 477 |
| `Papers/arxiv-2201.10676/LargeGaps.lean` | 1,360 |
| `Papers/arxiv-2201.10676.lean` | 167 |

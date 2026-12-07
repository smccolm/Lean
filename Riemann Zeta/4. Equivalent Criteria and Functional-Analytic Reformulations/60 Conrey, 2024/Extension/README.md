# Formalization of `arXiv:2404.19647`: *Character Sums and the Riemann Hypothesis*

## Source & Attribution

- **Title**: *Character Sums and the Riemann Hypothesis*
- **Author(s)**: Brian Conrey
- **Copyright**: Copyright © 2024 Brian Conrey (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.19647 (`arXiv:2404.19647`); published in *Acta Arithmetica* (DOI `10.4064/aa230530-13-11`, https://doi.org/10.4064/aa230530-13-11).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Axiom Dependencies

All declarations in `Papers.arxiv_2404_19647` depend solely on the standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`). Theorem 2
(`Papers.arxiv_2404_19647.conrey_theorem_two` and
`Papers.arxiv_2404_19647.conrey_theorem_two_of_rh`) takes an explicit
`(hRH : _root_.RiemannHypothesis)` hypothesis.

## Open Conjecture Definitions

Conjecture 1 (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:220–222`) is formalized
as the named predicate `Papers.arxiv_2404_19647.conreyConj1 : Prop` (with `conreyConj1_def`)
asserting $f_q(x) \ge 0$ on $[0, 1/2]$ for all squarefree $q \equiv 3 \bmod 8$, and passed
explicitly as a hypothesis `(hconj : conreyConj1)` to `conreyF_nonneg_of_conreyConj1`,
`conrey_rh_of_conreyConj1`, and `conreyConj1_iff_conreySq` (without introducing any conjecture
axiom).

---

## Scope & Fidelity Notes

- **Compiled Source Range**: Formalized from lines `1–598` (up to `\enddocument`) of
  `character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`.
  Post-`\enddocument` draft notes (lines `599–739`), inactive `%`-commented remarks, and the
  numerical plots (`grff.eps`, `gr163.eps`, `err.eps`) are excluded from formalization.
- **Qualitative / Numerical Remarks**: The heuristic observations in Section 7
  (*Conclusion*, e.g. Bober's verification up to $10^9$ on lines 223 and 540, the `$0.011$`
  Euler-product heuristic on line 208, the heuristic numerical truncation $2.86834\dots$ vs
  $0.264954\dots$ on lines 94–97, and the Montgomery–Vaughan GRH remark on lines 348–358) are
  qualitative/empirical commentary rather than proved claims; the quantitative theorems proved in
  Sections 1–6 (Theorems 1–6, Corollaries 1–3, Repaired Proposition 1, Lemmas 1–3, plus all 9
  counterexamples and sharp repairs in [Formalization Notes](#formalization-notes)) are completely formalized.

---

## Module Architecture

### Reusable Mathematical Foundations (`PaperLib/`)

- `PaperLib/Analysis/MellinTransform/Landau.lean` — integral form of Landau's nonnegativity
  theorem for Mellin/Laplace tails (`MeasureTheory.mellin_tail_meromorphicOrderAt_nonneg_of_analyticOn_Ioi`).
- `PaperLib/NumberTheory/RiemannHypothesis/Littlewood.lean` — vertical-strip Lindelöf convexity
  and $\log \zeta$ bounds under RH (`RiemannHypothesis.zeta_bound_of_le`, `inv_zeta_bound_of_half_lt`).
- `PaperLib/NumberTheory/RiemannHypothesis/Titchmarsh.lean` — Titchmarsh's good-height sequence
  with $1/\zeta(\sigma + i T_m) \ll T_m^\varepsilon$ under RH (`RiemannHypothesis.exists_good_height_seq_inv_zeta_bound`).

### Paper Modules (`Papers.arxiv_2404_19647`)

- `Papers/arxiv_2404_19647/Defs.lean` — `conreyF`, `conreyFq`, `conreyChar`, `conreyLqOne`,
  `conreySq`, `conreyConj1`, `conreyTestA`, continuity, periodicity, and truncation bounds (`eqn:test`).
- `Papers/arxiv_2404_19647/ZetaKernel.lean` — $X(s)$, desingularized kernel `conreyXKern`,
  `conreyZetaIntegrand`, and arithmetic function `ellArithmetic` ($\zeta(2s-1)/\zeta(s)$).
- `Papers/arxiv_2404_19647/MellinLemmas.lean` — Lemmas 1–3 (`lemma_one_bochner`, `lemma_one_pv`,
  `lemma_two_bochner`, `lemma_two_pv`, `lemma_three_bochner`) and `erratum_lemma_two_at_one`.
- `Papers/arxiv_2404_19647/CharacterCriterion.lean` — Chinese Remainder Theorem prime imitation
  of $\lambda(n)$, $q = 163$ agreement on $[1, 40]$, and character criteria for $f(x) \ge 0$.
- `Papers/arxiv_2404_19647/LiouvilleCriterion.lean` — analytic continuation via `conreyI2`,
  Theorems 1 and 3 (`conrey_theorem_one`, `conrey_theorem_three`), and `conrey_rh_of_conreyConj1`.
- `Papers/arxiv_2404_19647/ExplicitFormulaHelpers.lean` — $\zeta(1/2) < 0$, Mellin integral for
  $f(x)/\pi$, desingularized `conreyZetaIntegrandStrip`, and `Re s = -3/2` Bochner evaluation.
- `Papers/arxiv_2404_19647/ExplicitFormula.lean` — residues, `erratum_theorem_two_l294`, Theorem 2
  (`conrey_theorem_two_of_rh`, `conrey_theorem_two`), simple-zero residues, and `conrey_converse_of_eqn_ineq`.
- `Papers/arxiv_2404_19647/CharacterFormulaHelpers.lean` — analytic continuation, strip bounds,
  functional equation, and Bochner vertical integrals for $f_q(x)$ and $S_q(q x)$.
- `Papers/arxiv_2404_19647/CharacterFormula.lean` — Theorem 4 (`conrey_theorem_four_modEq_four`,
  `conrey_theorem_four`), finite-sum identities for $L_q(1)$, `erratum_l150_half_sum`, Dirichlet
  class number relation (`conrey_classNumber_eq`, `conrey_classNumber_eq_conreySq_half`), and Corollary 1.
- `Papers/arxiv_2404_19647/NumericsAndConjecture.lean` — $S_{163}(163/2) = 1$, `erratum_s163_not_const`,
  affine subinterval bounds and table for $f_{163}(a/163)$, Corollary 2 (`conrey_corollary_two`),
  Siegel small-$x$ positivity, and `eqn:inequality` / `conreyConj1` equivalences.
- `Papers/arxiv_2404_19647/RationalEvaluation.lean` — rational character decomposition of $f_q(a/p)$,
  positivity at $1/3$ and $1/5$, `erratum_one_fifth_l408_l409`, Theorem 5 (`conrey_theorem_five`),
  and `erratum_theorem_five_eq_moduli`.
- `Papers/arxiv_2404_19647/RationalZeros.lean` — Corollary 3 (`conrey_corollary_three`), Theorem 6
  (`conrey_theorem_six`), `erratum_l498_l505`, repaired $f_q(a/q)$ and sum-comparison identities
  (`conrey_sum_comparison_repaired`, `conrey_sum_comparison_mod_eight`), Proposition 1
  (`erratum_prop_one_irrational_zero`, `conrey_prop_one_repaired`), `erratum_l528_f19`, and
  `conrey_zero_dichotomy`.

## Formalization Notes

Discrepancies identified during formalization against the compiled LaTeX source
`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`
(compiled lines `1–598`, `arXiv:2404.19647`). For each of the nine items below, a formal
counterexample/disproof theorem and the sharp repaired theorem (together with all downstream claims)
are proved under standard Lean axioms in `Papers.arxiv_2404_19647`. (Additionally, in the
parenthetical proof sketch on line 119, choosing $N$ so that $|f(x_0)| > 2/N$ rather than $1/N$
guarantees $f_q(x_0) < 0$ directly from $|f(x_0) - f_q(x_0)| < 2/N$.)

1. **Lemma 2 at $a = 1$ (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:240–241`, `arXiv:2404.19647`)**:
   Lemma 2 states that for $c > 0$ and $\operatorname{Re}(a) > 0$,
   $\frac{1}{2\pi i}\int_{(c)} \frac{\Gamma(s)\Gamma(a)}{\Gamma(s+a)} x^{-s}\,ds$ equals $(1-x)^{a-1}$
   for $0 < x < 1$ and $0$ for $x \ge 1$. When $0 < \operatorname{Re}(a) \le 1$, the integrand decays
   only like $|t|^{-\operatorname{Re}(a)}$ and fails to be Lebesgue-integrable along $\operatorname{Re}(s) = c$,
   and at $a = 1$, $x = 1$ the symmetric principal-value limit is $1/2 \ne 0$.
   - Disproof: `Papers.arxiv_2404_19647.erratum_lemma_two_at_one` (`MellinLemmas.lean`)
     proves that at $a = 1$, $c = 1$, and $x = 1$, the symmetric principal-value limit
     $\frac{1}{2\pi i}\lim_{R\to\infty}\int_{-R}^R \frac{\Gamma(1+it)\Gamma(1)}{\Gamma(2+it)} 1^{-(1+it)} i\,dt$
     equals $1/2 \ne 0$, refuting the stated `0` branch for $x \ge 1$ when $0 < \operatorname{Re}(a) \le 1$.
   - Repair: `Papers.arxiv_2404_19647.lemma_two_bochner` proves absolute convergence and exact
     equality for $1 < \operatorname{Re}(a)$, while `Papers.arxiv_2404_19647.lemma_two_pv` proves
     the symmetric principal-value limit for $0 < \operatorname{Re}(a)$ (away from $x = 1$ when
     $\operatorname{Re}(a) \le 1$). All downstream uses (Theorem 2 uses $a = 5/2$) satisfy $1 < \operatorname{Re}(a)$.

2. **Residue at $s = -1/2$ in the proof of Theorem 2 (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:294`, `arXiv:2404.19647`)**:
   In computing the residue of $\frac{X(1-s)\zeta(2s+2) x^{1-s}}{(1-s)\zeta(s+1)}$ at $s = -1/2$,
   line 294 writes $\frac{X(3/2)}{\frac{3}{2}\zeta(1/2)} x^{3/2} = -\frac{4\pi}{3\zeta(1/2)} x^{3/2}$.
   Because $\operatorname{Res}_{s=-1/2} \zeta(2s+2) = 1/2$ (not $1$), the intermediate expression
   $\frac{X(3/2)}{(3/2)\zeta(1/2)} x^{3/2}$ actually evaluates to $-\frac{8\pi}{3\zeta(1/2)} x^{3/2}$.
   - Disproof: `Papers.arxiv_2404_19647.erratum_theorem_two_l294` (`ExplicitFormula.lean`) proves
     both the evaluation to $-\frac{8\pi}{3\zeta(1/2)} x^{3/2}$ and its non-equality to
     $-\frac{4\pi}{3\zeta(1/2)} x^{3/2}$.
   - Repair: `Papers.arxiv_2404_19647.residue_conreyIntegrand_neg_half` proves the true residue is
     $-\frac{4\pi}{3\zeta(1/2)} x^{3/2}$, so the target formula on lines 295 and 75–78 stands intact.

3. **Half-sum formula for $L_q(1)$ (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:150`, `arXiv:2404.19647`)**:
   Folding $n$ and $q-n$ in $L_q(1) = -\frac{\pi}{q^{3/2}} \sum_{n=1}^q n(n/q)$, line 150 omits the
   unweighted sum $\sum_{n=1}^{(q-1)/2} (n/q)$ and writes
   $L_q(1) = -\frac{2\pi}{q^{3/2}} \sum_{n=1}^{(q-1)/2} n(n/q)$.
   - Disproof: `Papers.arxiv_2404_19647.erratum_l150_half_sum` (`CharacterFormula.lean`) proves
     that at $q = 7$, the stated expression vanishes while $L_7(1) = \pi/\sqrt{7} > 0$.
   - Repair: `Papers.arxiv_2404_19647.sum_Icc_mul_jacobiSym_eq_half` and
     `Papers.arxiv_2404_19647.conreyLqOne_eq_half_sum` prove
     $L_q(1) = \frac{\pi}{\sqrt{q}}\big(\sum_{n=1}^{(q-1)/2} (n/q) - \frac{2}{q}\sum_{n=1}^{(q-1)/2} n(n/q)\big) = \frac{\pi}{\sqrt{q}} S_q(q/2)$ (`conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half`).

4. **Piecewise constancy assertion for $S_{163}(163x)$ (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:179`, `arXiv:2404.19647`)**:
   Line 179 asserts that for integer $a$, $S_{163}(163x)$ is constant on $[a/163, (a+1)/163)$.
   In fact, $S_{163}(163x) = \sum_{n \le 163x} (n/163)(1 - n/(163x))$ varies as $A - B/(163x)$; it is
   $x \cdot S_{163}(163x)$ (hence $f_{163}(x)$) that is affine on $[a/163, (a+1)/163]$.
   - Disproof: `Papers.arxiv_2404_19647.erratum_s163_not_const` (`NumericsAndConjecture.lean`)
     proves $S_{163}(163 \cdot \frac{1}{163}) \ne S_{163}(163 \cdot \frac{3}{326})$ ($0 \ne 1/3$).
   - Repair: `Papers.arxiv_2404_19647.conreyFq_163_affine_on_Icc` and
     `Papers.arxiv_2404_19647.conreyFq_163_ge_min_endpoints` establish the exact affine identity
     and endpoint-minimum bound on $[a/163, (a+1)/163]$, preserving Corollary 2 unconditionally.

5. **Conjugate character and prefactor in $f_q(1/5)$ (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:408–409`, `arXiv:2404.19647`)**:
   Line 408 writes $f_q(1/5) = \frac{2}{\phi(5)}\Im\{(-1.17557 + 1.90211i) L(2, \chi_q \psi_1)\}$
   instead of $\tau(\psi_1) L(2, \chi_q \overline{\psi_1})$ (or $\tau(\overline{\psi_1}) L(2, \chi_q \psi_1)$),
   and line 409 writes $1.9\alpha - 1.17\beta$, omitting the factor $2/\phi(5) = 1/2$ and reversing
   the sign of the $\beta$ contribution.
   - Disproof: `Papers.arxiv_2404_19647.erratum_one_fifth_l408_l409` (`RationalEvaluation.lean`)
     proves the discrepancy between the stated display and $f_q(1/5)$.
   - Repair: `Papers.arxiv_2404_19647.conreyFq_one_fifth_eq`,
     `Papers.arxiv_2404_19647.conreyFq_one_fifth_eq_gaussSum`, and
     `Papers.arxiv_2404_19647.conreyFq_one_fifth_pos` prove the exact evaluation and $f_q(1/5) > 0$.

6. **Tacit distinctness assumption $p \ne q$ in Theorem 5 (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:370, 475–479`, `arXiv:2404.19647`)**:
   Section 6 opens with the standing assumption `Let $p < q$ and $(a, p) = 1$` (line 370), while
   the standalone statement of Theorem 5 (lines 475–479) states the formula for $f_q(a/p)$ for
   primes $p, q \equiv 3 \bmod 4$ with $1 \le a < p/2$ without explicitly repeating $p \ne q$.
   - Boundary witness: `Papers.arxiv_2404_19647.erratum_theorem_five_eq_moduli` (`RationalEvaluation.lean`)
     shows that at $p = q = 7, a = 1$, all hypotheses written in Theorem 5 itself hold and the
     Theorem 5 formula gives $0$, whereas $f_7(1/7) > 0$, confirming that $p \ne q$ cannot be dropped.
   - Formalized statement: `Papers.arxiv_2404_19647.conrey_theorem_five` and
     `Papers.arxiv_2404_19647.conrey_theorem_five_explicit` make the distinctness guard `p ≠ q` explicit.

7. **Factor $3$ vs $2 - \chi_q(2)$ in the $f_q(a/q)$ comparison (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:498–505`, `arXiv:2404.19647`)**:
   Lines 498–500 state $f_q(a/q) = \frac{2\pi^2}{q^{3/2}}\big(\frac{a}{3}\sum_{n \le (q-1)/2}\chi_q(n) - \sum_{n=1}^a (a-n)\chi_q(n)\big)$ and lines 502–505 equate it to Theorem 6 for all $q \equiv 3 \bmod 4$. The factor $1/3$ holds only when $q \equiv 3 \bmod 8$ ($\chi_q(2) = -1$); for general squarefree $q > 3$ with $q \equiv 3 \bmod 4$, the exact coefficient is $(2 - \chi_q(2))^{-1}$ by $(2 - \chi_q(2)) S_q(q/2) = \sum_{n=1}^{(q-1)/2} \chi_q(n)$.
   - Disproof: `Papers.arxiv_2404_19647.erratum_l498_l505` (`RationalZeros.lean`) refutes both
     lines 498–500 and lines 502–505 at $q = 7, a = 1$.
   - Repair: `Papers.arxiv_2404_19647.two_sub_jacobiSym_two_mul_conreySq_half`,
     `Papers.arxiv_2404_19647.conrey_fq_div_q_repaired`,
     `Papers.arxiv_2404_19647.conrey_fq_div_q_mod_eight`,
     `Papers.arxiv_2404_19647.conrey_sum_comparison_repaired`, and
     `Papers.arxiv_2404_19647.conrey_sum_comparison_mod_eight`.

8. **Irrational zeros of $f_q$ for $q \equiv 7 \bmod 8$ in Proposition 1 (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:510–513`, `arXiv:2404.19647`)**:
   Proposition 1 asserts without restriction on $q$ or the vanishing of $\sum_{n \le qx} n(n/q)$ that
   $f_q(x) = 0$ implies $x \in \mathbb{Q}$. For every squarefree $q \ge 7$ with $q \equiv 7 \bmod 8$,
   $\sum_{n=1}^{(q-1)/2} n(n/q) = 0$ and $S_q(q/2) = \sum_{n=1}^{(q-1)/2} (n/q)$, so $f_q(x) = 0$
   identically on the interval $[(q-1)/(2q), (q+1)/(2q)]$.
   - Disproof: `Papers.arxiv_2404_19647.conreyFq_eq_zero_on_half_interval_of_modEq_eight` and
     `Papers.arxiv_2404_19647.erratum_prop_one_irrational_zero` (`RationalZeros.lean`) prove
     $f_7(\sqrt{2}/3) = 0$ while $\sqrt{2}/3 \notin \mathbb{Q}$.
   - Repair: `Papers.arxiv_2404_19647.conrey_prop_one_repaired` proves $x \in \mathbb{Q}$ under
     the nondegeneracy hypothesis `x - ⌊x⌋ = 0 ∨ ∑ n ∈ Icc 1 ⌊q * (x - ⌊x⌋)⌋₊, n * jacobiSym n q ≠ 0`
     (which also matches the paper's Remark on line 537).

9. **Missing normalization factor in $f_{19}$ examples (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex:528`, `arXiv:2404.19647`)**:
   Line 528 states $f_{19}(25/76) = 19/25$, $f_{19}(29/190) = 19/29$, and $f_{19}(30/209) = 19/30$.
   It is the normalized quantity $(\sqrt{19}/(2\pi^2 x)) f_{19}(x) = h(19) - S_{19}(19x)$ that equals
   $19/25$, $19/29$, and $19/30$ at these three points.
   - Disproof & Repair: `Papers.arxiv_2404_19647.erratum_l528_f19` (`RationalZeros.lean`)
     proves $f_{19}(25/76) \ne 19/25$, $f_{19}(29/190) \ne 19/29$, and $f_{19}(30/209) \ne 19/30$
     alongside the three exact normalized evaluations.

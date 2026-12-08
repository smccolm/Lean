# The de Bruijn–Newman constant in Lean 4

[![Lean Action CI](https://github.com/sebastiaoabreu/debruijn-newman-lean/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/sebastiaoabreu/debruijn-newman-lean/actions/workflows/lean_action_ci.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24877802.svg)](https://doi.org/10.5281/zenodo.24877802)

**Author:** Sebastião de Abreu Cavalcante, Independent Researcher
(ORCID [0009-0005-1879-7016](https://orcid.org/0009-0005-1879-7016))

This repository contains a formalization, in Lean 4 and Mathlib, of the two results that
determine the de Bruijn–Newman constant Λ: the classical equivalence between the Riemann
hypothesis and Λ ≤ 0 (Riemann, Pólya, de Bruijn), and Newman's conjecture Λ ≥ 0, proved by
Rodgers and Tao, formalized here along the lines of Dobner's proof. There is no `sorry`, and each
of the theorems below depends only on the three standard axioms of Lean (`propext`,
`Classical.choice`, `Quot.sound`).

| Theorem | Statement | Hypothesis |
|---|---|---|
| `DBN.riemannHypothesis_iff` | RH ⟺ (for every t > 0, H_t has only real zeros) | none |
| `DBN.newman_conjecture_infinite` | for every t < 0, H_t has infinitely many nonreal zeros | none |
| `DBN.newman_conjecture` | for every t < 0, H_t has a nonreal zero (Λ ≥ 0) | none |
| `DBN.onlyRealZeros_H_iff` | H_t has only real zeros ⟺ t ≥ 0 | RH |
| `DBN.deBruijnNewmanConstant_eq_zero` | Λ = 0 | RH |

Here RH is Mathlib's `RiemannHypothesis`. The family H_t is defined in `Dbn/Defs.lean`, in the
normalization of Polymath 15 and of Rodgers–Tao:

- Φ(u) = Σ_{n≥1} (2π²n⁴e^{9u} − 3πn²e^{5u}) e^{−πn²e^{4u}},
- H_t(z) = ∫₀^∞ e^{tu²} Φ(u) cos(zu) du,
- Λ = inf { t : H_t has only real zeros }.

The central statement is `onlyRealZeros_H_iff`, and `deBruijnNewmanConstant_eq_zero` is a
corollary. The former does not depend on Lean's convention that the infimum (`sInf`) of a set
that is empty or unbounded below is 0.

This version (1.2.0) uses Lean 4.36.0 and Mathlib v4.36.0, the versions used by
[Lean Pool](https://github.com/LeanPool/lean-pool), and the Lean module system.

## The definitions and the statements in Lean

The definitions are in the namespace `DBN`, in [`Dbn/Defs.lean`](Dbn/Defs.lean#L30)
(shown here without their docstrings):

```lean
def Φ (u : ℝ) : ℝ :=
  ∑' n : ℕ, (2 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (5 * u))
    * Real.exp (-Real.pi * ((n : ℝ) + 1) ^ 2 * Real.exp (4 * u))

def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * Φ u : ℝ) : ℂ) * Complex.cos (z * u)

def OnlyRealZeros (f : ℂ → ℂ) : Prop :=
  ∀ z : ℂ, f z = 0 → z.im = 0

def deBruijnNewmanConstant : ℝ :=
  sInf {t : ℝ | OnlyRealZeros (H t)}
```

The hypothesis is Mathlib's statement of the Riemann hypothesis
([source](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/RiemannZeta.lean#L185)):

```lean
def RiemannHypothesis : Prop :=
  ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1), s.re = 1 / 2
```

The main theorems are [`riemannHypothesis_iff`](Dbn/PartA.lean#L161),
[`newman_conjecture_infinite`](Dbn/PartB.lean#L224),
[`newman_conjecture`](Dbn/PartB.lean#L233),
[`onlyRealZeros_H_iff`](Dbn/MainTheorem.lean#L34), and
[`deBruijnNewmanConstant_eq_zero`](Dbn/MainTheorem.lean#L44):

```lean
theorem riemannHypothesis_iff : RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → OnlyRealZeros (H t)

theorem newman_conjecture_infinite {t : ℝ} (ht : t < 0) :
    {z : ℂ | H t z = 0 ∧ z.im ≠ 0}.Infinite

theorem newman_conjecture {t : ℝ} (ht : t < 0) : ¬ OnlyRealZeros (H t)

theorem onlyRealZeros_H_iff (hRH : RiemannHypothesis) (t : ℝ) :
    OnlyRealZeros (H t) ↔ 0 ≤ t

theorem deBruijnNewmanConstant_eq_zero (hRH : RiemannHypothesis) :
    deBruijnNewmanConstant = 0
```

In Mathlib, `∑'` of a family that is not summable is 0, and so is the integral of a function that
is not integrable; either convention could make a statement about Φ or H true for the wrong
reason. The library proves that the series defining Φ converges absolutely
([`summable_Φ_series`](Dbn/Basic.lean#L99)) and that the integrand of `H t z` is integrable for
every t and z ([`integrableOn_H_integrand`](Dbn/PhiDecay.lean#L206)). Both theorems are stated with
the expressions of `Dbn/Defs.lean`, and `Verify.lean` prints them with their axioms. Section 2 of
the note discusses these conventions.

## Relation to the formal proof of the Riemann hypothesis

On November 20, 2026, Levent Alpöge released a Lean library that proves Mathlib's
`RiemannHypothesis`; on November 21, 2026, the Lean FRO and the Mathlib Initiative published a
joint statement reporting that the statement and the proof had been checked
([statement](https://leanprover-community.github.io/blog/posts/riemann-hypothesis/)). The
hypothesis RH in the table above is the same declaration. Versions 1.0.0 and 1.0.1 of this
project were built against the Mathlib revision used by that library (commit `0df444a3`). Lean
Pool contains a compact edition of that proof, on Mathlib v4.36.0, in the project
`generalized-riemann-hypothesis` (theorem `GRH.riemannHypothesis : RiemannHypothesis`). On the
same Mathlib version, the conditional theorems combine with such a proof, by a one-line proof,
to give Λ = 0 unconditionally. This combination with the Lean Pool project was compiled on
December 6, 2026, with version 1.1.0 (about three and a half hours on a machine with two cores),
and again on December 7, 2026, with version 1.2.0: the theorems
`DBN.deBruijnNewmanConstant_eq_zero_unconditional` and `DBN.onlyRealZeros_H_iff_unconditional`
depend only on the three standard axioms. The files and the instructions are in
`extras/unconditional/`. Alpöge's original library was not compiled here.

## Related work

Newman's conjecture had already been formalized in Lean 4, along Dobner's proof, by Peter W.
Murphy, in the Arda project (Zenodo, October 2026,
[doi:10.5281/zenodo.23287832](https://doi.org/10.5281/zenodo.23287832)); according to that work,
de Bruijn's theorem had been formalized in Arda in September 2026. The author learned of it after
version 1.0.0 of this archive had been released. The two developments are independent; this one
builds only on Mathlib and the PrimeNumberTheoremAnd project.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan). The file `lean-toolchain` pins Lean 4.36.0,
and `lakefile.toml` pins Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
recorded in `lake-manifest.json`). Then run

```
lake exe cache get        # download the compiled Mathlib
lake build                # build Dbn/ and vendor/
lake env lean Verify.lean
```

`Verify.lean` prints the main statements, the definitions they use (`Φ`, `H`, `OnlyRealZeros`,
`deBruijnNewmanConstant`, and `RiemannHypothesis`), the two theorems on summability and
integrability, and the axioms used by each theorem. With the
Mathlib cache in place, `lake build` takes about two minutes on a machine with two cores.
Every warning is an error (`warningAsError`), and Mathlib's linters (`lake exe runLinter`,
`lake exe lint-style`) report no problems. The continuous integration workflow
(`.github/workflows/lean_action_ci.yml`) builds the library and runs `Verify.lean` on every push;
it fails unless each of the seven theorems printed by `Verify.lean` depends exactly on `propext`,
`Classical.choice`, and `Quot.sound`.

## Layout

- `Dbn/Defs.lean`, `Dbn/BDefs.lean`: definitions.
- Part A, RH ⟺ Λ ≤ 0 (Riemann 1859, Pólya 1927, de Bruijn 1950): `Basic`, `Kernel`, `PhiDecay`,
  `Riemann`, `KernelIBP`, `RiemannMellin`, `Xi`, `Hurwitz`, `Laguerre`, `RealRootedLimit`,
  `DeBruijn`, `EvenSqrt`, `Growth`, `Hadamard`, and `PartA`.
- Part B, Λ ≥ 0, following Dobner (Acta Arith. 201 (2021); arXiv:2005.05142): `XiGauss`,
  `Digamma`, `GammaFactor`, `DobnerAux`, `Dobner`, `Ft`, `Bohr`, `FtZero`, and `PartB`.
- `Dbn/MainTheorem.lean`: the final theorems.
- `vendor/`: 35 files from the
  [PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd) project (the
  Hadamard factorization of entire functions of finite order), commit `e9906138`, under the
  Apache 2.0 license (`vendor/LICENSE-PNT`), with the small changes listed in
  `vendor/README.md`.
- `paper/`: the LaTeX source of the accompanying note.
- `extras/unconditional/`: the combination with the Lean Pool proof of the Riemann hypothesis
  (not built by default; see its README).

The `Dbn/` directory has 27 files with about 5,800 lines (4,600 without comments and blank lines)
and 318 theorems and lemmas; `vendor/` has 9,800 lines.

## Where the results of the note are proved

All declarations are in the namespace `DBN`; Table 1 of the note lists the files.

| Result in the note | Lean declaration | File |
|---|---|---|
| Theorem 1.1(a) | [`riemannHypothesis_iff`](Dbn/PartA.lean#L161) | `PartA` |
| Theorem 1.1(b) | [`newman_conjecture_infinite`](Dbn/PartB.lean#L224), [`newman_conjecture`](Dbn/PartB.lean#L233) | `PartB` |
| Theorem 1.1(c) | [`onlyRealZeros_H_iff`](Dbn/MainTheorem.lean#L34), [`deBruijnNewmanConstant_eq_zero`](Dbn/MainTheorem.lean#L44) | `MainTheorem` |
| Section 2: the series and the integral in the definitions converge | [`summable_Φ_series`](Dbn/Basic.lean#L99), [`integrableOn_H_integrand`](Dbn/PhiDecay.lean#L206) | `Basic`, `PhiDecay` |
| Riemann's identity (1.2) | [`H_zero_eq_xi`](Dbn/PartA.lean#L42) | `PartA` (proof in `Riemann`, `KernelIBP`, `RiemannMellin`) |
| RH ⟺ H₀ has only real zeros | [`riemannHypothesis_iff_onlyRealZeros_H_zero`](Dbn/PartA.lean#L156) | `PartA` (with `Xi`) |
| Identity (3.1) | [`cosT_add_mul_sq`](Dbn/Kernel.lean#L211) | `Kernel` |
| Hurwitz's theorem | [`onlyRealZeros_of_tendstoLocallyUniformly`](Dbn/Hurwitz.lean#L41) | `Hurwitz` |
| Laguerre's theorem | [`onlyRealZeros_sub_smul_derivative_two`](Dbn/Laguerre.lean#L144) | `Laguerre` |
| Hadamard factorization in genus zero | [`hadamard_genus_zero`](Dbn/PartA.lean#L66) | `PartA` (proof in `Hadamard`, with `vendor/`) |
| RH implies that H_t has only real zeros for t ≥ 0 | [`onlyRealZeros_H_of_riemannHypothesis`](Dbn/PartA.lean#L90) | `PartA` (with `EvenSqrt`, `Growth`, `DeBruijn`) |
| Proposition 4.1 | [`integral_xi_gauss`](Dbn/XiGauss.lean#L153) | `XiGauss` |
| Proposition 4.2 | [`dobner_main`](Dbn/PartB.lean#L38) | `PartB` (proof in `DobnerAux`, `Dobner`) |
| Lemma 4.3 | [`exists_Ft_eq_zero`](Dbn/PartB.lean#L68) | `PartB` (proof in `FtZero`) |
| Lemma 4.4 | [`bohr_shift'`](Dbn/Bohr.lean#L113) | `Bohr` |
| Theorem 4.5 | [`exists_zero_Ξ_re_gt`](Dbn/PartB.lean#L125), [`exists_zero_H_im_lt`](Dbn/PartB.lean#L217), [`newman_conjecture_infinite`](Dbn/PartB.lean#L224) | `PartB` |

The results that the note lists as possible contributions to Mathlib are
[`digamma_eq_dgS`](Dbn/Digamma.lean#L308) (the series of the digamma function on the slit plane),
[`norm_Gamma_one_add_sq`](Dbn/DobnerAux.lean#L137) (|Γ(1 + it)|² = πt/sinh(πt)),
[`eq_mul_exp_segInt`](Dbn/DobnerAux.lean#L35) (f(z) = f(s) exp ∫ₛᶻ f′/f for zero-free holomorphic
functions on convex open sets), [`onlyRealZeros_sub_smul_derivative_two`](Dbn/Laguerre.lean#L144)
(Laguerre), and [`onlyRealZeros_of_tendstoLocallyUniformly`](Dbn/Hurwitz.lean#L41) (Hurwitz).

## Note

The accompanying note, "The de Bruijn–Newman constant in Lean" (`debruijn-newman-lean-note.pdf`,
version 1.2.0), describes the definitions, the statements, the proofs, and the formalization. It
is published on Zenodo together with this code,
[doi:10.5281/zenodo.24877802](https://doi.org/10.5281/zenodo.24877802) (this DOI resolves to the
latest version); its LaTeX source is `paper/debruijn-newman-lean-note.tex` (compile with
pdfLaTeX).

## Use of AI tools

The author used Claude (Anthropic), a generative AI system, as a tool in this work: to write and
debug the Lean code, to port it to Lean 4.36.0, and to draft and revise the accompanying note,
under the author's direction. In accordance with the position of the Committee on Publication
Ethics (COPE) on authorship and AI tools, the AI system is not an author. The author proposed and
directed the project and is solely responsible for its content. The correctness of the results
does not depend on the tool that produced the code: every proof is checked by the Lean kernel,
and `Verify.lean` displays the definitions and statements so that they can be compared with the
literature. The note has not been peer reviewed.

## Versions

- 1.2.0 (December 2026): part (b) of the main theorem is strengthened. `newman_conjecture_infinite`
  states that, for t < 0, H_t has infinitely many nonreal zeros. It follows from
  `exists_zero_Ξ_re_gt` (Ξ_κ has zeros with real part larger than any given M; this generalizes
  the last step of the proof of `exists_zero_Ξ_off_line`, which is kept as a corollary) through
  `exists_zero_H_im_lt`, and `newman_conjecture` is now derived from it. The theorems
  `summable_Φ_series` and `integrableOn_H_integrand` state, with the expressions of
  `Dbn/Defs.lean`, that the series defining Φ converges and that the integrand of H is integrable.
  `Verify.lean` prints these three theorems and their axioms; the rest of its output is unchanged,
  and the continuous integration now checks the axioms of all seven theorems. The definitions and
  the statements of the other theorems are unchanged. Changes suggested by the automated review
  of the partial import into Lean Pool ([PR #1229](https://github.com/LeanPool/lean-pool/pull/1229)):
  Hurwitz's theorem (`onlyRealZeros_of_tendstoLocallyUniformly`) and
  `IsRealRootedLimit.onlyRealZeros` now assume that the limit is not identically zero, instead of
  `f 0 ≠ 0`. `hasDerivAt_kernel` no longer assumes that `g` and `g'` are continuous, and
  `tendstoLocallyUniformly_cosT` no longer assumes the bound on the limit kernel; these follow
  from the other hypotheses. `tendstoLocallyUniformly_cosT` moved to `Kernel`. One lemma gives the
  comparison of exponentials used in the bounds for Φ and for q, and one lemma, with the
  coefficient of u² as a parameter, gives the admissibility of the kernels. `IsRealRootedLimit`
  moved to the new file `Dbn/RealRootedLimit.lean`, so that `Growth` no longer imports
  `DeBruijn`, and unused imports were removed from `EvenSqrt` and `Kernel`. `Dbn/Defs.lean` is
  unchanged: it still writes the definitions out in full, and lemmas proved by `rfl` tie them to
  the forms used in the proofs. The combination in `extras/unconditional/` was compiled again with
  this version, with the same output. The note was updated: part (b) of Theorem 1.1 and
  Theorem 4.5, the names of the two new theorems in Section 2, an intermediate step in Region I of
  the proof of Proposition 4.2, the sum of Section 3 renamed θ₀ (ψ is the digamma function in
  Section 4), Hurwitz's theorem as now stated in the code, Table 1, and the data availability
  statement.
- 1.1.0 (December 2026): port to Lean 4.36.0 and Mathlib v4.36.0 and to the module system. The
  vendored PNT+ files are now the upstream files, which target these versions, with the changes
  listed in `vendor/README.md`. In `Dbn/`, the proofs were adapted to the new versions (mostly
  `congr N` → `congr! N`), one step of `err_pointwise` became the lemma `eventually_err_small`,
  the `set_option` lines were removed, and each file imports only the Mathlib modules it needs.
  The definitions, the statements of the four theorems, and their axioms are unchanged:
  `Verify.lean` prints the same output under versions 1.0.1 and 1.1.0. The combination with the
  Lean Pool proof of the Riemann hypothesis was compiled (`extras/unconditional/`). This README
  now shows the definitions and statements in Lean and the declarations that prove the results of
  the note, and the continuous integration also runs `Verify.lean` and checks the axioms. The
  note was updated to describe this version.
- 1.0.1 (December 2026): the note and this README cite the earlier formalization described under
  "Related work". The Lean files are unchanged.
- 1.0.0 (December 5, 2026): first release.

## License

Apache License 2.0 (see `LICENSE`). The files in `vendor/` are the work of the
PrimeNumberTheoremAnd contributors and are distributed under the same license.

## How to cite

See `CITATION.cff`. The Zenodo record of all versions is
[doi:10.5281/zenodo.24877802](https://doi.org/10.5281/zenodo.24877802).

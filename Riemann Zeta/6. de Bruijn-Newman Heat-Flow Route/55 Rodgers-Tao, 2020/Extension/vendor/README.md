# Third-party code: a subset of PrimeNumberTheoremAnd (PNT+)

Source: https://github.com/AlexKontorovich/PrimeNumberTheoremAnd, commit
e9906138410f8f76ca66b9bc252d0993f3ee348c (November 24, 2026). License: Apache 2.0
(`LICENSE-PNT`).

The directory contains only the 35 files in the import closure of
`PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order`: Matteo Cipollina's
Hadamard factorization of entire functions of finite order and its prerequisites. The files
were read in full before they were compiled; they contain no `#eval`, `run_cmd`, `IO`,
`macro`/`elab`/`syntax`, `set_option`, or `sorry`.

Upstream uses Lean 4.36.0 and Mathlib v4.36.0, like the rest of this project, so the files are
compiled as they are, except for the changes listed below. The changes make the files pass
Mathlib's linters (`lake exe runLinter`, `lake exe lint-style`) and the code checks of Lean Pool
(a copyright header in every file, proofs of at most 200 lines, no `nolint`). Apart from the
two renamed definitions, no upstream statement was changed; two long proofs were split, and the
two new lemmas are listed below.

## Changes

- Two definitions renamed in lowerCamelCase, as required by Mathlib's `defsWithUnderscore`
  linter: `divisorZeroIndex₀_val` → `divisorZeroIndex₀Val` (defined in `DivisorIndex.lean`) and
  `divisorZeroIndex₀_fiberFinset` → `divisorZeroIndex₀FiberFinset` (defined in
  `DivisorFiber.lean`).
  The uses were renamed in all 14 files where they occur. The lemmas whose names contain these
  names (for example `divisorZeroIndex₀_val_ne_zero`) keep their names.
- `CanonicalProduct.lean`: the attribute `@[simp]` was removed from
  `canonicalProduct_apply_eq_zero`, which the `simpNF` linter rejects (its left-hand side is
  rewritten by `canonicalProduct_def`).
- `CartanBound.lean`: one line longer than 100 characters was wrapped.
- `CartanMajorantBound.lean`: the proof of `cartan_sum_majorant_le` (236 lines) now uses a new
  lemma, `cartan_majorant_combine`, for its final inequality; the proof has 191 lines.
- `ExpPoly.lean`: the step of `zero_free_polynomial_growth_is_exp_poly` (344 lines) showing that
  the derivatives of order greater than `n` of the exponent vanish at `0` is now a separate
  lemma, `iteratedDeriv_eq_zero_of_re_le_mul_one_add_pow` (196 lines). Inside it, two pairs of
  consecutive `have`s were each merged into one, one `simp` call was replaced by `ring`, and a
  space before a semicolon was removed (`lake exe lint-style`).
- `Norm.lean`, `AbsMax.lean`, `BorelCaratheodory.lean`: upstream, these files have no copyright
  header. A header was added, "Copyright (c) 2026 Matteo Cipollina", naming the author who
  created the files according to the upstream history (commit `ecbab15`, June 7, 2026, "prereqs
  for Hadamard factorization part1"; `BorelCaratheodory.lean` was later edited by `ajirving`).

## Relation to Tau Ceti

Tau Ceti now contains `TauCeti.finite_order_hadamard` (module
`TauCeti.Analysis.Complex.Hadamard.FiniteOrder`), adapted from the same PNT+ files. That module
is not in Tau Ceti commit `aa3cfad1`, the one pinned by Lean Pool when this version was
prepared (December 6, 2026). With a later Tau Ceti, this directory could be replaced by that
theorem; the two uses are in `Dbn/Hadamard.lean` and `Dbn/FtZero.lean`.

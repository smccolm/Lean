# Λ = 0 without hypotheses

The main theorems of this library assume Mathlib's `RiemannHypothesis`. Lean Pool contains a proof
of that statement: its project `generalized-riemann-hypothesis`, a port of the compact edition of
Alpöge's proof released by L. Sernau. The file `Unconditional.lean` in this folder combines the
two:

- `DBN.deBruijnNewmanConstant_eq_zero_unconditional : DBN.deBruijnNewmanConstant = 0`
- `DBN.onlyRealZeros_H_iff_unconditional (t : ℝ) : DBN.OnlyRealZeros (DBN.H t) ↔ 0 ≤ t`

Each is a one-line proof from `GRH.riemannHypothesis`.

## Reproducing the check

From the root of this repository:

1. Copy the file `LeanPool/GeneralizedRiemannHypothesis.lean` and the folder
   `LeanPool/GeneralizedRiemannHypothesis/` (801 files) from https://github.com/LeanPool/lean-pool,
   commit `8ba47778d833e03e269be15cd11a5137bc8dd69f`, into a new folder `grh/`, so that
   `grh/LeanPool/GeneralizedRiemannHypothesis.lean` exists. With git:

   ```
   git clone --filter=blob:none --no-checkout https://github.com/LeanPool/lean-pool grh-src
   git -C grh-src sparse-checkout set --no-cone '/LeanPool/GeneralizedRiemannHypothesis/' \
     '/LeanPool/GeneralizedRiemannHypothesis.lean'
   git -C grh-src checkout 8ba47778d833e03e269be15cd11a5137bc8dd69f
   mkdir grh && cp -r grh-src/LeanPool grh/
   ```

2. Copy `Unconditional.lean` and `CheckUnconditional.lean` from this folder to the root.
3. Append the contents of `lakefile-additions.toml` to `lakefile.toml`.
4. Run

   ```
   lake exe cache get
   lake build Unconditional
   lake env lean CheckUnconditional.lean
   ```

The last command prints the statements and the axioms of the two theorems and of
`GRH.riemannHypothesis`. On December 6, 2026, with version 1.1.0 of this repository, the build
took about three and a half hours on a Linux machine with two cores, and all three depended only
on `propext`, `Classical.choice`, and `Quot.sound`; the output is in `output.txt`. On December 7,
2026, the check was repeated with version 1.2.0, reusing the compiled files of the Lean Pool
project; the output was the same.

Alpöge's original library (about 17 million lines of Lean, on Mathlib commit `0df444a3`) was not
compiled here.

# Hardy and Bombieri–Lagarias proof replay

The patch applies to ArtiFish26’s Lean 4.32.2 source at `e9b20c778b19b5bba2e9a8e14a9bb4ca0afad850`. The original mathematical statements and pinned dependencies are preserved. The roadmap changes simplify proof tactics and express proposition-valued proofs as theorems. The upstream Apache license accompanies the patch.

1. From the roadmap’s External proof sources directory, run `python restore.py hardy <download-directory>` and extract the verified archive into a new directory.
2. From that extracted package, run `git apply --check <path-to-strict-proof.patch>` followed by `git apply <path-to-strict-proof.patch>`.
3. Run `lake exe cache get` with the package’s own toolchain. Run `python <path-to-roadmap-check.py> hardy .`. The checker builds both target modules, checks their exported axioms and rejects diagnostics.

The first theorem proves infinitude of the set of nontrivial critical-line zeros of the Riemann zeta function. The second specializes the Bombieri–Lagarias criterion to the full zeta Li coefficients and proves its equivalence with Mathlib’s RH proposition. The general zero-multiset criterion has other applications outside this check.

# Verification evidence

`scripts/verify_release.ps1` is the canonical verifier for the frozen
Guth--Maynard foundation. It produces a complete log and a JSON manifest tied
to the tested Git commit, verifier hash, contract version, toolchain, and
dependency revisions.

Local development runs write ignored evidence under `logs/`. The accepted
internal freeze evidence is a release-mode run from a clean checkout of exact
commit `2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be`, published as annotated tag
`gm-foundation-freeze-v1.0.1`. This directory stores the contract-version
identifier and reproduction instructions, not a self-referential manifest that
would alter the commit it claims to describe.

The fixed paper editions, theorem-display conventions, classical citations,
ANTEDB snapshot, dependency revisions, and the boundary between internal
verification and external review are recorded in [`SOURCE_FREEZE.md`](SOURCE_FREEZE.md).

Run locally from the project directory:

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_release.ps1
```

For a release candidate, the tree must be clean:

```powershell
powershell -NoProfile -ExecutionPolicy Bypass -File scripts/verify_release.ps1 -Mode release
```

Release mode must be run from a clean checkout of the exact candidate commit.
It classifies every non-root `9. Zero Density, Large Values and Prime Transfer/71 Guth-Maynard, 2026/**/*.lean` file mechanically as root-graph or
explicit regression coverage, treats `RiemannZeta.lean` as the seeded package root, scans the full Lean tree for prohibited proof
shortcuts, builds the root, checks the five exact publication contracts, runs
both retained regressions, executes the exhaustive dependency audit, and runs
all project linters. Any Lean warning, tactic suggestion, linter finding,
unclassified file, failed output gate, or nonzero stage fails the run.

## Declaration coverage

Batteries selects declarations by their Lean module prefix. The foundation root
`RiemannZeta.lean` contains only imports. `Lint.lean` runs the full default set on
the eight prefixes found in its import graph. The Lean 4.30.0 baseline is 9,402
declarations plus 7,925 generated declarations, with 16 linters per prefix.

The verifier checks the observed prefixes against the root graph and the
per-prefix minimum counts in [lint_coverage.ps1](../scripts/lint_coverage.ps1).
It fails on missing or duplicate reports, a drop below a declaration minimum,
a reduced linter count or a skipped slow check. The JSON manifest records the
counts and coverage failures under `lintCoverage`. When adding a new module
prefix, update both the Lean checks and the coverage contract.

Run the coverage regression tests from the project directory with
`powershell -NoProfile -ExecutionPolicy Bypass -File verification/test_lint_coverage.ps1`.

The former hosted workflow was retired during repository consolidation after
historical runs `33258211182` and `33278864901` ended with external exit `143`
before artifact upload. No hosted PASS or artifact is claimed. Local execution
of the canonical verifier is the maintained authority for the internal
foundation freeze and map-organized follow-on work.

## Node 86

The separate Lean 4.36.0 abelian ERH project passed its Windows launcher with zero warnings. The default build includes the unconditional theorem, and local independent kernels replay the reduction, analytic inputs and exact Dirichlet GRH dependency. [Verification record](../7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/Verification/Report.md) · [Windows instructions](../7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/README.md)

## Nodes 60 and 67

Both local builds passed on 7 December 2026 with Lean 4.36.0. Node 60 compiled 12 modules and its audit covered 1,165 declarations. Node 67 compiled 11 modules and its audit covered 891 declarations. Both reported only the three standard Lean axioms. Each record gives the source revision, module coverage, named theorem checks and package axiom audit. [Node 60 verification](../4.%20Equivalent%20Criteria%20and%20Functional-Analytic%20Reformulations/60%20Conrey,%202024/Verification/Report.md) · [Node 67 verification](../5.%20Critical%20Line,%20Mollifiers%20and%20Proportions/67%20Conrey%20et%20al.,%202025/Verification/Report.md)

# Node 86 local verification

**PASS.** The Windows launcher completed run `20261202T091437Z-60d6d5be` on this PC with exit code 0. Its proof and verification stages took 68.5 minutes. Lean 4.36.0 compiled the unconditional theorem, its continuation witness and its quadratic specialization. The production build and verification gates emitted zero Lean warnings. The proof audit found no `sorryAx` or project axioms. [Run receipt](Local/result.json) · [Full session transcript](Local/session.txt)

## The theorem

For every finite abelian number field over ℚ, each zero of its continued Dedekind zeta function with 0 < Re(s) < 1 has Re(s) = ½. The endpoint obtains Dirichlet GRH, Kronecker–Weber and the continuation properties from the pinned community proof. The concrete test proves that the fourth cyclotomic field has degree two and applies this same unconditional theorem. Lean also checks that deleting the abelian hypothesis or substituting ⅓ for ½ fails. [Default endpoint](../Proof/Node86/Endpoint.lean)

## Default build and proof integrity

| Check | Local result |
| --- | --- |
| Default Lake target | Exit 0 with 317,074 Lake jobs. The two complete declaration-linter gates passed. [Build and linter output](Local/default-build.txt) |
| Transitive axioms | Audited 78 theorems, including generated theorems, across all production proof modules. Each of the six public unconditional declarations used exactly `propext`, `Classical.choice` and `Quot.sound`. Every other theorem used a subset of these. [Declaration-by-declaration output](Local/default-build.txt) |
| Source checks | Scanned 9 production files, 149,395 imported community RH source files, 7 imported Artin source files and 0 imported Erdos985 source files for prohibited proof tokens. The separate upstream comparator template is outside the production import graph. [Receipt](Local/result.json) · [Exact imported module names, compressed](Local/production-imports.txt.gz) |
| Dependency identity | Checked all 12 locked package entries, their actual Lean search directories and all 14 original release files. The patched Artin files must have the committed post-patch hashes. [Dependency log](Local/dependencies.txt) · [Original file inventory](../Sources/source-files.json) |
| Independent reduction replay | con-ron accepted 85,656 declarations. The export contains both named reductions and exactly the standard three axioms. [Kernel](Local/reduction-kernel.txt) · [Axioms and targets](Local/reduction-axioms.txt) |
| Independent analytic replay | con-ron accepted 110,242 declarations for Kronecker–Weber and the continuation properties. [Kernel](Local/analytic-kernel.txt) · [Axioms and targets](Local/analytic-axioms.txt) |
| Corruption test | Substituting a theorem’s type for its proof made the checker exit 1 with a type mismatch at the named cyclotomic theorem. The launcher requires this rejection. [Mutation](Local/mutation.txt) · [Rejection](Local/tamper.txt) |
| Full independent replay | con-leche accepted 1,483,228 declarations from the actual compiled proof graph. The targets were every audited node theorem plus `LFunction_eq_zero_re`. They include proofs of exact equality with the independent Dirichlet specification and of the specification itself. [Full-kernel transcript](Local/full-kernel.txt) · [Target list](Local/result.json) · [Independent statement](../Proof/Node86/DirichletSpecification.lean) |
| Wrong-type GRH control | The checker rejected a namesake declaration with an unrelated type, as required. [Rejection transcript](Local/wrong-grh-type.txt) |

## Reproduction and provenance

Double-click [run_node86.bat](../run_node86.bat), or run `cmd /c run_node86.bat --no-pause` from the node. Each run creates a fresh node build directory in the local Docker volume, checks the physical package paths and runs both kernels. The first setup can restore compiled community and Mathlib imports from their pinned build caches. con-leche reads the proof bodies from those compiled modules and independently checks their dependencies on this PC. [Instructions](../README.md) · [Verifier](verify.py)

The run used Lean commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9` and community revision `507a75d91d131d627b380df4e32f6e9fb21dd067`. The full checker executable SHA-256 was `588c0b86a3cb5e9fbee489ec1d609435599d82b155df1bb4f5e6886d43e3a12e`, identical before and after applying the one-line checker-proof annotation. The two smaller proof exports have SHA-256 receipts. [Checker annotation](con-leche.patch) · [Before and after hashes](Local/checker-binary.json) · [Exact run metadata](Local/result.json)

The repository’s separate Lean 4.30 foundation regression also returned exit 0 with zero warnings. The checked working tree contained local changes. [Foundation receipt](Local/foundation-regression.json) · [Previous node 86 run and original diagnostics](Previous-run.md)

The Windows launcher restored WSL’s mapping limit to 262,144, removed its temporary swap file and stopped the dedicated proof container. [Host verification](Local/windows-host.json)

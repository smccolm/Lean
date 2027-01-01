# Node 91 verification · 1 January 2027

**PASS** · The empty-directory rebuild and the installed Windows runner checked the same 13,810-module Lean project. Both completed with zero Lean warnings, errors, tactic suggestions and linter findings. The installed runner additionally replayed the import closure with a fresh Lean kernel environment.

## Evidence

| Run | What was checked |
| --- | --- |
| [Linux rebuild](Rebuild.txt) | `bash verify.sh --local` with no project build artifacts. Lake compiled all 13,809 upstream modules and the local Riemann wrapper with `warningAsError = true`. |
| [Installed runner](Node91.txt) | `cmd /c run_node91.bat --no-pause` hashed the Windows checkout, matched the offline copy, repeated the audit and ran `leanchecker --fresh --verbose OAI.Riemann91`. |
| [Comparison](Comparison.txt) | The audit transcripts, imported module lists and decompressed axiom ledgers matched byte for byte. |
| Foundation | `cmd /c run_lake_build.bat --no-pause` in the Riemann Zeta root passed on Lean 4.30.0. This independent repository check includes the tree-wide integrity scans. Local log `logs/foundation_freeze_20270101_073646.log`. |

Both node 91 runs used [Lean 4.34.1](version.txt) and existing offline builds of the [nine dependencies](dependencies.txt). Their Git revisions matched the [pinned Lake manifest](../Proof/lake-manifest.json). Fresh replay uses the same Lean kernel implementation in a new environment.

## Proof coverage

- [Audit.lean](../Proof/Audit.lean) checks the quantified result for all real ordinates and the full divisor for the same witness. It separately checks the eigenspace action, order transport and the expanded statement of Mathlib's RH.
- The [transcript](audit.txt) reports seven named axiom checks and 29 direct references in proof terms. These include construction of a valid base and tower, the spectral package, the trivial-character divisor and the transfer to Riemann zeta.
- The [module list](modules.txt) matches the [source manifest](../Proof/SHA256SUMS) exactly. The [axiom ledger](axioms.tsv.gz) covers 320,295 constants, including generated declarations and 209,566 theorem constants. The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. Audit commands are checked separately in the driver.
- The 15 environment linters reported zero findings on 206,741 declarations plus 110,108 automatically generated declarations. The [totals](totals.json) record the counts, modules with no constants and source comparison.

## Provenance

The original 1,674,274 lines were verified against the [pinned Git blob IDs](Upstream.txt). The [patch](Changes.patch.gz) changes 6,111 upstream files and leaves 7,698 byte-identical. Applying it in reverse to a copy with LF line endings recovered all [13,809 original hashes](Original.sha256). The patch excludes the local wrapper, audit and build configuration. See the [change notes](../Proof/CHANGES.md) and [packaging manifest](../Proof/LocalFiles.sha256).

These checks establish the stated formal results in this Lean environment. They do not establish priority, independent peer review or the broader claims of Paper VII.

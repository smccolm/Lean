# Node 89 verification · 30 December 2026

**PASS** · The installed Windows runner and a separate Linux build from an empty project build directory checked the same 649-module selection, including all five named results. Neither run emitted a Lean warning or error. Both used existing, pinned dependency builds. Fresh replay checked the imported dependencies in the same Lean kernel implementation.

## Reproducing the checks

| Command | Evidence |
| --- | --- |
| `cmd /c run_node89.bat --no-pause` in node 89 | [Installed verification and fresh replay](Node89.txt) |
| `bash verify.sh --local` in an empty project build with only the offline dependencies available | [Full compilation of all 649 modules](Rebuild.txt) |
| `cmd /c run_lake_build.bat --no-pause` in the Riemann Zeta root | Passed the separate foundation verifier and its tree-wide integrity scans. Local log `logs/foundation_freeze_20261230_133625.log`. |

The [toolchain](version.txt) is Lean 4.34.1 for Linux. The nine [offline Git revisions](dependencies.txt) matched the [manifest](../Proof/lake-manifest.json). The two builds produced identical audit transcripts, module lists and axiom ledgers.

The main foundation retains Lean 4.30.0. Its former `#lint in RiemannZeta` step selected zero declarations. A [supplemental run](FoundationLint.txt) selected each of the eight substantive module prefixes directly. The updated [foundation verifier](../../../verification/README.md) checks these prefixes on every run. All 16 linters passed over 9,402 declarations plus 7,925 generated ones. Node 89 has its own nonempty lint check.

## Statement and proof checks

[Audit.lean](../Proof/Audit.lean) imports [the public root](../Proof/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean). It elaborates the five named statements, expands the formulas with their quantifiers and checks both idelic conclusions as well as the primitive, completed and strip projections. After removing documentation, the root, the two files defining these statements and the three assembly files listed in [totals.json](totals.json) match the source text.

The [audit transcript](audit.txt) records 20 direct proof-term dependencies. `Join.weilBound` consumes `Theta.weilBound`. The ordinary RH result applies the rational case through `WeilBound.zeta`. The Hecke result consumes the all-field bound. The idelic proof also uses the character comparison. The critical-line proof uses the Hecke result and its critical-line implication. The prime ideal estimate invokes the Hecke prime-sum theorem with the derived Hecke hypothesis. These checks concern the five precise formal conclusions in [the node overview](../README.md).

Every endpoint printed exactly `propext`, `Classical.choice` and `Quot.sound`. The audit rejects any other axiom dependency, including in auxiliary declarations. The [compressed ledger](axioms.tsv.gz) gives module, declaration and axiom list in tab-separated columns. It has 29,899 module–declaration pairs, including 21,876 theorem entries. The 29,727 distinct names include 114 generated equation or simplifier names shared across modules. Every shared name has a consistent axiom list. [Classes.Main](../Proof/GaussianModel/Foundations/Classes/Main.lean) contains only imports. It appears in the [649-module list](modules.txt) and contributes no declarations to the ledger.

## Source integrity and lint

The original selection had 89,110 lines. Of its 649 files, 539 changed and 110 remained byte-identical. The [reverse patch](Changes.patch.gz) was checked against [all original hashes](Original.sha256). The verifier checks the [edited hashes](../Proof/SHA256SUMS), [packaging hashes](../Proof/LocalFiles.sha256), source paths and exact imported modules.

The first build of the upstream files with diagnostics enabled emitted 437 warnings. The repaired package has `warningAsError = true` and no linter suppressions. The 15 default environment linters reported zero findings. Counts include generated declarations as reported by Lean. [Change notes](../Proof/CHANGES.md) describe the supporting interface changes.

The fresh run used `leanchecker --fresh --verbose GaussianModel.Foundations.RiemannHypothesisAndCodes`. It checks the formal terms and imported constants. Authorship, priority and any broader automorphic claim remain outside this result.

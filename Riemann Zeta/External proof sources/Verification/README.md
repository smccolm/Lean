# Reproducing the local checks

Each Lean source has an independent toolchain and Lake manifest. Use the revision in the [source lock](../Sources.json) and run commands from the root of the indicated package. The complete original archive is available through [restore.py](../restore.py). To replay a supported scope, run `python check.py <source-id> <unpacked-package-directory>` from the parent of this folder. The [replay script](../check.py) tests the expected output and returns a failing exit status on diagnostics. Numerical replays use Linux and the dependencies specified by each upstream project.

| Source | Local command | Checked output |
|---|---|---|
| De Bruijn–Newman | `lake --no-cache build`, then `lake env lean Verify.lean` | [Theorem statements and axioms](dbn-audit.log) |
| De Bruijn–Newman, full built library | From the same package, run `lake env lean <path-to-dbn-audit-all.lean>` | [Audit source](dbn-audit-all.lean) and [result](dbn-audit-all.log) |
| Node 55 with the roadmap’s RH theorem | From node 55, run `python check_heat.py <built-RH-checkout>`. Use the [pinned RH checkout](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067) and the local Extension package. | [Theorems on Λ and the real-zero times](heat-flow-consequence.txt) |
| Goldston–Trudgian–Turnage-Butterbaugh | `lake build`, then `lake exe axioms --root Papers` | [Build and axiom receipt](gaps.txt) |
| Jonnadula–Keating–Mezzadri | Same commands, from the arXiv 2106.11743 companion | [Build and axiom receipt](moments.txt) |
| Tan | Same commands, from the arXiv 2411.01385 companion | [Build and axiom receipt](tan.txt) |
| Logarithmic zero-free region | `lake build`, then `lake env lean Audit.lean` | [Checked logarithmic strip and axioms](region.txt) |
| Lamzouri | `lake build Solution`, then inspect the two proportions and the pair-correlation formula | [Named endpoint axioms](lamzouri.txt) |
| Historical counting and proportions | From node 79’s Proof package, run `lake build CriticalLineProportions`, then `lake env lean -DwarningAsError=true CriticalLineAudit.lean`. | [Actual zero-count definitions, limit inferior, linear lower bound and six historical thresholds](lamzouri-roadmap.txt) |
| Li’s criterion | `lake build Solution`, then inspect the equivalence and the symmetrized zero sum | [Named endpoint axioms](li.txt) |
| Dubon good-prime identity | From node 83’s existing Extension, run `lake env lean ../DubonGoodPrime.lean` | The original form supplies the recurrence for all Fourier indices. [Installed-file replay](dubon-good-prime.txt) |
| Varlamov | With python-flint 0.8.0, run `python verify.py` in the upstream root | [Seven finite bands and their Arb enclosures](varlamov-numerical.json) |
| Spectral triples | Run `src/replica_zst_80.py` from a temporary directory and compare the emitted JSON by zero index and parameter | [All 100 numerical comparisons](spectral.json) |
| Speiser | With SpeiserCompute.Core compiled, run Lean on node 06’s SpeiserBoxes.lean | [Two positive-area rectangles, each with no axioms](speiser-boxes.txt) |
| Speiser, derivative nonvanishing | From node 06’s Verified rectangles package, run `lake build` and `lake env lean SpeiserRectangles.lean`. The package treats warnings as errors. | [Analytic conclusions after tactic cleanup](speiser-clean.txt) and [full upstream theorem’s two extra axioms](speiser-upstream.txt) |
| Murphy | From node 55’s Companions/Murphy package, run `lake build` and `lake env lean Audit.lean`. | [Tagged materialization](murphy-source.txt) and [strict proof replay](murphy-installed.txt) |
| Hyperelliptic point counts | Restore the curves source and run `python check.py curves <package>`. With a shallow dependency checkout, ProofWidgets requires its v0.0.82 tag at commit 2aaad968. | [Proof scope and endpoint](curves-build.json) |
| Turing | Extract the complete source archive in node 14, run `lake exe cache get`, then `python check.py turing <package>` from the survey folder. | [Both theorems at height 10,011](turing-build.json) |
| Hardy and Bombieri–Lagarias | From node 04’s Verified proof patch, follow the fresh-extraction instructions and run the `hardy` scope. | [Patch application, fresh build and both endpoint audits](hardy-release.txt) |

The canonical roadmap verifier at commit `2a6f96fb101b794647613c44295d96a4ec85c335` passed before and after installation. It completed the 8,857-job production build, exact publication contract, regression, all 14,290 discovered nonprivate theorem axiom checks, and the declaration lint gate. Each companion above is independently scoped outside that production target. [Installed-checkout verifier receipt](foundation-verification.json)

The large RH import for the node 55 consequence exceeded the default WSL mapping limit of 262,144. The successful run used the temporary 2,097,152 setting from the existing node 86 verification procedure. Both projects use Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and Lean 4.36.0.

Run `python scan_sources.py` from the External proof sources folder to verify all delivered loose Lean files against their LF-normalized source digests and repeat the scan for proof placeholders, postulates, linter suppression and native or unsafe proof shortcuts. The original study archives have their own individual assessments above. [Source paths and digests](lean-source-scan.json)

### December 7 Feng submissions

The distinct-zero and simple-zero submissions are different revisions of the same repository. The restore IDs are `feng` and `feng-simple`. Each archive contains `submission.json`, its source, its upstream attestation and its verifier transcript. To reproduce the historical comparison, use the incumbent in the submission’s `previousRecordId`, the runtime manifest supplied with that revision, and the published compact worker. [Distinct-zero worker](https://github.com/josusanmartin/riemann/tree/6a19513b84ea62bcb7fe049661ee7bd21c6e6d24/boat/compact) · [Simple-zero worker](https://github.com/josusanmartin/riemann/tree/85ed5d312231149a692b3754bd0f354203fd5fc0/boat/compact)

Both submissions use a pinned proof of RH. The submitted bounds apply to dyadic and cumulative intervals with an arbitrary positive epsilon loss. Our local replay generates each trusted reference and candidate export, compares both SHA-256 values to the attestation, and runs the official statement comparator, nanoda and Lean kernel. Candidate-source diagnostics are recorded separately.

## Additional receipts

The following links give the commands, theorem names, and diagnostics retained for individual runs.

- Robin and Lagarias equivalences · [robin-build.json](robin-build.json) · [robin-strict.json](robin-strict.json) · [robin-target.json](robin-target.json)
- Lamzouri and the unconditional pair-correlation formula · [lamzouri-installed.txt](lamzouri-installed.txt) · [lamzouri-roadmap.txt](lamzouri-roadmap.txt) · [lamzouri.txt](lamzouri.txt)
- Ramanujan–Petersson for the original good primes · [dubon-good-prime.txt](dubon-good-prime.txt) · [ramanujan-build.json](ramanujan-build.json) · [ramanujan-strict.json](ramanujan-strict.json) · [ramanujan-target.json](ramanujan-target.json)
- Frobenius weights and the Weil conjectures · [weil-build.json](weil-build.json) · [weil-strict.json](weil-strict.json) · [weil-target.json](weil-target.json)
- Hyperelliptic curves over finite fields · [curves-build.json](curves-build.json)
- Alpöge–Furman and the explicit formula · [zeta23-build.json](zeta23-build.json) · [zeta23-strict.json](zeta23-strict.json) · [zeta23-target.json](zeta23-target.json)
- Heat flow for the Riemann ξ function · [dbn-audit-all.log](dbn-audit-all.log) · [dbn-audit.log](dbn-audit.log) · [heat-flow-consequence.txt](heat-flow-consequence.txt) · [heat-flow-replay.txt](heat-flow-replay.txt)
- Murphy’s independent Dobner-route formalization · [murphy-build.json](murphy-build.json) · [murphy-installed.txt](murphy-installed.txt) · [murphy-source.txt](murphy-source.txt)
- Critical-line infinitude and the Bombieri–Lagarias equivalence · [hardy-build.json](hardy-build.json) · [hardy-endpoints.txt](hardy-endpoints.txt) · [hardy-release.txt](hardy-release.txt)
- Li’s criterion · [li-installed.txt](li-installed.txt) · [li-warnings.txt](li-warnings.txt) · [li.txt](li.txt)
- Strong Báez-Duarte closure criterion · [duarte-build.json](duarte-build.json) · [duarte-strict.json](duarte-strict.json) · [duarte-target.json](duarte-target.json)
- Speiser’s forward implication · [speiser-boxes.txt](speiser-boxes.txt) · [speiser-clean.txt](speiser-clean.txt) · [speiser-nonvanishing.txt](speiser-nonvanishing.txt) · [speiser-upstream.txt](speiser-upstream.txt)
- Turing’s method and bounded-height certificates · [turing-build.json](turing-build.json)
- Feng mollifier and semidefinite certificates · [feng-distinct.json](feng-distinct.json) · [feng-simple.json](feng-simple.json)
- Logarithmic zero-free region · [region-installed.txt](region-installed.txt) · [region.txt](region.txt)
- Seven-band zero-free region certificate · [varlamov-focus-strict.json](varlamov-focus-strict.json) · [varlamov-numerical.json](varlamov-numerical.json)
- Montgomery–Odlyzko gap method · [gaps.txt](gaps.txt)
- Moments of characteristic polynomials · [moments-installed.txt](moments-installed.txt) · [moments.txt](moments.txt)
- Optimal cosine polynomials · [tan.txt](tan.txt)
- Independent numerical replication of zeta spectral triples · [spectral.json](spectral.json)
- December update on the exterior-zero comparison · [masullo-build.json](masullo-build.json) · [masullo-exterior-gap.json](masullo-exterior-gap.json)

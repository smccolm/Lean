# Local verification of node 86

**PASS for the unconditional abelian ERH theorem.** Lean 4.36.0 compiled the pinned original unconditional file and exited 0. All six public declarations reported exactly `propext`, `Classical.choice` and `Quot.sound`. The original file emitted no warnings. The default reduction build emitted 23 warning lines. [Original unconditional run](public-endpoint.txt) · [Unfiltered reduction build](abelian-build.txt)

**PASS for the strengthened endpoint audit.** The node verifier checked the hash of every source file, every locked package revision and the clean tracked dependency trees. Lean accepted an independently written version of the open-strip conclusion and a concrete analytic-continuation witness. Lean rejected applying the theorem to a field with the abelian assumption removed and rejected substituting ⅓ for ½. All eight audited declarations reported exactly the three standard axioms. [Complete verifier output](endpoint-audit.txt) · [Original auditor](verify-original.py.txt)

## The theorem checked

For every number field K with `IsAbelianGalois ℚ K`, the continued Dedekind zeta function has all its zeros in the open strip 0 < Re(s) < 1 on the line Re(s) = ½. The public proof applies the abelian reduction to the imported proofs of Dirichlet GRH and Kronecker–Weber. It separately identifies the Tate-thesis continuation as holomorphic off 1 and equal to the ideal-norm Dirichlet series to the right of 1. This gives an actual function satisfying the specification. [Public declarations](../Extension/Unconditional/AbelianERHUnconditional.lean) · [Expanded statement and witness](EndpointAudit.lean.txt)

## Source and statement integrity

- Verified the Git blob identities of all 14 files at abelian-erh commit `b0ef73ab394e7f831e14b5ed23bb09f5c61578f8`. An early Windows export converted line endings. The deposited files and SHA-256 inventory were regenerated directly from the Git objects. [File inventory](../Sources/source-files.json)
- The upstream tree ID is `5d2ebbd06508b9386b52387ce0b1e059ae7b3d86`. Its original file modes and blob IDs are recorded alongside the snapshot. [Git tree record](../Sources/upstream-tree.txt)
- Compared the two local ERH definitions with the pinned Formal Conjectures definitions and the Dirichlet GRH proposition with the community RH statement. All three matched after whitespace normalization. The Formal Conjectures file supplied a reference statement. Its placeholder theorem is outside this package’s imports. [Comparison receipt](statement-comparison.txt) · [Formal Conjectures source](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/Millennium/RiemannHypothesis.lean#L91-L111)
- Scanned all seven first-party Lean files for proof placeholders, new axioms, `unsafe`, `native_decide`, `implemented_by`, `run_tac` and related escapes. The scan found no matches. The dependency axiom reports and kernel tests below have a wider scope than this text scan. [Source scan](statement-comparison.txt)
- The manifest’s Artin repository URL returned HTTP 404. The author’s consolidated public repository supplied the exact commit `5263600d910226549b32ed2146871ace6112f79b` and tree `43ccb3d7d62082613ecc1ccd1268f5a229271324`. The node verifier applies the Git URL rewrite within its process and validates the locked revision and tracked files. [Historical Artin tree](https://github.com/senamakel/conjectures-lean/tree/5263600d910226549b32ed2146871ace6112f79b)

## Reduction and negative controls

| Check | Result |
| --- | --- |
| Default `lake build` | Exit 0, 18,277 jobs. This target stops at the deduction from Dirichlet GRH and Kronecker–Weber. [Build log](abelian-build.txt) |
| Lean kernel replay | Exit 0 for Statement, DirichletExp, the Artin von Mangoldt module, Factorisation, Cyclotomic and Subfield. [Replay log](reduction-replay.txt) |
| Independent Rust kernel, `con-ron --verified --jobs=6` | Exit 0. Accepted 85,657 declarations, with 84,351 deferred checks completed. Export contains both the abelian and cyclotomic reductions and their dependencies. [Kernel log](independent.txt) |
| Exported axiom declarations | A separate parser read the actual axiom records in that export. It found exactly `Classical.choice`, `Quot.sound` and `propext`. [Inventory](reduction-axioms.txt) · [Parser](export_axioms.py) |
| Deliberately corrupted export | Exit 1 as expected. Substituting a theorem’s type for its proof left the statement intact. The same checker rejected `AbelianERH.cyclotomicERH_of_GRH` for a type mismatch. [Rejection log](tamper.txt) · [Reproduce the mutation](corrupt_export.py) |
| Explicit nontrivial field | Lean proved that the fourth cyclotomic field has degree two over ℚ and instantiated the abelian ERH statement at this field. Its abelian and cyclotomic structures are proved locally. Both declarations have only the standard axioms. [Lean source](QuadraticField.lean.txt) · [Compiler output](quadratic.txt) |
| Warning-free reduction build | Failed. The log has 23 warning lines, including repeated module-system notices and deprecated `if_pos`/`if_neg` names in the pinned Artin dependency. [Unfiltered build log](abelian-build.txt) |

The reduction export SHA-256 is `a9cbc1ec97aa791bde7ee474d897d838552246083d83433271ac2f05131864b8`. The mutated export SHA-256 is `aa245535f621e4300fa8e133bb7c0c0f861dfc961b5ffbff604d2c427c1f475a`. The Linux Lean 4.36.0 release supplied `leanexport` (SHA-256 `8298d4412a1f8986b5dbfd1d9925211778d8d320fc47b72040c8fdfdd5b603d5`) and `con-ron` (SHA-256 `4e5616d94374cae37324dad2594f6230c2bb2297240249fc78ff508f3bc5acef`). [Reproduction commands](../README.md#reproduce-the-proof)

## Imported proof provenance

**Independent kernel PASS for the three imported analytic and algebraic declarations.** A second export contained `UpperTheory.V.CF.kwHom`, `GroundTheory.Global.differentiableOn_continuedDedekindZeta` and `GroundTheory.Global.continuedDedekindZeta_eq`, with all their proof dependencies. The Rust kernel accepted 110,242 declarations and completed 108,751 deferred checks. The export contains exactly the three standard axiom records. Its size is 1,107,269,642 bytes and its SHA-256 is `95093ccd023c4c2774a2ef699fc31611f03610aef56c5d227ea97b52a77c88c4`. The two export counts have overlapping dependencies. [Kernel output](analytic-inputs.txt) · [Axiom inventory](analytic-axioms.txt)

The independent kernel runs conducted here covered the reduction, Kronecker–Weber and the continuation. For the Dirichlet GRH input, this run used the pinned Lean 4.36.0 community cache. Its full proof closure was not independently replayed at that revision during this run. The original release has the separate independent verification described below.

The original upstream shell script completed both build steps on the first run with a restored cache, then its final Lean import exceeded WSL’s limit of 262,144 memory mappings per process. Repeating the original compiler invocation with a limit of 2,097,152 produced the six public reports above. The separate node verifier subsequently ran its complete build, revision and endpoint checks with the same limit. The large files live outside the repository in the local Docker volume `node86-erh-proof`. The container `node86-erh-verify` sees the abelian source at `/work/abelian` and the full pinned RH checkout at `/work/rh`.

After verification the VM limit was restored and read back as 262,144. The dedicated container was stopped with its source, cache and proof exports retained.

Andrew Sutherland’s independent verification of the original release reports a sandboxed rebuild, a byte-identical export and five successful challenge comparisons. Its fourth theorem is the Dirichlet zero-location proposition used here. [MIT verification record](https://math.mit.edu/~drew/grh/)

The Linux run used Lean 4.36.0 at `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. The community RH source revision was `507a75d91d131d627b380df4e32f6e9fb21dd067`, with `src` tree `0ba0b4d44fa26b97a376ec10889be6b553237103`. Its cache tool selected CI build `2e43e1406f4398c615e1e527eeb3334600726cc4` for matching build inputs and restored 149,395 modules. These are prebuilt imports. Node 84 separately records two independent local kernel checks of the original Lean 4.33.1 proof export. [Node 84 verification](../../84%20Alpoge,%202026/README.md#verification-record) · [Pinned community source](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067)

## Repository regression

The separate Guth–Maynard foundation verifier passed in development mode with Lean 4.30.0. Each of its six Lean stages exited 0 with zero warnings or linter failures. Its production build reported 8,857 jobs. The Windows batch launcher first stopped because its PowerShell process could not find `Get-FileHash`. The same canonical `scripts/verify_release.ps1 -Mode development` completed under PowerShell 7. [Regression receipt](foundation-regression.json)

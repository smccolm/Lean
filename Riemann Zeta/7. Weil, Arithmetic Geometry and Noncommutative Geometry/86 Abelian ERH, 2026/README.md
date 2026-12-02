# 86 · Unconditional ERH for abelian number fields

For every finite abelian extension of the rational numbers, every zero of the continued Dedekind zeta function in the open critical strip has real part ½. This includes every quadratic field and every cyclotomic field. Steven Enamakel formalized the deduction in Lean 4.36.0. The public theorem supplies all its mathematical inputs. [Unconditional theorem](Proof/Node86/Endpoint.lean) · [Verification record](Verification/Report.md)

The default Lake target imports the unconditional theorem and a concrete quadratic specialization. The verifier treats Lean warnings as failures and checks every theorem in the node’s production modules for transitive axiom dependencies. [Local verification report](Verification/Report.md)

## Place on the roadmap

Node 84 supplies GRH for all Dirichlet characters. Kronecker–Weber embeds an abelian number field in a cyclotomic field. For the embedded subfield, the proof factors the Dedekind zeta function into Dirichlet L-functions multiplied by a nonvanishing exponential accounting for primes dividing the modulus. The identity theorem extends the factorization into the open strip. Every zero there therefore comes from a Dirichlet factor, where node 84 applies. The proof builds an actual continuation agreeing with the ideal-norm series for real part greater than one. [Node 84](../84%20Alpoge,%202026/README.md) · [Factorization](Extension/AbelianERH/Factorisation.lean) · [Subfields and transport](Extension/AbelianERH/Subfield.lean)

The solid arrow from 84 to 86 records this deduction. The quantified class in the theorem is `[IsAbelianGalois ℚ K]`. The arbitrary-number-field version of ERH is a separate open target. [Roadmap](../../The%20RH%20Map%20-%20Dec%201,%202026%20-%20Mermaid%20Diagram.txt) · [Formal statement](Extension/AbelianERH/Statement.lean)

## Sources

The complete 14-file upstream release, including its license, Lake manifest, unconditional module and original verification script, is in [Extension](Extension/README.md). The snapshot records each file’s SHA-256 in the [source manifest](Sources/source-files.json). Git revisions used for the build are:

| Component | Revision |
| --- | --- |
| [Abelian ERH](https://github.com/senamakel/abelian-erh/tree/b0ef73ab394e7f831e14b5ed23bb09f5c61578f8) | `b0ef73ab394e7f831e14b5ed23bb09f5c61578f8` |
| [Community RH proof](https://github.com/leanprover-community/riemann-hypothesis/tree/507a75d91d131d627b380df4e32f6e9fb21dd067) | `507a75d91d131d627b380df4e32f6e9fb21dd067` |
| [Artin](https://github.com/senamakel/conjectures-lean/tree/5263600d910226549b32ed2146871ace6112f79b) | `5263600d910226549b32ed2146871ace6112f79b` |
| [Erdos985](https://github.com/senamakel/erdos-985/tree/9538edb73dc72c8fdc04b4e0df076c8930ee2fba) | `9538edb73dc72c8fdc04b4e0df076c8930ee2fba` |
| [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) | `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` |

## Run on Windows

Double-click [run_node86.bat](run_node86.bat) with Docker Desktop running on its WSL 2 backend. To run unattended, open a terminal in this directory and use `cmd /c run_node86.bat --no-pause`. The launcher starts the dedicated local container, verifies the proof, copies the transcript and receipts to `logs/<run-id>/`, and returns the verifier's exit code. A successful run prints **PASS**. [Windows launcher](run_node86.ps1)

The first run with an empty volume downloads the pinned source checkouts, Lean distribution and community build cache. Subsequent runs reuse these inputs on disk. Each invocation builds the node and patched Artin sources in a fresh directory. The independent kernel reads and checks the full mathematical dependencies directly from the compiled Lean files on this PC. Docker retains the inputs in the `node86-erh-proof` volume. Allow 250 GiB free for an initial setup. The launcher temporarily raises WSL’s mapping limit and, if needed, adds enough swap to bring RAM plus swap to 48 GiB. It restores those settings when the run ends. [Dependency preparation](Verification/prepare.py) · [Verification driver](Verification/verify.py)

## What runs

- The default target builds the abelian reduction, the unconditional endpoint, its explicit continuation witness and the field of fourth roots of unity. The quadratic example applies the unconditional theorem directly. Two Lean controls check rejection of a missing abelian hypothesis and an incorrect critical line. [Endpoint and concrete example](Proof/Node86/Endpoint.lean)
- The declaration audit obtains transitive axioms from Lean, enumerates production modules, and runs the declaration linters. The driver checks the loaded package directories, source revisions, the 14 archived file hashes and imported submission sources. [Lean audit](Proof/Node86.lean)
- The bundled con-ron checker replays the reduction, Kronecker–Weber and the analytic-continuation inputs. A deliberately corrupted proof must produce the expected theorem-specific type error. [Mutation](Verification/corrupt_export.py)
- A locally built con-leche independently checks every audited node theorem and the pinned Dirichlet GRH theorem in verified mode. It reads the same compiled module graph as Lake and checks the proof bodies and their transitive dependencies. A separate module specifies the expected open-strip proposition using only Mathlib. The kernel checks both the literal equality of the propositions and the proof of that proposition. A negative control also requires rejection of a namesake with the wrong type. [Dirichlet specification](Proof/Node86/DirichletSpecification.lean) · [Kernel driver](Verification/verify.py) · [Export audit](Verification/export_axioms.py)

The [original upstream package](Extension/README.md) is retained with its license and exact release bytes. The active package uses public module headers for two reduction sources and a pinned two-file Artin compatibility patch. A one-line annotation makes the checker’s own grind pattern explicit in a proof about the checker. Its Linux executable has identical SHA-256 before and after that edit. [Artin patch](Verification/Artin.patch) · [Patched source hashes](Verification/artin-files.json) · [Checker annotation](Verification/con-leche.patch) · [Historical verification](Verification/Previous-run.md)

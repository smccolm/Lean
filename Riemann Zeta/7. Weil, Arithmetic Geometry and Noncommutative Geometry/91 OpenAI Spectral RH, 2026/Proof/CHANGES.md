# Local changes for Riemann node 91

The selection starts at [OpenAI Mathematics](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI) revision `a2bbc6fd79ca59f967fa6599169d1e688ca75185`. Two upstream roots supply the spectral route to RH and its specialization to the trivial character. The upstream [license](LICENSE) applies. [Original file hashes](../Verification/Original.sha256) and [Git blob IDs](../Verification/Upstream.txt) identify all 13,809 sources. Each edited source carries a notice. The [patch](../Verification/Changes.patch.gz) runs from the original selection to the edited files.

## Local mathematics

[OAI/Riemann91.lean](OAI/Riemann91.lean) obtains a valid arithmetic base and tower, applies the spectral law to the trivial character over ℚ and transfers the meromorphic order to Mathlib's `riemannZeta`. A punctured neighborhood suffices even at 1. One witness gives the finite eigenspaces for every real ordinate and the signed divisor on ℂ. A separate theorem checks classical RH against Mathlib's definition.

## Supporting source edits

- Removed linter option overrides. Restricted the scope of section variables and removed unused assumptions from supporting results. Generalized some helper definitions, including finite places. Where a class selected a filter or a rounding rule through an output parameter, the selected value now travels with the witness for its law.
- Removed redundant global simplification attributes. Some proofs now specify the relevant rewrites. Applied the five informational tactic suggestions with `rwa` and `ring_nf`. Renamed definitions, instances and syntax declarations to avoid ambiguous generated names. The growth estimator constructs equality proofs using `Eq.refl` directly.
- Documented tactics, structures, fields and definitions. Many supporting descriptions and cross-references were generated from declaration ranges, defining expressions and direct uses in Lean. The explanations of the Riemann endpoints were written for this selection.
- Clarified terminology in prose and renamed a field for admitting bundles. The case-insensitive foundation scan also flagged a pricing predicate. Its new name is `AdmissiblePrice` and its two defining conditions are unchanged. Spelled out a quantified field type, joined wrapped lines and removed trailing whitespace for the repository's integrity scans.
- Added the standalone Lake configuration, [statement and dependency audit](Audit.lean), manifests and [verification script](verify.sh). The offline path overrides are optional. The portable manifest pins the same nine dependency revisions.

The six upstream statement and assembly files named in [the comparison record](../Verification/totals.json) retain their original code after stripping the local notice and documentation. The patch records the supporting edits in full.

# Local modifications for node 89

The 649 Lean modules under `GaussianModel/Foundations` come from [constantterm/gln at 2e2c0bf](https://github.com/constantterm/gln/tree/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations), licensed under [Apache 2.0](LICENSE). The import root is [RiemannHypothesisAndCodes.lean](GaussianModel/Foundations/RiemannHypothesisAndCodes.lean). This selection includes all transitive project imports of that file, including its coding and category results.

## 30 December 2026

- Removed unused assumptions from supporting lemmas, narrowed section-variable scopes and updated callers. Proofs now name several rewrite rules explicitly. Redundant global simplifier annotations, unused tactic branches and obsolete lemma names were removed or replaced.
- Classified `HarderNarasimhanLattice` as a proposition. It consists of laws on the supplied lattice, rank and degree. The proofs of these laws are now theorems. The fields and the required laws are unchanged.
- Spelled out two universally quantified structure fields called `constant`. Both are fields of section structures. Their types are unchanged.
- Named tactic parsers explicitly and added documentation. The descriptions of the five results were written for this selection. Many supporting descriptions and cross-references were generated from declarations and their direct users in the original Lean environment.
- Removed trailing spaces from ten upstream lines and normalized the local JSON files to LF so that the checked hashes survive checkout.
- Kept the original five theorem statements and their defining predicates. The audit separately checks the expanded formulas, including both conjuncts for idèles and all three critical-line fields.
- Supplied a standalone Lake configuration with warnings as errors, a dependency lock, checksums, a local path override, an audit and a verifier. These are local packaging files. The upstream Lake options are outside this selection.

[Original hashes](../Verification/Original.sha256) and the [compressed unified diff](../Verification/Changes.patch.gz) describe the source changes. In a separate copy of this directory, `gzip -dc ../Verification/Changes.patch.gz | git apply -R` restores the upstream files. Check them with `sha256sum -c ../Verification/Original.sha256`. The verifier expects the edited versions listed in [SHA256SUMS](SHA256SUMS).

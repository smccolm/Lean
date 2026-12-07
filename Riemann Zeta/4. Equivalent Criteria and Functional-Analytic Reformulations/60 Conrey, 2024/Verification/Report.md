# Node 60 local verification

**Passed on 7 December 2026.** The default Lake target compiled every one of the 12 Lean modules in this paper from source on the local machine. The package audit checked 1,165 declarations and reported `propext`, `Classical.choice` and `Quot.sound`, with zero PaperLib megatheorems. Lean also printed the transitive axioms of four named theorems. Each command exited 0. The paper build and audits produced zero Lean warnings or errors. [Build transcript](Build.txt) · [Axiom audit output](Axioms.txt)

## Source and environment

- Formalization of arXiv:2404.19647 by Google DeepMind, pinned to `f54240219dccbd2a3aeddb0ced92be0e4e48a41e`. [Upstream package](https://github.com/google-deepmind/formal-papers-2024/tree/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2404.19647)
- Lean 4.36.0, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, on x86-64 Linux in local Docker Desktop. The build used the package’s original default target and warning-as-error settings. [Lake configuration](../Extension/lakefile.toml)
- PaperLib revision `73c76b4ba5589d4214cc55baeacc7d3984d29c86`. All 13 dependency revisions were checked against the package manifest. The two paper builds had separate output directories and shared pinned dependencies. Mathlib artifacts were reused at the matching commit. Selected PaperLib dependencies were restored from the upstream cache and TauCeti dependencies were built locally. [Dependency manifest](../Extension/lake-manifest.json)

The 18 installed source, manifest, documentation and license files match their upstream Git blobs. The upstream hidden agent-session logs were omitted.

## Reproduction

In a Linux shell with Elan, Git and the upstream cache prerequisites, run the following from this node’s directory. The cache command prepares dependencies. For a fresh paper build, start with a checkout whose `Extension/.lake/build` directory does not yet exist.

```sh
cd Extension
lake exe cache get
lake --no-cache build
lake exe axioms --root Papers
lake env lean --stdin < ../Verification/CheckAxioms.txt
```

The recorded local Docker build is retained in volume `dm-rh-20261207-a` at `/work/60` in its verification container. The package audit traverses declarations in every module under `Papers`. The [four individual queries](CheckAxioms.txt) check the published roadmap claims and selected supporting results. See the [node summary](../README.md) for the mathematical hypotheses and the scope of the proof.

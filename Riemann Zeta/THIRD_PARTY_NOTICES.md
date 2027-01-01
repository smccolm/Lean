# Third-Party Notices

## Node 91 · OpenAI Spectral RH, 2026

The [spectral selection](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/README.md) contains the 13,809 Lean modules needed from [OpenAI Mathematics](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/HeckeLFunctions/ZerosAndOpenStrip.lean), distributed under the [Apache License 2.0](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/Proof/LICENSE). The [change notes](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/Proof/CHANGES.md), [original hashes](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/Verification/Original.sha256) and [patch](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/Verification/Changes.patch.gz) distinguish local edits from the release. The Riemann specialization and audit are local additions.

## Node 89 · Anonymous Gaussian RH, 2026

The [649-module selection](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/Proof/CHANGES.md) adapts the import closure of [RiemannHypothesisAndCodes.lean](https://github.com/constantterm/gln/blob/2e2c0bfdd88ec0fd0bc137d3b503558aeb2d7474/GaussianModel/Foundations/RiemannHypothesisAndCodes.lean) from `constantterm/gln` under the [Apache License 2.0](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/Proof/LICENSE). [Original SHA-256 hashes](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/Verification/Original.sha256) and the [local patch](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/Verification/Changes.patch.gz) identify the changes.

## PrimeNumberTheoremAnd (PNT+)

The files under `9. Zero Density, Large Values and Prime Transfer/71 Guth-Maynard, 2026/GuthMaynardExternal/PNT/` are adapted from
[AlexKontorovich/PrimeNumberTheoremAnd](https://github.com/AlexKontorovich/PrimeNumberTheoremAnd).
The upstream work is distributed under the Apache License 2.0. Copyright remains
with the upstream contributors.

The local port combines the Lean 4.30-compatible rectangle and contour core from
upstream commit `80c12dfd93` with later divisor-support and rectangle
argument-principle developments. The sharp-zeta files `ZetaBoundsUpstream.lean`
and `ZetaAppendix.lean` come from pinned upstream revision
`4ecb950126c4290293c5662dfe0e884123171df5`, with imports and declaration
visibility adapted to this project's exact Lean/Mathlib versions. Source
attribution is also retained in each adapted file.

## Node 86 · Abelian ERH

[Steven Enamakel’s Lean project](https://github.com/senamakel/abelian-erh/tree/b0ef73ab394e7f831e14b5ed23bb09f5c61578f8) is reproduced in full under [Extension](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/Extension/). The upstream [GPLv3 license](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/Extension/LICENSE) and original source notices are included. The upstream README credits Formal Conjectures, the RH formalization, Artin and Tau Ceti. Separate dependencies are identified by revision in the manifest and the node’s verification instructions.

## Google DeepMind Formal Papers

The Lean translations at [Node 60](4.%20Equivalent%20Criteria%20and%20Functional-Analytic%20Reformulations/60%20Conrey,%202024/README.md) and [Node 67](5.%20Critical%20Line,%20Mollifiers%20and%20Proportions/67%20Conrey%20et%20al.,%202025/README.md) are by Google DeepMind and distributed under Apache 2.0. Each package includes its upstream license, manifest, paper attribution and source notices. The authors retain copyright in the original papers, which the manifests identify as CC BY 4.0. [Node 60 license](4.%20Equivalent%20Criteria%20and%20Functional-Analytic%20Reformulations/60%20Conrey,%202024/Extension/LICENSE) · [Node 67 license](5.%20Critical%20Line,%20Mollifiers%20and%20Proportions/67%20Conrey%20et%20al.,%202025/Extension/LICENSE)

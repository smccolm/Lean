# Research Organization

**1 January 2027** · [91 OpenAI Spectral RH, 2026](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/README.md) identifies the order of ζ at ½ + it with the complex dimension of a harmonic eigenspace. Its [verification record](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/Verification/README.md) covers the signed divisor and classical RH as well.

**30 December 2026** · [89 Anonymous Gaussian RH, 2026](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/README.md) adds a standalone Lean check of classical RH, three Hecke results and a prime ideal sum estimate. [90 Anonymous Automorphic RH, 2026](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/90%20Anonymous%20Automorphic%20RH%2C%202026/README.md) is reserved for later review.

The [December 1, 2026 RH map](The%20RH%20Map%20-%20Dec%201,%202026%20-%20Mermaid%20Diagram.txt) organizes the research tree into nine corridors.

1. `1. Classical Analytic Foundations/`
2. `2. Computation and Explicit Zero-Free Control/`
3. `3. Quantum Chaos, Random Matrices and Spectral Physics/`
4. `4. Equivalent Criteria and Functional-Analytic Reformulations/`
5. `5. Critical Line, Mollifiers and Proportions/`
6. `6. de Bruijn-Newman Heat-Flow Route/`
7. `7. Weil, Arithmetic Geometry and Noncommutative Geometry/`
8. `8. Pair Correlation, Zero Statistics and Weil-Form Methods/`
9. `9. Zero Density, Large Values and Prime Transfer/`

Each corridor contains numbered node directories matching the map. These are stable homes for source material, research notes, and Lean packages as each line of work matures. The placeholders do not claim that their corresponding results have been formalized.

The [December 7 external proof sources](External%20proof%20sources/README.md) index maps 21 pinned repositories to 38 roadmap nodes and records the exact scope of each local check.

## Current formalizations and groundwork

The December roadmap includes two Lean 4.36.0 packages published by Google DeepMind.

- [Node 60](4.%20Equivalent%20Criteria%20and%20Functional-Analytic%20Reformulations/60%20Conrey,%202024/README.md) · *Character sums and the Riemann Hypothesis*. Nonnegativity of Conrey’s Liouville sine series on [0, ¼] implies RH. His character-sum positivity conjecture also implies RH and remains an explicit hypothesis.
- [Node 67](5.%20Critical%20Line,%20Mollifiers%20and%20Proportions/67%20Conrey%20et%20al.,%202025/README.md) · *Short mollifiers of the Riemann zeta-function*. For every sufficiently small positive mollifier length θ, an admissible weight gives κ > 2θ/3. Conrey’s 1989 theorem [28] supplies the arithmetic link to the proportion of critical-line zeros.

- [91 OpenAI Spectral RH, 2026](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/91%20OpenAI%20Spectral%20RH%2C%202026/README.md) belongs on the Hilbert–Pólya branch. It takes the rational field and trivial character in the rank-one construction. Higher-rank Langlands and Ramanujan results are outside this selection.

- [89 Anonymous Gaussian RH, 2026](7.%20Weil%2C%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/89%20Anonymous%20Gaussian%20RH%2C%202026/README.md) contains the 649-module import closure, the five statement checks and the proof dependency audit. It is independent of the Guth–Maynard package.

- [86 Abelian ERH, 2026](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/README.md) derives ERH for abelian number fields from node 84. The [verification record](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/86%20Abelian%20ERH,%202026/Verification/Report.md) distinguishes the theorem, its inputs and its local checks.

- [85 Masullo, 2026](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/85%20Masullo,%202026/README.md) was added to Corridor 7 after the November 21 map. It holds the original manuscript of *The Music of the Primes* and the community Lean formalization of its proposed adelic trace formula argument for Hecke L-functions. The main proof remains open in the archived revision.

- [84 Alpöge with Claude, 2026](7.%20Weil,%20Arithmetic%20Geometry%20and%20Noncommutative%20Geometry/84%20Alpoge,%202026/README.md) adds a direct proof edge from Corridor 7 to RH. The node records the original Lean release, its five exported statements and the independent checks. It supplies the November bibliography entry and reading guide for the addition to the [September bibliography](The%20RH%20Map%20-%20Sep%2019,%202026%20-%20Bibliography.docx) and [September explanation](The%20RH%20Map%20-%20Sep%2019,%202026%20-%20Explanation.docx).

- The frozen [Guth--Maynard foundation](9.%20Zero%20Density,%20Large%20Values%20and%20Prime%20Transfer/71%20Guth-Maynard,%202026/README.md) occupies node 71. Its `GuthMaynard/`, collision-safe `GuthMaynardExternal/`, and support modules sit directly in that node, while the project-root Lake package and verifier use it as their source root.
- The [Tao--Trudgian--Yang formalization](9.%20Zero%20Density,%20Large%20Values%20and%20Prime%20Transfer/63%20Tao-Trudgian-Yang,%202025/README.md) occupies node 63. All 42 owner-authorized acceptance gates are complete, including the unchanged density table. Its closed Pintz endpoints are original research strengthenings; both disproved supporting statements and their counterexamples remain preserved.
- The [Tao 2026 four-theorem release](9.%20Zero%20Density,%20Large%20Values%20and%20Prime%20Transfer/73%20Tao,%202026/README.md) occupies node 73. It proves the four unchanged Theorem 1.7--1.10 contracts with documented owner-approved endpoint-equivalent PNT and sieve substitutions, not every stronger auxiliary statement in the paper.
- The isolated [Gafni--Tao release](9.%20Zero%20Density,%20Large%20Values%20and%20Prime%20Transfer/74%20Gafni-Tao,%202026/README.md) occupies node 74 in the same corridor.

## Investigations outside the map

Cross-node synthesis and experiments that do not correspond to a single map node live in [`Investigations/`](Investigations/README.md):

- [`PrimeShell`](Investigations/PrimeShell/README.md) contains the completed separated-amplitude route analysis and its isolated Lean package.

The previously proposed `Inference (63, 71, 73, 74)` directory is not present
in this checkout; it is not an implemented investigation or a navigation target.

The Guth--Maynard foundation remains frozen at commit `2ace9e7c09a69fdcd1edae1ab6deb7cb3b4df1be`, tag `gm-foundation-freeze-v1.0.1`. Map-aligned work and investigations must remain outside that frozen import graph unless a future migration is separately designed and verified.

Exceptional-set, density-one, computational, and route-analysis results are not described as proofs of the Riemann Hypothesis.

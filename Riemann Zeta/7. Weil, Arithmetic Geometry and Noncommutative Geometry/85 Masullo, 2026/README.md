# 85. Alessandro Maria Masullo, 2026

*The Music of the Primes* proposes a proof of the generalized Riemann hypothesis for unitary Hecke characters over every number field. Chapters 10–12 develop the spectral and geometric sides of an adelic trace formula. Section 1.5 connects the approach to Connes and Deninger, both filed in this corridor. [Author’s page](https://sites.google.com/view/tmotp/home)

| Material | Local copy | Source |
| --- | --- | --- |
| Masullo’s 940-page draft, released November 20, 2026 | [Read the PDF](Sources/The%20Music%20of%20the%20Primes.pdf) | [Original PDF](https://math216.wordpress.com/wp-content/uploads/2026/11/the-music-of-the-primes.pdf) |
| Community Lean 4 formalization, archived November 24, 2026 | [Full source ZIP](Sources/riemann-masullo-10e8477.zip) | [Pinned GitHub revision](https://github.com/mccorvie/riemann-masullo/tree/10e8477623ed5d80c7b27fdd4ac9aac96da2f426) |

The archive contains 548 Lean files and pins Lean 4.36.0. To read the source locally, open [Statements.lean](.lake/riemann-masullo/Statements.lean) for the seven targets, [Main.lean](.lake/riemann-masullo/Main.lean) for their dependencies, or [ERRATA.md](.lake/riemann-masullo/ERRATA.md) for the project’s findings. The maintainers report that Comparator rejects the targets because their dependencies still contain unfinished proofs. [Status at this revision](https://github.com/mccorvie/riemann-masullo/blob/10e8477623ed5d80c7b27fdd4ac9aac96da2f426/README.md#comparator)

The paper inside the Lean archive matches the separately downloaded PDF byte for byte. The archive passed its CRC check. The local reading copy reproduces all 697 files, with the upstream license symlink materialized as a copy of its target on Windows.

| Artifact | SHA-256 |
| --- | --- |
| Manuscript PDF | `e039d3f6cf0a4b14f03c7edb85097752dd65c0a2fe543c76fe992be234f97bf5` |
| Source ZIP | `79b5ff89c75b1c0d21aa8c2954b92c11671183c9ab415f748c71d7befb07a93d` |

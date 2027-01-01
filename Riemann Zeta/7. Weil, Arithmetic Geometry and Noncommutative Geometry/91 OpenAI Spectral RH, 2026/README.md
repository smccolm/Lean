# 91 · OpenAI Spectral RH, 2026

[RH map](../../The%20RH%20Map%20-%20Dec%201%2C%202026%20-%20Mermaid%20Diagram.txt) · [Lean statement](Proof/OAI/Riemann91.lean) · [Audit](Proof/Audit.lean) · [Verification record](Verification/README.md)

**Riemann zeta, with multiplicities.** Take the rational field and the trivial rank-one character. A single harmonic representation from a valid tower supplies a finite-dimensional complex eigenspace $E_t$ for every real $t$. The theorem identifies

$$
\operatorname{ord}_{s=1/2+it}\zeta(s)=\dim_{\mathbb C} E_t .
$$

A zero of order two corresponds to a two-dimensional space. An ordinate with no zero gives the zero space. This makes multiplicity the point of contact with the Hilbert–Pólya branch and with work on simplicity. The formula alone gives no estimate for how many zeros are simple.

## What Lean checks

| Statement | Content |
| --- | --- |
| [`Riemann91.spectral`](Proof/OAI/Riemann91.lean) | Existence of a valid base and tower, finite dimensionality, the order formula on the line and the signed divisor on all of ℂ. The same tower works at every ordinate. |
| [`Riemann91.order_eq`](Proof/OAI/Riemann91.lean) | Transfers the order from the continued Euler product to Mathlib's `riemannZeta`. The lemma takes continuation as input. The spectral theorem supplies it. |
| [`Riemann91.riemann`](Proof/OAI/Riemann91.lean) | Mathlib's `RiemannHypothesis` via [`riemannHypothesis_spectral`](Proof/OAI/NumberTheory/Langlands/HeckeLFunctions/ZerosAndOpenStrip.lean). |

The [eigenspace law](Proof/OAI/NumberTheory/Langlands/HeckeChar/HeckeLaw.lean) uses the left action, with time character at **−t**. The [specialization](Proof/OAI/NumberTheory/Langlands/HeckeChar/Specialize.lean) checks that action on vectors and gives the divisor of the trivial character. The [signed spectrum](Proof/OAI/NumberTheory/Langlands/EulerData/Spectrum.lean) includes the two contributions of order −1 at 0 and 1 for the completion. Over ℚ the [archimedean correction](Proof/OAI/NumberTheory/Langlands/HeckeLFunctions/Zeta.lean) adds one at 0 and each negative even integer. Thus the terms at 0 cancel and the pole at 1 remains. Comparing on punctured neighborhoods avoids any reliance on the assigned value of a function at a pole.

## Place in the roadmap

Node 91 belongs beside Deninger and the Hilbert–Pólya comparisons. It provides the multiplicity interpretation and a direct formal endpoint for RH. [Node 89](../89%20Anonymous%20Gaussian%20RH%2C%202026/README.md) records a different selection with Hecke and prime-sum consequences. Each package has its own Lake project. Node 91 does not import the local node 87 or 89 projects. The [series guide](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/guide/guide.tex#L459-L490) traces the manuscript's prior ERH input through Paper I. Treat this route as sharing that background when comparing proofs.

The reading selection is [Paper II, Theorem 1.2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex#L220-L242) and its [Section 25 Dedekind corollary](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex#L22786-L22801), viewed inside [Paper VII, Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L191-L202), [Section 2](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L830-L852) and [Section 9](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/VII/paper.tex#L2770-L2819). Higher ranks, Ramanujan, the separate short ξ route and an independent construction of a self-adjoint operator are outside the claims recorded here.

## Reproduce the checks

The source is pinned to [OpenAI Mathematics](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Langlands/HeckeChar/Specialize.lean). [Change notes](Proof/CHANGES.md) and the [license](Proof/LICENSE) accompany the sources. Use the [verification record](Verification/README.md) for counts, proof references and logs.

On the configured Windows machine, run `cmd /c run_node91.bat --no-pause` here. It compares the local files with the offline verifier's manifest and requests fresh kernel replay. A checkout on another machine can use Lean 4.34.1, Bash, GNU core utilities and the pinned Lake manifest. Run the following in `Proof` with the dependencies available. The dependency cache may be populated first with `lake exe cache get`.

```bash
bash verify.sh --fresh
```

The optional `--local` flag is for the prepared dependency mirror. The main Riemann Zeta foundation uses its own toolchain and runner.

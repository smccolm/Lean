# 58 Mossinghoff et al., 2024

## External work

Roadmap source review of December 7, 2026.

### Seven-band zero-free region certificate

A FLINT/Arb calculation checks seven finite bands for R = 4.81406. The Lean deduction takes eight published analytic inputs, including RH to height 3 × 10¹². Upstream reports approximately 3,200 linter warnings for its Lean files.

The 160-bit FLINT/Arb replay passed all seven finite bands for R = 4.81406. The Lean deduction assumes eight named analytic inputs. The local Lean build emits diagnostics. The zero-warning gate stopped the umbrella build after 42 warning lines.

[Upstream source extract](External%20sources/varlamov-8174537348c6.zip) · [Pinned upstream source](https://github.com/ArseniyVarlamov/zeta-zero-free-region/tree/8174537348c691eb969171d45673ca1b13682cc6) · [Related publication or verification](https://teorth.github.io/optimizationproblems/constants/8a.html)

### Optimal cosine polynomials

Tan’s package formalizes finite-degree extremal cosine-polynomial results with corrections to printed decimal equalities. Those polynomials are numerical inputs to zero-free-region arguments.

Companion built and passed its local duplicate and axiom audits for 1,238 declarations across 11 modules.

[Lean package](Companions/Tan) · [Pinned upstream source](https://github.com/google-deepmind/formal-papers-2024/tree/8c34f76dd2f3b34eb1690de3e4c723a8941a48f1/arxiv/2411.01385) · [Related publication or verification](https://arxiv.org/abs/2411.01385)

[Roadmap source and verification index](../../External%20proof%20sources/README.md)

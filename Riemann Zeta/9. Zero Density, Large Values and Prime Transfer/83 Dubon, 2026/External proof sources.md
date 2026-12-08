# 83 Dubon, 2026

## External work

Roadmap source review of December 7, 2026.

### Ramanujan–Petersson for the original good primes

The Γ₀ theorem bounds the actual q-expansion coefficient of a normalized good-prime eigenform at weight at least two. Dubon uses trivial character. Consuming the proof in its Lean 4.30 package requires a compatible implementation. Full non-CM Sato–Tate is a distinct DUB-17 obligation.

The zero-warning gate stopped the umbrella build after 208 warning lines. RamanujanPetersson/EllipticCurve/JLine/VarChange.lean:84:24: Numeric projections are disallowed. The separate good-prime recurrence for Dubon’s original form passed in Lean 4.30. The narrowed target also failed its strict gate.

[Upstream source extract](External%20sources/ramanujan-370925d38490.zip) · [Pinned upstream source](https://github.com/AxiomMath/RamanujanPetersson/tree/370925d38490a88e5e8c302ea3a9086279eb8f2b) · [Related publication or verification](https://axiommath.ai/research/ramanujan-tau-function/)

The [local good-prime recurrence](DubonGoodPrime.lean) runs from the existing Dubon Extension and retains the original form and its coefficients.

[Roadmap source and verification index](../../External%20proof%20sources/README.md)

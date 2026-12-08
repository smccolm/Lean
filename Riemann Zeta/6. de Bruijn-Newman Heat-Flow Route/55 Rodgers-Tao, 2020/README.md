# 55 Rodgers-Tao, 2020

## External work

Roadmap source review of December 7, 2026.

### Heat flow for the Riemann ξ function

Every negative time has a nonreal zero. RH is equivalent to real zeros at every positive time and implies Λ = 0. The proof of the lower bound follows Dobner. The original Rodgers–Tao spacing argument and general historical kernel classes have separate scope.

Built with Lean 4.36.0. The complete local library audit passed for 1,148 declarations, including 1,054 theorems in 63 modules. Seven named endpoints and support lemmas passed explicit axiom checks. The two additional consequences using the roadmap’s pinned RH theorem also passed their named axiom checks.

[Lean package](Extension) · [Pinned upstream source](https://github.com/sebastiaoabreu/debruijn-newman-lean/tree/e97ba3a55a0a388096bd89af946261007d76d5da) · [Related publication or verification](https://doi.org/10.5281/zenodo.24877802)

### Murphy’s independent Dobner-route formalization

The ζ specialization of Dobner’s argument establishes the nonnegative lower bound for Λ. Its proof island and its comparator reference are separate packages.

Matched 25 publication files against tagged Arda source. The 13-module proof package passed strict replay of dbn_newman after two tactic corrections.

[Runnable Lean proof](Companions/Murphy) · [Upstream source extract](External%20sources/murphy-2222e494f3eb.zip) · [Pinned upstream source](https://github.com/DrMurphyIsIn/newman-lambda-nonneg/tree/2222e494f3ebcb73f31366526d43d887d503a8ee) · [Related publication or verification](https://doi.org/10.5281/zenodo.23287832)

### Consequences of the existing RH proof

Combining the heat-flow theorem with the same Mathlib RH declaration proved in the pinned community checkout yields Λ = 0. For every real t, all zeros of H(t, ·) are real exactly when t ≥ 0. Both exported results have no RH premise and use only the three standard axioms.

[Lean proof](HeatFlowConsequence.lean) · [Replay launcher](check_heat.py) · [Checked output](../../External%20proof%20sources/Verification/heat-flow-consequence.txt)

[Roadmap source and verification index](../../External%20proof%20sources/README.md)

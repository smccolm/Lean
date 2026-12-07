# Node 60 · Character sums and the Riemann Hypothesis

Brian Conrey (2024). Corridor 4, equivalent criteria. [Paper](https://arxiv.org/abs/2404.19647) · [Journal article](https://doi.org/10.4064/aa230530-13-11)

## What the formalization proves

Theorem 1 (`conrey_theorem_one`) takes the hypothesis $f(x)\ge 0$ for every $x\in[0,1/4]$ and derives Mathlib’s `RiemannHypothesis`. Here $f(x)=\sum_{n\ge1}\lambda(n)\sin(2\pi n x)/n^2$, with $\lambda$ the Liouville function.

The separate theorem `conrey_rh_of_conreyConj1` starts from Conrey’s Conjecture 1, which requires $f_q(x)\ge0$ on $[0,1/2]$ for every squarefree $q\equiv3\pmod8$. The package derives the required positivity and then RH. Conjecture 1 remains open in this package. [Lean proof](Extension/Papers/arxiv_2404_19647/LiouvilleCriterion.lean)

Theorem 2 assumes RH in its explicit formula. The formalized Proposition 1 includes a nondegeneracy condition for rationality of zeros. DeepMind gives a counterexample at $q=7$ to the unrestricted statement. [Explicit formula](Extension/Papers/arxiv_2404_19647/ExplicitFormula.lean) · [Rational zeros](Extension/Papers/arxiv_2404_19647/RationalZeros.lean)

## Source and verification

Google DeepMind’s Lean 4.36.0 package is in [Extension](Extension/). The source and Lake manifest are pinned to upstream commit `f54240219dccbd2a3aeddb0ced92be0e4e48a41e`. The package includes the [Apache 2.0 license](Extension/LICENSE), the [upstream formalization record](Extension/formalization.yaml), and attribution to the paper’s authors. [Pinned upstream source](https://github.com/google-deepmind/formal-papers-2024/tree/f54240219dccbd2a3aeddb0ced92be0e4e48a41e/arxiv/2404.19647)

On 7 December 2026, all 12 paper modules compiled locally on Lean 4.36.0. The package audit covered 1,165 declarations and found only the three standard Lean axioms. [Local build, audit and reproduction commands](Verification/Report.md)

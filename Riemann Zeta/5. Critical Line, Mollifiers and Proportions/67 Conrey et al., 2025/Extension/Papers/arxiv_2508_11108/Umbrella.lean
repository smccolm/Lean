module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Brian Conrey, David W. Farmer,
   Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh, "Short mollifiers of the
   Riemann zeta-function", arXiv:2508.11108v2, https://arxiv.org/abs/2508.11108v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11108.Asymptotics
public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.Errata
public import Papers.arxiv_2508_11108.GeneralHypergeometric
public import Papers.arxiv_2508_11108.Generalization
public import Papers.arxiv_2508_11108.HypergeometricODE
public import Papers.arxiv_2508_11108.MainTheorem
public import Papers.arxiv_2508_11108.OptimalProfile
public import Papers.arxiv_2508_11108.PolynomialApprox
public import Papers.arxiv_2508_11108.Variational

/-!
# Short Mollifiers of the Riemann Zeta-Function (`arXiv:2508.11108`)

Complete Lean 4 formalization of the variational, hypergeometric ODE, asymptotic, and
critical-zero proportion results of J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and
C. L. Turnage-Butterbaugh, *Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Structure

* `Papers.«arxiv-2508.11108».Defs`: Siegel step function `QInfty`, Conrey–Levinson functionals
  `cVal`, `kappaVal`, `JVal`, `KVal`, `KStar`, admissibility predicates, golden ratio `phiGold`,
  and hypergeometric optimizer components `FPlus`, `FMinus`, `F1Plus`, `F1Minus`, `g1`, `g2`,
  `fFun`, `g0Fun`, `wronskianW`, `v1Fun`, `v2Fun`, `w1Fun`, `w2Fun`, `C1Val`, `SOpt`, `QOpt`,
  `QTheta`.
* `Papers.«arxiv-2508.11108».PolynomialApprox`: Section 2.1 (`\label{Q-funcopt}`) Weierstrass
  `C¹`-polynomial approximation on `[0, 1]` preserving `AdmissibleQ` and `AdmissibleQDeriv`.
* `Papers.«arxiv-2508.11108».Variational`: Section 2.2 functional reductions, Section 3 first
  variation and Euler–Lagrange equations, and strict-convexity global minimality for `KStar`.
* `Papers.«arxiv-2508.11108».HypergeometricODE`: Section 3.1 homogeneous hypergeometric ODE
  solutions `g1`, `g2`, exact Wronskian `wronskianW u = √5 / (2 cosh u) > 0`, and nonvanishing
  of the boundary denominator for `C1Val R`.
* `Papers.«arxiv-2508.11108».OptimalProfile`: Section 3.1 variation-of-parameters profile
  `SOpt R`, global ODE and boundary-value verification, `AdmissibleQ`/`AdmissibleQDeriv`
  regularity of `QOpt R` and `QTheta θ`, and complete solution (existence, uniqueness, value) of
  Problem `\ref{mainprob}`.
* `Papers.«arxiv-2508.11108».Asymptotics`: Section 3.2 DLMF 15.8.2 inversion and Gamma-function
  asymptotics, ODE maximum-principle barrier `0 ≤ SOpt R t ≤ e^{-t/2}`, limiting profile
  `SInfty`, and Section 1.3 / Section 4 Proposition `\ref{appSige}` (`Q_θ(y) → Q_∞(y)`).
* `Papers.«arxiv-2508.11108».MainTheorem`: Section 5 unconditional proof of Theorem
  `\ref{precimain}` (`κ > 2θ / 3 > 0` for all sufficiently small `θ > 0`) and its polynomial
  linear-combination corollary.
* `Papers.«arxiv-2508.11108».Generalization`: Section 7 general mollifier weight `P ∈ C¹[0, 1]`,
  general variational functional `KGen`, `kappaGen`, Euler–Lagrange optimality, and closed-form
  integrals for Conrey's optimal mollifier `P_r(x) = sinh(rx) / sinh(r)`.
* `Papers.«arxiv-2508.11108».GeneralHypergeometric`: Section 7 generalized hypergeometric
  fundamental system, Wronskian, unconditional non-degeneracy for `c < 1/4`, and global ODE
  and optimality of `SOptGen`.
* `Papers.«arxiv-2508.11108».Errata`: compiling counterexamples and sharp repairs for compiled
  source discrepancies in Section 3.2, Section 4, and Section 7.
-/

@[expose] public section

namespace Papers.arxiv_2508_11108

end Papers.arxiv_2508_11108

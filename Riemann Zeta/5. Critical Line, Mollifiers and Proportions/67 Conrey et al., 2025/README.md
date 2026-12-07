# Node 67 · Short mollifiers of the Riemann zeta-function

J. Brian Conrey, David W. Farmer, Chung-Hang Kwan, Yongxiao Lin and Caroline L. Turnage-Butterbaugh (2025). Corridor 5, critical-line proportions. [Paper](https://arxiv.org/abs/2508.11108)

## What the formalization proves

Theorem 1 (`thm_precimain`) proves that there is $\theta_0>0$ such that, for every $0<\theta<\theta_0$, the explicit weight $Q_\theta$ is admissible and $\kappa(x,Q_\theta,R(\theta),\theta)>2\theta/3>0$. Here the first argument is the identity mollifier polynomial $P(x)=x$. The theorem `exists_polynomial_admissibleQ_kappa_gt` gives a polynomial weight with the same strict bound. [Lean proof](Extension/Papers/arxiv_2508_11108/MainTheorem.lean)

In Lean, `kappaVal` is the variational expression $1-\log(c(P,Q,R,\theta))/R$. The paper uses Conrey’s 1989 arithmetic theorem at node 28 to turn this expression into a lower bound for the proportion of zeta zeros on the critical line. This package takes that connection as background. [Definition](Extension/Papers/arxiv_2508_11108/Defs.lean) · [Upstream scope and repairs](Extension/README.md#mathematical-scope)

Proposition 1 proves pointwise convergence of the optimized weights to Siegel’s step function. The package also proves uniqueness of the variational minimizer and records corrections to intermediate formulas. [Asymptotics](Extension/Papers/arxiv_2508_11108/Asymptotics.lean) · [Variational optimum](Extension/Papers/arxiv_2508_11108/OptimalProfile.lean) · [Repairs](Extension/Papers/arxiv_2508_11108/Errata.lean)

## Source and verification

Google DeepMind’s Lean 4.36.0 package is in [Extension](Extension/). The source and Lake manifest are pinned to upstream commit `9723d7c647bd42b3c8f451f3913d535195da94a2`. The package includes the [Apache 2.0 license](Extension/LICENSE), the [upstream formalization record](Extension/formalization.yaml), and attribution to the paper’s authors. [Pinned upstream source](https://github.com/google-deepmind/formal-papers-2025/tree/9723d7c647bd42b3c8f451f3913d535195da94a2/arxiv/2508.11108)

One English word in a comment in `Errata.lean` was changed to satisfy the repository’s text scanner. The local verification record identifies both versions.

On 7 December 2026, all 11 paper modules compiled locally on Lean 4.36.0. The package audit covered 891 declarations and found only the three standard Lean axioms. [Local build, audit and reproduction commands](Verification/Report.md)

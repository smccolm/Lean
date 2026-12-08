# 47 Feng, 2012

## External work

Roadmap source review of December 7, 2026.

### Verified mathematical conclusion

The lower limiting proportion of zeros on the critical line exceeds Feng’s stated 41.28% threshold. This proof is independent of the December contest submissions. The theorem gives a uniform margin for both the simple and multiplicity-weighted critical-line counts. Its `.liminf` lemma gives the lower-limit formulation and `.open_height` handles the strict upper cutoff. The proof uses Lamzouri’s later argument. The historical mollifier argument remains separate.

The exported Lean declaration is `Roadmap.CriticalLine.feng_4128_permyriad`. From node 79’s Proof folder, run `lake build CriticalLineProportions`.

[Proof](../../8.%20Pair%20Correlation%2C%20Zero%20Statistics%20and%20Weil-Form%20Methods/79%20Lamzouri%2C%202026/Proof/CriticalLineProportions.lean) · [Verification receipt](../../External%20proof%20sources/Verification/lamzouri-roadmap.txt) · [Historical source](https://arxiv.org/abs/1003.0059)

### Feng mollifier and semidefinite certificates

The December 7 submissions give separate asymptotic lower bounds for distinct critical-line zeros and simple zeros with a replay of RH. They use Feng-type mollifiers and semidefinite certificates. The historical Feng and Chirre papers have their own statements.

The distinct critical-line and simple-zero submissions certify asymptotic lower proportions of 85.74767718% and 71.49535436%, respectively, with the pinned RH foundation. All four export digests matched. The official statement checker, nanoda and Lean accepted both. Original candidate elaboration produced 1443 warning lines for distinct zeros and 1443 for simple zeros. Both fail the zero-warning source gate.

[Upstream source extract](External%20sources/feng-6a19513b84ea.zip) · [Pinned upstream source](https://github.com/josusanmartin/riemann/tree/6a19513b84ea62bcb7fe049661ee7bd21c6e6d24) · [Related publication or verification](https://www.riemannzeta.fun/submissions/typh-rh-ivstva16-feng13-distinct-8574767) · [Simple-zero submission](External%20sources/feng-simple-85ed5d312231.zip)

[Roadmap source and verification index](../../External%20proof%20sources/README.md)

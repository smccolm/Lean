/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Dbn.Defs
public import Dbn.Basic
public import Dbn.Xi
public import Dbn.Hurwitz
public import Dbn.Laguerre
public import Dbn.RealRootedLimit
public import Dbn.Kernel
public import Dbn.KernelIBP
public import Dbn.PhiDecay
public import Dbn.DeBruijn
public import Dbn.Riemann
public import Dbn.RiemannMellin
public import Dbn.EvenSqrt
public import Dbn.Growth
public import Dbn.Hadamard
public import Dbn.PartA
public import Dbn.FtZero
public import Dbn.Digamma
public import Dbn.GammaFactor
public import Dbn.XiGauss
public import Dbn.DobnerAux
public import Dbn.Dobner
public import Dbn.PartB
public import Dbn.MainTheorem

/-!
# The de Bruijn–Newman constant

Root module of the library. The definitions are in `Dbn/Defs.lean` and `Dbn/BDefs.lean`, and the
main theorems in `Dbn/PartA.lean`, `Dbn/PartB.lean`, and `Dbn/MainTheorem.lean`.

## References

* N. G. de Bruijn, *The roots of trigonometric integrals*, Duke Math. J. 17 (1950), 197–226.
* C. M. Newman, *Fourier transforms with only real zeros*, Proc. Amer. Math. Soc. 61 (1976),
  245–251.
* B. Rodgers and T. Tao, *The de Bruijn–Newman constant is non-negative*, Forum Math. Pi 8
  (2020), e6.
* A. Dobner, *A proof of Newman's conjecture for the extended Selberg class*, Acta Arith. 201
  (2021), 29–62 (arXiv:2005.05142).

## Related work

Newman's conjecture was formalized earlier in Lean 4, also along Dobner's proof, by P. W. Murphy
in the Arda project (Zenodo, October 2026, doi:10.5281/zenodo.23287832). The author learned of
that work after the first release of this library; the two developments are independent.
-/

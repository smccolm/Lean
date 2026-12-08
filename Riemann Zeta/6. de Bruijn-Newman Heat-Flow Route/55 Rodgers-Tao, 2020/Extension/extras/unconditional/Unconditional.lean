/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Dbn
public import LeanPool.GeneralizedRiemannHypothesis

/-!
# The de Bruijn–Newman constant without hypotheses

Combines `DBN.deBruijnNewmanConstant_eq_zero` and `DBN.onlyRealZeros_H_iff` with
`GRH.riemannHypothesis`, the proof of Mathlib's `RiemannHypothesis` in the Lean Pool project
`generalized-riemann-hypothesis` (Lean Pool's port of the compact edition of Alpöge's proof
released by L. Sernau).
-/

@[expose] public section

namespace DBN

/-- The de Bruijn–Newman constant is `0`. -/
theorem deBruijnNewmanConstant_eq_zero_unconditional : deBruijnNewmanConstant = 0 :=
  deBruijnNewmanConstant_eq_zero GRH.riemannHypothesis

/-- `H_t` has only real zeros exactly when `t ≥ 0`. -/
theorem onlyRealZeros_H_iff_unconditional (t : ℝ) : OnlyRealZeros (H t) ↔ 0 ≤ t :=
  onlyRealZeros_H_iff GRH.riemannHypothesis t

end DBN

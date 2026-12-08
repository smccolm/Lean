/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Dbn.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Locally uniform limits of polynomials with only real zeros

The class `IsRealRootedLimit`, shared by de Bruijn's theorem (`Dbn/DeBruijn.lean`) and by the
final step of A6 (`Dbn/Growth.lean`).
-/

@[expose] public section

open Filter Polynomial

namespace DBN

/-- `f` is a locally uniform limit of polynomials with only real zeros. -/
def IsRealRootedLimit (f : ℂ → ℂ) : Prop :=
  ∃ P : ℕ → ℂ[X], (∀ n, OnlyRealZeros (fun z ↦ (P n).eval z)) ∧
    TendstoLocallyUniformly (fun n z ↦ (P n).eval z) f atTop

end DBN

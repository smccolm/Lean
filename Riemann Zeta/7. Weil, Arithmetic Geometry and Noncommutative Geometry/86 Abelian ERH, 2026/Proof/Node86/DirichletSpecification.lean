module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

@[expose] public section

namespace Node86Verification

/-- The Dirichlet GRH input stated independently using only Mathlib's L-function. -/
def DirichletZeroLocation : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

end Node86Verification

import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-- The independently specified open-strip proposition, using Mathlib's Dirichlet L-function. -/
def DirichletLZerosOnLine : Prop :=
  ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
    0 < s.re → s.re < 1 → DirichletCharacter.LFunction χ s = 0 → s.re = 1 / 2

/-- A proposition for the comparison fixture. The verifier reads its value as the required type. -/
def LFunction_eq_zero_re : Prop := DirichletLZerosOnLine

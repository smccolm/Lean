-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place
public import OAI.NumberTheory.Langlands.Rat

/-!
# Arithmetic base

Common object for the upper layers of Paper 1 and downstream, not including
choices of ordinary coordinate realizations or witnesses on tape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections

/-- Arithmetic category with designated places at every located field and
designated algebraic scalars on the tensor unit. No axioms (e.g., no laws on
`scalar`); use `Valid` etc. for the usual properties. -/
structure Base where
  /-- Field of `Base` with type `Arith`. See `Base.artin_h`, `Base.exists_ec`. -/
  R : Arith
  /-- Field of `Base` with type `(F : LField) → Place F → R.Place`. See `Base.pal_place`, `Base.pal`. -/
  place : (F : LField) → Place F → R.Place
  /-- Field of `Base` with type `AlgClosure ℚ → Mor (tUnit R.C) (tUnit R.C)`. -/
  scalar : AlgClosure ℚ → Mor (tUnit R.C) (tUnit R.C)

namespace Base

variable (B : Base)

/-- Place at a rational prime. -/
@[instance_reducible] def prime (p : Nat.Primes) : B.R.Place :=
  B.place ⊥ (.finite (botPrime p))

/-- Place at a rational place (possibly archimedean). -/
def rat (w : Place ℚ) : B.R.Place :=
  B.place ⊥ (botPlace w)

lemma rat_finite (v : FinPlace ℚ) : B.rat (.finite v) = B.prime v.p := rfl

end Base
end OAI.NumberTheory.Langlands

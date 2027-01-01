-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.EN.EntropyGeo

/-!
# Coloring Gaussian states

A single-state predicate like “has Gaussian scores.” Not necessarily
convex on its own; behaves well under dyadic replication.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN Lab

variable {K : LabelKit} {G : Geo K}

/-- Data for dye with fields `lab`, `join`. See `ArithmeticIntersections.Selection.Grid.ladder`, `ArithmeticIntersections.Selection.Ladder.Square`. -/
structure Ladder (K : LabelKit) where
  /-- Field of `Ladder` with type `ℕ → Lab K`. See `ArithmeticIntersections.Selection.Ladder.Square`. -/
  lab : ℕ → Lab K
  /-- Field of `Ladder` with type `ℕ) : Gate ((lab (n+1)).prod (lab (n+1))) (lab n)`. See `ArithmeticIntersections.Selection.Ladder.Square`. -/
  join (n : ℕ) : Gate ((lab (n+1)).prod (lab (n+1))) (lab n)

/-- In dye, `Square` denotes `∀ n, push (l.join n) (x (n+1) ⊗ₑ x (n+1)) = x n`. See `ArithmeticIntersections.Selection.Grid.Consistent.square`. -/
def Ladder.Square (l : Ladder K) (x : ∀ n, State G (l.lab n)) : Prop :=
  ∀ n, push (l.join n) (x (n+1) ⊗ₑ x (n+1)) = x n

/-- Data for dye with fields including `clean`, `closed`. -/
structure Dye (G : Geo K) where
  /-- Field of `Dye` with type `State G A → Prop`. -/
  clean {A} : State G A → Prop
  closed (A) : IsClosed {x : State G A | clean x}
  clean_anchor (A t) : clean (anchor G A t)
  clean_push {A B} (e : Gate A B) (x) : clean (push e x) ↔ clean x
  clean_tens {A B} {x : State G A} {y : State G B} :
    clean x → clean y → clean (x ⊗ₑ y)
  clean_factor (l m : Ladder K) (x y) :
    l.Square x → m.Square y → clean (x 0 ⊗ₑ y 0) → clean (x 0) ∧ clean (y 0)
  clean_interp (l : Ladder K) (x y) (t) :
    l.Square x → l.Square y → clean (x 0) → clean (y 0) → clean (interp (x 0) (y 0) t)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

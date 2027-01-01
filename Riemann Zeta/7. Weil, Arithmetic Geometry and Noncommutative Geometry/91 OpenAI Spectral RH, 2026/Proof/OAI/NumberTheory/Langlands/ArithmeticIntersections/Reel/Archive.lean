-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Diagram
public import OAI.NumberTheory.Langlands.Base.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.L
public import OAI.NumberTheory.Langlands.PrimeFact

/-!
# Arithmetic literal payload

Choice of ordinary-place central structures and literal diagrams on actual
global bundles, interpreted with bounded local arrows. Part of Paper 1's
simultaneous system. No assumption that this payload is related to any one
specified realization of ordinary coordinates.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

variable {R : Arith} {v : R.Place}

/-- Arithmetic literal payload at one prime. -/
structure ReelCase (p : ℕ) [Fact p.Prime] (v : R.Place) where
  /-- Instance of `ReelCase` with type `v.Central`. See `ArithmeticIntersections.Reel.ReelCase.bundle`, `ArithmeticIntersections.Reel.ReelCase.imprint`. -/
  [central : v.Central]
  /-- Field of `ReelCase` with type `Shelf p v.L`. See `ArithmeticIntersections.Reel.ReelCase.bundle`, `ArithmeticIntersections.Reel.ReelCase.imprint`. -/
  shelf : Shelf p v.L

namespace ReelCase

/-! Central structure not registered globally; use `letI := d.central`. -/

variable {p : ℕ} [Fact p.Prime] (d : ReelCase p v)

/-- Assigned global bundle. -/
abbrev bundle (a : PosReal) (X : Block) : R.Bundle :=
  (d.shelf a).obj X

/-- Conditions for archive with fields `law`, `neutral`. See `ArithmeticIntersections.Reel.ReelCase.Along.lifts`, `ArithmeticIntersections.Reel.ReelCase.trace_stable`. -/
structure Valid : Prop where
  law : letI := d.central; d.shelf.Law Arith.Bundle.rank v.HasBound
  neutral (a X) : (d.bundle a X).Neutral

end ReelCase

/-- Arithmetic literal payload. -/
abbrev Archive (B : Base) :=
  ∀ p : Nat.Primes, ReelCase p (B.prime p)

/-- In archive, `Valid` denotes `∀ p, (A p).Valid`. See `ArithmeticIntersections.Reel.Archive.Along.lifts`. -/
def Archive.Valid {B : Base} (A : Archive B) : Prop :=
  ∀ p, (A p).Valid

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel

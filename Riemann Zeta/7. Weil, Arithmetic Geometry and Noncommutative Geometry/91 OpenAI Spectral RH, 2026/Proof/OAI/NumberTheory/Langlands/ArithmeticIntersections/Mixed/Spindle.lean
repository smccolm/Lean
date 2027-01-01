-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Node
public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.GField
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace

/-!
# Slots and assembled carriers

Basic data for Paper 1 mixed:diagram, active tapes, and mix of the two
described in the strategy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

variable {R : Arith}

/-- Slots for all profiles on each label field. -/
abbrev Spool (X : R.Bundle) := (F : GField) → Profile F.G → X.Cut

/-- Assembled scalar carriers with their slots. -/
structure Spindle (R : Arith) extends Shaft R where
  /-- Field of `Spindle` with type `ℝ) : Spool (toShaft.X w)`. See `ArithmeticIntersections.Mixed.Spindle.box`, `ArithmeticIntersections.Mixed.Spindle.hub`. -/
  slot (w : ℝ) : Spool (toShaft.X w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Laws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces.PlacesValid

/-! Tape validity. See `Laws` file. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ}

/-- Data for valid with fields `places`. See `ArithmeticIntersections.Tape.Valid.toLaws`, `FundamentalCurve.Tower.Atlas.tapeValid`. -/
structure Valid (t : Tape P L) : Prop extends t.Laws where
  places : P.ValidOn t.uses

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

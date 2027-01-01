-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GLift.Good
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Mirror

/-! # Display: a selection reading a script -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Meters Arith

variable {K : LabelKit}

/-- Data for display with fields `sky`, `lift`. See `ArithmeticIntersections.BX.Display.Valid.rate`, `ArithmeticIntersections.BX.Ordinary`. -/
structure Display (B : Base) [HaveSys] [LengthComplete B.R.G] (T : Script K) where
  /-- Field of `Display` with type `Sky K B.R`. See `ArithmeticIntersections.BX.Display.Valid.rate`, `ArithmeticIntersections.BX.Display.mark`. -/
  sky : Sky K B.R
  /-- Field of `Display` with type `GLift sky`. See `ArithmeticIntersections.BX.Display.mark`. -/
  lift : GLift sky
  /-- Field of `Display` with type `Sky.Screen B sky T`. See `ArithmeticIntersections.BX.Display.mark`. -/
  screen : Sky.Screen B sky T

namespace Display
variable {B : Base} {T : Script K}

/-- In display, `mark` denotes `D.screen.mark D.lift d`. See `ArithmeticIntersections.BX.Ordinary.marking`. -/
def mark [HaveSys] [LengthComplete B.R.G] (D : Display B T)
    (d : Stencil T.samples) : Marking B :=
  D.screen.mark D.lift d

variable [HaveSun] [Full B.R]

/-- Conditions for display with fields `lift`, `screen`. See `ArithmeticIntersections.BX.Display.Valid.rate`, `ArithmeticIntersections.BX.Ordinary.Correct`. -/
structure Valid (D : Display B T) (E : Set Nat.Primes) (r : Lab K → ℝ) : Prop where
  lift : D.lift.Good
  screen : D.screen.Valid E r 1
  mirror : D.sky.Mirror

theorem Valid.rate {D : Display B T} {E r} (h : D.Valid E r) :
    D.sky.gen.rate = r :=
  funext fun _ => (h.screen.rate_eq _).trans (one_mul _)

end Display
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

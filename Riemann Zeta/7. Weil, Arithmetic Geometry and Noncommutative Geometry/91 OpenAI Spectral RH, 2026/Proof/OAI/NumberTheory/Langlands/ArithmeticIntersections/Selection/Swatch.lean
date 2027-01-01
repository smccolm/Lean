-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mark

/-! # A stage carrying a script -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection
open Arith Meters

variable {K : LabelKit}

/-- Data for swatch with fields `stage`, `tape`. See `ArithmeticIntersections.Selection.Swatch.lifts`, `ArithmeticIntersections.Selection.Swatch.Valid.issue`. -/
structure Swatch (B : Base) [HaveSys] [LengthComplete B.R.G]
    (o : Loom K) (T : Script K) where
  /-- Field of `Swatch` with type `Stage B o`. See `ArithmeticIntersections.Selection.Swatch.lifts`, `ArithmeticIntersections.Selection.Swatch.Valid.issue`. -/
  stage : Stage B o
  /-- Field of `Swatch` with type `Tape stage T`. See `ArithmeticIntersections.Selection.Swatch.lifts`, `ArithmeticIntersections.Selection.Swatch.Valid.realize`. -/
  tape : Tape stage T

namespace Swatch
variable {B : Base} {o : Loom K} {T : Script K}

section
variable [HaveSys] [LengthComplete B.R.G] (P : Swatch B o T)

/-- In swatch, `mark` denotes `P.tape.mark d`. See `ArithmeticIntersections.Selection.Swatch.lifts`, `ArithmeticIntersections.Selection.Swatch.Valid.issue`. -/
abbrev mark (d : Stencil T.samples) : Marking B := P.tape.mark d

/-- In swatch, `Tight` denotes `P.tape.Tight E`. -/
abbrev Tight (E : Set Nat.Primes) : Prop := P.tape.Tight E

end

/-- In swatch, `Level` denotes `P.tape.Level`. See `ArithmeticIntersections.Selection.Swatch.Valid.level`. -/
abbrev Level [HaveSys] [Coherent B.R] (P : Swatch B o T) : Prop := P.tape.Level

variable [HaveSun] [Full B.R] (P : Swatch B o T)

/-- Does not require `Level`, although in applications over base
arithmetics in good standing, it too can be recovered by
selection (when E nonempty). -/
structure Valid (E : Set Nat.Primes) : Prop where
  stage : P.stage.Valid
  tape : P.tape.Valid E

end Swatch
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

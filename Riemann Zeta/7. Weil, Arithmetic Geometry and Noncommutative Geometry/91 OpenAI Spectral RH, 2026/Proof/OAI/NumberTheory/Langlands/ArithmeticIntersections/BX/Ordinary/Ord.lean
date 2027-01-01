-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Display
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Script
public import OAI.NumberTheory.Langlands.StrongStencil

/-! # Ordinary payload -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith

/-- In ord, `Ordinary` denotes `Display B (First.narrow o T C)`. See `ArithmeticIntersections.BX.Ordinary.Correct`, `ArithmeticIntersections.BX.Ordinary.marking`. -/
abbrev Ordinary (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (C : GField → ℝ) (o : OrdFrame) :=
  Display B (First.narrow o T C)

variable {B : Base} {T : PlaceTower} {C : GField → ℝ} {o : OrdFrame}

/-- In ord, `marking` denotes `D.mark (Meters.Ordinary.strong o)`. -/
def Ordinary.marking [HaveSys] [LengthComplete B.R.G] (D : Ordinary B T C o) : Marking B :=
  D.mark (Meters.Ordinary.strong o)

/-- In ord, `Correct` denotes `D.Valid Set.univ o.labScale.rate`. -/
abbrev Ordinary.Correct [HaveSun] [Full B.R] (D : Ordinary B T C o) : Prop :=
  D.Valid Set.univ o.labScale.rate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

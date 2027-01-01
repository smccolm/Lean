-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Dial
import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Hit

/-!
# Calibrated tape from a narrow screen

This `Plate` is our first complete stage before using prime distribution.
Its machine has actual slots and the comparison to the reader is installed.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

variable [Fire] {o : OrdFrame} {B : Base} {T : PlaceTower} {C : GField → ℝ}
  {N : Sky o.kit B.R} [B.Regular] [N.Good]

/-- Data for plate with fields `screen`, `valid`. See `ArithmeticIntersections.First.scalar`, `ArithmeticIntersections.First.survey`. -/
structure Plate (N : Sky o.kit B.R) (T : PlaceTower) (C : GField → ℝ) where
  /-- Field of `Plate` with type `Sky.Screen B N (narrow o T C)`. See `ArithmeticIntersections.First.Plate.dial`. -/
  screen : Sky.Screen B N (narrow o T C)
  valid : screen.Valid Set.univ o.labScale.rate 1

namespace Plate

open ArithmeticGeometry.Langlands

variable (P : Plate N T C)

/-- In plate, `dial` denotes `Dial.install P.valid`. See `ArithmeticIntersections.First.Plate.on`, `ArithmeticIntersections.First.Plate.console`. -/
abbrev dial := Dial.install P.valid
/-- In plate, `console` denotes `P.dial.S`. See `ArithmeticIntersections.First.Plate.fit`, `ArithmeticIntersections.First.Plate.run`. -/
abbrev console := P.dial.S

omit [Fire] [B.Regular] [N.Good] in
lemma on : P.dial.On Set.univ := P.valid

/-- Construction for plate used in `ArithmeticIntersections.First.Plate.machine`. -/
def slots : Machine.SlotsOf P.console.base.toEngine :=
  letI : Nonempty (Machine.SlotsOf P.console.base.toEngine) := ⟨P.console.base.slot⟩
  Classical.epsilon fun s => (P.console.base.load s).Calibrated P.console.roller

/-- In plate, `machine` denotes `P.console.base.load P.slots`. See `ArithmeticIntersections.First.Plate.amp`, `ArithmeticIntersections.First.Plate.fit`. -/
@[instance_reducible] def machine := P.console.base.load P.slots

lemma run [N.Grouped] : P.console.Valid Set.univ := P.on.valid

variable [N.Grouped] [B.R.Grouping] [B.R.GroupingEval] [BoxBranchAPI] [ReadTheory]

lemma calibrated : P.machine.Calibrated P.console.roller := by
  have narrow : ∀ c : Case o, c.Narrow → P.console.roller.Shot Set.univ C c :=
    fun c hc => P.on.hit ⟨c,hc⟩ trivial ((c.narrow_iff.mp hc).le)
  exact Classical.epsilon_spec (P.console.base.exists_calibrated _ P.run.works narrow
    (ReadTheory.separates o))

lemma amp : P.machine.Amp :=
  P.calibrated.amplify P.run.amp

end Plate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

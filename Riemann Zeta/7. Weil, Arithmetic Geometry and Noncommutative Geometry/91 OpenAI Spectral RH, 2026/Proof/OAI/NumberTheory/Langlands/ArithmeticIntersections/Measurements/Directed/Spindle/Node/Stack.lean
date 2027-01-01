-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle.TieShelf

/-! Normalizing raw spindles. -/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {I : Type} {c : Clock I}
  {w : Marks I C}
  (J : Ribbon C)

namespace Node

/-- Construction for stack used in `ArithmeticIntersections.Measurements.Directed.Spindle.Spring.drip`, `ArithmeticIntersections.Measurements.Directed.Spindle.Spring.old_call`. -/
def stack (X : Node c w) (i : I) : C :=
  Node.ind (motive := fun _ ↦ C)
    (tUnit C)
    (fun a ↦ (shelf J a.wire i).obj)
    (fun v ↦ J.hold (v.val i) (v.energy i))
    (fun _ _ x y ↦ x ⊗ₒ y) X

/-- Construction for stack used in `ArithmeticIntersections.Measurements.Directed.Spindle.Spring.drip`, `ArithmeticIntersections.Measurements.Directed.Spindle.Spring.old_call`. -/
def tie (X : Node c w) (i : I) :
    J.Tie (X.obj i) (X.energy i) (X.stack J i) :=
  Node.ind (motive := fun X ↦ J.Tie (X.obj i) (X.energy i) (X.stack J i))
    (.unit J)
    (fun a ↦ tieShelf J a i)
    (fun v ↦ .refl J (v.val i) (v.energy i))
    (fun _ _ x y ↦ x.pair y) X

end Node

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Spindle

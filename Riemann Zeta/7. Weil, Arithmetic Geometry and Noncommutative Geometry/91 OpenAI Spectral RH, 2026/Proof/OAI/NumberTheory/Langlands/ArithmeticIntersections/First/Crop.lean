-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Pull
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow

/-!
# Cropping an arithmetic row

The restriction at one search step is a saturated mono followed by
tensoring (to normalize the rank). It induces real operations on local
metric systems before clipping. We record a mode of convergence useful
for these crops.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open Arith Filter
open scoped Ac _root_.Topology

variable {R : Arith}

/-- Data for crop with fields `row`, `tensor`. See `ArithmeticIntersections.First.Seen`, `ArithmeticIntersections.First.Tagged`. -/
structure Crop (X : Row R.B) where
  /-- Field of `Crop` with type `Row R.B`. See `ArithmeticIntersections.First.Crop.cut`, `ArithmeticIntersections.First.Crop.out`. -/
  row : Row R.B
  /-- Field of `Crop` with type `Row R.B`. See `ArithmeticIntersections.First.Crop.cut`, `ArithmeticIntersections.First.Crop.out`. -/
  tensor : Row R.B
  /-- Field of `Crop` with type `Mor row.bdl.obj X.bdl.obj`. See `ArithmeticIntersections.First.Crop.cut`, `ArithmeticIntersections.First.Crop.localize`. -/
  i : Mor row.bdl.obj X.bdl.obj
  sat : i.SatMono

variable [R.Complete] [LMS.CompletionTheory.{0}]

namespace Crop

variable {X : Row R.B} (c : Crop X)

/-- In crop, `out` denotes `c.row * c.tensor`. See `ArithmeticIntersections.First.Crop.cap`, `ArithmeticIntersections.First.Crop.cut`. -/
abbrev out := c.row * c.tensor

/-- In crop, `localize` denotes `v.system.mul (v.pull c.sat x) 0`. See `ArithmeticIntersections.First.Crop.cap`. -/
def localize (v : R.Place) (x : v.system X) : v.system c.out :=
  v.system.mul (v.pull c.sat x) 0

/-- In crop, `cap` denotes `c.localize v x ⊓ BT.shift 0 b`. See `ArithmeticIntersections.First.Seen`, `ArithmeticIntersections.First.Dock.cap`. -/
def cap (v : R.Place) (x : v.system X) (b : ℝ) : v.system c.out :=
  c.localize v x ⊓ BT.shift 0 b

end Crop

variable {I : Type} {U : UFrame I}
  {p : Passage U (fun _ => R) R}
  {A : I → Row R.B} {X : R.Bundle} {v : R.Place}

/-- Window limit after lower clipping, with a vanishing lower tail. -/
structure Climbs
    (br : PlaceBridge p (fun _ => v) v) (q : Bridge p (fun i => (A i).bdl) X)
    (b : ℝ) (z : ∀ i, v.system (A i)) (x : v.Lat X) : Prop where
  dry : Tendsto (fun i => dist (z i) (z i ⊔ 0)) U.f (𝓝 0)
  win : ∃ Y : ∀ i, Sb (v.reduce 0 b (A i).bdl.obj),
    (∀ i, (v.grow 0 b (A i).bdl (Y i)).pt = z i ⊔ 0) ∧
    v.grow 0 b X (br.win q 0 b Y) = x

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

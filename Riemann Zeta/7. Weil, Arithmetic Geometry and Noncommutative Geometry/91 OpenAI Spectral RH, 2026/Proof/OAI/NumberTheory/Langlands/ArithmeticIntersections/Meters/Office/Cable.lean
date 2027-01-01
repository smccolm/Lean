-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.Orchestra
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.OneNight

/-!
# The circuit and its matrices
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

namespace Office
open Patchwork
variable (o : Office d)

/-- In cable, `Word` denotes `o.V.story.Word`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.entry`. -/
abbrev Word := o.V.story.Word
/-- In cable, `Label` denotes `o.row.lLab.flat`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.entry`. -/
abbrev Label := o.row.lLab.flat

/-- Label identification. -/
def jack (s : ℕ) : o.row.lLab.flat s ≃ o.Word s :=
  (Equiv.uniqueProd _ Unit).trans (o.V.word s)

/-- In cable, `trunk` denotes `tRUnit _`. See `ArithmeticIntersections.Meters.Office.plug`, `ArithmeticIntersections.Meters.Office.cable`. -/
abbrev trunk : IsoA o.row.lBase.obj o.A.obj :=
  tRUnit _

/-- In cable, `core` denotes `⟨_,TFun.id _⟩`. See `ArithmeticIntersections.Meters.Office.in_place`, `ArithmeticIntersections.Meters.Office.cable`. -/
@[instance_reducible] def core (s : ℕ) : Projection o.K s :=
  ⟨_,TFun.id _⟩

/-- In cable, `Auto` denotes `Mor o.row.obj o.row.obj`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.chain`. -/
abbrev Auto := Mor o.row.obj o.row.obj

/-- Evaluate a morphism of the category with sensors on the word labels, over the base. -/
def cable (m : o.Auto) (s : ℕ) (x y : o.Label s) : Mor o.A.obj o.A.obj :=
  o.trunk.inv ≫ₐ
    (o.core s).map o.row o.row m x y ≫ₐ
    o.trunk.hom

/-- In cable, `circuit` denotes `fun s l => B.R.bs.incl.map (o.cable m s ((o.jack s).symm l.1) ((o.jack s).symm l.2))`. See `ArithmeticIntersections.Meters.Office.entry`, `ArithmeticIntersections.Meters.Office.circuit_entry`. -/
def circuit (m : o.Auto) : o.Circuit :=
  fun s l => B.R.bs.incl.map (o.cable m s ((o.jack s).symm l.1) ((o.jack s).symm l.2))

/-- In cable, `line` denotes `o.circuit o.e.inv`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.casts`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.finance`. -/
def line := o.circuit o.e.inv

variable (p : Nat.Primes)

/-- In cable, `plug` denotes `(Harp.atBs (B.prime p)).iso o.trunk`. See `ArithmeticIntersections.Meters.Office.Side.fan`, `ArithmeticIntersections.Meters.Office.Side.collect`. -/
abbrev plug : IsoA ((Harp.atBs (B.prime p)) o.row.lBase.obj) (Harp.port p o.A) :=
  (Harp.atBs (B.prime p)).iso o.trunk

lemma in_place (s) (m : o.Auto) (x y) :
    (Harp.atBs (B.prime p)).map ((o.core s).map o.row o.row m x y) =
      (o.proj p s).map o.row o.row m x y := by
  induction m using o.K.mor_induction o.row.pure o.row.pure with
  | zero => rw [map_zero, map_zero, Mat.zero_apply, AF.map_zero]; rfl
  | add _ _ hi hj =>
    rw [map_add, map_add, Mat.add_apply,Mat.add_apply, AF.map_add, hi,hj]
  | single =>
    rw [Projection.map_single, Projection.map_single, Mat.jump, Mat.jump]
    split
    · rfl
    · rw [AF.map_zero]

lemma circuit_entry (m : o.Auto) (s) (x y : o.Label s) :
    (B.prime p).atL.map (o.circuit m s (o.jack s x, o.jack s y)) =
      (o.plug p).inv ≫ₐ (o.proj p s).map o.row o.row m x y ≫ₐ (o.plug p).hom := by
  simp only [circuit, Equiv.symm_apply_apply]
  change (Harp.atBs (B.prime p)).map (o.cable ..) = _
  rw [cable,AF.map_seq,AF.map_seq,o.in_place p]
  rfl

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

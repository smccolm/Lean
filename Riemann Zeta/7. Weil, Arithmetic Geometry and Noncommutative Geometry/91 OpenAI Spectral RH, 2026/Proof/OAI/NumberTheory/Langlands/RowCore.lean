-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Row.RowIso
public import OAI.NumberTheory.Langlands.SGBasic

/-!
# Groupoid of rows

`Row.core C : SG` with objects rows and arrows `Row.Iso`. With
`F : SGFun G (Row.core C)`, write `F.row x`, `F.iso g`, `F.mulIso x y`,
`F.unitIso` for expressions already typed in `Row C` resp. `Row.Iso`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open scoped Ac SG

namespace Row

/-- Construction for row core used in `LMS.Rail.map`, `SGFun.iso_id`. -/
@[instance_reducible]
def core (C : Ac) [Tensor C] [Rows C] : SG where
  Carrier := Row C
  Hom := Iso
  id := Iso.refl
  seq := Iso.trans
  inv := Iso.symm
  id_seq := Iso.refl_trans
  seq_id := Iso.trans_refl
  seq_assoc f g h := Iso.ext (Mor.seq_assoc f.hom g.hom h.hom)
  seq_inv := Iso.self_trans_symm
  inv_seq := Iso.symm_trans_self
  unit := 1
  mul := (· * ·)
  tensor := Iso.mul
  tensor_id A B := Iso.ext (tMap_aid A.obj B.obj)
  tensor_seq f f' g g' := Iso.ext (tMap_seq f.hom f'.hom g.hom g'.hom)
  assoc := Iso.mulAssoc
  braid := Iso.mulComm
  lUnit := Iso.oneMul
  rUnit := Iso.mulOne
  assoc_nat f g h := Iso.ext (tAssoc_nat f.hom g.hom h.hom)
  braid_nat f g := Iso.ext (tBraid_nat f.hom g.hom)
  lUnit_nat f := Iso.ext (tLUnit_nat f.hom)
  rUnit_nat f := Iso.ext (tRUnit_nat f.hom)
  pentagon A B D E := Iso.ext (tPentagon A.obj B.obj D.obj E.obj)
  symmetry A B := Iso.ext (tSymmetry A.obj B.obj)
  hexagon A B D := Iso.ext (tHexagon A.obj B.obj D.obj)
  triangle A B := Iso.ext (tTriangle A.obj B.obj)

variable {C : Ac} [Tensor C] [Rows C]

/-- In row core, `ofCore` denotes `x`. See `Row.Iso.ofCore`. -/
@[instance_reducible] def ofCore (x : Row.core C) : Row C := x
/-- In row core, `toCore` denotes `A`. See `Row.Iso.toCore`. -/
@[instance_reducible] def toCore (A : Row C) : Row.core C := A

/-- In row core, `ofCore` denotes `g`. -/
def Iso.ofCore {x y : Row.core C} (g : GA x y) : Iso (ofCore x) (ofCore y) := g
/-- In row core, `toCore` denotes `g`. -/
def Iso.toCore {A B : Row C} (g : Iso A B) : GA A.toCore B.toCore := g

end Row

namespace SGFun

variable {C : Ac} [Tensor C] [Rows C]
variable {G : SG} (F : SGFun G (Row.core C)) {x x' y y' z : G}

/-- In row core, `row` denotes `F x`. See `SGFun.iso_id`, `SGFun.iso_inv`. -/
@[instance_reducible] def row (x : G) : Row C := F x

/-- In row core, `iso` denotes `F.map g`. See `SGFun.iso_id`, `SGFun.iso_inv`. -/
def iso (g : GA x y) : Row.Iso (F.row x) (F.row y) := F.map g

/-- In row core, `mulIso` denotes `F.mul x y`. See `SGFun.mulIso_nat`, `SGFun.mulIso_assoc`. -/
def mulIso (x y : G) : Row.Iso (F.row x * F.row y) (F.row (x ⋄₉ y)) := F.mul x y

/-- In row core, `unitIso` denotes `F.unit`. See `SGFun.mulIso_lUnit`, `SGFun.mulIso_rUnit`. -/
def unitIso : Row.Iso 1 (F.row G.one) := F.unit

@[simp] theorem iso_id (x : G) : F.iso (.id x) = .refl _ := F.map_id x

@[simp] theorem iso_seq (f : GA x y) (g : GA y z) :
    F.iso (f ≫₉ g) = (F.iso f).trans (F.iso g) := F.map_seq f g

@[simp] theorem iso_inv (f : GA x y) : F.iso f.inv = (F.iso f).symm := F.map_inv f

theorem mulIso_nat (f : GA x x') (g : GA y y') :
    ((F.iso f).mul (F.iso g)).trans (F.mulIso _ _) =
      (F.mulIso _ _).trans (F.iso (f ⊗₉ g)) :=
  F.mul_nat f g

end SGFun
end OAI.NumberTheory.Langlands

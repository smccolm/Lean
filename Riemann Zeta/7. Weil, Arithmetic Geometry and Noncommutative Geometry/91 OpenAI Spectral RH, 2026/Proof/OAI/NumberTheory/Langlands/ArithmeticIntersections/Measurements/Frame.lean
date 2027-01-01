-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Clock
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Clock frame

A symmetric monoidal realization of pure wires and their matrices,
as in Paper 1 "Wires". Rank and charge conditions separately.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac
open Filter

variable {I : Type} {c : Clock I} {K : Ac} [Tensor K]

open scoped Classical in
/-- In frame, `moveMatrix` denotes `Matrix.of fun b a ↦ if b = f a then 1 else 0`. See `ArithmeticIntersections.Measurements.moveMatrix_id`, `ArithmeticIntersections.Measurements.shelfMap_move`. -/
def moveMatrix {α β : Type*} (f : α → β) : Matrix β α ℚ :=
  Matrix.of fun b a ↦ if b = f a then 1 else 0

namespace PureWire

/-- In frame, `Mat` denotes `(i : I) → Matrix (Y.idx i) (X.idx i) ℚ`. See `ArithmeticIntersections.Measurements.shelfMap_seq`, `ArithmeticIntersections.Measurements.shelfMul_nat`. -/
abbrev Mat (X Y : PureWire c) :=
  (i : I) → Matrix (Y.idx i) (X.idx i) ℚ

/-- In frame, `idMat` denotes `fun _ ↦ moveMatrix id`. See `ArithmeticIntersections.Measurements.shelfMap_id`, `ArithmeticIntersections.Measurements.Mist.Valve.cancel`. -/
def idMat (X : PureWire c) : Mat X X := fun _ ↦ moveMatrix id

/-- Construction for frame used in `ArithmeticIntersections.Measurements.shelfMap_seq`, `ArithmeticIntersections.Measurements.Frame.seq_apply`. -/
def Mat.seq {X Y Z : PureWire c} (f : Mat X Y) (g : Mat Y Z) : Mat X Z :=
  fun i ↦ letI := Fintype.ofFinite (Y.idx i); g i * f i

/-- In frame, `tensor` denotes `fun i ↦ Matrix.kronecker (f i) (g i)`. See `ArithmeticIntersections.Measurements.shelfMul_nat`. -/
def Mat.tensor {X X' Y Y' : PureWire c} (f : Mat X X') (g : Mat Y Y') :
    Mat (X.tensor Y) (X'.tensor Y') :=
  fun i ↦ Matrix.kronecker (f i) (g i)

end PureWire

/-- Realization data. Off-energy matrices taken to zero. -/
structure Frame (c : Clock I) (K : Ac) [Tensor K] where
  /-- Field of `Frame` with type `PureWire c → K`. See `ArithmeticIntersections.Measurements.Frame.Has.push`, `ArithmeticIntersections.Measurements.Frame.law_pack`. -/
  obj : PureWire c → K
  /-- Field of `Frame` with type `∀ X Y, X.Mat Y → Mor (obj X) (obj Y)`. See `ArithmeticIntersections.Measurements.Frame.has_map`, `ArithmeticIntersections.Measurements.Frame.Law.add_units`. -/
  map : ∀ X Y, X.Mat Y → Mor (obj X) (obj Y)
  /-- Field of `Frame` with type `∀ X Y, IsoA (obj X ⊗ₒ obj Y) (obj (X.tensor Y))`. See `ArithmeticIntersections.Measurements.Frame.Law.has_tensor`, `ArithmeticIntersections.Measurements.Frame.Law.move_tensor`. -/
  mul : ∀ X Y, IsoA (obj X ⊗ₒ obj Y) (obj (X.tensor Y))
  /-- Field of `Frame` with type `IsoA (tUnit K) (obj c.unit)`. See `ArithmeticIntersections.Measurements.Frame.push`, `ArithmeticIntersections.Measurements.Frame.generic`. -/
  unit : IsoA (tUnit K) (obj c.unit)

namespace Frame

instance : CoeFun (Frame c K) (fun _ ↦ PureWire c → K) := ⟨obj⟩

variable (F : Frame c K)

/-- In frame, `move` denotes `F.map X Y fun i ↦ moveMatrix (f i)`. See `ArithmeticIntersections.Measurements.Frame.push_move`, `ArithmeticIntersections.Measurements.Frame.Law.move_id`. -/
def move (X Y : PureWire c) (f : (i : I) → X.idx i → Y.idx i) : Mor (F X) (F Y) :=
  F.map X Y fun i ↦ moveMatrix (f i)

/-- Conditions for frame with fields including `map_congr`, `map_off`. See `ArithmeticIntersections.Measurements.Frame.Law.push`, `ArithmeticIntersections.Measurements.Frame.Law.valid`. -/
structure Law : Prop where
  map_congr {X Y : PureWire c} {f g : X.Mat Y} :
    (∀ᶠ i in c.U.f, f i = g i) → F.map X Y f = F.map X Y g
  map_off {X Y : PureWire c} (h : ¬X.Matches Y) (f : X.Mat Y) : F.map X Y f = 0
  map_id (X : PureWire c) : F.map X X X.idMat = aid _
  map_seq {X Y Z : PureWire c} (h : X.Matches Y) (k : Y.Matches Z)
      (f : X.Mat Y) (g : Y.Mat Z) :
    F.map X Z (f.seq g) = F.map X Y f ≫ₐ F.map Y Z g
  map_add {X Y : PureWire c} (f g : X.Mat Y) :
    F.map X Y (f + g) = F.map X Y f + F.map X Y g
  mul_nat {X X' Y Y' : PureWire c} (h : X.Matches X') (k : Y.Matches Y')
      (f : X.Mat X') (g : Y.Mat Y') :
    F.map X X' f ⊗ₐ F.map Y Y' g ≫ₐ (F.mul X' Y').hom =
      (F.mul X Y).hom ≫ₐ F.map _ _ (f.tensor g)
  assoc (X Y Z : PureWire c) :
    (F.mul X Y).hom ▷ₐ F Z ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ (X.tensor (Y.tensor Z))
        (fun _ u ↦ (u.1.1,u.1.2,u.2)) =
      (tAssoc _ _ _).hom ≫ₐ F X ◁ₐ (F.mul Y Z).hom ≫ₐ (F.mul _ _).hom
  braid (X Y : PureWire c) :
    (F.mul X Y).hom ≫ₐ F.move _ (Y.tensor X) (fun _ ↦ Prod.swap) =
      (tBraid (F X) (F Y)).hom ≫ₐ (F.mul Y X).hom
  lunit (X : PureWire c) :
    F.unit.hom ▷ₐ F X ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ X (fun _ ↦ Prod.snd) = (tLUnit (F X)).hom
  runit (X : PureWire c) :
    F X ◁ₐ F.unit.hom ≫ₐ (F.mul _ _).hom ≫ₐ F.move _ X (fun _ ↦ Prod.fst) = (tRUnit (F X)).hom

/-- Construction for frame used in `ArithmeticIntersections.Measurements.Frame.Has.push`, `ArithmeticIntersections.Measurements.Frame.Law.push`. -/
def push {L : Ac} [Tensor L] (P : TFun K L) : Frame c L where
  obj X := P (F X)
  map X Y f := P.map (F.map X Y f)
  mul X Y := (P.mul (F X) (F Y)).trans (P.iso (F.mul X Y))
  unit := P.unit.trans (P.iso F.unit)

end Frame

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

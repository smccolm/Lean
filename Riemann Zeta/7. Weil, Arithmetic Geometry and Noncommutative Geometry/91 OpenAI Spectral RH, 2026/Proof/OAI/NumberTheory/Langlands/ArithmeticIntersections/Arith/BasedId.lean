-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Based
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.Id

/-! Identity based map. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {C : Ac} {R : Arith}

/-- Construction for based id used in `ArithmeticIntersections.Arith.BasedMap.id`. -/
@[instance_reducible]
protected def BasedAddMap.id (F : AF C R.B) : BasedAddMap F F where
  toAddMap := (Map.id R).toAddMap
  iso := {
    app X := isoObj (.refl (R.obj (F X)))
    natural f := by
      change R.obj.map (F.map f) ≫ₐ aid _ = aid _ ≫ₐ R.obj.map (F.map f)
      simp
  }

variable [Tensor C]

/-- Construction for based id used in `WireSys.ArithModel.res`, `WireSys.ArithModel.liftEnd`. -/
@[instance_reducible]
protected def BasedMap.id (F : TFun C R.B) : BasedMap F F where
  toMap := Map.id R
  iso := (BasedAddMap.id F.toAF).iso
  iso_mul X Y := by
    let f := R.obj.map (F.mul X Y).hom
    change (aid _ ≫ₐ f) ≫ₐ aid _ = aid _ ⊗ₐ aid _ ≫ₐ f
    simp
  iso_unit := by
    let f := R.obj.map F.unit.hom
    change (aid _ ≫ₐ f) ≫ₐ aid _ = f
    simp

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

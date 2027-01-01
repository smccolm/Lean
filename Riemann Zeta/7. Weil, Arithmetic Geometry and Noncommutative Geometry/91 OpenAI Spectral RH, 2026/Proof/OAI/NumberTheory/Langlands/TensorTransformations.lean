-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-! # Transformations and isomorphisms of tensor functors -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C D : Ac}

section

variable [SemTensor C] [SemTensor D]

/-- Data for tensor transformations with fields `mul`. See `TT.id_toSTT`, `STT.pre_toAT`. -/
structure STT (F G : STFun C D) extends AT F.toAF G.toAF where
  mul (X Y : C) :
    (F.mul X Y).hom ≫ₐ app (X ⊗ₒ Y) =
      app X ⊗ₐ app Y ≫ₐ (G.mul X Y).hom

/-- Data for tensor transformations with fields `mul`. See `STI.hom_toAT`, `STI.pre_toAI`. -/
structure STI (F G : STFun C D) extends AI F.toAF G.toAF where
  mul (X Y : C) :
    (F.mul X Y).hom ≫ₐ (app (X ⊗ₒ Y)).hom =
      (app X).hom ⊗ₐ (app Y).hom ≫ₐ (G.mul X Y).hom

end

variable [Tensor C] [Tensor D]

/-- Data for tensor transformations with fields `unit`. See `TT.pre_toSTT`, `TT.seq_toSTT`. -/
structure TT (F G : TFun C D) extends STT F.toSTFun G.toSTFun where
  unit : F.unit.hom ≫ₐ app (tUnit C) = G.unit.hom

/-- Data for tensor transformations with fields `unit`. See `TFun.unit_ti`, `TI.hom_toSTT`. -/
structure TI (F G : TFun C D) extends STI F.toSTFun G.toSTFun where
  unit : F.unit.hom ≫ₐ (app (tUnit C)).hom = G.unit.hom

end OAI.NumberTheory.Langlands

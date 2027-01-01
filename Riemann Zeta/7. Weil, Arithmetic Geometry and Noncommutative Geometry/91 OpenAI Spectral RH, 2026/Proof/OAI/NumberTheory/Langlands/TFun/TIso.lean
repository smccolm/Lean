-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.TransformationBasic

public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! Monoidal natural isomorphisms. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.TFun

open scoped Ac

variable {B C D E : Ac} [Tensor B] [Tensor C] [Tensor D] [Tensor E]

/-- Deprecated; use TI. -/
abbrev TIso (F G : TFun C D) := TI F G

namespace TIso
/-- Construction for tiso used in `TFun.TIso.assoc_toAI`, `ArithmeticIntersections.Arith.ALim.attach`. -/
def assoc (K : TFun B C) (L : TFun C D) (M : TFun D E) :
    TI ((K.seq L).seq M) (K.seq (L.seq M)) where
  toAI := AI.refl ((K.toAF.seq L.toAF).seq M.toAF)
  mul := by simp
  unit := by simp

/-- Construction for tiso used in `TFun.TIso.idSeq_toAI`. -/
def idSeq (F : TFun C D) : TI ((TFun.id _).seq F) F where
  toAI := AI.refl F.toAF
  mul := by simp
  unit := by simp

/-- Construction for tiso used in `TFun.TIso.seqId_toAI`, `ArithmeticIntersections.Arith.ALim.widenStep`. -/
def seqId (F : TFun C D) : TI (F.seq (TFun.id _)) F where
  toAI := AI.refl F.toAF
  mul := by simp
  unit := by simp

@[simp] theorem assoc_toAI (K : TFun B C) (L : TFun C D) (M : TFun D E) :
    (assoc K L M).toAI = AI.refl ((K.toAF.seq L.toAF).seq M.toAF) := rfl

@[simp] theorem idSeq_toAI (F : TFun C D) : (idSeq F).toAI = AI.refl F.toAF := rfl

@[simp] theorem seqId_toAI (F : TFun C D) : (seqId F).toAI = AI.refl F.toAF := rfl

end TIso
end OAI.NumberTheory.Langlands.TFun

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.TensorFunctorComposition
public import OAI.NumberTheory.Langlands.ATBasic
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-! # Composition and whiskering for tensor functor transformations -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {B C D E : Ac}

section
variable [SemTensor B] [SemTensor C] [SemTensor D] [SemTensor E] {F G H : STFun C D}

namespace STT

@[ext]
theorem ext {α β : STT F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr; exact AT.ext h

/-- Construction for transformation basic used in `STT.id_toAT`, `TT.id_toSTT`. -/
def id (F : STFun C D) : STT F F :=
  ⟨AT.id _, by simp⟩

/-- Construction for transformation basic used in `STT.seq_toAT`, `TT.seq_toSTT`. -/
def seq (α : STT F G) (β : STT G H) : STT F H :=
  ⟨α.toAT.seq β.toAT, fun X Y => by
    simp only [AT.seq_app]
    rw [raₐ% α.mul, β.mul, tMap_seq, Mor.seq_assoc]⟩

/-- Construction for transformation basic used in `STT.pre_toAT`, `TT.pre_toSTT`. -/
def pre (P : STFun B C) (α : STT F G) : STT (P.seq F) (P.seq G) :=
  ⟨α.toAT.pre P.toAF, fun _ _ => by
    simp only [STFun.seq_mul, IsoA.trans_hom, AF.iso_hom, AT.pre_app, Mor.seq_assoc]
    rw [α.natural, raₐ% α.mul]⟩

/-- Construction for transformation basic used in `STT.post_toAT`, `TT.post_toSTT`. -/
def post (α : STT F G) (P : STFun D E) : STT (F.seq P) (G.seq P) :=
  ⟨α.toAT.post P.toAF, fun _ _ => by
    simp only [STFun.seq_mul, IsoA.trans_hom, AF.iso_hom, AT.post_app, Mor.seq_assoc]
    rw [← P.map_seq, α.mul, P.map_seq, raₐ% P.mul_nat]⟩

end STT

namespace STI

@[ext]
theorem ext {α β : STI F G} (h : ∀ X, (α.app X).hom = (β.app X).hom) : α = β := by
  cases α; cases β; congr; exact AI.ext h

/-- In transformation basic, `hom` denotes `⟨α.toAI.hom, α.mul⟩`. See `STI.hom_toAT`, `TI.hom_toSTT`. -/
def hom (α : STI F G) : STT F G :=
  ⟨α.toAI.hom, α.mul⟩

/-- In transformation basic, `refl` denotes `⟨AI.refl _, (STT.id F).mul⟩`. See `STI.refl_toAI`, `TI.refl_toSTI`. -/
def refl (F : STFun C D) : STI F F :=
  ⟨AI.refl _, (STT.id F).mul⟩

/-- Construction for transformation basic used in `STI.symm_toAI`, `TI.symm_toSTI`. -/
def symm (α : STI F G) : STI G F :=
  ⟨α.toAI.symm, fun X Y =>
    IsoA.inv_natural (e := (α.app X).tensor (α.app Y)) (α.mul X Y)⟩

/-- In transformation basic, `trans` denotes `⟨α.toAI.trans β.toAI, (α.hom.seq β.hom).mul⟩`. See `STI.trans_toAI`, `TI.trans_toSTI`. -/
def trans (α : STI F G) (β : STI G H) : STI F H :=
  ⟨α.toAI.trans β.toAI, (α.hom.seq β.hom).mul⟩

/-- In transformation basic, `pre` denotes `⟨α.toAI.pre P.toAF, (α.hom.pre P).mul⟩`. See `STI.pre_toAI`, `TI.pre_toSTI`. -/
def pre (P : STFun B C) (α : STI F G) : STI (P.seq F) (P.seq G) :=
  ⟨α.toAI.pre P.toAF, (α.hom.pre P).mul⟩

/-- In transformation basic, `post` denotes `⟨α.toAI.post P.toAF, (α.hom.post P).mul⟩`. See `STI.post_toAI`, `TI.post_toSTI`. -/
def post (α : STI F G) (P : STFun D E) : STI (F.seq P) (G.seq P) :=
  ⟨α.toAI.post P.toAF, (α.hom.post P).mul⟩

end STI

/-- In transformation basic, `iso` denotes `⟨α.toAT.iso h, α.mul⟩`. See `TT.iso`. -/
noncomputable def STT.iso (α : STT F G) (h : ∀ X, (α.app X).IsIso) : STI F G :=
  ⟨α.toAT.iso h, α.mul⟩

namespace STT

@[simp] theorem id_toAT (F : STFun C D) : (id F).toAT = AT.id _ := rfl

@[simp] theorem seq_toAT (α : STT F G) (β : STT G H) :
    (α.seq β).toAT = α.toAT.seq β.toAT := rfl

@[simp] theorem pre_toAT (α : STT F G) (P : STFun B C) :
    (α.pre P).toAT = α.toAT.pre P.toAF := rfl

@[simp] theorem post_toAT (α : STT F G) (P : STFun D E) :
    (α.post P).toAT = α.toAT.post P.toAF := rfl

end STT

namespace STI

@[simp] theorem hom_toAT (α : STI F G) : α.hom.toAT = α.toAI.hom := rfl

@[simp] theorem refl_toAI (F : STFun C D) : (refl F).toAI = AI.refl _ := rfl

@[simp] theorem symm_toAI (α : STI F G) : α.symm.toAI = α.toAI.symm := rfl

@[simp] theorem trans_toAI (α : STI F G) (β : STI G H) :
    (α.trans β).toAI = α.toAI.trans β.toAI := rfl

@[simp] theorem pre_toAI (α : STI F G) (P : STFun B C) :
    (α.pre P).toAI = α.toAI.pre P.toAF := rfl

@[simp] theorem post_toAI (α : STI F G) (P : STFun D E) :
    (α.post P).toAI = α.toAI.post P.toAF := rfl

end STI

end

variable [Tensor B] [Tensor C] [Tensor D] [Tensor E] {F G H : TFun C D}

namespace TT

@[ext]
theorem ext {α β : TT F G} (h : ∀ X, α.app X = β.app X) : α = β := by
  cases α; cases β; congr; exact STT.ext h

/-- Construction for transformation basic used in `TT.id_toSTT`. -/
def id (F : TFun C D) : TT F F :=
  ⟨STT.id _, by simp⟩

/-- Construction for transformation basic used in `TT.seq_toSTT`. -/
def seq (α : TT F G) (β : TT G H) : TT F H :=
  ⟨α.toSTT.seq β.toSTT, by simp [← Mor.seq_assoc, unit]⟩

/-- Construction for transformation basic used in `TT.pre_toSTT`. -/
def pre (P : TFun B C) (α : TT F G) : TT (P.seq F) (P.seq G) :=
  ⟨α.toSTT.pre P.toSTFun, by
    simp only [TFun.seq_unit, IsoA.trans_hom, AF.iso_hom, STT.pre_toAT, AT.pre_app]
    rw [Mor.seq_assoc, α.natural, raₐ% α.unit]⟩

/-- Construction for transformation basic used in `TT.post_toSTT`. -/
def post (α : TT F G) (P : TFun D E) : TT (F.seq P) (G.seq P) :=
  ⟨α.toSTT.post P.toSTFun, by
    simp only [TFun.seq_unit, IsoA.trans_hom, AF.iso_hom, STT.post_toAT, AT.post_app]
    rw [Mor.seq_assoc, ← P.map_seq, α.unit]⟩

end TT

namespace TI

@[ext]
theorem ext {α β : TI F G} (h : ∀ X, (α.app X).hom = (β.app X).hom) : α = β := by
  cases α; cases β; congr; exact STI.ext h

/-- In transformation basic, `hom` denotes `⟨α.toSTI.hom, α.unit⟩`. See `TI.hom_toSTT`. -/
def hom (α : TI F G) : TT F G := ⟨α.toSTI.hom, α.unit⟩

/-- In transformation basic, `refl` denotes `⟨STI.refl _, (TT.id F).unit⟩`. See `TI.refl_toSTI`. -/
def refl (F : TFun C D) : TI F F :=
  ⟨STI.refl _, (TT.id F).unit⟩

/-- Construction for transformation basic used in `TI.symm_toSTI`, `TFun.η`. -/
def symm (α : TI F G) : TI G F :=
  ⟨α.toSTI.symm, by rw [← α.unit]; simp⟩

/-- In transformation basic, `trans` denotes `⟨α.toSTI.trans β.toSTI, (α.hom.seq β.hom).unit⟩`. See `TI.trans_toSTI`. -/
def trans (α : TI F G) (β : TI G H) : TI F H :=
  ⟨α.toSTI.trans β.toSTI, (α.hom.seq β.hom).unit⟩

/-- In transformation basic, `pre` denotes `⟨α.toSTI.pre P.toSTFun, (α.hom.pre P).unit⟩`. See `TI.pre_toSTI`, `TI.prePair`. -/
def pre (P : TFun B C) (α : TI F G) : TI (P.seq F) (P.seq G) :=
  ⟨α.toSTI.pre P.toSTFun, (α.hom.pre P).unit⟩

/-- In transformation basic, `post` denotes `⟨α.toSTI.post P.toSTFun, (α.hom.post P).unit⟩`. See `TI.post_toSTI`, `ArithmeticIntersections.Arith.BasedTMap.cTI`. -/
def post (α : TI F G) (P : TFun D E) : TI (F.seq P) (G.seq P) :=
  ⟨α.toSTI.post P.toSTFun, (α.hom.post P).unit⟩

end TI

/-- In transformation basic, `iso` denotes `⟨α.toSTT.iso h, α.unit⟩`. -/
noncomputable def TT.iso (α : TT F G) (h : ∀ X, (α.app X).IsIso) : TI F G :=
  ⟨α.toSTT.iso h, α.unit⟩

namespace TT

@[simp] theorem id_toSTT (F : TFun C D) : (id F).toSTT = STT.id _ := rfl

@[simp] theorem seq_toSTT (α : TT F G) (β : TT G H) :
    (α.seq β).toSTT = α.toSTT.seq β.toSTT := rfl

@[simp] theorem pre_toSTT (α : TT F G) (P : TFun B C) :
    (α.pre P).toSTT = α.toSTT.pre P.toSTFun := rfl

@[simp] theorem post_toSTT (α : TT F G) (P : TFun D E) :
    (α.post P).toSTT = α.toSTT.post P.toSTFun := rfl

end TT

namespace TI

@[simp] theorem hom_toSTT (α : TI F G) : α.hom.toSTT = α.toSTI.hom := rfl

@[simp] theorem refl_toSTI (F : TFun C D) : (refl F).toSTI = STI.refl _ := rfl

@[simp] theorem symm_toSTI (α : TI F G) : α.symm.toSTI = α.toSTI.symm := rfl

@[simp] theorem trans_toSTI (α : TI F G) (β : TI G H) :
    (α.trans β).toSTI = α.toSTI.trans β.toSTI := rfl

@[simp] theorem pre_toSTI (α : TI F G) (P : TFun B C) :
    (α.pre P).toSTI = α.toSTI.pre P.toSTFun := rfl

@[simp] theorem post_toSTI (α : TI F G) (P : TFun D E) :
    (α.post P).toSTI = α.toSTI.post P.toSTFun := rfl

end TI

end OAI.NumberTheory.Langlands

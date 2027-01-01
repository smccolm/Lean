-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Simulation.Peel
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Names by formal arrows

We will apply to the page category.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open scoped Ac
open Simulation

variable {C D E : Ac.{0}} [Tensor C] [Tensor D] [Tensor E] [Abel C] [Abel E]
  (J : TFun C D) (i : TFun C E)

/-- Data for cast with fields `A`, `f`. See `FundamentalCurve.Quill.doff`, `FundamentalCurve.Quill.fray`. -/
structure Cast (X : C) where
  /-- Field of `Cast` with type `D`. See `FundamentalCurve.Quill.Reel.bass`, `FundamentalCurve.Quill.Reel.cost`. -/
  A : D
  /-- Field of `Cast` with type `Mor A (J X)`. See `FundamentalCurve.Quill.Reel.tandem`, `FundamentalCurve.Quill.Reel.duet_eq`. -/
  f : Mor A (J X)

/-- Construction for cast used in `FundamentalCurve.Quill.Reel.old`, `FundamentalCurve.Quill.Reel.left`. -/
def castOps : Ops (Cast J) where
  old U := ⟨_,J.map U.incl⟩
  push f x := ⟨_,x.f ≫ₐ J.map f⟩
  plus x y := ⟨_,bip.desc x.f y.f⟩
  both x y := ⟨_,x.f ⊗ₐ y.f ≫ₐ (J.mul ..).hom⟩
  both_push f g x y := by rw [← tMap_seq_tMap, Mor.seq_assoc, J.mul_nat,Mor.seq_assoc]
  push_id x := by rw [J.map_aid,Mor.seq_aid]

omit [Tensor D] [Tensor E] in
theorem splitRange (F : AF D E) {A B Z : D} (f : Mor A Z) (g : Mor B Z) :
    (F.map (bip.desc f g)).range = (F.map f).range ⊔ (F.map g).range := by
  rw [← bip.range_desc,← F.bipIso_desc,(F.bipIso A B).inv_epic.range_seq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill

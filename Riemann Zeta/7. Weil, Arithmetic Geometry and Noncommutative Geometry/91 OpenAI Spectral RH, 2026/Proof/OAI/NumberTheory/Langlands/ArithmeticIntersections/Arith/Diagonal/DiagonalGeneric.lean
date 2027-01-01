-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.AbelSbBasic

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal.Diagonal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.TransformationBasic
public import OAI.NumberTheory.Langlands.FunctorStrict

/-! Generic comparison for arithmetic diagonals, on bundles. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

open scoped Ac

variable {I : Type} {U : UFrame I} {R S L : Arith}
    {p : Passage U (fun _ => R) S} {m : Map R S}

/-- In diagonal generic, `seqBund` denotes `p.closed.sub.liftT (.pi fun _ => .id R.B) (fun X => (d.bridge X).ui)`. See `ArithmeticIntersections.Arith.Diagonal.side_hom`, `ArithmeticIntersections.Arith.Diagonal.side_push`. -/
@[instance_reducible]
def seqBund (d : Diagonal p m) : TFun R.B (UISeq p.closed) :=
  p.closed.sub.liftT (.pi fun _ => .id R.B) (fun X => (d.bridge X).ui)

private theorem bridgeCongr {A} {B : S.Bundle} {b c : Bridge p A B} (h : b = c) :
    b.iso.hom = c.iso.hom := by subst h; rfl

/-- Construction for diagonal generic used in `ArithmeticIntersections.Arith.Diagonal.seqBundTI`. -/
@[instance_reducible]
def bundIso (d : Diagonal p m) (X : R.B) :
    IsoA (p.bundleT (d.seqBund X)) (m.bundleT X) :=
  let i := (d.bridge X).iso
  ⟨i.hom, i.inv, i.hom_inv, i.inv_hom⟩

/-- Construction for diagonal generic used in `ArithmeticIntersections.Arith.Diagonal.toRight`, `ArithmeticIntersections.Arith.Port.Sender.diagonal`. -/
def seqBundTI (d : Diagonal p m) : TI (d.seqBund.seq p.bundleT) m.bundleT where
  app := bundIso d
  natural {X Y} f :=
    ((d.bundIso X).hom_seq_eq_iff.mpr (d.mor _ _ (R.obj.map f)).symm).symm
  mul X Y := by
    let e := p.bundleT.mul (d.seqBund X) (d.seqBund Y)
    change (e.hom ≫ₐ p.bundleT.map (aid _)) ≫ₐ _ = _
    erw [AF.map_aid, Mor.seq_aid, e.hom_seq_eq_iff]
    have h : (d.bundIso (X ⊗ₒ Y)).hom =
        (e.inv ≫ₐ (d.bundIso X).hom ⊗ₐ (d.bundIso Y).hom) ≫ₐ (m.bundleT.mul X Y).hom :=
      bridgeCongr (d.tensor X Y)
    exact h.trans (Mor.seq_assoc ..)
  unit := by
    change (p.bundleT.unit.hom ≫ₐ p.bundleT.map (aid _)) ≫ₐ _ = _
    erw [AF.map_aid, Mor.seq_aid, IsoA.hom_seq_eq_iff]
    exact bridgeCongr d.unit

variable {s : Map S L} {l : ALim U (fun _ => R) s} (d : Diagonal l.pass m)

/-- In diagonal generic, `idGen` denotes `(Map.id S).bundleGenTI.symm.copyEnds (TFun.seq_id _) rfl`. See `ArithmeticIntersections.Arith.Diagonal.toRight`. -/
def idGen (S : Arith) : TI S.genT ((Map.id S).bundleT.seq S.genT) :=
  (Map.id S).bundleGenTI.symm.copyEnds (TFun.seq_id _) rfl

/-- Construction for diagonal generic used in `ArithmeticIntersections.Arith.Diagonal.toRight_hom`, `ArithmeticIntersections.Arith.Diagonal.sideTI`. -/
def toRight :
    TI (d.seqBund.seq (l.b.seq S.genT)) (R.genT.seq m.gT) :=
  (((idGen S).pre l.b).pre d.seqBund).trans
    (((d.seqBundTI.post S.genT).copyEnds (by
      rw [TFun.seq_assoc, show l.pass.bundleT = l.b.seq (Map.id S).bundleT from rfl,
        TFun.seq_assoc]) rfl).trans m.bundleGenTI)

private theorem toRight_hom (X : R.Bundle) :
    (d.toRight.app X).hom = (d.bridge X).right.hom := by
  change aid _ ≫ₐ (d.bridge X).right.hom ≫ₐ aid _ = _
  rw [Mor.seq_aid, Mor.aid_seq]

/-- In diagonal generic, `sideTI` denotes `(l.fiber.symm.pre d.seqBund).trans ((d.toRight.post s.gT).copyEnds (TFun.seq_assoc ..) rfl)`. See `ArithmeticIntersections.Arith.Diagonal.side_hom`, `ArithmeticIntersections.Arith.Diagonal.side_push`. -/
def sideTI :
    TI (d.seqBund.seq (l.closed.genT.seq l.g)) ((R.genT.seq m.gT).seq s.gT) :=
  (l.fiber.symm.pre d.seqBund).trans
    ((d.toRight.post s.gT).copyEnds (TFun.seq_assoc ..) rfl)

theorem side_hom (X : R.Bundle) :
    (d.sideTI.app X).hom =
      (d.bridge X).left.inv ≫ₐ s.g.map (d.bridge X).right.hom := by
  change _ ≫ₐ s.g.map (d.toRight.app X).hom = _
  rw [d.toRight_hom]
  rfl

theorem side_push (X : R.Bundle) (p : ∀ _ : I, X.Cut) :
    (d.sideTI.app X).hom.push (l.gCut (d.bridge X).ui.gen p) =
      (s.g.map (d.bridge X).right.hom).push (l.wideCut (d.bridge X).ui p) := by
  erw [d.side_hom, Mor.seq_push]
  erw [← (d.bridge X).left.pull_eq_push]
  rfl

theorem side_const (X : R.Bundle) (p : X.Cut) :
    (d.sideTI.app X).hom.push (l.gCut (d.bridge X).ui.gen (fun _ => p)) =
      s.g.sub (m.g.sub p) := by
  rw [d.side_push]
  obtain ⟨z,hz,h⟩ := d.cut X p
  change (d.bridge X).right.hom.push ((AF.id _).sub z) = _ at h
  rw [AF.id_sub] at h
  erw [← h, s.exactG.sub_push, hz]
  rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Diagonal

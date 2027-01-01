-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ExtensionRowFun
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleTI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceSeq

/-!
# Composition comparison on bundle rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

open scoped Ac

variable {R S T : Arith}

/-- In bundle row seq, `idBundleRow` denotes `⟨(idBundleTI R).app A.obj, rfl⟩`. See `ArithmeticIntersections.Arith.Map.id_loc`, `ArithmeticIntersections.Arith.Map.idBundleRow_gen`. -/
def idBundleRow (A : Row R.B) : ((id R).bundleR.row A).Iso A :=
  ⟨(idBundleTI R).app A.obj, rfl⟩

/-- In bundle row seq, `seqBundleRow` denotes `⟨(m.seqBundleTI n.toTMap).app A.obj, rfl⟩`. See `ArithmeticIntersections.Arith.Map.seq_loc`, `ArithmeticIntersections.Arith.Map.seqBundleRow_gen`. -/
def seqBundleRow (m : Map R S) (n : Map S T) (A : Row R.B) :
    ((m.seq n).bundleR.row A).Iso (n.bundleR.row (m.bundleR.row A)) :=
  ⟨(m.seqBundleTI n.toTMap).app A.obj, rfl⟩

private theorem gen_refl (A : R.Bundle) : A.mapIso A (.refl _) = IsoA.refl _ := by
  apply IsoA.ext
  exact A.map_aid

theorem idBundleRow_gen (A : Row R.B) : (idBundleRow A).bdlGen = IsoA.refl A.bdl.gen := by
  exact (id_cmp A.bdl A.bdl (.refl _)).trans (gen_refl A.bdl)

theorem seqBundleRow_gen (m : Map R S) (n : Map S T) (A : Row R.B) :
    (seqBundleRow m n A).bdlGen = IsoA.refl (n.g (m.g A.bdl.gen)) := by
  exact (m.seq_cmp' n.toAddMap A.bdl (n.bundle (m.bundle A.bdl)) (.refl _)).trans (gen_refl (n.bundle (m.bundle A.bdl)))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.BiAF

/-!
# Tensor as a bifunctor
-/

@[expose] public section

namespace OAI.CategoryTheory.Langlands

open NumberTheory.Langlands

/-- In tensor bifunctor, `tensorBi` denotes `⟨tObj, tMap, tMap_aid, tMap_seq, add_tMap, tMap_add⟩`. See `DenseBuild.lift`, `DenseBuild.Fit.draft`. -/
@[instance_reducible] def tensorBi (C : Ac) [SemTensor C] : BiAF C C C :=
  ⟨tObj, tMap, tMap_aid, tMap_seq, add_tMap, tMap_add⟩

end OAI.CategoryTheory.Langlands

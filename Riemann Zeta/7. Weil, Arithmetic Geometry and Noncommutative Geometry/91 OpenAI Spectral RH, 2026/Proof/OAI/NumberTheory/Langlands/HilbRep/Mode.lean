-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.HilbRep.Isotypic
public import OAI.NumberTheory.Langlands.TimeMode.Mode

/-! Isotypic subspaces at time modes. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {K : Type*} [Group K] [TopologicalSpace K] (H : HilbRep (TimeGroup K))

/-- In mode, `mode` denotes `H.Isotypic p.urep`. See `HilbRep.LevelMap.fixed`, `HilbRep.ProLie.mode_eq`. -/
abbrev mode (p : TimeMode K) := H.Isotypic p.urep

/-- In mode, `DenseModes` denotes `Dense ((⨆ p, H.mode p : Submodule ℂ H) : Set H)`. See `HilbRep.LevelMap.range_le`, `HilbRep.ProLie.denseModes`. -/
def DenseModes : Prop :=
  Dense ((⨆ p, H.mode p : Submodule ℂ H) : Set H)

end OAI.NumberTheory.Langlands.HilbRep

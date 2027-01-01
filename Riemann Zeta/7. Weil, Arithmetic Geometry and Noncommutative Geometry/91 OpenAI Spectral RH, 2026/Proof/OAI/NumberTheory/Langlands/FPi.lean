-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Lab.Parts
public import OAI.NumberTheory.Langlands.LabelFinite
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Pi.Basic

/-! # Pi type as product label for finite alphabets -/

@[expose] public section

namespace OAI.NumberTheory.Langlands

variable {ι : Type} [Finite ι]

/-- In fpi, `fpi` denotes `Lab.ofFinite (∀ i, A i)`. See `Lab.Parts.fpi_get`, `LatticeModifications.Compression.Msg.pi_m`. -/
abbrev Lab.fpi (A : ι → Lab finiteKit) : Lab finiteKit :=
  Lab.ofFinite (∀ i, A i)

/-- In fpi, `fpi` denotes `ALab.ofFinite (∀ i, A i)`. See `Lab.Parts.isAdd_fpi`, `LatticeModifications.Compression.Mark.pi_J`. -/
abbrev ALab.fpi (A : ι → ALab finiteKit) : ALab finiteKit :=
  ALab.ofFinite (∀ i, A i)

/-- Product coordinates on `Lab.fpi`. Also for `ALab.fpi` by defeq. -/
def Lab.Parts.fpi (A : ι → Lab finiteKit) : Lab.Parts (Lab.fpi A) A where
  get i x := x i
  isMap _ := True.intro
  bij := Function.bijective_id

@[simp] lemma Lab.Parts.fpi_get (A : ι → Lab finiteKit) (i : ι) (x : Lab.fpi A) :
    (Lab.Parts.fpi A).get i x = x i := rfl

end OAI.NumberTheory.Langlands

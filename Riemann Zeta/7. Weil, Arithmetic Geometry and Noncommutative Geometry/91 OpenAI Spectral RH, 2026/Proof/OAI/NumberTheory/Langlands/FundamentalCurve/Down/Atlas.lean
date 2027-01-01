-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Cash
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.TensorMeasured
public import OAI.NumberTheory.Langlands.LengthRanked
public import OAI.NumberTheory.Langlands.Meter.Basic

/-! Ward meter compatibility across word shapes. Ingredients for the law part of
the Gram experiment. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle MeasureTheory
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C]

/-- Data for atlas with fields `n`. See `FundamentalCurve.Down.factory`, `FundamentalCurve.Down.panorama`. -/
structure Atlas (M : ModeAlg) (Λ : Type) [MeasurableSpace Λ] (X : C) where
  /-- Field of `Atlas` with type `Tree) : Meter (Sb (w.eval X)) (Ward M Λ w.pos)`. See `FundamentalCurve.Down.Atlas.atIndex_cell`, `FundamentalCurve.Down.Atlas.Coherent.of_cells`. -/
  n (w : Tree) : Meter (Sb (w.eval X)) (Ward M Λ w.pos)

namespace Atlas

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {X : C} (a : Atlas M Λ X)

/-- Conditions for atlas with fields `size`, `perm`. See `FundamentalCurve.Down.Atlas.Coherent.mu`, `FundamentalCurve.Down.Atlas.Coherent.prob`. -/
structure Coherent : Prop where
  size : len C X = 1
  perm {w v : Tree} (e : w.pos ≃ v.pos) {E} (he : MeasurableSet E) :
    (a.n v).cell (Ward.pull e.toEmbedding ⁻¹' E) =
      (Tree.reindex e X).hom.push ((a.n w).cell E)
  left (w v : Tree) {E} (he : MeasurableSet E) :
    (a.n (w.pair v)).cell
      (Ward.pull (Function.Embedding.inl : w.pos ↪ (w.pair v).pos) ⁻¹' E) =
      (tRight (v.eval X)).sub ((a.n w).cell E)

/-- Data for atlas with fields `right`. See `FundamentalCurve.Down.Atlas.Woven.L`, `FundamentalCurve.Down.Atlas.Woven.R`. -/
structure Woven : Prop extends a.Coherent where
  right (w v : Tree) {E} (he : MeasurableSet E) :
    (a.n (w.pair v)).cell
      (Ward.pull (Function.Embedding.inr : v.pos ↪ (w.pair v).pos) ⁻¹' E) =
      (tLeft (w.eval X)).sub ((a.n v).cell E)

/-- In atlas, `Flush` denotes `∀ w, Ward.Flush τ (a.n w).measure`. See `FundamentalCurve.Down.Atlas.Flush.law`, `FundamentalCurve.Down.Atlas.Woven.input`. -/
def Flush (τ : Λ → Gram.Triple) : Prop :=
  ∀ w, Ward.Flush τ (a.n w).measure

/-- A row indexing for a Tree. -/
structure Index (I : Type) where
  /-- Field of `Index` with type `Tree`. See `FundamentalCurve.Down.loud`, `FundamentalCurve.Down.chord`. -/
  w : Tree
  /-- Field of `Index` with type `I ≃ w.pos`. See `FundamentalCurve.Down.loud`, `FundamentalCurve.Down.chord`. -/
  e : I ≃ w.pos

variable {I J K : Type}

/-- In atlas, `pair` denotes `⟨i.w.pair j.w, i.e.sumCongr j.e⟩`. See `FundamentalCurve.Down.Atlas.Woven.L`, `FundamentalCurve.Down.Atlas.Woven.R`. -/
abbrev Index.pair (i : Index I) (j : Index J) : Index (I ⊕ J) :=
  ⟨i.w.pair j.w, i.e.sumCongr j.e⟩

variable [Fintype I]

private theorem has_size (n : ℕ) : ∃ w : Tree, Fintype.card w.pos = n + 1 := by
  induction n with
  | zero => exact ⟨.leaf, show Fintype.card Unit = 1 from Fintype.card_unit⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w.pair .leaf, ?_⟩
    change Fintype.card (w.pos ⊕ Unit) = _
    simp [hw]

instance [Nonempty I] : Nonempty (Index I) := by
  obtain ⟨w,hw⟩ := has_size (Fintype.card I - 1)
  exact ⟨w,Fintype.equivOfCardEq (by rw [hw, Nat.sub_add_cancel Fintype.card_pos])⟩

/-- In atlas, `index` denotes `Classical.ofNonempty`. See `FundamentalCurve.Down.Atlas.law`. -/
def index (I : Type) [Fintype I] [Nonempty I] : Index I :=
  Classical.ofNonempty

/-- In atlas, `atIndex` denotes `(a.n i.w).map _ (Ward.meas_pull i.e.toEmbedding)`. See `FundamentalCurve.Down.Atlas.Woven.L`, `FundamentalCurve.Down.Atlas.Woven.R`. -/
def atIndex (i : Index I) : Meter (Sb (i.w.eval X)) (Ward M Λ I) :=
  (a.n i.w).map _ (Ward.meas_pull i.e.toEmbedding)

/-- In atlas, `law` denotes `(a.atIndex (index I)).measure`. See `FundamentalCurve.Down.Atlas.Woven.mp`, `FundamentalCurve.Down.Atlas.Flush.law`. -/
def law (I : Type) [Fintype I] [Nonempty I] : Measure (Ward M Λ I) :=
  (a.atIndex (index I)).measure

end Atlas
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

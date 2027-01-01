-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Recording.Motion
public import OAI.CategoryTheory.Langlands.TensorAll
public import OAI.NumberTheory.Langlands.Recording.Layers.LayersScore
public import OAI.CategoryTheory.Langlands.TensorScaling
public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore

/-!
# Recording outcomes

Core definitions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open CategoryTheory.Langlands

open scoped Ac
open Equiv

variable {C D : Ac.{0}} [Tensor C] [Tensor D]
variable {I L S R : Type}

namespace Room

variable (A : Room I C)

/-- In record, `PairLayers` denotes `∀ i j, Layers (A.pair i j) L`. See `Recording.Room.signs_sq`, `Recording.Room.Boost.drift_iff`. -/
abbrev PairLayers (L : Type) := ∀ i j, Layers (A.pair i j) L

/-- In record, `via` denotes `⟨fun i => f (A.left i), fun j => f (A.right j)⟩`. See `Recording.posVia`, `Recording.testVia`. -/
def via (f : TFun C D) : Room I D :=
  ⟨fun i => f (A.left i), fun j => f (A.right j)⟩

/-- Construction for record used in `Recording.testVia`, `Recording.Record.via_drift`. -/
def viaPairs (P : A.PairLayers L) (f : TFun C D) : (A.via f).PairLayers L :=
  fun i j => {
    (P i j).map f.toAF with
    inc := fun l =>
      f.map ((P i j).inc l) ≫ₐ (f.mul (A.left i) (A.right j)).inv
  }

/-- Construction for record used in `Recording.Room.Boost.drift_iff`, `Recording.CheapBinary.boost`. -/
def Boost.pairs {A : Room I C} (b : A.Boost) (P : A.PairLayers L) : b.target.PairLayers L :=
  fun i j => {
    (P i j).map (tRight (b.extra.pair i j)) with
    inc := fun l =>
      (P i j).inc l ▷ₐ b.extra.pair i j ≫ₐ (b.pairIso i j).inv
  }

variable [Finite I]

/-- In record, `slot` denotes `tAll A.left ⊗ₒ tAll A.right`. See `Recording.Room.peel_pair`, `Recording.Room.pairUp_nat`. -/
def slot : C := tAll A.left ⊗ₒ tAll A.right

/-- In record, `pairUp` denotes `((IsoA.refl _).tensor (tAllPerm A.right π)).trans (tAllMul ..)`. See `Recording.Room.peel_pair`, `Recording.Room.pairUp_nat`. -/
def pairUp (π : Perm I) : IsoA A.slot (tAll fun i => A.pair i (π i)) :=
  ((IsoA.refl _).tensor (tAllPerm A.right π)).trans (tAllMul ..)

end Room

namespace Record

/-- In record, `Label` denotes `S → (I → L) → R`. See `Recording.Record.tri`, `Recording.Record.diag`. -/
abbrev Label (S I L R : Type) := S → (I → L) → R

/-- Summands in the record. -/
abbrev Fiber (r : Label S I L R) (z : R) := {a : S × (I → L) // r a.1 a.2 = z}

/-- Conditions for record with fields `mono`, `inj`. See `Recording.Record.tri`, `Recording.Record.diag`. -/
structure Ordered [LinearOrder L] [LinearOrder R] (r : Label S I L R) : Prop where
  mono (s : S) : Monotone (r s)
  inj (s : S) : Function.Injective (r s)

lemma Ordered.fiber_inj [LinearOrder L] [LinearOrder R] {r : Label S I L R}
    (h : Ordered r) (z : R) :
    Function.Injective (fun a : Fiber r z => a.1.1) := by
  rintro ⟨⟨_,_⟩, ha⟩ ⟨⟨_,_⟩, hb⟩ e
  cases e
  exact Subtype.ext (Prod.ext rfl (h.inj _ (ha.trans hb.symm)))

variable [Finite I] (X : S → C) (p : S → Perm I) {A : Room I C}
  (P : A.PairLayers L) (r : Label S I L R)

/-- In record, `source` denotes `X a.1 ⊗ₒ tAll fun i => (P i (p a.1 i)).source (a.2 i)`. See `Recording.Record.incl_layers_read`, `FundamentalCurve.AlignCal.Hall.inc`. -/
def source (a : S × (I → L)) : C :=
  X a.1 ⊗ₒ tAll fun i => (P i (p a.1 i)).source (a.2 i)

/-- In record, `target` denotes `X a.1 ⊗ₒ tAll fun i => (P i (p a.1 i)).obj (a.2 i)`. See `Recording.Record.target_mass`, `Recording.Record.incl_layers_read`. -/
def target (a : S × (I → L)) : C :=
  X a.1 ⊗ₒ tAll fun i => (P i (p a.1 i)).obj (a.2 i)

/-- In record, `out` denotes `target X p P a.1`. See `Recording.Record.near`, `Recording.Record.grading`. -/
abbrev out (z : R) (a : Fiber r z) : C := target X p P a.1

variable [Finite S] [Finite L]

/-- In record, `inc` denotes `bipro.incl X a.1 ⊗ₐ (tAllMap (fun i => (P i (p a.1 i)).inc (a.2 i)) ≫ₐ (A.pairUp (p a.1)).inv)`. See `Recording.Record.incl_layers_inc`, `FundamentalCurve.AlignCal.Hall.inc`. -/
def inc (a : S × (I → L)) : Mor (source X p P a) (bipro X ⊗ₒ A.slot) :=
  bipro.incl X a.1 ⊗ₐ
  (tAllMap (fun i => (P i (p a.1 i)).inc (a.2 i)) ≫ₐ (A.pairUp (p a.1)).inv)

/-- In record, `read` denotes `X a.1 ◁ₐ tAllMap (fun i => (P i (p a.1 i)).read (a.2 i))`. See `Recording.Record.incl_layers_read`, `FundamentalCurve.AlignCal.Hall.prints`. -/
def read (a : S × (I → L)) : Mor (source X p P a) (target X p P a) :=
  X a.1 ◁ₐ tAllMap (fun i => (P i (p a.1 i)).read (a.2 i))

/-- Grading of the extended object by records. -/
def layers : Layers (bipro X ⊗ₒ A.slot) R where
  source z := bipro (fun a : Fiber r z => source X p P a.1)
  obj z := bipro (out X p P r z)
  inc z := bipro.desc (fun a : Fiber r z => inc X p P a.1)
  read z := bipro.map (fun a : Fiber r z => read X p P a.1)

variable {X}
variable [Abel C] [Measured C] [TensorMeasured C] [LengthComplete C]

/-- Score extended trivially to the added factors. -/
def propagate (A : Room I C) (F : Score (Sb (bipro X))) :
    Score (Sb (bipro X ⊗ₒ A.slot)) :=
  (tRight_scales A.slot).score F

/-- Output score. -/
def grade [Finite R] [LinearOrder R] (F : Score (Sb (bipro X))) (z : R) :
    Score (Sb (bipro (out X p P r z))) :=
  (layers X p P r).score z (propagate A F)

end Record

end OAI.NumberTheory.Langlands.Recording

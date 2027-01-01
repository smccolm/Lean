-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AbelSb
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Presentations of a finite grading by spans

Used in the recording lemma for P2 & P4. This syntax makes computation
of the graded cuts especially simple (no quotients).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Recording

open scoped Ac

variable {C D : Ac} {X : C} {L : Type}

/-- A family of spans `X ← source l → obj l`. -/
structure Layers (X : C) (L : Type) where
  /-- Field of `Layers` with type `L → C`. See `Recording.Layers.row_top`, `Recording.Layers.span_le`. -/
  source : L → C
  /-- Field of `Layers` with type `L → C`. See `Recording.Layers.cut_map`, `Recording.Layers.sum_cut`. -/
  obj : L → C
  /-- Field of `Layers` with type `∀ l, Mor (source l) X`. See `Recording.Layers.row_top`, `Recording.Layers.span_le`. -/
  inc : ∀ l, Mor (source l) X
  /-- Field of `Layers` with type `∀ l, Mor (source l) (obj l)`. See `Recording.Layers.peel_step`, `Recording.Layers.cut`. -/
  read : ∀ l, Mor (source l) (obj l)

namespace Layers

variable (P : Layers X L)

/-- Construction for layers used in `Recording.Layers.cut_map`, `Recording.Layers.span_map`. -/
def map (f : AF C D) : Layers (f X) L where
  source l := f (P.source l)
  obj l := f (P.obj l)
  inc l := f.map (P.inc l)
  read l := f.map (P.read l)

/-- Two layers for a short exact sequence. -/
def two {U V : C} (i : Mor U X) (p : Mor X V) : Layers X Bool where
  source := Bool.rec U X
  obj := Bool.rec U V
  inc := Bool.rec i (aid X)
  read := Bool.rec (aid U) p

variable [Abel C] [Finite L]

/-- In layers, `span` denotes `s.toFinite.toFinset.sup fun l => (P.inc l).range`. See `Recording.Layers.row_top`, `Recording.Layers.span_le`. -/
def span (s : Set L) : Sb X :=
  s.toFinite.toFinset.sup fun l => (P.inc l).range

variable [LinearOrder L]

/-- Presents a finite filtration: each layer is a quotient of
the range, modulo the sum of earlier ranges. -/
structure Valid : Prop where
  top : P.span Set.univ = ⊤
  epic (l : L) : (P.read l).Epic
  kernel (l : L) : (P.inc l).pull (P.span (Set.Iio l)) = (P.read l).ker

/-- The induced cut in a layer. -/
def cut (l : L) (S : Sb X) : Sb (P.obj l) :=
  (P.read l).push ((P.inc l).pull (S ⊔ P.span (Set.Iio l)))

end Layers

end OAI.NumberTheory.Langlands.Recording

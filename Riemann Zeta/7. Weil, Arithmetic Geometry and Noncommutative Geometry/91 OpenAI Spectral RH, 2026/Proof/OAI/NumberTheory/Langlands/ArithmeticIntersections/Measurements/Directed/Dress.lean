-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.NNReal.Defs

/-!
# Dressed baths

Vertical score list at finite stage, for the old calls. The colors scale slope flags
(ignored in local pricing).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal

/-- Tensor expression, underlying a vertical bath. -/
inductive Fold (V : Type)
  | one
  | leaf (x : V)
  | pair (f g : Fold V)

/-- Coloring data. -/
abbrev Fold.Palette {V : Type} : Fold V → Type :=
  Fold.rec Unit (fun _ => ℝ≥0) (fun _ _ => Prod)

/-- In dress, `eval` denotes `Fold.rec u (fun x => x) (fun _ _ => p)`. See `ArithmeticIntersections.Measurements.Directed.Dress.obj`. -/
abbrev Fold.eval {V : Type} (u : V) (p : V → V → V) : Fold V → V :=
  Fold.rec u (fun x => x) (fun _ _ => p)

/-- Vertical list with colors. -/
structure Dress (V : Type) where
  /-- Field of `Dress` with type `Fold V`. See `ArithmeticIntersections.Measurements.Directed.Scroll.Law.pair`, `ArithmeticIntersections.Measurements.Directed.Scroll.Law.assoc'`. -/
  shape : Fold V
  /-- Field of `Dress` with type `shape.Palette`. See `ArithmeticIntersections.Measurements.Directed.Dress.ind`, `ArithmeticIntersections.Measurements.Directed.Dress.pair`. -/
  color : shape.Palette

namespace Dress

variable {V : Type}

/-- In dress, `one` denotes `⟨.one, ()⟩`. See `ArithmeticIntersections.Measurements.Directed.Dress.band_one`, `ArithmeticIntersections.Measurements.Directed.Dress.valid_one`. -/
abbrev one : Dress V := ⟨.one, ()⟩
/-- In dress, `leaf` denotes `⟨.leaf X, c⟩`. See `ArithmeticIntersections.Measurements.Directed.Dress.band_leaf`, `ArithmeticIntersections.Measurements.Directed.Dress.valid_leaf`. -/
abbrev leaf (X : V) (c : ℝ≥0) : Dress V := ⟨.leaf X, c⟩
/-- In dress, `pair` denotes `⟨.pair f.1 g.1, f.2, g.2⟩`. See `ArithmeticIntersections.Measurements.Directed.Dress.Band.pair`, `ArithmeticIntersections.Measurements.Directed.Dress.Valid.pair`. -/
abbrev pair (f g : Dress V) : Dress V := ⟨.pair f.1 g.1, f.2, g.2⟩

/-- In dress, `obj` denotes `f.shape.eval (tUnit C) tObj`. See `ArithmeticIntersections.Measurements.Directed.Dress.Valid.good`, `ArithmeticIntersections.Measurements.Directed.Snow.iso`. -/
abbrev obj {C : Ac.{0}} [Tensor C] (f : Dress C) : C :=
  f.shape.eval (tUnit C) tObj

universe u

/-- Construction for dress used in `ArithmeticIntersections.Measurements.Directed.Dress.hn`, `ArithmeticIntersections.Measurements.Directed.Dress.Band`. -/
@[elab_as_elim]
abbrev ind {motive : Dress V → Sort u}
    (one : motive one) (leaf : ∀ X c, motive (leaf X c))
    (pair : ∀ f g, motive f → motive g → motive (pair f g)) (d : Dress V) :
    motive d :=
  Fold.rec (motive := fun s => (c : s.Palette) → motive ⟨s,c⟩)
    (fun _ => one) leaf (fun _ _ f g c => pair _ _ (f c.1) (g c.2)) d.shape d.color

end Dress

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

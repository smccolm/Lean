-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Maps of emitter tapes

Uncolored maps, integral on sources and slots, compatible with evaluation,
radices and restrictions. Compatibility with crossings is automatic.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

open scoped Ac
open Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t t' : ETape P L)

/-- In map, `TArrow` denotes `∀ w, Mor (t.T w).obj (t'.T w).obj`. See `ArithmeticIntersections.ETape.slot_extension`, `ArithmeticIntersections.ETape.extendMap_valid`. -/
abbrev TArrow :=
  ∀ w, Mor (t.T w).obj (t'.T w).obj

/-- In map, `SArrow` denotes `∀ B w, Mor (t.S B w).obj (t'.S B w).obj`. See `ArithmeticIntersections.ETape.slot_extension`, `ArithmeticIntersections.ETape.Map.Valid.unique`. -/
abbrev SArrow :=
  ∀ B w, Mor (t.S B w).obj (t'.S B w).obj

/-- Data for map with fields `T`, `S`. See `ArithmeticIntersections.ETape.cross_eq`, `ArithmeticIntersections.ETape.Map.Valid.seq`. -/
structure Map where
  /-- Field of `Map` with type `TArrow t t'`. See `ArithmeticIntersections.ETape.Map.Valid.isIso`, `ArithmeticIntersections.ETape.Map.Valid.unique`. -/
  T : TArrow t t'
  /-- Field of `Map` with type `SArrow t t'`. See `ArithmeticIntersections.ETape.Map.Valid.unique`, `ArithmeticIntersections.ETape.Map.Valid.seq_S_eq_aid`. -/
  S : SArrow t t'

variable {t t'}

/-- In map, `Respects` denotes `∀ (p) ⦃u w⦄, 0 ≤ u → u ≤ w → t.radT p u w ≫ₐ g u = g w ≫ₐ t'.radT p u w`. See `ArithmeticIntersections.ETape.TArrow.Respects.seq`, `ArithmeticIntersections.ETape.TArrow.exists_inverse`. -/
def TArrow.Respects (g : TArrow t t') : Prop :=
  ∀ (p) ⦃u w⦄, 0 ≤ u → u ≤ w →
    t.radT p u w ≫ₐ g u = g w ≫ₐ t'.radT p u w

/-- Criterion for extendability to slots. -/
structure TArrow.Carries (g : TArrow t t') : Prop where
  respects : g.Respects
  ev (B) : ∀ᶠ w in atTop,
    ((t.T w).map (t'.T w) (g w)).push (t.evG B w).range ≤ (t'.evG B w).range

/-- Conditions for map with fields `radT`, `radS`. See `ArithmeticIntersections.ETape.Map.valid_id`, `ArithmeticIntersections.ETape.Map.Valid.seq`. -/
structure Map.Valid (f : Map t t') : Prop where
  radT : f.T.Respects
  radS (p B) {u w} : u ≤ w →
    t.radS p B u w ≫ₐ f.S B u = f.S B w ≫ₐ t'.radS p B u w
  ev (B) {w} : 0 ≤ w →
    t.ev B w ≫ₐ f.T w = f.S B w ≫ₐ t'.ev B w
  res {B C} (w) : C ≤ B →
    t.res B C w ≫ₐ f.S B w = f.S C w ≫ₐ t'.res B C w

/-- Construction for map used in `ArithmeticIntersections.ETape.extendMap`. -/
@[irreducible] def extendSlot (g : TArrow t t') : SArrow t t' :=
  open Classical in
    if h : ∃ a, Map.Valid (t := t) (t' := t') ⟨g,a⟩ then h.choose else fun _ _ => 0

/-- Extension of source arrows to slots, when possible. -/
@[instance_reducible] def extendMap (t t' : ETape P L) (g : TArrow t t') : Map t t' where
  T := g
  S := extendSlot g

end OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape

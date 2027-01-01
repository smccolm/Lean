-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs
public import OAI.NumberTheory.Langlands.ED.Row
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion

/-!
# Two-pencil test with projectors

For the application to alignment: partition of the mixed product by simultaneous
events factoring into events from left and right, with one shared spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open CategoryTheory.Langlands

open ArithmeticIntersections
open scoped Ac

variable {d e : Type} [Fintype d] [Fintype e]

/-- The width testing the joint height with either sign. -/
def theta (x : d → GaussRat) (y : e → GaussRat) (neg : Bool) : Width (d ⊕ e) :=
  -twice (Sum.elim x (if neg then -y else y))

variable [Division] {R : Arith}

set_option backward.isDefEq.respectTransparency.types false in
/-- A family paired with fixed reference B, spectator P; events indexed by κ. -/
structure Frame (d : Type) [Fintype d] (B : Diagram e R.B) (P : R.B) (κ : Type) where
  /-- Field of `Frame` with type `Diagram d R.B`. See `ED.Mix.Frame.Valid.totals`, `ED.Mix.event_laws`. -/
  A : Diagram d R.B
  /-- Field of `Frame` with type `Diagram (d ⊕ e) R.B`. See `ED.Mix.Frame.image`, `ED.Mix.Frame.center`. -/
  C : Diagram (d ⊕ e) R.B
  /-- Field of `Frame` with type `Splitting (tensorBi R.B) Set.univ Set.univ (A.post (tRight P)) B C`. See `ED.Mix.Frame.center`, `ED.Mix.EventPanel`. -/
  split : Splitting (tensorBi R.B) Set.univ Set.univ (A.post (tRight P)) B C
  /-- Field of `Frame` with type `κ → Mor (A 0 ⊗ₒ P) (A 0 ⊗ₒ P)`. See `ED.Mix.event_sound`, `ED.Mix.Frame.left`. -/
  p : κ → Mor (A 0 ⊗ₒ P) (A 0 ⊗ₒ P)
  /-- Field of `Frame` with type `κ → Mor (P ⊗ₒ B 0) (P ⊗ₒ B 0)`. See `ED.Mix.event_sound`, `ED.Mix.Frame.right`. -/
  q : κ → Mor (P ⊗ₒ B 0) (P ⊗ₒ B 0)
  /-- Field of `Frame` with type `κ → ∀ W, Mor (C W) (C W)`. See `ED.Mix.Frame.image`, `ED.Mix.Frame.center`. -/
  E : κ → ∀ W, Mor (C W) (C W)

namespace Frame

variable {B : Diagram e R.B} {P : R.B} {κ : Type}
variable (F : Frame d B P κ)

/-- Construction for mix events used in `FundamentalCurve.FrameBridge.Offer.image`, `ED.Mix.Frame.mass`. -/
@[instance_reducible] def image (j : κ) (W : Width (d ⊕ e)) : R.B :=
  have : Arith.IsBundle (R.obj (F.C W)) := Arith.Bundle.isBundle _
  have : Arith.IsBundle (R.obj.map (F.E j W)).range.obj := by infer_instance
  Arith.Bundle.of (R.obj.map (F.E j W)).range.obj

/-- Rank of an event. -/
def mass (j : κ) : ℝ := brank (F.image j 0)

/-- Degree of an event at a joint width. -/
def degree (j : κ) (W : Width (d ⊕ e)) : ℝ := bdeg (F.image j W)

/-- In mix events, `fiber` denotes `(F.A 0 ⊗ₒ P) ⊗ₒ B 0`. See `FundamentalCurve.FrameBridge.Offer.center_aux`, `ED.Mix.Frame.left`. -/
@[instance_reducible] def fiber : R.B := (F.A 0 ⊗ₒ P) ⊗ₒ B 0
/-- In mix events, `left` denotes `F.p j ▷ₐ _`. See `ED.Mix.EventPanel`. -/
abbrev left (j : κ) : Mor F.fiber F.fiber := F.p j ▷ₐ _
/-- In mix events, `right` denotes `(tAssoc _ _ _).hom ≫ₐ _ ◁ₐ F.q j ≫ₐ (tAssoc _ _ _).inv`. -/
abbrev right (j : κ) : Mor F.fiber F.fiber :=
  (tAssoc _ _ _).hom ≫ₐ _ ◁ₐ F.q j ≫ₐ (tAssoc _ _ _).inv
/-- In mix events, `center` denotes `F.split.inv 0 0 ≫ₐ F.E j _ ≫ₐ F.split.hom 0 0`. See `FundamentalCurve.FrameBridge.Offer.center_aux`. -/
abbrev center (j : κ) : Mor F.fiber F.fiber :=
  F.split.inv 0 0 ≫ₐ F.E j _ ≫ₐ F.split.hom 0 0

/-- Event arrangement for horizontal families (caller separately asserts B horizontal).
We assume numerical totalities rather than requiring partition identities. -/
structure Valid [Fintype κ] (s : Scalar R) : Prop where
  horizontal : s.Horizontal F.A
  joint : s.Horizontal F.C
  left (j) : F.p j ≫ₐ F.p j = F.p j
  right (j) : F.q j ≫ₐ F.q j = F.q j
  idem (j W) : F.E j W ≫ₐ F.E j W = F.E j W
  lr (j) : F.left j ≫ₐ F.right j = F.center j
  rl (j) : F.right j ≫ₐ F.left j = F.center j
  natural (j) : F.C.Natural F.C Set.univ (F.E j)
  rank (j W) : brank (F.image j W) = F.mass j
  sum_mass : ∑ j, F.mass j = brank (F.C 0)
  sum_degree (W) : ∑ j, F.degree j W = bdeg (F.C W)

end Frame
end OAI.NumberTheory.Langlands.ED.Mix

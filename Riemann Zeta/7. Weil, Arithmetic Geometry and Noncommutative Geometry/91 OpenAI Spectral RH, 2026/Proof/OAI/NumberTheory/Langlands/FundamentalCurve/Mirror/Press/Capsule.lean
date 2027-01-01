-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press.Lease
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst
public import OAI.NumberTheory.Langlands.Recording.Layers
public import OAI.NumberTheory.Langlands.Recording.Tests

/-!
# A passive slot supply

Capsule = two-factor, two-layer grading in the passive
category. Award computed from the layer. For each factor, slots offer
a lift of pulses (# width = d + award) into a d-pulse family acting
on that factor alone. Width changes with the bit; this is how the B
contribution enters graded cuts. Signs assert availability.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

open scoped Ac
open Recording Filter

/-- In capsule, `award` denotes `if b then 2 else -2`. See `FundamentalCurve.Mirror.Press.Capsule.neutral`, `FundamentalCurve.Mirror.Press.Capsule.zero_sum`. -/
def award (b : Bool) : ℤ := if b then 2 else -2

/-- In capsule, `width` denotes `((d : ℤ) + award b).toNat`. See `FundamentalCurve.Mirror.Press.Capsule.relay`, `FundamentalCurve.Mirror.Press.Capsule.balance`. -/
def width (d : ℕ) (b : Bool) : ℕ := ((d : ℤ) + award b).toNat

/-- Data for capsule with fields `left`, `right`. See `FundamentalCurve.Mirror.Press.Capsule.runs`, `FundamentalCurve.Mirror.Press.Capsule.relay`. -/
structure Capsule (τ : Type) (N : Ac.{0}) [Tensor N] where
  /-- Field of `Capsule` with type `N`. See `FundamentalCurve.Mirror.Press.Capsule.folded_all`, `FundamentalCurve.Mirror.Press.Capsule.tests_repeated`. -/
  left : N
  /-- Field of `Capsule` with type `N`. See `FundamentalCurve.Mirror.Press.Capsule.folded_all`, `FundamentalCurve.Mirror.Press.Capsule.tests_repeated`. -/
  right : N
  /-- Field of `Capsule` with type `Layers (left ⊗ₒ right) Bool`. See `FundamentalCurve.Mirror.Press.Capsule.folded_all`, `FundamentalCurve.Mirror.Press.Capsule.tests_repeated`. -/
  layers : Layers (left ⊗ₒ right) Bool
  /-- Field of `Capsule` with type `Bool) : Lease τ (ℤ × ℤ) (layers.obj b)`. See `FundamentalCurve.Mirror.Press.Capsule.rate`, `FundamentalCurve.Mirror.Press.Capsule.Offers`. -/
  lease (b : Bool) : Lease τ (ℤ × ℤ) (layers.obj b)

namespace Capsule

variable {τ : Type} {N : Ac.{0}} [Tensor N] (u : Capsule τ N)

/-- In capsule, `room` denotes `⟨fun _ => u.left, fun _ => u.right⟩`. See `FundamentalCurve.Mirror.Press.Capsule.resource`, `FundamentalCurve.Mirror.Press.Capsule.tests_repeated`. -/
abbrev room (J : Type) : Room J N := ⟨fun _ => u.left, fun _ => u.right⟩

variable [Abel N]

/-- Predicate for capsule used in `FundamentalCurve.Mirror.Signal.Portico.left`, `FundamentalCurve.Mirror.Signal.Portico.right`. -/
def Offers (x : ℤ × ℤ) {d : ℕ} (pre : Burst τ (u.left ⊗ₒ u.right) d) : Prop :=
  ∀ b, ∃ post : Burst τ (u.layers.obj b) (width d b),
    post.Reliable ∧ (∀ i, (u.lease b).emits x d (post.pulse i)) ∧
    pre.Lifts post (u.layers.inc b) (u.layers.read b)

variable [Measured N]

/-- Conditions for capsule with fields including `left_pos`, `right_pos`. See `FundamentalCurve.Mirror.Press.Capsule.runs`, `FundamentalCurve.Mirror.Press.Capsule.relay`. -/
structure Good (p : Signs τ N) : Prop where
  left_pos : 0 < len N u.left
  right_pos : 0 < len N u.right
  valid : u.layers.Valid
  half (b) : len N (u.layers.obj b) = len N (u.left ⊗ₒ u.right) / 2
  split (b) : ∃ s, s ≫ₐ u.layers.read b = aid _
  signs (b) : p (u.lease b)
  price (b x y) : (u.lease b).q (x, y) = award b * (x + y)^2
  left : ∀ᶠ d : ℕ in atTop, ∃ pre : Burst τ u.left d, u.Offers (1, 0) (pre.map (tRight _))
  right : ∀ᶠ d : ℕ in atTop, ∃ pre : Burst τ u.right d, u.Offers (0, 1) (pre.map (tLeft _))

/-- In capsule, `Test` denotes `(u.room Unit).Test (fun _ _ => (u.layers.inc false).range) δ n`. See `FundamentalCurve.Mirror.Press.Capsule.runs`, `FundamentalCurve.Mirror.Press.Capsule.tests_repeated`. -/
def Test (δ : ℝ) (n : ℕ) : Prop :=
  (u.room Unit).Test (fun _ _ => (u.layers.inc false).range) δ n

end Capsule

variable {τ : Type} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

/-- In capsule, `HasCapsules` denotes `∀ δ : ℝ, 0 < δ → ∃ (u : Capsule τ N) (n : ℕ), u.Good p ∧ u.Test δ n`. -/
def HasCapsules (p : Signs τ N) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (u : Capsule τ N) (n : ℕ), u.Good p ∧ u.Test δ n

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Press

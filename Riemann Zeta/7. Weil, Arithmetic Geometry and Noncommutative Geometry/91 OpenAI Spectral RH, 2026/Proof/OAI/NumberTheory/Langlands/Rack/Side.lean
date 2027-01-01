-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.RankedBasic

/-! # Two orientations of lattice inequalities -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

/--
Side of an expression/inequality in a Jensen test.
A positive expression is a subsolution: its center lies **below**
its transfer, and its rank is subharmonic.
-/
inductive Side
| pos | neg

namespace Side

variable {X : Type*}

/-- Predicate for side used in `Rack.Side.neg_LE`, `Rack.Side.pos_LE`. -/
def LE [LE X] (s : Side) (x y : X) : Prop :=
  match s with
  | .pos => x ≤ y
  | .neg => y ≤ x

@[simp] theorem pos_LE [_root_.LE X] (x y : X) : pos.LE x y ↔ x ≤ y := Iff.rfl
@[simp] theorem neg_LE [_root_.LE X] (x y : X) : neg.LE x y ↔ y ≤ x := Iff.rfl

/-- Construction for side used in `Rack.Side.neg_orient`, `Rack.Side.pos_orient`. -/
def orient (s : Side) (a : ℝ) : ℝ :=
  match s with
  | .pos => a
  | .neg => -a

@[simp] theorem pos_orient (a) : pos.orient a = a := rfl
@[simp] theorem neg_orient (a) : neg.orient a = -a := rfl

variable [Lattice X]

/-- Construction for side used in `Rack.Side.neg_bound`, `Rack.Side.pos_bound`. -/
def bound (s : Side) (x y : X) : X :=
  match s with
  | .pos => x ⊔ y
  | .neg => x ⊓ y

@[simp] theorem pos_bound (x y : X) : pos.bound x y = x ⊔ y := rfl
@[simp] theorem neg_bound (x y : X) : neg.bound x y = x ⊓ y := rfl

variable [Ranked X]

/-- Construction for side used in `Rack.Side.neg_gap`, `Rack.Side.pos_gap`. -/
def gap (s : Side) (x y : X) : ℝ :=
  match s with
  | .pos => Langlands.gap x y
  | .neg => Langlands.gap y x

@[simp] theorem pos_gap (x y : X) : pos.gap x y = Langlands.gap x y := rfl
@[simp] theorem neg_gap (x y : X) : neg.gap x y = Langlands.gap y x := rfl

end Side
end OAI.NumberTheory.Langlands.Rack

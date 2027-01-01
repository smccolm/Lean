-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator.Osc
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Run

/-!
# Racks of surrounding polynomial gates

A stamp may carry extra Gate-like factors with their own literal ports.
This is to include arbitrary surrounding polynomial matrix gates of the
local theory in our notion of robustness. They need not be controlled
by a held symbol; like other stamp entries they can be open-label.

A rack is just a finite family; we organize reindexing so that empty
rack on the left (as in prepending offers) preserves the rack
definitionally. No external tag here: the rack is independent of the
small-leg choices in the rest of the stamp. The manuscript gate data are
literal ports at that gate's site.

A `Panel` differs from the extra `Gate` used in pricing estimates:
no external tag, Here condition at all scales. One can enforce it
everywhere (zero out exceptional scales).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

open OC Literal Filter

variable {p : ℕ} [Fact p.Prime] {s : Scale} {L L' : Type}

/-- Data for rack with fields `time`, `src`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.map_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.Same.map`. -/
structure Panel (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  /-- Field of `Panel` with type `ℝ`. See `ArithmeticIntersections.Measurements.Oscillator.Plan.clock`, `ArithmeticIntersections.Measurements.Oscillator.Rack.legal_gather`. -/
  time : ℝ
  /-- Field of `Panel` with type `Bundle s`. See `ArithmeticIntersections.Measurements.Vertical.Glass.End.fixed`, `ArithmeticIntersections.Measurements.Oscillator.Panel.pull`. -/
  src : Bundle s
  /-- Field of `Panel` with type `Bundle s`. See `ArithmeticIntersections.Measurements.Vertical.Glass.End.fixed`, `ArithmeticIntersections.Measurements.Oscillator.Panel.pull`. -/
  dst : Bundle s
  /-- Field of `Panel` with type `L → Block (Poly p Var) src dst`. See `ArithmeticIntersections.Measurements.Vertical.Glass.End.fixed`, `ArithmeticIntersections.Measurements.Oscillator.Panel.pull`. -/
  val : L → Block (Poly p Var) src dst

namespace Panel
variable (G : Panel s p L)

/-- In rack, `range` denotes `{P | ∃ l y x, P = G.val l i y x}`. -/
def range (i : s.ι) : Set (Poly p Var) := {P | ∃ l y x, P = G.val l i y x}

/-- Conditions for rack with fields including `src`, `dst`. See `ArithmeticIntersections.Measurements.Oscillator.Panel.Legal.pull`, `ArithmeticIntersections.Measurements.Oscillator.Panel.Legal.extend`. -/
structure Legal (M : Osc p L) : Prop where
  src : G.src.At G.time
  dst : G.dst.At G.time
  grade : G.src.grade = G.dst.grade
  here : ∀ l i y x, M.Here G.time l (G.val l i y x)
  tame : Tame s G.range

/-- Construction for rack used in `ArithmeticIntersections.Measurements.Oscillator.Panel.Legal.pull`, `ArithmeticIntersections.Measurements.Oscillator.Rack.pull`. -/
abbrev pull (g : L' → L) : Panel s p L' :=
  { G with val := G.val ∘ g }

/-- Construction for rack used in `ArithmeticIntersections.Measurements.Oscillator.Panel.rename_refl`, `ArithmeticIntersections.Measurements.Oscillator.Panel.Legal.rename`. -/
abbrev rename (e : Equiv.Perm Var) : Panel s p L :=
  { G with val := fun l i y x => MvPolynomial.rename e (G.val l i y x) }

end Panel

/-- Rack shape. -/
inductive Board where
  | nil
  | pack (I : Type) [Finite I]

namespace Board

/-- Construction for rack used in `ArithmeticIntersections.Measurements.Oscillator.Board.finite`, `ArithmeticIntersections.Measurements.Oscillator.Plan.clock`. -/
def I : Board → Type
  | nil => Empty
  | pack I => I

instance finite (b : Board) : Finite b.I := by
  cases b <;> unfold I <;> infer_instance

/-- Construction for rack used in `ArithmeticIntersections.Measurements.Oscillator.Board.span`, `ArithmeticIntersections.Measurements.Oscillator.Rack.join`. -/
def join (a b : Board) : Board :=
  match a with
  | nil => b
  | pack i => pack (i ⊕ b.I)

instance : IsEmpty nil.I := inferInstanceAs (IsEmpty Empty)

/-- Construction for rack used in `ArithmeticIntersections.Measurements.Oscillator.Rack.join`, `ArithmeticIntersections.Measurements.Oscillator.Rack.span`. -/
def span (a b : Board) : a.I ⊕ b.I ≃ (a.join b).I :=
  match a with
  | nil => Equiv.emptySum _ _
  | pack _ => Equiv.refl _

end Board

/-- Data for rack with fields `board`, `cell`. See `ArithmeticIntersections.Measurements.Oscillator.Plan.clock`, `ArithmeticIntersections.Measurements.Oscillator.Plan.deps_W`. -/
structure Rack (s : Scale) (p : ℕ) [Fact p.Prime] (L : Type) where
  /-- Field of `Rack` with type `Board`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.cell_join`, `ArithmeticIntersections.Measurements.Oscillator.Rack.legal_gather`. -/
  board : Board
  /-- Field of `Rack` with type `board.I → Panel s p L`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.cell_join`, `ArithmeticIntersections.Measurements.Oscillator.Rack.Same.reindex`. -/
  cell : board.I → Panel s p L

namespace Rack
variable (R S : Rack s p L)

/-- In rack, `I` denotes `R.board.I`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.cell_join`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_fiber`. -/
abbrev I := R.board.I

/-- In rack, `src` denotes `.pi (fun j : R.I => (R.cell j).src)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.val_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_pull`. -/
abbrev src : Bundle s := .pi (fun j : R.I => (R.cell j).src)
/-- In rack, `dst` denotes `.pi (fun j : R.I => (R.cell j).dst)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.val_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_pull`. -/
abbrev dst : Bundle s := .pi (fun j : R.I => (R.cell j).dst)

/-- In rack, `val` denotes `fun l i y x => ∏ᶠ j : R.I, (R.cell j).val l i (y j) (x j)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.val_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_pull`. -/
def val : L → Block (Poly p Var) R.src R.dst :=
  fun l i y x => ∏ᶠ j : R.I, (R.cell j).val l i (y j) (x j)

/-- In rack, `Legal` denotes `∀ j, (R.cell j).Legal M`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.Legal.dom`, `ArithmeticIntersections.Measurements.Oscillator.Rack.legal_nil`. -/
def Legal (M : Osc p L) : Prop := ∀ j, (R.cell j).Legal M

/-- In rack, `Same` denotes `∃ e : R.I ≃ S.I, ∀ j, R.cell j = S.cell (e j)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.Same.map`, `ArithmeticIntersections.Measurements.Oscillator.Rack.Same.comm`. -/
def Same : Prop := ∃ e : R.I ≃ S.I, ∀ j, R.cell j = S.cell (e j)

/-- In rack, `nil` denotes `⟨.nil, fun j => Empty.elim j⟩`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.map_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_nil`. -/
abbrev nil : Rack s p L := ⟨.nil, fun j => Empty.elim j⟩

/-- In rack, `join` denotes `⟨R.board.join S.board, Sum.elim R.cell S.cell ∘ (R.board.span S.board).symm⟩`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.map_join`, `ArithmeticIntersections.Measurements.Oscillator.Rack.nil_join`. -/
def join : Rack s p L :=
  ⟨R.board.join S.board, Sum.elim R.cell S.cell ∘ (R.board.span S.board).symm⟩

/-- In rack, `span` denotes `R.board.span S.board`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.cell_join`. -/
def span : R.I ⊕ S.I ≃ (R.join S).I := R.board.span S.board

theorem cell_join (j) :
    (R.join S).cell (R.span S j) = Sum.elim R.cell S.cell j :=
  congrArg _ ((R.span S).symm_apply_apply j)

@[simp] theorem nil_join : nil.join S = S := rfl

/-- In rack, `map` denotes `⟨R.board, fun j => f (R.cell j)⟩`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.map_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.Same.map`. -/
abbrev map (f : Panel s p L → Panel s p L') : Rack s p L' :=
  ⟨R.board, fun j => f (R.cell j)⟩

/-- In rack, `pull` denotes `R.map (·.pull g)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.pull_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_pull`. -/
abbrev pull (g : L' → L) := R.map (·.pull g)
/-- In rack, `rename` denotes `R.map (·.rename e)`. See `ArithmeticIntersections.Measurements.Oscillator.Rack.rename_nil`, `ArithmeticIntersections.Measurements.Oscillator.Rack.val_rename`. -/
abbrev rename (e : Equiv.Perm Var) := R.map (·.rename e)

end Rack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Oscillator

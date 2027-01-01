-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Algebra.Group.Action.Defs

/-!
# Wire names and supports

We use one fixed supply of more than continuum many names in each colour.
Local supports have cardinality at most continuum (enough for countable
limits as well as joint stabilization over families).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Wire types. Typically the left summand indexes packet widths, and
the right gives room for spectator wires. -/
abbrev Tag := ℕ ⊕ ℝ

/-- In names, `Copy` denotes `Set ℝ`. See `ArithmeticIntersections.Packet.mk_copy`, `ArithmeticIntersections.Packet.Local.smul`. -/
abbrev Copy := Set ℝ

/-- A wire name in a typed supply. -/
@[ext]
structure Wire where
  /-- Field of `Wire` with type `Tag`. See `ArithmeticIntersections.Packet.exists_sym`, `ArithmeticIntersections.Packet.Local.extend`. -/
  tag : Tag
  /-- Field of `Wire` with type `Copy`. See `ArithmeticIntersections.Packet.Pack.wire_copy`, `ArithmeticIntersections.Packet.smul_wire_copy`. -/
  copy : Copy
  deriving Inhabited

/-- Group of type-preserving permutations. -/
abbrev Sym := Tag → Equiv.Perm Copy

instance : MulAction Sym Wire where
  smul g w := ⟨w.tag, (g w.tag) w.copy⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp] theorem smul_wire_tag (g : Sym) (w : Wire) : (g • w).tag = w.tag := rfl
theorem smul_wire_copy (g : Sym) (w : Wire) : (g • w).copy = (g w.tag) w.copy := rfl

/-- Support size allowed when asserting independence. -/
def Local (s : Set Wire) : Prop := Cardinal.mk s ≤ Cardinal.continuum

/-- Nominal (permutation) support, not by itself a size constraint. -/
def Supports {X : Type*} [SMul Sym X] (s : Set Wire) (x : X) : Prop :=
  ∀ g : Sym, (∀ w ∈ s, g • w = w) → g • x = x


/-- Array coordinates with disjoint tags can be paired strictly commutatively
by adding addresses. -/
abbrev Address := Wire →₀ ℕ

/-- Bit stack for direct sums (head/tail after cons evaluate definitionally). -/
abbrev Stack := ℕ → Fin 2
/-- Array coordinate address with additional direct-sum index. -/
abbrev Key := Address × Stack

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

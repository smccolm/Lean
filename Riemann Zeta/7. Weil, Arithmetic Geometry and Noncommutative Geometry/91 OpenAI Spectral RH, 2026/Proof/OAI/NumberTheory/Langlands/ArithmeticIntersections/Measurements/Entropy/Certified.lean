-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Gem
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Warm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Roll

/-!
# K packets

Concrete packet structure.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

variable {lens : Unit} [Observer lens]

namespace Desk

open Thin _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Literal Filter NumberField
open scoped Topology
open Real (log exp)

set_option autoImplicit false

/-- Data for certified with fields including `P`, `o`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Till.one`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.peel`. -/
structure Leaf where
  /-- Field of `Leaf` with type `Palette`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.peel`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`. -/
  P : Palette
  /-- Field of `Leaf` with type `Pole`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.peel`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`. -/
  o : Pole
  /-- Field of `Leaf` with type `Cone`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.earned`. -/
  C : Cone
  /-- Field of `Leaf` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.Has.cut`. -/
  m : ℕ
  /-- Field of `Leaf` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.Has.cut`. -/
  a : ℝ
  /-- Field of `Leaf` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.Has.cut`. -/
  b : ℝ
  /-- Field of `Leaf` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.zero`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.divide`. -/
  N : ℕ

variable [VerticalSystem] {V : Venue} {L M : Type}
  [Finite L] [Nonempty L] [Finite M] [Nonempty M]

namespace Leaf
variable (r : Leaf)

/-- Conditions for certified with fields `box`, `typed`. See `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.marks`, `ArithmeticIntersections.Measurements.Entropy.Desk.Leaf.Writes.on`. -/
structure Writes (s : Raster V L) (y : L → 𝓞 r.P.F) : Prop where
  box : r.P.Box y r.N
  typed (w : View V) : w.Typed s r.o r.C (info y)
  tag (w : View V) : w.Tag s r.P r.o r.a r.b r.m y

end Leaf

end Desk

namespace Literal

open Filter NumberField Thin Desk

set_option autoImplicit false

variable [VerticalSystem] {V : Venue}

/-- Raster at port, at resolution ρ. -/
def Bundle.page (u : Bundle V) (ρ : u.file.A.C → ℕ) : Raster V u.file.L :=
  fun σ => (u.file.pad ρ σ).vert (-u.port.y (σ ∘ ρ))

/-- At port: n lanes of specification r. Does not include readiness. -/
def Bundle.Registers (u : Bundle V) (r : Leaf) (n : ℕ) : Prop :=
  ∃ y : Fin n → u.file.L → 𝓞 r.P.F,
    u.port.code = ⨆ i, info (y i) ∧
    ∀ ρ, u.file.A.Realizes ρ → ∀ i, r.Writes (u.page ρ) (y i)

open scoped Classical in
/-- K packet for a specification. -/
structure Packet (V : Venue) (P : File V → Prop) (rigid : Bool) (r : Leaf) where
  /-- Field of `Packet` with type `Bundle V`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Dust.exists_packet`, `ArithmeticIntersections.Measurements.Entropy.Literal.Selection.zero_packet`. -/
  u : Bundle V
  /-- Field of `Packet` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Dust.exists_packet`, `ArithmeticIntersections.Measurements.Entropy.Literal.Selection.zero_packet`. -/
  n : ℕ
  /-- Field of `Packet` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Literal.Dust.exists_packet`, `ArithmeticIntersections.Measurements.Entropy.Literal.Selection.zero_packet`. -/
  e : ℝ
  pos : 0 < n
  legal : Generated P u.file
  resp : u.file.Response u.port r.o e
  back : u.file.Back rigid (u.file.q - {u.port}) u.port r.o
  registers : u.Registers r n

/-- In certified, `report` denotes `⟨x.e / (x.n * r.C.arch), h x.u / (x.n * r.C.arch)⟩`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.actual`, `ArithmeticIntersections.Measurements.Entropy.Literal.deficit`. -/
def Packet.report {P rigid r} (x : Packet V P rigid r) (h : Bundle V → ℝ) : Ridge.Report :=
  ⟨x.e / (x.n * r.C.arch), h x.u / (x.n * r.C.arch)⟩

end Literal

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

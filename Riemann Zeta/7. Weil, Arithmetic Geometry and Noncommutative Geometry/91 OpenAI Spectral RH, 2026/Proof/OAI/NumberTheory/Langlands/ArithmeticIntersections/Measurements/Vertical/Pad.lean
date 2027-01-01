-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Bill

/-!
# Finite independent pads

Auxiliary group of fresh oscillators for strip/catalyst arguments.
Each is a zero-transition oscillator with one full request at a common interior
time. `tax` shifts endpoint and request intercepts together.
 -/

@[expose] public section
noncomputable section

open Filter
open scoped NNRat

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC Oscillator
namespace Vertical

/-- Data for pad with fields `name`, `port`. See `ArithmeticIntersections.Measurements.Vertical.Pad.kit_osc`, `ArithmeticIntersections.Measurements.Vertical.Pad.mem_dom`. -/
@[ext] structure Pad (J : Type) where
  /-- Field of `Pad` with type `J ↪ Var`. See `ArithmeticIntersections.Measurements.Vertical.Pad.mem_dom`, `ArithmeticIntersections.Measurements.Vertical.Pad.atom_kit`. -/
  name : J ↪ Var
  /-- Field of `Pad` with type `J → Port`. See `ArithmeticIntersections.Measurements.Vertical.Pad.atom_kit`, `ArithmeticIntersections.Measurements.Vertical.Pad.osc_port`. -/
  port : J → Port
  /-- Field of `Pad` with type `ℝ`. See `ArithmeticIntersections.Measurements.Vertical.Pad.atom_kit`, `ArithmeticIntersections.Measurements.Vertical.Pad.kit_full`. -/
  time : ℝ
  /-- Field of `Pad` with type `J → ℝ`. See `ArithmeticIntersections.Measurements.Vertical.Pad.atom_kit`, `ArithmeticIntersections.Measurements.Vertical.Pad.kit_full`. -/
  center : J → ℝ

namespace Pad

variable {I J : Type} (P : Pad J)

/-- Conditions for pad with fields `portGood`, `active`. See `ArithmeticIntersections.Measurements.Vertical.Pad.Good.kit`, `ArithmeticIntersections.Measurements.Vertical.Pad.Good.sub`. -/
structure Good : Prop where
  portGood : ∀ j, (P.port j).Good
  active : ∀ j, (P.port j).Active P.time
  row : ∀ j, (P.port j).bPower < (P.port j).bRow
  center : ∀ j, P.center j < (P.port j).bRow

/-- Tax shift by `d`, increasing all three intercepts by `d`. -/
def tax (d : ℝ) : Pad J where
  name := P.name
  time := P.time
  port j := { P.port j with
    bRow := (P.port j).bRow + d
    bPower := (P.port j).bPower + d
    base := (P.port j).base + d }
  center j := P.center j + d

/-- Subfamily. -/
def sub (i : I ↪ J) : Pad I :=
  ⟨i.trans P.name, P.port ∘ i, P.time, P.center ∘ i⟩

/-- Construction for pad used in `ArithmeticIntersections.Measurements.Vertical.Pad.rename_dom`, `ArithmeticIntersections.Measurements.Vertical.Pad.rename_kit`. -/
def rename (e : Equiv.Perm Var) : Pad J :=
  { P with name := P.name.trans e.toEmbedding }

variable [Finite J]

/-- In pad, `dom` denotes `(Set.finite_range P.name).toFinset`. See `ArithmeticIntersections.Measurements.Vertical.Pad.mem_dom`, `ArithmeticIntersections.Measurements.Vertical.Pad.osc_dom`. -/
def dom : Finset Var := (Set.finite_range P.name).toFinset

/-- In pad, `osc` denotes `Osc.make P.dom (Function.extend P.name P.port (fun _ ↦ .blank)) (fun _ ↦ 0)`. See `ArithmeticIntersections.Measurements.Vertical.Pad.kit_osc`, `ArithmeticIntersections.Measurements.Vertical.Pad.osc_dom`. -/
def osc (p : ℕ) [Fact p.Prime] (L : Type) : Osc p L :=
  Osc.make P.dom (Function.extend P.name P.port (fun _ ↦ .blank)) (fun _ ↦ 0)

variable {p : ℕ} [Fact p.Prime] {N L : Type} (c : LocalScene p N)

/-- In pad, `Fresh` denotes `Disjoint K.osc.dom P.dom`. See `ArithmeticIntersections.Measurements.Vertical.Pad.over_sub`, `ArithmeticIntersections.Measurements.Vertical.Pad.Fresh.tax`. -/
def Fresh {s : Scale} (K : Kit s p N L) : Prop :=
  Disjoint K.osc.dom P.dom

/-- In pad, `kit` denotes `⟨P.osc p L, ⋃ j, full c.frame (0, P.time) (fun _ ↦ .X (P.name j)) (P.center j)⟩`. See `ArithmeticIntersections.Measurements.Vertical.Pad.kit_osc`, `ArithmeticIntersections.Measurements.Vertical.Pad.sub_kit`. -/
def kit (L : Type) : Kit c.s p N L :=
  ⟨P.osc p L,
    ⋃ j, full c.frame (0, P.time) (fun _ ↦ .X (P.name j)) (P.center j)⟩

/-- Append the pad to an existing kit, on fresh variables. -/
def over (K : Kit c.s p N L) : Kit c.s p N L :=
  K.union (P.kit c L)

/-- Independent price. -/
def cost : ℝ := (bill c (P.kit c Unit) .one).price.toReal

/-- Degree in pad variables of a monomial. -/
def deg (d : Var →₀ ℕ) : ℕ := ∑ o ∈ P.dom, d o

/-- Cost shift lower bound permitted by tax on every supporting monomial. -/
def Rescore (x : ℝ) (a : Offer c.s p N L) (b : ℝ) : Prop :=
  ∀ᶠ i in c.s.U, ∀ l, ∀ d ∈ (a.val l i).support, (a.score - b) * c.frame.k i ≤ x * P.deg d

end Pad

end Vertical
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

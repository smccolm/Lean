-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OKMod
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Alpha

/-!
# Stories: simultaneous requests at raw scale

Paper 1, `realization:F:pf`. Syntax binding the `s`–filter.
All references to prices are elsewhere.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Filter Real
open scoped Topology
open Measurements.Entropy (alpha)

namespace Story

/-- Counting slots (per drawer). Empty allowed. -/
structure Copies where
  /-- Field of `Copies` with type `ℕ → Type`. See `ArithmeticIntersections.Meters.Spool.reconstitute`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`. -/
  index : ℕ → Type
  [finite : ∀ s, Finite (index s)]
attribute [instance] Copies.finite

/-- In story, `Rate` denotes `Tendsto (fun s => (Nat.card (c.index s) : ℝ) / (2 * scale s ^ 2)) l (𝓝 w)`. See `ArithmeticIntersections.Meters.Story.Copies.Rate.nonneg`, `ArithmeticIntersections.Meters.Spool.reconstitute`. -/
def Copies.Rate (c : Copies) (l : Filter ℕ) (w : ℝ) : Prop :=
  Tendsto (fun s => (Nat.card (c.index s) : ℝ) / (2 * scale s ^ 2)) l (𝓝 w)

lemma Copies.Rate.nonneg {c : Copies} {l : Filter ℕ} [l.NeBot] {w : ℝ}
    (h : c.Rate l w) : 0 ≤ w :=
  ge_of_tendsto h (Eventually.of_forall fun _ => by positivity)

/-- Physical reading family. M = baseline; T = reading duration. -/
structure Phys where
  /-- Field of `Phys` with type `Reading`. See `ArithmeticIntersections.Meters.Story.Phys.bill`, `ArithmeticIntersections.Meters.Story.lab`. -/
  r : Reading
  /-- Field of `Phys` with type `Gauge r`. See `ArithmeticIntersections.Meters.Story.Phys.bill`. -/
  gauge : Gauge r
  /-- Field of `Phys` with type `ℕ → Rise`. -/
  slope : ℕ → Rise
  /-- Field of `Phys` with type `ℝ`. -/
  M : ℝ
  /-- Field of `Phys` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Phys.bill`. -/
  T : ℝ
  /-- Field of `Phys` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Phys.bill`. -/
  w : ℝ
  /-- Field of `Phys` with type `Copies`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  copies : Copies

/-- In story, `bill` denotes `p.w * p.T * p.gauge.bill`. See `ArithmeticIntersections.Meters.Story.bill`. -/
def Phys.bill (p : Phys) : ℝ := p.w * p.T * p.gauge.bill

/-- Conditions for story with fields `base`, `duration`. -/
structure Phys.Valid (p : Phys) (l : Filter ℕ) (e : ℝ) : Prop where
  base : 0 ≤ p.M
  duration : 0 < p.T
  rate : p.copies.Rate l p.w
  steep : e ≤ p.gauge.c ^ 2

/-- Ordinary letter box at one scale. Orientation: use branch `ι ∘ color`. -/
structure Cube where
  /-- Field of `Cube` with type `GField`. See `ArithmeticIntersections.Meters.Story.Cube.dil`, `ArithmeticIntersections.Meters.Story.Cube.letters`. -/
  F : GField
  /-- Field of `Cube` with type `F ≃ₐ[ℚ] F`. See `ArithmeticIntersections.Meters.Story.Cube.dil`. -/
  color : F ≃ₐ[ℚ] F
  /-- Field of `Cube` with type `ℕ+`. See `ArithmeticIntersections.Meters.Story.Cube.dil`, `ArithmeticIntersections.Meters.Story.Cube.letters`. -/
  N : ℕ+
  /-- Field of `Cube` with type `ℕ`. See `ArithmeticIntersections.Meters.Story.Cube.dil`, `ArithmeticIntersections.Meters.Story.Box.bill`. -/
  q : ℕ
  /-- Field of `Cube` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Cube.Valid.b_small`, `ArithmeticIntersections.Meters.Story.Cube.nu`. -/
  a : ℝ
  /-- Field of `Cube` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Cube.Valid.b_pos`, `ArithmeticIntersections.Meters.Story.Cube.Valid.b_small`. -/
  b : ℝ

namespace Cube

variable (c : Cube)

/-- In story, `letters` denotes `OKMod c.F c.N`. See `ArithmeticIntersections.Meters.Story.Cube.lab`. -/
abbrev letters := OKMod c.F c.N
/-- In story, `lab` denotes `Lab.ofFinite c.letters`. See `ArithmeticIntersections.Meters.Story.lab`. -/
abbrev lab := Lab.ofFinite c.letters
/-- In story, `width` denotes `log (c.b / c.a)`. See `ArithmeticIntersections.Meters.CaseData.width`, `ArithmeticIntersections.Meters.Story.Box.bill`. -/
def width := log (c.b / c.a)
/-- In story, `nu` denotes `1 / c.a - 1 / c.b`. See `ArithmeticIntersections.Meters.CaseData.nu`, `ArithmeticIntersections.Meters.Story.Box.bill`. -/
def nu := 1 / c.a - 1 / c.b

/-- Construction for story used in `ArithmeticIntersections.Meters.Story.Cube.Valid.dil`, `ArithmeticIntersections.Meters.Story.Box.drawer`. -/
def dil (x : ℝ) : Cube := { c with a := x*c.a, b := x*c.b }

/-- Conditions for story with fields including `order`, `a_pos`. See `ArithmeticIntersections.Meters.Story.Cube.Valid.dil`, `ArithmeticIntersections.Meters.Story.Cube.Valid.b_pos`. -/
structure Valid (E : Finset Nat.Primes) : Prop where
  order : 0 < c.q
  a_pos : 0 < c.a
  lt : c.a < c.b
  width_lt : c.width < log 2
  dvd (p) : p ∈ E → (p:ℕ)^c.q ∣ (c.N:ℕ)

lemma Valid.b_pos {c : Cube} {E} (h : c.Valid E) : 0 < c.b := h.a_pos.trans h.lt

lemma Valid.b_small {c : Cube} {E} (h : c.Valid E) : c.b < 2*c.a :=
  (div_lt_iff₀ h.a_pos).mp ((log_lt_log_iff (div_pos h.b_pos h.a_pos) (by norm_num)).mp h.width_lt)

lemma Valid.dil {c : Cube} {E} (h : c.Valid E) {x : ℝ} (hx : 0 < x) :
    (c.dil x).Valid E where
  order := h.order
  a_pos := mul_pos hx h.a_pos
  lt := mul_lt_mul_of_pos_left h.lt hx
  width_lt := by
    change log (x*c.b/(x*c.a)) < log 2
    rw [mul_div_mul_left _ _ hx.ne']
    exact h.width_lt
  dvd := h.dvd

end Cube

/-- KRIN constants depending just on the field;
thresholds depending only on E, field, CI,a,b. -/
structure Schedule where
  /-- Field of `Schedule` with type `GField → ℝ`. See `ArithmeticIntersections.Meters.Story.Box.bill`. -/
  C : GField → ℝ
  nonneg : ∀ F, 1 ≤ C F
  /-- Field of `Schedule` with type `Finset Nat.Primes → GField → ℝ → ℝ → ℝ → ℕ`. -/
  floor : Finset Nat.Primes → GField → ℝ → ℝ → ℝ → ℕ

/-- Box family over J ordinary drawers. Baseline M and duration T are
divided by `α` in a drawer with factor `α`; band is multiplied by `α`. -/
structure Box where
  /-- Field of `Box` with type `Cube`. See `ArithmeticIntersections.Meters.Story.Box.bill`, `ArithmeticIntersections.Meters.Story.Box.drawer`. -/
  c : Cube
  /-- Field of `Box` with type `ℝ`. -/
  M : ℝ
  /-- Field of `Box` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Box.bill`. -/
  T : ℝ
  /-- Field of `Box` with type `ℝ`. See `ArithmeticIntersections.Meters.Story.Box.bill`. -/
  w : ℝ
  /-- Field of `Box` with type `ℝ`. -/
  CI : ℝ
  /-- Field of `Box` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  J : ℕ
  /-- Field of `Box` with type `Fin J → Copies`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  copies : Fin J → Copies

namespace Box

variable (p : Box)

/-- In story, `α` denotes `alpha p.J j`. See `ArithmeticIntersections.Meters.Story.Box.drawer`. -/
def α (j : Fin p.J) : ℝ := alpha p.J j

/-- In story, `drawer` denotes `p.c.dil (p.α j)`. -/
def drawer (j : Fin p.J) : Cube := p.c.dil (p.α j)

/-- In story, `bill` denotes `p.w * p.T * p.c.q * p.c.nu * (log p.c.N + S.C p.c.F * p.c.q / p.c.width^2)`. See `ArithmeticIntersections.Meters.Story.bill`. -/
def bill (S : Schedule) : ℝ :=
  p.w * p.T * p.c.q * p.c.nu *
    (log p.c.N + S.C p.c.F * p.c.q / p.c.width^2)

/-- Conditions for story with fields including `cube`, `base`. -/
structure Valid (S : Schedule) (E : Finset Nat.Primes) (l : Filter ℕ) : Prop where
  cube : p.c.Valid E
  base : 0 ≤ p.M
  duration : 0 < p.T
  bins : 0 < p.J
  ci : 1 ≤ p.CI
  parameters : p.M + 4*p.T ≤ p.CI * p.c.q
  j_le : p.J ≤ p.CI * p.c.q
  size_le : log p.c.N ≤ p.CI * p.c.q
  large : S.floor E p.c.F p.CI p.c.a p.c.b ≤ min p.J p.c.q
  rate (j) : (p.copies j).Rate l (p.w * p.α j ^ 2 / p.J)

end Box

/-- Plain heat motion on arbitrary labels. Signed duration. -/
structure Heat where
  /-- Field of `Heat` with type `ℕ → Lab finiteKit`. See `ArithmeticIntersections.Meters.Story.lab`. -/
  lab : ℕ → Lab finiteKit
  /-- Field of `Heat` with type `ℝ`. -/
  M : ℝ
  /-- Field of `Heat` with type `ℝ`. -/
  T : ℝ

/-- Conditions for story with fields `base`, `target`. -/
structure Heat.Valid (p : Heat) (l : Filter ℕ) : Prop where
  base : 0 ≤ p.M
  target : 0 ≤ p.M + p.T
  growth : ∃ C : ℝ, ∀ᶠ s in l, log (Nat.card (p.lab s)) ≤ C * scale s ^ 2

end Story

/-- A simultaneous request for the raw comparison theorem. -/
structure Story where
  /-- Field of `Story` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  P : Type
  [finiteP : Finite P]
  /-- Field of `Story` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  O : Type
  [finiteO : Finite O]
  /-- Field of `Story` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  H : Type
  [finiteH : Finite H]
  /-- Field of `Story` with type `P → Story.Phys`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  phys : P → Story.Phys
  /-- Field of `Story` with type `O → Story.Box`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
  box : O → Story.Box
  /-- Field of `Story` with type `H → Story.Heat`. See `ArithmeticIntersections.Meters.Story.lab`. -/
  heat : H → Story.Heat

namespace Story

attribute [instance] Story.finiteP Story.finiteO Story.finiteH

variable (p : Story)

/-- In story, `bill` denotes `(∑ᶠ i, (p.phys i).bill) + ∑ᶠ j, (p.box j).bill S`. -/
def bill (S : Schedule) :=
  (∑ᶠ i, (p.phys i).bill) + ∑ᶠ j, (p.box j).bill S

/-- Conditions for story with fields `phys`, `box`. See `ArithmeticIntersections.Meters.Story.Valid.growth`, `ArithmeticIntersections.Measurements.Entropy.Comparison.slot_growth`. -/
structure Valid (S : Schedule) (E : Finset Nat.Primes) (l : Filter ℕ) (e : ℝ) : Prop where
  phys (i) : (p.phys i).Valid l e
  box (i) : (p.box i).Valid S E l
  heat (i) : (p.heat i).Valid l

/-- In story, `PhysSlot` denotes `Σ i, (p.phys i).copies.index s`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Meters.Story.lab`. -/
abbrev PhysSlot (s : ℕ) := Σ i, (p.phys i).copies.index s
/-- In story, `BoxSlot` denotes `Σ i, Σ j, ((p.box i).copies j).index s`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Meters.Story.lab`. -/
abbrev BoxSlot (s : ℕ) := Σ i, Σ j, ((p.box i).copies j).index s

/-- In story, `Slot` denotes `p.PhysSlot s ⊕ p.BoxSlot s ⊕ p.H`. See `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_slot`, `ArithmeticIntersections.Measurements.Entropy.Comparison.sum_bySlot`. -/
abbrev Slot (s : ℕ) := p.PhysSlot s ⊕ p.BoxSlot s ⊕ p.H

/-- Alphabet by slot. -/
def lab {s : ℕ} : p.Slot s → Lab finiteKit
  | .inl i => (p.phys i.1).r.lab
  | .inr (.inl i) => (p.box i.1).c.lab
  | .inr (.inr i) => (p.heat i).lab s

/-- Total letter alphabet. -/
abbrev Word (s : ℕ) := (i : p.Slot s) → (p.lab i)

instance wordFinite {s : ℕ} : Finite (p.Word s) := by unfold Word; infer_instance

instance wordNonempty {s : ℕ} : Nonempty (p.Word s) := by unfold Word; infer_instance

end Story

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Kit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Rack
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Filter.Ultrafilter.Defs

/-!
# Admissibility at the clock

The calculations take place along a fixed ultrafilter, with clock stage `n`
tending to infinity there.

Bonds:

* `Sized X e`: energy makes normalized rank tend to a positive limit.
* `Stable X`: slopes O(n).
* `WireSize`: Sized for boxes with energy O(n²).
* `Rack.Valid`: leafwise the relevant conditions.
* `Temp`: arrow families admitted (there is a uniform cap rate).
* `Safe`: call computation supported, including exact balance of total energy.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open Filter
open scoped Ac NNReal Topology

/-- Data for safe with fields `u`, `n`. See `ArithmeticIntersections.Measurements.Directed.safe_id`, `ArithmeticIntersections.Measurements.Directed.temp_id`. -/
structure Timer (I : Type) where
  /-- Field of `Timer` with type `Ultrafilter I`. See `ArithmeticIntersections.Measurements.Directed.Timer.fl`. -/
  u : Ultrafilter I
  /-- Field of `Timer` with type `I → ℕ`. See `ArithmeticIntersections.Measurements.Directed.Timer.N`, `ArithmeticIntersections.Measurements.Directed.Timer.Bits`. -/
  n : I → ℕ
  pos : ∀ i, 0 < n i
  top : Tendsto n (u : Filter I) atTop

variable {I H : Type} {C : Ac.{0}} [Tensor C]

/-- In safe, `fl` denotes `(t.u : Filter I)`. See `ArithmeticIntersections.Measurements.Directed.Timer.N_top`, `ArithmeticIntersections.Measurements.Directed.Size.pos`. -/
abbrev Timer.fl (t : Timer I) : Filter I := (t.u : Filter I)

/-- In safe, `N` denotes `(t.n i : ℝ)`. See `ArithmeticIntersections.Measurements.Directed.Timer.N_ge`, `ArithmeticIntersections.Measurements.Directed.Timer.N_pos`. -/
abbrev Timer.N (t : Timer I) (i : I) : ℝ := (t.n i : ℝ)

section
variable (t : Timer I)

/-- Size as a property of a bare rank profile. -/
def Size (r e : I → ℝ) : Prop :=
  ∃ m : ℝ, 0 < m ∧ Tendsto (fun i => r i * Real.exp (-e i)) t.fl (𝓝 m)

/-- Conditions for safe with fields `size`, `energy`. See `ArithmeticIntersections.Measurements.Directed.wireSize_one`, `ArithmeticIntersections.Measurements.Directed.WireSize.prod`. -/
structure WireSize (B : I → Box) (e : I → ℝ) : Prop where
  size : Size t (fun i => Nat.card (B i).Ix) e
  energy : ∃ M, ∀ᶠ i in t.fl, e i ≤ M * t.N i ^ 2

/-- In safe, `duration` denotes `limUnder t.fl (fun i => e i / t.N i ^ 2)`. See `ArithmeticIntersections.Measurements.Directed.WireSize.duration`. -/
def Timer.duration (e : I → ℝ) : ℝ :=
  limUnder t.fl (fun i => e i / t.N i ^ 2)

variable (k : Kit C)

/-- In safe, `Stable` denotes `∃ r, ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i)`. See `ArithmeticIntersections.Measurements.Directed.Stable.good`, `ArithmeticIntersections.Measurements.Directed.Stable.nonneg`. -/
def Stable (X : I → C) : Prop :=
  ∃ r, ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i)

/-- In safe, `Sized` denotes `Size t (fun i => k.rank (X i))`. -/
abbrev Sized (X : I → C) : (I → ℝ) → Prop :=
  Size t (fun i => k.rank (X i))

/-- Conditions for safe with fields `sized`, `stable`. See `ArithmeticIntersections.Measurements.Directed.healthy_unit`, `ArithmeticIntersections.Measurements.Directed.Healthy.tensor`. -/
structure Healthy (X : I → C) (e : I → ℝ) : Prop where
  sized : Sized t k X e
  stable : Stable t k X

-- use conjunctions internally (definitional wrt category)
/-- In safe, `ok` denotes `Loom.rec True p (WireSize t) (fun _ _ => And)`. See `ArithmeticIntersections.Measurements.Directed.Rack.Valid`, `ArithmeticIntersections.Measurements.Directed.Spindle.Node.ind`. -/
def Loom.ok {V : Type} (p : (I → V) → (I → ℝ) → Prop) : Loom I V → Prop :=
  Loom.rec True p (WireSize t) (fun _ _ => And)

/-- Predicate for safe used in `ArithmeticIntersections.Measurements.Directed.Rack.Valid.fst`, `ArithmeticIntersections.Measurements.Directed.Rack.Valid.snd`. -/
def Rack.Valid (A : Rack I C H) : Prop :=
  Loom.ok t (fun X e => Size t (fun i => k.rank (X i)) e ∧
    ∃ r, ∀ᶠ i in t.fl, k.fits (X i) (r * t.N i)) A.shape

/-- In safe, `mass` denotes `limUnder t.fl (fun i => k.rank (A.obj i) * Real.exp (-A.energy i))`. See `ArithmeticIntersections.Measurements.Directed.Rack.Valid.mass_pos`, `ArithmeticIntersections.Measurements.Directed.Rack.Valid.mass_pair`. -/
def Rack.mass (A : Rack I C H) : ℝ :=
  limUnder t.fl (fun i => k.rank (A.obj i) * Real.exp (-A.energy i))

end

section
variable (t : Timer I) (k : Kit C)

/-- In safe, `Arr` denotes `∀ i, Mor (X i) (Y i)`. See `ArithmeticIntersections.Measurements.Directed.Safe.add`, `ArithmeticIntersections.Measurements.Directed.Safe.neg`. -/
abbrev Arr (X Y : I → C) : Type := ∀ i, Mor (X i) (Y i)

/-- Tempered (budget grows at most linearly in the clock). -/
def Temp {X Y : I → C} (f : Arr X Y) : Prop :=
  ∃ c : k.Cap, ∀ᶠ i in t.fl, k.Pays (t.n i • c) (f i)

/-- Conditions for safe with fields `src`, `tgt`. See `ArithmeticIntersections.Measurements.Directed.safe_id`, `ArithmeticIntersections.Measurements.Directed.Safe.add`. -/
structure Safe (A B : Rack I C H) (f : Arr A.obj B.obj) : Prop where
  src : A.Valid t k
  tgt : B.Valid t k
  balance : A.energy = B.energy
  temp : Temp t k f

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

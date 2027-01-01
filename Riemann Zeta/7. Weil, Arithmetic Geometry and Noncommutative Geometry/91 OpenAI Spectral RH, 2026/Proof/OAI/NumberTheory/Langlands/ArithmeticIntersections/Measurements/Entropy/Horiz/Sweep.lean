-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.Request
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Alpha

/-!
# Core definitions of ridge comparison (measurements:N:ridge)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Horiz

open Filter NumberField Thin
open scoped Topology

set_option autoImplicit false

open scoped RealInnerProductSpace
open Real (log)

/-- Constants (field/grid), thresholds. -/
structure Forecast where
  /-- Field of `Forecast` with type `Prices`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.target`. -/
  C : Prices
  ge (g) : 1 ≤ C g
  /-- Field of `Forecast` with type `Finset Nat.Primes → Grid → ℝ → ℝ → ℝ → ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.floor`. -/
  floor : Finset Nat.Primes → Grid → ℝ → ℝ → ℝ → ℕ

/-- Geometry parameters. -/
structure Sweep where
  /-- Field of `Sweep` with type `Finset Nat.Primes`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.charge_bound`. -/
  E : Finset Nat.Primes
  /-- Field of `Sweep` with type `Palette`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`. -/
  P : Palette
  /-- Field of `Sweep` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.nu`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
  a : ℝ
  /-- Field of `Sweep` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.nu`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
  b : ℝ
  /-- Field of `Sweep` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.speed`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`. -/
  CI : ℝ
  /-- Field of `Sweep` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.low`. -/
  J : ℕ
  /-- Field of `Sweep` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.qp`. -/
  q : ℕ
  /-- Field of `Sweep` with type `ℕ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`. -/
  N : ℕ
  /-- Field of `Sweep` with type `Fin J → Plane`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.rest_bound`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
  v : Fin J → Plane
  /-- Field of `Sweep` with type `Pole → ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.mp`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.low`. -/
  M : Pole → ℝ

/-- Specification of slope bins and their allowances. -/
structure Bins where
  /-- Field of `Bins` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
  idx : Type
  [finite : Finite idx]
  [exists_idx : Nonempty idx]
  /-- Field of `Bins` with type `idx → Bin`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
  bin : idx → Bin

namespace Sweep

variable (w : Sweep)

/-- In sweep, `α` denotes `alpha w.J j.val`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.low`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.side_bound`. -/
def α (j : Fin w.J) := alpha w.J j.val

/-- In sweep, `width` denotes `log (w.b/w.a)`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.ratio`. -/
def width := log (w.b/w.a)
/-- In sweep, `nu` denotes `1/w.a - 1/w.b`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.target`. -/
def nu := 1/w.a - 1/w.b
/-- In sweep, `arc` denotes `∑ s, 1 / w.M s`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.target`. -/
def arc := ∑ s, 1 / w.M s
/-- In sweep, `W` denotes `log w.N`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.total_lt`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.target`. -/
def W := log w.N
/-- In sweep, `wedge` denotes `Set.Ici (w.α j * w.M s)`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.req`. -/
def wedge (j : Fin w.J) (s : Pole) := Set.Ici (w.α j * w.M s)
/-- In sweep, `floor` denotes `F.floor w.E w.P.toGrid w.CI w.a w.b`. -/
def floor (F : Forecast) := F.floor w.E w.P.toGrid w.CI w.a w.b

/-- Conditions for sweep with fields including `two_mem`, `a_pos`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.K`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Valid.mp`. -/
structure Valid (F : Forecast) : Prop where
  two_mem : two ∈ w.E
  a_pos : 0 < w.a
  lt : w.a < w.b
  width_lt : w.width < log 2
  ci : 1 ≤ w.CI
  j_pos : 0 < w.J
  q_pos : 0 < w.q
  n_pos : 0 < w.N
  large : w.floor F ≤ min w.J w.q
  size : w.W ≤ w.CI * w.q
  dvd (p) : p ∈ w.E → p.val ^ w.q ∣ w.N
  wedge_lb (s) : 1 ≤ w.M s
  marks (j s x) : x ∈ w.wedge j s → ⟪w.v j, s.slice x⟫ ≤ w.CI * w.q * x

/-- Construction for sweep used in `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.Good`, `ArithmeticIntersections.Measurements.Entropy.Horiz.Sweep.total`. -/
def req (b : Fin w.J → Bins) (j : Fin w.J) : Request where
  P := w.P
  a := w.α j * w.a
  b := w.α j * w.b
  q := w.q
  N := w.N
  v := w.v j
  wedge := w.wedge j
  idx := (b j).idx
  finite := (b j).finite
  bin := (b j).bin

/-- Request with its bin set. -/
def Good (b : Fin w.J → Bins) :=
  ∀ j, (w.req b j).Valid w.E

/-- Weighted total charge (divide by J for average). -/
def total (b : Fin w.J → Bins) (Y : ∀ j, (w.req b j).idx → Ridge.Report) :=
  ∑ j, (w.α j)^2 * (w.req b j).charge w.E.card (Y j)

/-- Target average. -/
def target (F : Forecast) : ℝ :=
  w.arc / 2 * (w.q * w.nu * (w.W + F.C w.P.toGrid * w.q / w.width^2))

/-- In sweep, `Strong` denotes `∀ S : Album C w.P, ∃ Y, (∀ j, (w.req b j).Has S (Y j)) ∧ w.total b Y < w.J * w.target F`. See `ArithmeticIntersections.Measurements.Entropy.Horiz.ChartLaw`. -/
def Strong (F : Forecast) (C : Prices) (b : Fin w.J → Bins) : Prop :=
    ∀ S : Album C w.P, ∃ Y,
      (∀ j, (w.req b j).Has S (Y j)) ∧ w.total b Y < w.J * w.target F

end Sweep

/-- Abstract goal with albums. -/
def ChartLaw (F : Forecast) (C : Prices) : Prop :=
  ∀ w : Sweep, w.Valid F → ∃ b, w.Good b ∧ w.Strong F C b

end Horiz

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Energy of a raw degree

`p` is the domain predicate. `d` only matters on it.
`fuel p d` is **unhalved** slope energy via the profit integral,
not requiring upper semicontinuity. For P2.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open MeasureTheory
open scoped ENNReal

variable {L : Type*} [Lattice L] [BoundedOrder L]
variable (p : L → Prop) (d : L → ℝ)

/-- Conditions for fuel defs with fields `bot`, `top`. See `IsRaw.add`, `IsRaw.mul`. -/
structure IsRaw : Prop where
  bot : p ⊥
  top : p ⊤
  zero : d ⊥ = 0
  bounded : ∃ C, ∀ x, p x → d x ≤ C

/-- Data for fuel defs with fields `sup`, `inf`. See `GoodRaw.add`, `GoodRaw.mul`. -/
structure GoodRaw : Prop extends IsRaw p d where
  sup : ∀ {x y}, p x → p y → p (x ⊔ y)
  inf : ∀ {x y}, p x → p y → p (x ⊓ y)
  supermod : ∀ {x y}, p x → p y → d x + d y ≤ d (x ⊔ y) + d (x ⊓ y)

variable [Ranked L]

/-- In fuel defs, `rawProfit` denotes `⨆ x : Subtype p, d x - t * rk (x : L)`. See `fuel_le`, `Paid.tail`. -/
def rawProfit (t : ℝ) : ℝ := ⨆ x : Subtype p, d x - t * rk (x : L)

/-- In fuel defs, `rawPut` denotes `rawProfit p d t - (d ⊤ - t * rk (⊤ : L))`. See `IsRaw.put_mono`, `IsRaw.kernel_neg`. -/
def rawPut (t : ℝ) : ℝ := rawProfit p d t - (d ⊤ - t * rk (⊤ : L))

/-- In fuel defs, `fuelKernel` denotes `rawProfit p d t - if t ≤ 0 then d ⊤ - t * rk (⊤ : L) else 0`. See `Paid.bill`, `Paid.tail`. -/
def fuelKernel (t : ℝ) : ℝ :=
  rawProfit p d t - if t ≤ 0 then d ⊤ - t * rk (⊤ : L) else 0

/-- In fuel defs, `fuel` denotes `2 * ∫⁻ t, ENNReal.ofReal (fuelKernel p d t)`. See `fuel_le`, `fuel_congr`. -/
def fuel : ℝ≥0∞ :=
  2 * ∫⁻ t, ENNReal.ofReal (fuelKernel p d t)

end OAI.NumberTheory.Langlands

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Test

/-!
Fixed choices of plane tests for the moment comparison.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle

/-- In tests, `Plane` denotes `Fin 2 → ℝ`. See `FundamentalCurve.Reactor.ST.split`, `FundamentalCurve.Hull.payout_vertex`. -/
abbrev Plane := Fin 2 → ℝ
/-- In tests, `Test₂` denotes `Test (Fin 2)`. See `FundamentalCurve.Reactor.ST.a`, `FundamentalCurve.Reactor.ST.b`. -/
abbrev Test₂ := Test (Fin 2)
/-- In tests, `Pay` denotes `Test₂ →ₗ[ℝ] ℝ`. See `FundamentalCurve.Reactor.City.L2`, `FundamentalCurve.Reactor.City.bill`. -/
abbrev Pay := Test₂ →ₗ[ℝ] ℝ

/-- In tests, `sgn` denotes `if σ then -1 else 1`. See `FundamentalCurve.Reactor.ST.split`, `FundamentalCurve.Reactor.signed`. -/
def sgn (σ : Bool) : ℤ := if σ then -1 else 1

/-- Integer parameter for sign σ and size n. False gives +n; true gives −n. -/
def signed (σ : Bool) (n : ℕ) : ℤ := sgn σ * n

/-- In tests, `lo` denotes `999/1000`. See `FundamentalCurve.Reactor.Contract.bill_eq`, `FundamentalCurve.Reactor.y`. -/
def lo : ℝ := 999/1000
/-- In tests, `hi` denotes `1001/1000`. See `FundamentalCurve.Reactor.B`, `FundamentalCurve.Reactor.ST.δ`. -/
def hi : ℝ := 1001/1000

/-- In tests, `axis` denotes `if σ then 1 else 0`. See `FundamentalCurve.Reactor.u`, `FundamentalCurve.Reactor.plusDir`. -/
def axis (σ : Bool) : Fin 2 := if σ then 1 else 0
/-- In tests, `u` denotes `Pi.single (axis σ) 1`. See `FundamentalCurve.Reactor.ST.split`, `FundamentalCurve.Reactor.v`. -/
def u (σ : Bool) : Plane := Pi.single (axis σ) 1
/-- In tests, `v` denotes `u (!σ)`. See `FundamentalCurve.Reactor.ST.split`, `FundamentalCurve.Reactor.B`. -/
def v (σ : Bool) : Plane := u (!σ)

/-- Identity in the unused block. -/
def dummy : Test₂ := Pi.single 1 1

/-- In tests, `x` denotes `probe 0 (u σ)`. See `FundamentalCurve.Reactor.ST.x0`, `FundamentalCurve.Reactor.ST.axes`. -/
def x (σ : Bool) : Test₂ := probe 0 (u σ)
/-- In tests, `y` denotes `probe 0 (lo • v σ)`. See `FundamentalCurve.Reactor.ST.y0`, `FundamentalCurve.Reactor.ST.b_eq`. -/
def y (σ : Bool) : Test₂ := probe 0 (lo • v σ)
/-- In tests, `z` denotes `mix 0 (u σ) (lo • v σ)`. See `FundamentalCurve.Reactor.Basin.contact`, `FundamentalCurve.Reactor.Guard`. -/
def z (σ : Bool) : Test₂ := mix 0 (u σ) (lo • v σ)

/-- In tests, `A` denotes `x σ + dummy + y σ`. See `FundamentalCurve.Reactor.ST.a`, `FundamentalCurve.Reactor.ST.b_eq`. -/
def A (σ : Bool) : Test₂ := x σ + dummy + y σ
/-- In tests, `B` denotes `x σ + dummy + probe 0 (hi • v σ)`. See `FundamentalCurve.Reactor.ST.b`, `FundamentalCurve.Reactor.ST.b_eq`. -/
def B (σ : Bool) : Test₂ := x σ + dummy + probe 0 (hi • v σ)

/-- Vectors for the cost allocations. -/
def plusVec (σ j : Bool) : Plane := u σ + (sgn j * hi) • v σ
/-- In tests, `minusVec` denotes `u σ + (sgn k * lo) • v σ`. See `FundamentalCurve.Hull.minus_perp`, `FundamentalCurve.Reactor.minus`. -/
def minusVec (σ k : Bool) : Plane := u σ + (sgn k * lo) • v σ

/-- In tests, `plus` denotes `(2:ℝ)⁻¹ • (probe 0 (plusVec σ j) + dummy)`. See `FundamentalCurve.Reactor.ST.plus0`, `FundamentalCurve.Reactor.ST.plus_sum`. -/
def plus (σ j : Bool) : Test₂ :=
  (2:ℝ)⁻¹ • (probe 0 (plusVec σ j) + dummy)
/-- In tests, `minus` denotes `(2:ℝ)⁻¹ • (probe 0 (minusVec σ k) + dummy)`. See `FundamentalCurve.Reactor.ST.minus0`, `FundamentalCurve.Reactor.ST.minus_sum`. -/
def minus (σ k : Bool) : Test₂ :=
  (2:ℝ)⁻¹ • (probe 0 (minusVec σ k) + dummy)

/-- Primitive directions perpendicular to the cost allocation probes. -/
def plusDir (σ j : Bool) : Fin 2 → ℤ :=
  Pi.single (axis σ) 1001 + Pi.single (axis (!σ)) (-1000 * sgn j)
/-- In tests, `minusDir` denotes `Pi.single (axis σ) 999 + Pi.single (axis (!σ)) (-1000 * sgn k)`. See `FundamentalCurve.Hull.skew`, `FundamentalCurve.Hull.deg_neg'`. -/
def minusDir (σ k : Bool) : Fin 2 → ℤ :=
  Pi.single (axis σ) 999 + Pi.single (axis (!σ)) (-1000 * sgn k)

/-- Anchor edges in the 2×2 incidence graph. -/
def Edge (j k : Bool) : Prop := j = false ∨ k = false

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

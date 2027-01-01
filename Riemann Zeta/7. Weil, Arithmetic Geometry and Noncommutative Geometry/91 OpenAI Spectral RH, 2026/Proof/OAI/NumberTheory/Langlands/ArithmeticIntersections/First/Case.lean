-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Slot
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script
public import OAI.NumberTheory.Langlands.RectangularProfile
public import OAI.NumberTheory.Langlands.PlaceTower

/-!
# Ordinary box parameters

We use index x = −log(r), interval (x,y] (endpoints negligible).
The permeability coefficient is `Bin.ω`. In particular it uses **positive**
exponential. Color `g` uses branch embedding ι ∘ g⁻¹.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First
open OrdFrame

/-- Data for case with fields including `x`, `y`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.mass`. -/
structure Bin (F : GField) where
  /-- Field of `Bin` with type `ℝ`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.miss`. -/
  x : ℝ
  /-- Field of `Bin` with type `ℝ`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.miss`. -/
  y : ℝ
  /-- Field of `Bin` with type `F.G`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.apply`. -/
  g : F.G
  /-- Field of `Bin` with type `ℝ`. See `ArithmeticIntersections.First.Bin.apply`, `ArithmeticIntersections.First.Bin.le_period`. -/
  h : ℝ
  xy : x < y
  narrow : y - x ≤ 0.54
  h_pos : 0 < h

namespace Bin
variable {F : GField} (b : Bin F)

/-- In case, `profile` denotes `.colored b.x b.y {b.g} b.h`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.mass`. -/
def profile : Profile F.G := .colored b.x b.y {b.g} b.h
/-- In case, `ℓ` denotes `b.y - b.x`. See `ArithmeticIntersections.First.Bin.ℓ_pos`, `ArithmeticIntersections.First.Machine.Invoiced.band`. -/
def ℓ : ℝ := b.y - b.x
/-- In case, `ν` denotes `Real.exp b.y - Real.exp b.x`. See `ArithmeticIntersections.First.Bin.ν_pos`, `ArithmeticIntersections.First.Bin.ω`. -/
def ν : ℝ := Real.exp b.y - Real.exp b.x
/-- In case, `μ` denotes `b.h * b.ℓ`. See `ArithmeticIntersections.First.Bin.mass`, `ArithmeticIntersections.First.Bin.μ_pos`. -/
def μ : ℝ := b.h * b.ℓ
/-- In case, `ω` denotes `b.h * b.ν`. See `ArithmeticIntersections.First.Bin.ω_pos`, `ArithmeticIntersections.First.Bin.moment`. -/
def ω : ℝ := b.h * b.ν
/-- In case, `q` denotes `⌈n.factorial * b.h⌉₊`. See `ArithmeticIntersections.First.Bin.hit`, `ArithmeticIntersections.First.Bin.word_eq`. -/
def q (n : ℕ) : ℕ := ⌈n.factorial * b.h⌉₊

theorem step : b.profile.Step := Profile.step_bar _ _ (.of_discrete) _

/-- In case, `active` denotes `b.h * Real.log (p : ℕ)`. See `ArithmeticIntersections.First.Bin.active_pos`, `ArithmeticIntersections.First.Bin.cover_charge`. -/
def active (p : Nat.Primes) : ℝ := b.h * Real.log (p : ℕ)
/-- In case, `precision` denotes `b.active p + H * Real.exp (-b.x)`. See `ArithmeticIntersections.First.Bin.precise`. -/
def precision (p : Nat.Primes) (H : ℝ) : ℝ := b.active p + H * Real.exp (-b.x)

/-- Weak cost factor per moment. -/
def fee (C w : ℝ) : ℝ := w + C * b.h / b.ℓ^2

end Bin

/-- Data for case with fields `F`, `b`. See `ArithmeticIntersections.First.exists_wide`, `ArithmeticIntersections.First.boxShots`. -/
structure Case (o : OrdFrame) where
  /-- Field of `Case` with type `GField`. See `ArithmeticIntersections.First.exists_wide`, `ArithmeticIntersections.First.Case.Wide`. -/
  F : GField
  /-- Field of `Case` with type `Bin F`. See `ArithmeticIntersections.First.exists_wide`, `ArithmeticIntersections.First.Case.Wide`. -/
  b : Bin F
  /-- Field of `Case` with type `Axes o`. See `ArithmeticIntersections.First.exists_wide`, `ArithmeticIntersections.First.Case.cost`. -/
  m : Axes o
  /-- Field of `Case` with type `Width o`. See `ArithmeticIntersections.First.Case.Wide`, `ArithmeticIntersections.First.Case.cost`. -/
  W : Width o

namespace Case
variable {o : OrdFrame} (c : Case o)

/-- Wide requests for a measured segment. -/
def Wide (E : Set Nat.Primes) : Prop :=
  ∀ p ∈ E, c.b.active p < c.W.w ∧ ∀ n, p.val ^ c.b.q n ∣ (c.W.L n : ℕ)

/-- All widths initially desired (excluding the very narrow). -/
def Narrow : Prop := c.b.h * Real.log 2 < c.W.w

/-- In case, `cost` denotes `c.m.ρ * c.b.ω * c.b.fee (C c.F) c.W.w`. See `ArithmeticIntersections.First.boxShots`. -/
def cost (C : GField → ℝ) : ℝ :=
  c.m.ρ * c.b.ω * c.b.fee (C c.F) c.W.w

/-- In case, `tape` denotes `vecLab c.F c.m c.W`. See `ArithmeticIntersections.First.boxShots`. -/
abbrev tape : ALab o.kit := vecLab c.F c.m c.W

end Case

open Meters

/-- Construction for case in terms of `ArithmeticIntersections.OrdFrame`, `GField`. -/
def boxShots {o : OrdFrame} (C : GField → ℝ) (P : Case o → Prop) :
    Shots o.kit where
  Name := { c // P c }
  lab i := i.1.tape.lab
  mass i := i.1.m.ρ * i.1.b.μ
  budget i := {i.1.cost C}
  nonempty _ := Set.singleton_nonempty _

/-- In case, `through` denotes `(algebraMap (QpBar p) (Cp p)).comp ((T.emb p n v).toRingHom.comp (GField.incl h))`. See `ArithmeticIntersections.First.Flashes`. -/
def through (T : PlaceTower) {F : GField} {n : ℕ} (h : F ≤ T.K n)
    {p : Nat.Primes} (v : AbovePrime (T.K n) p) : F →+* Cp p :=
  (algebraMap (QpBar p) (Cp p)).comp
    ((T.emb p n v).toRingHom.comp (GField.incl h))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

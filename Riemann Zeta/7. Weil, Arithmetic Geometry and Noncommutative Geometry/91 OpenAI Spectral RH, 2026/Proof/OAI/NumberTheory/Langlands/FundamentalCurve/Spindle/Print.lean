-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Grade
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Hub
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Negative
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Toll
public import OAI.NumberTheory.Langlands.LengthRanked

/-!
# Printing

Stage-side carriers x(i), graded, produce a single object Y on the post side.
Via the grading relations and the hub one can pass, in particular,
any cut of any column-of-word to the post side (`land`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror Filter Topology

variable {M : ModeAlg} {N : Ac.{0}} [Tensor N]
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {I : Type} (U : UFrame I)
variable {S : Stage M N C} {x : I → C} {Λ : Type}

/-- Choice of grading and realization. -/
structure Print (r : Negative S x Λ) (Y : D) where
  /-- Field of `Print` with type `Hub U C D`. See `FundamentalCurve.Spindle.Print.land_lin`, `FundamentalCurve.Spindle.airplay`. -/
  hub : Hub U C D
  /-- Field of `Print` with type `I → C`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.radio`. -/
  Z : I → C
  /-- Field of `Print` with type `Grading (x i) (Z i) (Fin (r.tray i).n)`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.radio`. -/
  G (i) : Grading (x i) (Z i) (Fin (r.tray i).n)
  /-- Field of `Print` with type `Pivot hub Z Y`. See `FundamentalCurve.Spindle.Print.cell`, `FundamentalCurve.Spindle.Print.land`. -/
  pivot : Pivot hub Z Y

/-- In print, `key` denotes `r.tag i ∘ w.axis k`. See `FundamentalCurve.Mirror.Fleet.focus`, `FundamentalCurve.Mirror.Lit`. -/
def Negative.key (r : Negative S x Λ) (i : I) (w : Tree) (k : w.choice (Fin (r.tray i).n)) :
    w.pos → Λ :=
  r.tag i ∘ w.axis k

namespace Print

variable {U} {r : Negative S x Λ} {Y : D}
variable (p : Print U r Y)

/-- In print, `land` denotes `((p.pivot.word w).col c).cut fun i => (c.grade (w.grade (p.G i))).grSub (u i)`. See `FundamentalCurve.Spindle.Print.land_lin`, `FundamentalCurve.Mirror.Letterpress.stamp`. -/
def land (w : Tree) (c : Col) (u : ∀ i, Sb (c.eval (w.eval (x i)))) :
    Sb (c.eval (w.eval Y)) :=
  ((p.pivot.word w).col c).cut fun i => (c.grade (w.grade (p.G i))).grSub (u i)

/-- In print, `cell` denotes `(p.pivot.word w).cut fun i => (w.grade (p.G i)).split.part {k | r.key i w k = ℓ}`. See `FundamentalCurve.Mirror.Letterpress.stamp`, `FundamentalCurve.Mirror.Letterpress.cell_eq`. -/
def cell (w : Tree) (ℓ : w.pos → Λ) : Sb (w.eval Y) :=
  (p.pivot.word w).cut fun i =>
    (w.grade (p.G i)).split.part {k | r.key i w k = ℓ}

variable [LengthComplete C]

/-- Ideal-price stage cut in a column. -/
def Ideal {X : C} (s : Sheet S X) (c : Col) (K : Sb (c.eval X)) : Prop :=
  (s.col c).reg K ∧
    ∃ m : ℝ, rk K = m * len C X ∧ (s.col c).g K = m • s.g ⊤

/-- Asymptotic grade size condition for a column cut. -/
def Mass (w : Tree) (c : Col) (u : ∀ i, Sb (c.eval (w.eval (x i))))
    (goal : (w.pos → Λ) → ℝ) : Prop :=
  Tendsto (fun i =>
      let g := w.grade (p.G i)
      ∑ k, |rk (((c.grade g).cut k).push (u i)) - goal (r.key i w k) * rk (g.split.block k)|)
    U.f (𝓝 0)

/-- Criterion with external pre free condition and post bid predicate.
A bid guarantees a price bound at probes transverse to z. -/
structure Ready (τ : BaseToll Λ)
    (free : (w : Tree) → (i : I) → (c : Col) → Sb (c.eval (w.eval (x i))) → Prop)
    (bid : (w : Tree) → (c : Col) → (w.pos × Fin 2 → ℤ) → Sb (c.eval (w.eval Y)) → Prop) :
    Prop where
  ker (i k) : ((p.G i).cut k).ker = (r.tray i).F.lo k
  dom (i k) : ((p.G i).cut k).dom = (r.tray i).F.hi k
  ideal (w i c K) : Ideal ((r.tray i).s.word w) c K → free w i c K
  price (w c u) : (∀ i, Ideal ((r.tray i).s.word w) c (u i)) →
    ∀ (z : w.pos × Fin 2 → ℤ) (d : ℤ),
    p.Mass w c u (fun ℓ => ↑(d + dotProduct z ((wordToll τ w ℓ).mulVec z))) →
      bid w c z (p.land w c u)

end Print

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

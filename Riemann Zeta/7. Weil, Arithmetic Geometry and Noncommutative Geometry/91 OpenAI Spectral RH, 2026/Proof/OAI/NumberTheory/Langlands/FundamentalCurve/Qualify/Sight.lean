-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
public import OAI.NumberTheory.Langlands.Profile.Pull

/-!
# Expressions in a cover with a candidate return
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac

open JetLaw _root_.MeasureTheory

variable {R : Arith} [R.NeutralTensor]
variable {G : Type} [Group G]
variable (D : R.wires.SubRightAct (TimeGroup G))

/-- Leaf in the construction of sight. See `FundamentalCurve.Qualify.Scroll.ok`, `FundamentalCurve.Qualify.Sight.g_eq`. -/
inductive Leaf (A : R.N) (H : Type) [TopologicalSpace H] [MeasurableSpace H] where
 | fixed (X : (R.ofN A).Cut)
 | jet (Y : (R.ofN A).Cut) (h : Member D A Y)
 | step (g : Profile H)

/-- In sight, `SeedExpr` denotes `LatExpr (Leaf D A Unit)`. See `FundamentalCurve.Qualify.Pad.ext_seed`, `FundamentalCurve.Qualify.Pad.seed`. -/
abbrev SeedExpr (A : R.N) := LatExpr (Leaf D A Unit)
variable [TopologicalSpace G] [MeasurableSpace G]

/-- In sight, `Expr` denotes `LatExpr (Leaf D A G)`. See `FundamentalCurve.Qualify.Sight.g_eq`, `FundamentalCurve.Qualify.Sight.g_le`. -/
abbrev Expr (A : R.N) := LatExpr (Leaf D A G)

/-- Data for locally evaluating expressions with cover coefficients. -/
structure Sight (P : PrimePlaces R) (D : R.wires.SubRightAct (TimeGroup G)) where
  /-- Field of `Sight` with type `ReturnGerm P`. See `FundamentalCurve.Qualify.Sight.gapAt_eq`, `FundamentalCurve.Qualify.Sight.integrable`. -/
  γ : ReturnGerm P
  /-- Field of `Sight` with type `TimeGroup G`. See `FundamentalCurve.Qualify.Sight.probe`. -/
  θ : TimeGroup G
  continuous : D.IsContinuous
  good : γ.Good
  control (A : R.Bundle) : Control γ A

variable {D} {P : PrimePlaces R} {A : R.N}

namespace Sight
variable (s : Sight P D)

/-- Construction for sight used in `FundamentalCurve.Qualify.Sight.regular`, `FundamentalCurve.Qualify.Sight.gapAt_eq`. -/
def probe : Leaf D A G → TimeGroup G → Probe (R.ofN A)
  | .fixed X, _ => .cut fun _ => X
  | .jet Y _, z => .cut fun n => turn D A (z * s.θ⁻¹ * tauBack n) Y
  | .step g, z => .mark (g z * scale z)

/-- A predicate on the depth window. -/
def atDepth (b : ℝ) (z : TimeGroup G) (e : Expr D A) :
    s.γ.Cut (R.ofN A) b :=
  e.eval fun x => (s.probe x z).window _ _

end Sight

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- In sight, `delay` denotes `f z * scale z`. See `FundamentalCurve.Qualify.Sight.gapAt`. -/
abbrev delay (f : Profile G) (z : TimeGroup G) := f z * scale z

/-- Construction for sight used in `FundamentalCurve.Qualify.Scroll.xrow`. -/
def Leaf.ext : Leaf D A Unit → Leaf D A G
  | .fixed X => .fixed X
  | .jet Y h => .jet Y h
  | .step g => .step (g.pull 1)

/-- In sight, `ext` denotes `e.map Leaf.ext`. See `FundamentalCurve.Qualify.Pad.ext_seed`. -/
def ext (e : SeedExpr D A) : Expr D A := e.map Leaf.ext

namespace Sight
variable (s : Sight P D) (f : Profile G)

/-- Integrated colength. -/
def col (e : Expr D A) : ℝ := total s.γ f e s.probe

/-- In sight, `gapAt` denotes `gap (s.atDepth (delay f z) z e) (s.atDepth (delay f z) z d) / scale z`. See `FundamentalCurve.Qualify.Sight.intGap`, `FundamentalCurve.Qualify.Sight.gapAt_eq`. -/
def gapAt (e d : Expr D A) (z : TimeGroup G) : ℝ :=
  gap (s.atDepth (delay f z) z e) (s.atDepth (delay f z) z d) / scale z

/-- In sight, `g` denotes `∫ z, s.gapAt f e d z ∂kappa G`. See `FundamentalCurve.Qualify.Sight.g_eq`, `FundamentalCurve.Qualify.Sight.g_le`. -/
def g (e d : Expr D A) : ℝ := ∫ z, s.gapAt f e d z ∂kappa G

/-- In sight, `d` denotes `s.g f e e' + s.g f e' e`. See `FundamentalCurve.Qualify.Sight.g_le`, `FundamentalCurve.Qualify.Sight.d_inf`. -/
def d (e e' : Expr D A) : ℝ := s.g f e e' + s.g f e' e

end Sight
end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

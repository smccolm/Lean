-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Ledger
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Space
public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Grand

/-!
# Diorama

Columns of charts for the Reactor, aligned with a Studio via
a Ledger.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open Entangle Var MeasureTheory Mirror Hull
open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] [LengthComplete C] [Tensor C]
variable {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] [Tensor D]
variable {I : Type}

/-- Data for diorama with fields `s`, `l`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Reach.Start.output`. -/
structure Diorama (M : ModeAlg) (Λ : Type) [MeasurableSpace Λ] (x : I → C) (Z : D) where
  /-- Field of `Diorama` with type `Studio M Z`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Reach.Start.output`. -/
  s : Studio M Z
  /-- Field of `Diorama` with type `Ledger Λ Z`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Salary.windfall_paid`. -/
  l : Ledger Λ Z
  /-- Field of `Diorama` with type `Tree) : Grand (fun i => w.eval (x i)) (w.eval Z)`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Salary.windfall_paid`. -/
  grand (w : Tree) : Grand (fun i => w.eval (x i)) (w.eval Z)

variable {M : ModeAlg} {Λ : Type} [MeasurableSpace Λ] {x : I → C} {Z : D}

/-- Price zero on rowwise transverse probes. -/
def Studio.Bid (s : Studio M Z) (w : Tree) (c : Col)
    (z : w.channel → ℤ) (K : Studio.cut Z w c) : Prop :=
  s.reg w c K ∧
  ∀ (p : Phase M w) (u : w.channel → ℝ),
    (∀ i, (∑ j, z (i,j) * u (i,j)) = 0) →
    (s.d w c p).deg K (probe 0 u) = 0

namespace Diorama

variable (d : Diorama M Λ x Z)

/-- Predicate for diorama used in `FundamentalCurve.Spindle.Camera.Harbor.ready`, `FundamentalCurve.Spindle.Diorama.show`. -/
def Free (w : Tree) (i : I) (c : Col) (K : Sb (c.eval (w.eval (x i)))) : Prop :=
  let f := (d.grand w).pre i c
  f.reg K ∧ f.deg K = 0

/-- In diorama, `land` denotes `(d.grand w).land`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Salary.windfall_paid`. -/
abbrev land (w : Tree) := (d.grand w).land

/-- Conditions for diorama with fields including `studio`, `ledger`. See `FundamentalCurve.Salary.windfall`, `FundamentalCurve.Reach.Start.output`. -/
structure Valid [Space C] [Space D] (U : UFrame I) (τ : BaseToll Λ) : Prop where
  studio : d.s.Valid
  ledger : d.l.Valid d.s
  cal : d.l.Calibrated M.a τ
  shows (w) : (d.grand w).Shows U M.a⁻¹ (d.l.cost M.a⁻¹ w)
  lands (w) : (d.grand w).Lands (fun _ => Space.scalar _) (Space.scalar _)
  salary (w c) : d.l.Salaried d.s w c ((d.grand w).post c)

end Diorama

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

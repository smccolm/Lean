-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atlas
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Paycheck
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Yaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Crest

/-! Studio crest characterization of Ward threshold cuts. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Var Spindle
open scoped Ac

/-! Bit selects interval above graph vs below. -/
namespace Pier

/-- In sounding, `col` denotes `Col.one.plus Col.one`. See `FundamentalCurve.Down.Pier.drift_cut`, `FundamentalCurve.Down.Pier.Tracks.move`. -/
abbrev col : Col := Col.one.plus Col.one

/-- Construction for sounding used in `FundamentalCurve.Down.pay`, `FundamentalCurve.Down.Ward.flag`. -/
def wage : Bool → ℝ
  | true => 2
  | false => -2

variable {C : Ac.{0}} [Abel C]

/-- Construction for sounding used in `FundamentalCurve.Down.Pier.lo_cut`, `FundamentalCurve.Down.Pier.bay`. -/
def lo {X : C} (r : Mor X X) : Bool → Sb (bip X X)
  | true => r.graph
  | false => ⊥

/-- Construction for sounding used in `FundamentalCurve.Down.Pier.hi_cut`, `FundamentalCurve.Down.Pier.bay`. -/
def hi {X : C} (r : Mor X X) : Bool → Sb (bip X X)
  | true => ⊤
  | false => r.graph

/-- Send a cut in the graph or over it back to width zero. -/
def reel {X : C} : Bool → Sb (bip X X) → Sb X
  | true => bip.inr.pull
  | false => bip.fst.push

end Pier

variable {M : ModeAlg} {Λ I : Type} [MeasurableSpace Λ] [Fintype I]

/-- In sounding, `flag` denotes `{ω | t ≤ Pier.wage b * ω.read k x}`. See `FundamentalCurve.Down.Ward.meas_flag`, `FundamentalCurve.Down.Ward.zero_flag`. -/
def Ward.flag (b : Bool) (k : I → Knob M) (x : I → ℤ) (t : ℝ) :
    Set (Ward M Λ I) :=
  {ω | t ≤ Pier.wage b * ω.read k x}

theorem Ward.meas_flag (b : Bool) (k : I → Knob M) (x : I → ℤ) (t : ℝ) :
    MeasurableSet (flag (Λ := Λ) b k x t) :=
  measurableSet_le measurable_const (measurable_const.mul (Ward.meas ..))

variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [LengthComplete C]
    {X : C} {w : Tree}

/-- In sounding, `bay` denotes `{P | s.reg w col P ∧ lo r b ≤ P ∧ P ≤ hi r b}`. See `FundamentalCurve.Down.Pier.Tracks.move`, `FundamentalCurve.Down.Sail.Ready.transport`. -/
def Pier.bay (s : Studio M X) (r : Mor (w.eval X) (w.eval X)) (b : Bool) :
    Set (Studio.cut X w col) :=
  {P | s.reg w col P ∧ lo r b ≤ P ∧ P ≤ hi r b}

/-- Conditions for sounding with fields `graph`, `flag`. See `FundamentalCurve.Down.windUp`, `FundamentalCurve.Down.sounding`. -/
structure Sounding (s : Studio M X) (y : Yaw X)
    (m : Meter (Sb (w.eval X)) (Ward M Λ w.pos)) : Prop where
  graph (x : w.pos → ℤ) : x ≠ 0 → s.reg w Pier.col (y.y w (draw x)).graph
  flag (x : w.pos → ℤ) (hx : x ≠ 0) (b : Bool) (k : w.pos → Knob M) (t : ℝ) :
    ∃ P,
      Crest (Pier.bay s (y.y w (draw x)) b) ((aim k).degree s Pier.col) t P ∧
      m.cell (Ward.flag b k x t) = Pier.reel b P

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

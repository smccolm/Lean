-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Ward
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Score

/-!
Moment seam: choose a valid Reel with a Ledger labeling,
and derive signed moments at all sign marks.
 -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open Spindle ED Var

variable {M : ModeAlg} {w : Tree}

/-- In paycheck, `aim` denotes `.hit (Knob.phase ∘ k) (castRay 1 0 (Knob.vol ∘ k))`. See `FundamentalCurve.Down.pay`, `FundamentalCurve.Down.crest`. -/
def aim (k : w.pos → Knob M) : Ticket M w :=
  .hit (Knob.phase ∘ k) (castRay 1 0 (Knob.vol ∘ k))

/-- Mark m in first column. -/
def draw (x : w.pos → ℤ) : w.channel → ℤ := RankUpper.bothRow x 0

/-- In paycheck, `wall` denotes `Width.sq fun i => draw x i`. See `FundamentalCurve.Down.wall_eq`, `FundamentalCurve.Down.Balanced.plane`. -/
def wall (x : w.pos → ℤ) : Width w.channel :=
  Width.sq fun i => draw x i

/-- Price at first-column shot. -/
def Price.read (p : Price M w) : Readings M w.pos :=
  fun k x => p (aim k) (wall x)

variable [Division] {G : Ac.{0}} [Abel G] [Measured G]
    {S : Atelier G (Ticket M w)} {A : Diagram w.channel G}
    {F : Cloth S A} [F.Still]
    {Ω : Type} [MeasurableSpace Ω]

namespace Reel

variable (r : Reel F Ω)

/-- In paycheck, `read` denotes `(r.score ω).read k x`. See `FundamentalCurve.Down.Reel.Valid.meas`, `FundamentalCurve.Salary.ray`. -/
def read (k : w.pos → Knob M) (x : w.pos → ℤ) (ω) := (r.score ω).read k x

/-- In paycheck, `Flush` denotes `Cash M τ r.m.measure row (r.read 1)`. See `FundamentalCurve.Salary.windfall_paid`, `FundamentalCurve.Down.Warp`. -/
def Flush {Λ : Type} (τ : Λ → Gram.Triple) (row : Ω → Record Λ w.pos) : Prop :=
  Cash M τ r.m.measure row (r.read 1)

end Reel
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Win

/-! Criterion for slicing a central label, supplied by mass splitting. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped RankMetric

variable {L : Type} [Lattice L] [Ranked L] [BoundedOrder L]

/-- Data for mass with fields `tip`, `split`. See `FundamentalCurve.Down.Spike.low`, `FundamentalCurve.Down.Spike.meet`. -/
structure Sorted (b : L → ℝ) : Prop extends Tariff b where
  tip {U V : L} (h : U ≤ V) (t) : ∃ X, Tip b U V t X
  split (X : L) (t) : win b ⊥ ⊤ t = win b ⊥ X t + win b X ⊤ t

variable [MetricSpace L]

/-- Conditions for mass with fields including `pos`, `neg`. See `FundamentalCurve.Down.Dials.board`, `FundamentalCurve.Down.center_duplex`. -/
structure Mass (b : L → ℝ) : Prop where
  pos : Sorted b
  neg : Sorted (-b)
  cont : Continuous b
  bot : b ⊥ = 0
  mono : Monotone b

end OAI.NumberTheory.Langlands.FundamentalCurve.Down

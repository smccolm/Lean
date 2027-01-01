-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Tri.ExistDefs
public import OAI.NumberTheory.Langlands.Tensor.Format.Local
public import OAI.NumberTheory.Langlands.Tensor.Price.ScoresDef
public import OAI.NumberTheory.Langlands.Tensor.Price.Comparison

/-!
# Raw scalar volume from a price in the plane
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Tensor

namespace Tri

variable {F R B C : Type}

/-- Format for tri-array with row leg at `J` along real axis, bath at `I`, columns at zero. -/
def fmt (J : ℝ) : Format ℂ (R × B × C) :=
  (Format.single (J : ℂ)).prod ((Format.single Complex.I).prod (.single 0))

/-- In price, `entries` denotes `X.mat (i.1,i.2.1) i.2.2`. See `ArithmeticIntersections.Wire.Swap.entry`, `ArithmeticIntersections.Sep.Runway.Good.ne`. -/
def entries (X : Tri F R B C) (i : R × B × C) : F :=
  X.mat (i.1,i.2.1) i.2.2

/-- In price, `scores` denotes `X.score i.2.2`. See `ArithmeticIntersections.Sep.Tri.scores_local`, `ArithmeticIntersections.Wire.Swap.score_zero`. -/
def scores (X : Tri F R B C) (i : R × B × C) : ℝ :=
  X.score i.2.2

theorem scores_local (X : Tri F R B C) (J : ℝ) : (fmt J).LocalSum X.scores :=
  .site 0 fun _ _ h => congrArg X.score (h.2.2 (Finset.mem_singleton_self _))

variable [Field F] [Fintype R] [Fintype B] [Fintype C]

/-- In price, `priced` denotes `(p.score (fmt J) X.entries X.scores).unbotD 0`. See `ArithmeticIntersections.Wire.Swap.cost_tape`, `ArithmeticIntersections.Sep.Tri.centered`. -/
def priced (X : Tri F R B C) (p : Price ℂ F) (J : ℝ) : ℝ :=
  (p.score (fmt J) X.entries X.scores).unbotD 0

/-- In price, `centered` denotes `X.priced p J - J * Real.log (Fintype.card R)`. See `ArithmeticIntersections.Wire.Swap.anti`, `ArithmeticIntersections.Wire.Swap.centered`. -/
def centered (X : Tri F R B C) (p : Price ℂ F) (J : ℝ) : ℝ :=
  X.priced p J - J * Real.log (Fintype.card R)

/-- Raw volume for a single finite tensor. -/
def vol (X : Tri F R B C) (p : Price ℂ F) : ℝ :=
  limUnder atTop (X.centered p)

end Tri
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

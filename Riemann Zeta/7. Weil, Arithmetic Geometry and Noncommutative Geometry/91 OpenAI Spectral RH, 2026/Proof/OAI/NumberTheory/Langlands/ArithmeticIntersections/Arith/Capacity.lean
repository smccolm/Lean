-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Shifted Euler characteristic and capacity

On objects of an arithmetic category. For bundles, capacity is the call
payoff (strike −w) on the slope law, under coherence.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable (R : Arith)

/-- In capacity, `chi` denotes `R.deg X + w * R.rk X`. See `ArithmeticIntersections.Arith.chi_claim`, `ArithmeticIntersections.Arith.capacity_le`. -/
def chi (w : ℝ) (X : R.C) : ℝ := R.deg X + w * R.rk X

/-- Supremum of chi on subobjects, assuming boundedness. -/
def capacity (w : ℝ) (X : R.C) : ℝ := ⨆ S : Sb X, R.chi w S.obj

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

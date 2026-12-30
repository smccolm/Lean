-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.MergingBound
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Main
import GaussianModel.Foundations.CostComplexityMeasures.AuxiliaryRegisters.Main

namespace GaussianFoundations.Cost
open Real (exp)

variable (K : Type) [Field K] [CharZero K]

/-- Construction for cost complexity measures in terms of `Cost.Sizes`, `Cost.ComplexityMeasureFamily`. -/
noncomputable def Sizes.complexityMeasureFamilyOfSizes (z : Sizes) : ComplexityMeasureFamily K where
  cost Φ s _ _ j v ε := z.cost s Φ v ε j
  isComplexityMeasure₂Cost _ _ _ _ _ _ _ := z.isComplexityMeasure_limit
  product _ _ _ _ _ _ _ _ _ _ _ _ _ _ := z.product
  compare _ _ _ _ _ _ _ _ _ _ _ _ b _ hε _ := z.compare hε b
  same Φ Φ' _ _ _ _ _ _ _ _ _ _ _ _ _ a hU hN h := (z.same Φ Φ' a hU hN h).le
  lower := z.exists_one_lt_complexity
  upper := by
    refine ⟨exp (exp 1) * exp 1, fun Φ j a ha => (z.complexity_mergeRow_le Φ j a).trans ?_⟩
    have key (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ exp 1) : exp y ≤ 1 + exp (exp 1) * y := by
      have e : exp y * exp (-y) = 1 := by simp [← Real.exp_add]
      nlinarith [Real.add_one_le_exp (-y), Real.exp_pos y, Real.exp_le_exp.2 h1]
    refine (key _ (by positivity) ?_).trans (by rw [sub_eq_add_neg, Real.exp_add]; apply le_of_eq; ring)
    exact (mul_le_of_le_one_left (by positivity) (div_le_self zero_le_one (one_le_pow₀ (by simp)))).trans
      (by simpa)

theorem nonempty_complexityMeasureFamily (h : Seed.Claim) : Nonempty (ComplexityMeasureFamily K) :=
  (exists_sizes (MonotoneAdditiveFunctionalsPrice.swapArrayLowerBound_of_claim h) MonotoneAdditiveFunctionalsPrice.freeMerging batches_holds).map (Sizes.complexityMeasureFamilyOfSizes K)

end GaussianFoundations.Cost

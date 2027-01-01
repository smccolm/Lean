-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.TimeGroup.Lambda
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveDefs
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

/-! The wave and its contact intensity (Paper 2) at a Lie level. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open _root_.MeasureTheory

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] (m : PrimeMotion P G)

/-- In intensity, `wave` denotes `lieWave m.retainedᶜ m.law`. See `ArithmeticIntersections.PrimeMotion.intensity`. -/
def wave : LieWave G := lieWave m.retainedᶜ m.law

/-- In intensity, `intensity` denotes `TimeGroup.lambda m.wave.Ω`. See `ArithmeticIntersections.PrimeMotion.IsContactIdeal.toIdealLaw`, `Base.Anchored`. -/
def intensity : Measure (TimeGroup G) := TimeGroup.lambda m.wave.Ω

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

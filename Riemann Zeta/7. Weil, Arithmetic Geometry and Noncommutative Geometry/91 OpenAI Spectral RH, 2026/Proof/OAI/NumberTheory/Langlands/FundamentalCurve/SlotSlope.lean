-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Fair
public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.KernelBelow

/-! # Kernel slope bound for slots -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Renewal

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}

/-- Predicate for slot slope in terms of `IsCompactLie`, `ArithmeticIntersections.Arith`. -/
def EvalSlope (l : t.Label G) : Prop :=
  ∀ {w} {f : Profile G}, l.SlotOK w f → LowerSemicontinuous f → 0 ≤ w →
    KernelBelow (l.eval w f) (-f.moment)

/-- Eval slope api in the construction of slot slope. See `FundamentalCurve.EvalSlopeAPI.proof`, `FundamentalCurve.Parade.Bill.kernel`. -/
class EvalSlopeAPI : Prop where
  law
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {l : t.Label G} {m : PrimeMotion P G}
      (h : Fair l m) :
    EvalSlope l

end OAI.NumberTheory.Langlands.FundamentalCurve

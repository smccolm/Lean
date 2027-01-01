-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Prices

/-!
# Comparing prices by motion laws
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections

section
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}

/-- Conditions for rates with fields `regular`, `eligible`. See `FundamentalCurve.SameRates.symm`, `FundamentalCurve.SameRates.regularLSC`. -/
structure SameRates (l : t.Label G) (l' : t'.Label G) : Prop where
  regular : l.Regular = l'.Regular
  eligible : l.Eligible = l'.Eligible
  slotOK : l.SlotOK = l'.SlotOK
  cost {f} : l.Eligible f → l.slotCost f = l'.slotCost f

namespace SameRates

variable {l : t.Label G} {l' : t'.Label G}

theorem regularLSC (h : SameRates l l') : l.RegularLSC = l'.RegularLSC := by
  unfold Tape.Label.RegularLSC
  rw [h.regular]

theorem symm (h : SameRates l l') : SameRates l' l where
  regular := h.regular.symm
  eligible := h.eligible.symm
  slotOK := h.slotOK.symm
  cost hf := (h.cost (h.eligible.symm ▸ hf)).symm

end SameRates
end

/-- Rates api in the construction of rates. See `FundamentalCurve.Pennant.Valid.fair_slot`, `FundamentalCurve.Pennant.Valid.fair_rates`. -/
class RatesAPI : Prop where
  compare
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
        [IsCompactLie G]
      {L : ℝ}
      {R : Arith} {P : PrimePlaces R} {t : Tape P L}
      {S : Arith} {Q : PrimePlaces S} {t' : Tape Q L}
      {l : t.Label G} {m : PrimeMotion P G}
      {l' : t'.Label G} {m' : PrimeMotion Q G}
      (h : l.Prices m) (h' : l'.Prices m')
      (same : m.retained = m'.retained)
      (laws : Set.EqOn m.law m'.law m.retained) :
    SameRates l l'

end OAI.NumberTheory.Langlands.FundamentalCurve

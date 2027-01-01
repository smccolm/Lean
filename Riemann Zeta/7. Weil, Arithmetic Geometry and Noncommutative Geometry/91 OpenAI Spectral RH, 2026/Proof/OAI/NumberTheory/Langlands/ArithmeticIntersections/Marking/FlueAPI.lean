-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Lifts

/-!
# Preservation of L-M structure in samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

open Arith Filter

/-- Conditions for flue api with fields `valid`. See `ArithmeticIntersections.Marking.flue`, `ArithmeticIntersections.Marking.flueAPI`. -/
class FlueAPI : Prop where
  valid [LMS.RevalueAPI.{0}] {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
    [∀ i, Full (R i)] [Full S] {p : Passage U R S} {v w} {br : PlaceBridge p v w}
    {e : w.Eval} (s : br.Sample e) :
    s.flue.Valid 1

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Marking

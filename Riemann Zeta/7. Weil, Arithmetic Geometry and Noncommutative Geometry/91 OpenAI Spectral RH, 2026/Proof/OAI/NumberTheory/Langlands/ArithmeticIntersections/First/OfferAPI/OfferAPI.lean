-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.Base.Coherent

/-! # Availability of paired restriction. -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

/-- Conditions for offer api with fields `plan`. See `ArithmeticIntersections.Mixed.haveSpindle`. -/
class OfferAPI : Prop where
  plan (o : OrdFrame) (T : PlaceTower) (B : Base) [B.Valid] :
    ∃ M : Machine o T, M.Offer B

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

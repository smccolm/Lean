-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Universal transverse projection theorem for valid bases
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Transverse

/-- Conditions for base strong api with fields `strong`. See `FundamentalCurve.atlasAmplifyAPI`, `FundamentalCurve.haveSimultaneous`. -/
class BaseStrongAPI : Prop where
  strong (B : Base) [B.Valid] [B.R.NeutralTensor] : Strong (len B.R.N)

end OAI.NumberTheory.Langlands.Transverse

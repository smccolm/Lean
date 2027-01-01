-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Scope

/-! A valid base is in scope for descent. -/

public section

namespace OAI.NumberTheory.Langlands

/-- Conditions for base descent with fields `scope`. See `Base.descentScope`, `BaseDescentAPI.proved`. -/
class BaseDescentAPI : Prop where
  scope (B : Base) [B.Valid] : B.R.DescentScope

theorem Base.descentScope [BaseDescentAPI] (B : Base) [B.Valid] :
    B.R.DescentScope := BaseDescentAPI.scope B

end OAI.NumberTheory.Langlands

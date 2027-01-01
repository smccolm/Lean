-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Transverse.BaseStrongAPI
public import OAI.NumberTheory.Langlands.TensorOp

/-!
# Strong transverse projection theorem for opposite neutrals
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac


/-- Conditions for strong op api with fields `strong`. -/
class BaseStrongOpAPI : Prop where
  strong (B : Base) [B.Valid] [B.R.NeutralTensor] :
    Strong (fun X : B.R.N.op => len B.R.N X.unop)

end OAI.NumberTheory.Langlands.Transverse

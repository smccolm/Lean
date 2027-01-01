-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.CategoryTheory.Langlands.BiexactTensor
public import OAI.NumberTheory.Langlands.AbelSb
import OAI.NumberTheory.Langlands.AFExact

/-!
# Tensor of subobjects

`U.tensor V`: image in product (not the definition via cylinder intersection,
as we use this without assuming biexactness).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open CategoryTheory.Langlands

open scoped Ac

/-- Conditions for tensor sb with fields `tLeft_rightExact`, `tRight_rightExact`. See `Sb.sup_tensor`, `Sb.tensor_sup`. -/
class TensorRightExact (C : Ac) [Abel C] [SemTensor C] : Prop where
  tLeft_rightExact : ∀ X : C, (tLeft X).RightExact
  tRight_rightExact : ∀ X : C, (tRight X).RightExact

export TensorRightExact (tLeft_rightExact tRight_rightExact)

variable {C : Ac} [Abel C] [SemTensor C]

instance (priority := 100) [TensorExact C] : TensorRightExact C where
  tLeft_rightExact X := (tLeft_exact X).rightExact
  tRight_rightExact X := (tRight_exact X).rightExact

/-- In tensor sb, `tensor` denotes `(U.incl ⊗ₐ V.incl).range`. See `Sb.pair_rect`, `Sb.rk_tensor`. -/
def Sb.tensor {X Y : C} (U : Sb X) (V : Sb Y) : Sb (X ⊗ₒ Y) :=
  (U.incl ⊗ₐ V.incl).range

end OAI.NumberTheory.Langlands

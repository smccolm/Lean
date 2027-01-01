-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-! # Soft sum including both infinities -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Tensor

/-- In esoft, `esoft` denotes `if 0 < w then w * ENNReal.log (∑' i, EReal.exp (f i / w)) else ⨆ i, f i`. See `Tensor.le_esoft`, `Tensor.esoft_iSup`. -/
def esoft {ι : Type*} (w : ℝ) (f : ι → EReal) : EReal :=
  if 0 < w then w * ENNReal.log (∑' i, EReal.exp (f i / w))
  else ⨆ i, f i

end OAI.NumberTheory.Langlands.Tensor

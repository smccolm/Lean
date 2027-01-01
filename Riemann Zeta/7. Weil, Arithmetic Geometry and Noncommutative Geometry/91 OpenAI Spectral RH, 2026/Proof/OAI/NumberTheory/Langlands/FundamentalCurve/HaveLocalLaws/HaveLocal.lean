-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveBoxes
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaws

/-! LocalLaws interface in the arithmetic setting. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

/-- Data for have local with fields `towerLocalLaws`. See `FundamentalCurve.HaveLocalLaws.toHaveBoxes`. -/
class HaveLocalLaws : Prop extends HaveBoxes where
  towerLocalLaws {B : Base} [B.Valid] (T : Tower B) [T.Valid] : LocalLaws T.K

attribute [instance] HaveLocalLaws.towerLocalLaws

end OAI.NumberTheory.Langlands.FundamentalCurve

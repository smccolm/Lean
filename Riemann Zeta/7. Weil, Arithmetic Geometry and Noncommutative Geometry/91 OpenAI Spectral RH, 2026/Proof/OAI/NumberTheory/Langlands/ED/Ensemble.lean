-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Model.Group
public import OAI.NumberTheory.Langlands.ED.CurveLaw
public import OAI.NumberTheory.Langlands.ED.FramedLaw
public import OAI.NumberTheory.Langlands.ED.GeometryAPI
public import OAI.NumberTheory.Langlands.ED.Rigid
public import OAI.NumberTheory.Langlands.ED.Diagonal

/-! # Data to instantiate the division geometry -/

public section

namespace OAI.NumberTheory.Langlands.ED

/-- Ensemble including a torsion existence assertion (leaving room to choose
a gauge). -/
structure Ensemble [Curve] where
  /-- Instance of `Ensemble` with type `OriginData`. -/
  [orig : OriginData]
  [curveLaw : CurveLaw]
  /-- Instance of `Ensemble` with type `LineData`. -/
  [lines : LineData]
  [rigid : Rigid]
  [fiberLaw : FiberLaw]
  /-- Instance of `Ensemble` with type `Division`. -/
  [division : Division]
  /-- Instance of `Ensemble` with type `Realize`. -/
  [realize : Realize]
  [laws : Division.Laws]
  [geometryLaw : GeometryLaw]
  [framedLaw : FramedLaw]
  [maskLaw : MaskLaw]
  torsion : ∃ _ : TorsionData, TorsionLaws

/-- In ensemble, `OnModel` denotes `∃ _ : Model.GroupReady, Nonempty (@Ensemble Model.curve)`. See `ED.onModel`, `ED.assembly`. -/
@[expose] def OnModel : Prop :=
  ∃ _ : Model.GroupReady, Nonempty (@Ensemble Model.curve)

end OAI.NumberTheory.Langlands.ED

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Ensemble
import OAI.NumberTheory.Langlands.ED.Assembly
import OAI.NumberTheory.Langlands.AG.AmpleClosure
import OAI.NumberTheory.Langlands.AG.AffineLimitClosure
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.AG.SectionClosure

/-!
# Standard instances

-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ED

/-- Existence with all required geometry. -/
theorem onModel : OnModel := by
  have := AG.ampleAPI
  have := AG.embeddingAPI
  have := AG.affineLimitLaw
  have := AG.sectionCartierAPI K0
  exact assembly

namespace Standard

scoped instance : Model.GroupReady := onModel.choose
/-- In closure, `instCurve` denotes `Model.curve`. See `ED.Standard.ensemble`. -/
scoped instance : Curve := Model.curve

/-- In closure, `ensemble` denotes `onModel.choose_spec.some`. -/
def ensemble : Ensemble := onModel.choose_spec.some

/-- In closure, `instOriginData` denotes `ensemble.orig`. -/
scoped instance : OriginData := ensemble.orig
scoped instance : CurveLaw := ensemble.curveLaw
/-- In closure, `instLineData` denotes `ensemble.lines`. -/
scoped instance : LineData := ensemble.lines
scoped instance : Rigid := ensemble.rigid
scoped instance : FiberLaw := ensemble.fiberLaw
/-- In closure, `instDivision` denotes `ensemble.division`. See `ED.Standard.core`, `ED.Standard.pencil`. -/
scoped instance : Division := ensemble.division
/-- In closure, `instRealize` denotes `ensemble.realize`. -/
scoped instance : Realize := ensemble.realize
scoped instance : Division.Laws := ensemble.laws
scoped instance : GeometryLaw := ensemble.geometryLaw
scoped instance : FramedLaw := ensemble.framedLaw
scoped instance : MaskLaw := ensemble.maskLaw

theorem torsion : ∃ _ : TorsionData, TorsionLaws := ensemble.torsion

end Standard
end OAI.NumberTheory.Langlands.ED

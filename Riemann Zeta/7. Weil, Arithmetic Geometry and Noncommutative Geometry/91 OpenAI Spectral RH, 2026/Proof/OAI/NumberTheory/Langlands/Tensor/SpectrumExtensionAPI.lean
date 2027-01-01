-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.CurvatureExtensionAPI

/-! # Extension preserving comparison monotonicity -/

public section

namespace OAI.NumberTheory.Langlands.Tensor

/-- Conditions for spectrum extension api with fields `extension`. See `Tensor.Comparisons.Rules.extension`. -/
class ModularExtensionAPI : Prop where
  extension : ∀ {X K} [Field K] [Nonempty X] {R : Comparisons K} {p : Price X K},
    R.Rules → R.Simulation → p.Law .trivial → p.Respects R →
    ∃ (Y : Type) (_ : MetricSpace Y), CompleteSpace Y ∧ HasSegments Y ∧
      ∃ (q : Price Y K), q.MetricLaw .trivial ∧ q.Respects R ∧ ∃ f : X → Y, q.along f = p

alias Comparisons.Rules.extension := ModularExtensionAPI.extension

end OAI.NumberTheory.Langlands.Tensor

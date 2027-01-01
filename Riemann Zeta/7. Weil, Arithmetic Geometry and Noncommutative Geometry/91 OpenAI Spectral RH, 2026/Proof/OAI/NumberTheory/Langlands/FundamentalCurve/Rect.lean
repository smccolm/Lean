-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Profile.Basic
public import OAI.NumberTheory.Langlands.TimeGroup.Scale

/-!
# Rectangle inequalities

Paper 2 `fc:O8:rectangle` and `fc:contact:eq3`.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve
open TimeGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- In rect, `FirstRect` denotes `∀ u x : TimeGroup G, 0 < X x → 0 < E (u * x) → E (u * x) + X x / scale u ≤ P u`. See `FundamentalCurve.FirstRect.of_cover`, `FundamentalCurve.FirstRect.grow_subset`. -/
def FirstRect (X P E : Profile G) : Prop :=
  ∀ u x : TimeGroup G, 0 < X x → 0 < E (u * x) →
    E (u * x) + X x / scale u ≤ P u

/-- In rect, `SecondRect` denotes `∀ u x : TimeGroup G, 0 < X x → 0 < P u → P u + X x / scale u ≤ E (u * x)`. See `FundamentalCurve.SecondRect.of_cover`. -/
def SecondRect (X P E : Profile G) : Prop :=
  ∀ u x : TimeGroup G, 0 < X x → 0 < P u →
    P u + X x / scale u ≤ E (u * x)

end OAI.NumberTheory.Langlands.FundamentalCurve

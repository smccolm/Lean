-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Hub
public import OAI.NumberTheory.Langlands.UFrame.RankedFlat

/-!
# The flattening hub
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac

variable {I J : Type} (U : UFrame I) (V : UFrame J)

/-- In flat hub, `double` denotes `U.bind (fun _ => V)`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.duo`. -/
abbrev double := U.bind (fun _ => V)

variable [Serre.Available.{0}]
variable (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C]

/-- In flat hub, `pathCat` denotes `(pathPlan U C).cat`. See `FundamentalCurve.Spindle.AirOK.fades`, `FundamentalCurve.Spindle.AirOK.frost`. -/
abbrev pathCat := (pathPlan U C).cat

/-- Construction for flat hub used in `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.fades`. -/
@[instance_reducible]
def flatHub : Hub U (pathCat V C) (pathCat (double U V) C) where
  g := (pathPlan U _).qT.seq (U.rankedFlatT (fun _ => V) (fun _ _ => C))
  exact := (pathPlan U _).q_exact.seq (U.rankedFlat_scales (fun _ => V) (fun _ _ => C)).exact
  scale X := by
    change Filter.Tendsto _ _ (nhds (len _ (U.rankedFlat (fun _ => V) (fun _ _ => C)
      ((pathPlan U _).q X))))
    rw [(U.rankedFlat_scales (fun _ => V) (fun _ _ => C)).len_mul,one_mul]
    exact U.ranked_transfers (fun _ => pathCat V C) ((pathPlan U _).q X)

lemma flatHub_strict : (flatHub U V C).g.Strict :=
  TFun.Strict.seq (show (pathPlan U (pathCat V C)).qT.Strict from
    ⟨fun _ _ => IsoA.isRefl_refl _,IsoA.isRefl_refl _⟩)
    (U.rankedFlatT_strict ..)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

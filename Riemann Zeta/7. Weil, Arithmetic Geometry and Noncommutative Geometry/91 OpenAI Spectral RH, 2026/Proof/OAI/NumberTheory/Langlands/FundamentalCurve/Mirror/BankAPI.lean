-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Tile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.SpaceLimit
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor

/-! # Deep banks after passing to a limit -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

/-- Bank api in the construction of bank api. See `FundamentalCurve.Mirror.bankAPI`, `FundamentalCurve.Reach.engine`. -/
class BankAPI : Prop where
  «exists» {I : Type} [Serre.Available.{0}] (U : UFrame I) (C : Ac.{0}) [U.CI]
      [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [AllLengths C]
      [Space C] [SpaceTensor C] :
    ∃ W : Bank (U.ranked (fun _ => C)).cat, W.Deep

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

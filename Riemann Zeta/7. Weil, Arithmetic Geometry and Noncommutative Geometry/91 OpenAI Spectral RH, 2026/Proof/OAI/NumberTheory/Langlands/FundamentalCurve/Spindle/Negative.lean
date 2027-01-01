-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.SheetCol

/-!
# Standard carrier data

`Sleeve` is a carrier with a grading. `Negative` is a sequence of
sleeves, with an external tag (per grade).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable (S : Stage M N C)

/-- Finitely filtered carrier. -/
structure Sleeve (X : C) where
  /-- Field of `Sleeve` with type `Sheet S X`. See `FundamentalCurve.Spindle.Sleeve.pay`, `FundamentalCurve.Spindle.Sleeve.topV`. -/
  s : Sheet S X
  /-- Field of `Sleeve` with type `ℕ`. See `FundamentalCurve.Spindle.Sleeve.pay`, `FundamentalCurve.Spindle.Sleeve.topV`. -/
  n : ℕ
  /-- Field of `Sleeve` with type `FlagChain (Sb X) n`. See `FundamentalCurve.Spindle.Sleeve.pay`, `FundamentalCurve.Spindle.Sleeve.topV`. -/
  F : FlagChain (Sb X) n

/-- Sequence with externally tagged grades. -/
structure Negative {I : Type} (x : I → C) (Λ : Type) where
  /-- Field of `Negative` with type `I) : Sleeve S (x i)`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Mirror.Fleet.pair`. -/
  tray (i : I) : Sleeve S (x i)
  /-- Field of `Negative` with type `I) : Fin (tray i).n → Λ`. See `FundamentalCurve.Mirror.Letterpress.vanishes`, `FundamentalCurve.Spindle.Negative.dot`. -/
  tag (i : I) : Fin (tray i).n → Λ

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

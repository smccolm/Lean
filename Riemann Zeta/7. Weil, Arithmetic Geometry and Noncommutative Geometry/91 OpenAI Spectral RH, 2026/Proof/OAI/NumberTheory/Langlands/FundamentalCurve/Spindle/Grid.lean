-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Stage.Horizontal
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Signal

/-!
# Grid pricing

On each grade cell, a designation of the horizontal degree for
that cell, up to centering. Cell price sums exactly give the degree on
split cuts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C}

variable (s : Sheet S X) (g : Grading X Y ι)

/-- Pullback into a slot room at one grid cell.
Equivalent to cutting by the output block first. -/
def tapCut (i : ι) (K : Sb Y) :=
  s.inc.push ((g.cut i).pull K)

/-- Predicate of clarity migrates across this grading. -/
structure Frost (P : Sb (S.room s.w s.E) → Prop) (Q : Sb Y → Prop) : Prop where
  inf {K L} : Q K → Q L → Q (K ⊓ L)
  sup {K L} : Q K → Q L → Q (K ⊔ L)
  part (B : Set ι) : Q (g.split.part B)
  taps (K) : g.split.Stable K → (Q K ↔ ∀ i, P (tapCut s g i K))

variable [Measured C] [LengthComplete C]

/-- Grid price. Pieces may be realized by different horizontals. -/
structure Grid (s : Sheet S X) (_g : Grading X Y ι) where
  /-- Field of `Grid` with type `Degree (Sb Y)`. See `FundamentalCurve.Spindle.Lit.cap`, `FundamentalCurve.Spindle.Lit.cell`. -/
  d : Degree (Sb Y)
  /-- Field of `Grid` with type `ι → S.Deg s.w s.E`. See `FundamentalCurve.Spindle.Transceiver.rows.play`, `FundamentalCurve.Spindle.Transceiver.Settle.grid`. -/
  h : ι → S.Deg s.w s.E

namespace Grid

variable {s g} (b : Grid s g)

/-- Cell price shift not prescribed a priori; forces centering via zero total per cell. -/
structure Sound (H : S.Horizons) (a : M.Probe s.slot) : Prop where
  here (i) : H.Here a (b.h i)
  cell (i) : ∃ slope : ℝ, ∀ K, K ≤ g.split.block i →
    b.d K = (b.h i) (tapCut s g i K) - (b.h i) (tapCut s g i ⊥) - ↑(rk K * slope)
  zero (i) : b.d (g.split.block i) = 0
  split (K) : g.split.Stable K → b.d K = ∑ i, b.d (K ⊓ g.split.block i)

/-- In grid, `Opposite` denotes `∀ i, S.Prefix P (b.h i) (c.h i)`. See `FundamentalCurve.Spindle.Lit.beacon`, `FundamentalCurve.Spindle.Camera.Harbor.through_pair`. -/
def Opposite (P : Sb (S.room s.w s.E) → Prop) (c : Grid s g) : Prop :=
  ∀ i, S.Prefix P (b.h i) (c.h i)

end Grid

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

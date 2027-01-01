-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet

/-!
# Sheet in a column
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Spindle Var Mirror
open scoped Ac

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable (S : Stage M N C)

/-- In sheet col, `table` denotes `S.amp.toAF.seq (tLeft (w.eval S.slot))`. See `FundamentalCurve.Spindle.inc_plus`, `FundamentalCurve.Spindle.seat_leg`. -/
def Var.Stage.table (w : Ctx Noise) : AF N C :=
  S.amp.toAF.seq (tLeft (w.eval S.slot))

variable {S} {X : C}

/-- Construction for sheet col used in `FundamentalCurve.Mirror.Sheet.col`. -/
def Var.Roster.col {w : Ctx Noise} {E : N} {ι : Type}
    (r : Roster w E ι) (c : Col) : Roster w (c.eval E) ι where
  mat := r.mat
  p i := c.eval (r.p i)
  enter i := c.map (r.enter i)

/-- Construction for sheet col used in `FundamentalCurve.Mirror.Sheet.feed_hem`, `FundamentalCurve.Mirror.Sheet.feed_inc`. -/
def Mirror.Sheet.col (s : Sheet S X) (c : Col) : Sheet S (c.eval X) where
  w := s.w
  E := c.eval s.E
  ι := s.ι
  r := s.r.col c
  inc := c.map s.inc ≫ₐ (c.af (S.table s.w) s.E).hom

/-- Construction for sheet col used in `FundamentalCurve.Spindle.home_word`, `FundamentalCurve.Spindle.keys_left`. -/
def Mirror.Sheet.word (s : Sheet S X) : (w : Tree) → Sheet S (w.eval X)
  | .leaf => s
  | .pair w v => (Mirror.Sheet.word s w).tensor (Mirror.Sheet.word s v)

end OAI.NumberTheory.Langlands.FundamentalCurve

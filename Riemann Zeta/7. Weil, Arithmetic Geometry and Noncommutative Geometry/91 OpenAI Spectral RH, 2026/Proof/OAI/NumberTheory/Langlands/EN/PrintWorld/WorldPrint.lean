-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.EN.EntropyWorld
public import OAI.NumberTheory.Langlands.LMS.ArithSetup
public import OAI.NumberTheory.Langlands.EN.Print

/-!
# Printing a world in an arithmetic setup
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.EN

variable {K : LabelKit} {V : Type} {C : Ac} [Tensor C] [Rows C]

/-- Data for world print with fields `gen`, `loc`. See `EN.PrintWorld.OK.law`, `EN.PrintWorld.OK.site_sun`. -/
structure PrintWorld (W : World K V) (D : LMS.ArithSetup C V)
    (F : SGFun K.groupoid (Row.core C)) (t : PosReal) where
  /-- Field of `PrintWorld` with type `Print W.gen D.G F t`. See `EN.PrintWorld.OK.site_sun`, `EN.PrintWorld.site`. -/
  gen : Print W.gen D.G F t
  /-- Field of `PrintWorld` with type `V) : Print (W.loc v) (D.L v) F t`. See `EN.PrintWorld.site`. -/
  loc (v : V) : Print (W.loc v) (D.L v) F t

namespace PrintWorld

variable {W : World K V} {D : LMS.ArithSetup C V} {F : SGFun K.groupoid (Row.core C)} {t}
  (P : PrintWorld W D F t)

/-- Construction for world print used in `EN.PrintWorld.OK.site_sun`, `EN.PrintWorld.refs`. -/
def site : ∀ p, EN.Print (W.geo p) (D.system p) F t
  | .gen => P.gen
  | .loc v => P.loc v

/-- In world print, `refs` denotes `fun i => P.site (S.site i) (z i)`. See `EN.PrintWorld.MapsMin`. -/
def refs {S : RefSpec V} {A} (z : W.Refs S A) : D.Refs S (F.row A) :=
  fun i => P.site (S.site i) (z i)

/-- Conditions for world print with fields `neutral`, `wt`. See `EN.PrintWorld.OK.law`, `EN.PrintWorld.OK.site_sun`. -/
structure OK : Prop where
  neutral (A) : D.Neutral (F.row A)
  wt : D.wt = W.wt
  height {A} (x : State W.gen A) : D.height (P.gen x) = ↑t.val * W.height x
  sun (v : V) {A} (x : State W.gen A) : D.sun v (P.gen x) = P.loc v (W.sun v x)

/-- Arithmetic minimization compatibility. -/
def MapsMin : Prop :=
  ∀ ⦃S : RefSpec V⦄, S.Valid W.wt →
    ∀ ⦃A⦄ (z : W.Refs S A), P.gen (W.minimizer S z) = D.minimizer S (P.refs z)

end PrintWorld
end OAI.NumberTheory.Langlands.EN

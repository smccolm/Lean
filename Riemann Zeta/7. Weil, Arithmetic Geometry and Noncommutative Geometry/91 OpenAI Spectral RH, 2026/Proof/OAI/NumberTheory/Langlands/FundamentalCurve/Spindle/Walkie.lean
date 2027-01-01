-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Radio

/-!
# Single-sleeve horizontal specification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open ArithmeticIntersections Filter Topology

variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {R : Arith} [R.NeutralTensor] [Serre.Available.{0}]
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

open Var Mirror
variable [TopologicalSpace G] [V.CI] {M : ModeAlg}
variable {N : Ac.{0}} [Tensor N] {S : Stage M N (Raw V R)}
variable {z : Raw V R} {l : Sleeve S z}
variable (band : l.Band) (H : S.Horizons)

/- A single sleeve's grading and chosen row seats. -/
variable (D l) in
/-- Data for walkie with fields `X`, `g`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.radio`. -/
structure Walkie where
  /-- Field of `Walkie` with type `Clear V R`. See `FundamentalCurve.Spindle.AirOK.radio`, `FundamentalCurve.Spindle.AirOK.seated`. -/
  X : Clear V R
  /-- Field of `Walkie` with type `Grading z (amber V R X) (Fin l.n)`. See `FundamentalCurve.Spindle.AirOK.rebroadcast`, `FundamentalCurve.Spindle.Transceiver.rows.play`. -/
  g : Grading z (amber V R X) (Fin l.n)
  /-- Field of `Walkie` with type `Cabinet D M X`. See `FundamentalCurve.Spindle.AirOK.radio`, `FundamentalCurve.Spindle.AirOK.seated`. -/
  k : Cabinet D M X

namespace Walkie
variable (s : Walkie D l)

/-- In walkie, `Panel` denotes `Grid (screen l w c) (reel s.g w c)`. See `FundamentalCurve.Spindle.AirOK.rebroadcast`, `FundamentalCurve.Spindle.Transceiver.rows.play`. -/
abbrev Panel (w : Tree) (c : Col) := Grid (screen l w c) (reel s.g w c)

variable (q : TimeGroup G → M.Mat) (P : ∀ w E, Sb (S.room w E) → Prop)

/-- Conditions for walkie with fields `valid`, `sound`. See `FundamentalCurve.Spindle.AirOK.rebroadcast`, `FundamentalCurve.Spindle.Transceiver.rows.play`. -/
structure Reads {w : Tree} {c : Col} (x : M.Probe w.channel) (a : w.pos → Port D s.X) (b : s.Panel w c) :
    Prop where
  valid : ((wordPort w a).col c).Valid
  sound : b.Sound H (signal l band w x)
  price (K) : b.d K = Cabinet.price w c a K

/-- Conditions for walkie with fields including `fits`, `frost`. See `FundamentalCurve.Spindle.airplay`, `FundamentalCurve.Spindle.AirOK.radio`. -/
structure Ready : Prop where
  fits : Fits l s.g
  frost (w c) :
    Frost (screen l w c) (reel s.g w c) (P _ _)
      (fun K => ClearCut ((compare s.X w c).hom.push K))
  fee (p x b) : (s.k.seat p x b).c = s.k.fee
  offer (w : Tree) (c : Col) (x : M.Probe w.channel) (a : w.pos → Port D s.X) :
    (∀ j, s.k.Offer q (fun k => x (j,k)) (a j)) →
    ∃ b : s.Panel w c, s.Reads band H x a b
  duo (w : Tree) (c : Col) (x : M.Probe w.channel) (a a' : w.pos → Port D s.X) :
    (∀ j, s.k.Duo (fun k => x (j,k)) (a j) (a' j)) →
    ∃ b b' : s.Panel w c, s.Reads band H x a b ∧ s.Reads band H x a' b' ∧ b.Opposite (P _ _) b'

end Walkie

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

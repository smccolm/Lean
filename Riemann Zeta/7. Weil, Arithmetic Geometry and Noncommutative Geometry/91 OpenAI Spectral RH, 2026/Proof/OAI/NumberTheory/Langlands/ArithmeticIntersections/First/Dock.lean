-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Switch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Machine.Offer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.First.Crop
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# Scalar search with access to selection stages

This is used in constructing simultaneous motions. The joint output is a
scalar Return, switches, and convergence of paired target scores via local
restrictions on printed rows.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.First

open EN OrdFrame Arith

/-- In dock, `dockU` denotes `(Survey.fuel 0).W`. See `ArithmeticIntersections.First.Dock.cap`. -/
abbrev dockU := (Survey.fuel 0).W
/-- In dock, `DockIndex` denotes `(Survey.fuel 0).Ω`. See `ArithmeticIntersections.First.Dock.cap`. -/
abbrev DockIndex := (Survey.fuel 0).Ω

example : Countable DockIndex := inferInstance
example : dockU.CI := inferInstance

variable {o : OrdFrame} {T : PlaceTower} {B : Base} [LMS.CompletionTheory.{0}]

/-- Which prints to operate on (only the local maps relevant here). -/
structure Press (N : Sky o.kit B.R) where
  /-- Field of `Press` with type `PosReal → Lab o.kit → Row B.R.B`. See `ArithmeticIntersections.First.Dock.cap`. -/
  row : PosReal → Lab o.kit → Row B.R.B
  /-- Field of `Press` with type `∀ t (v : B.R.Place) {L}, State (N.loc v) L → v.system (row t L)`. See `ArithmeticIntersections.First.Dock.cap`. -/
  loc : ∀ t (v : B.R.Place) {L}, State (N.loc v) L → v.system (row t L)

variable [B.R.Coherent] [B.R.Complete]
  (M : Machine o T) {N : Sky o.kit B.R}
  (G : Press N) (r : B.Home dockU)
  (k : ℕ) (m : o.Axes) (W : o.Width)

/-- Data for dock with fields including `frame`, `X`. See `ArithmeticIntersections.First.Dock.cap`. -/
structure Dock where
  /-- Field of `Dock` with type `Frame M N k m W`. See `ArithmeticIntersections.First.Dock.cap`. -/
  frame : Frame M N k m W
  /-- Field of `Dock` with type `B.R.Bundle`. -/
  X : B.R.Bundle
  /-- Field of `Dock` with type `ScorePair (M.Slab (T.K k) m W) X.Cut`. -/
  pair : ScorePair (M.Slab (T.K k) m W) X.Cut
  /-- Field of `Dock` with type `DockIndex → PosReal`. See `ArithmeticIntersections.First.Dock.cap`. -/
  time : DockIndex → PosReal
  /-- Field of `Dock` with type `Crop (G.row (time i) (vecLab (T.K k) m W).lab)`. See `ArithmeticIntersections.First.Dock.cap`. -/
  crop (i) : Crop (G.row (time i) (vecLab (T.K k) m W).lab)
  /-- Field of `Dock` with type `Bridge r.p (fun i => (crop i).out.bdl) X`. -/
  bridge : Bridge r.p (fun i => (crop i).out.bdl) X

variable {M G r k m W}

variable {C : GField → ℝ}
  (S : Sky.Screen B N (narrow o T C))

namespace Dock

variable (d : Dock M G r k m W)

/-- In dock, `cap` denotes `(d.crop i).cap _ (G.loc _ _ (d.frame.mark v f)) b`. -/
def cap (v : FinPlace (T.K k)) (f : Score (M.Slab (T.K k) m W)) (b : ℝ) (i : DockIndex) :
    (B.place _ (.finite v)).system (d.crop i).out :=
  (d.crop i).cap _ (G.loc _ _ (d.frame.mark v f)) b

/-- Conditions for dock with fields `returns`, `switches`. -/
structure Valid (d : Dock M G r k m W) (ratio : ℝ) : Prop where
  returns : M.Return B k m W ratio d.X d.pair
  switches : d.frame.Switches S
  climbs (v : FinPlace (T.K k)) [(B.place _ (.finite v)).canSpec.Good] {f g} {b : ℝ} :
    d.pair.rel f g → 0 ≤ f → 0 ≤ b → f ≤ .constant b →
      Climbs (r.place _ (.finite v)) d.bridge b (d.cap v f b)
        (((B.place _ (.finite v)).canSpec.prism d.X).send g)

end Dock

/-- Conditions for dock with fields `offer`, `dock`. -/
structure Machine.Launch (M : Machine o T) (G : Press N)
    (S : Sky.Screen B N (narrow o T C)) : Prop where
  offer : M.Offer B
  dock (r : B.Home dockU) [r.p.T.IsDense] (k : ℕ) (m : o.Axes) (W : o.Width)
      (H : 0 < m.ρ) (h : 0 < W.w) (ratio : ℝ) (hr : 0 < ratio) :
    ∃ d : Dock M G r k m W, d.Valid S ratio

end OAI.NumberTheory.Langlands.ArithmeticIntersections.First

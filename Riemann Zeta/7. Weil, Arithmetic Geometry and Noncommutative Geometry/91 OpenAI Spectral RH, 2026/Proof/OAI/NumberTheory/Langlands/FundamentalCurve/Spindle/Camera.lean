-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Furnace
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drift
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Scroll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.DrumWord
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Drum.DrumCol

/-!
# One negative with fitted grading
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable [Measured C] [LengthComplete C]
variable [Abel N] [Measured N] [TensorMeasured C] [Booth S]

variable {I : Type}

/-- Base data between stopping and UL. This is a unit-size cloud with
a coherent grading. Carries background furnace for pinning. -/
structure Camera (U : UFrame I) (Λ : Type) (H : S.Horizons) where
  /-- Field of `Camera` with type `I → C`. See `FundamentalCurve.Spindle.Camera.due`, `FundamentalCurve.Spindle.Camera.lit`. -/
  X : I → C
  /-- Field of `Camera` with type `Negative S X Λ`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.leaf`. -/
  r : Negative S X Λ
  /-- Field of `Camera` with type `BaseToll Λ`. See `FundamentalCurve.Spindle.Camera.cov`, `FundamentalCurve.Spindle.Camera.T_det`. -/
  τ : BaseToll Λ
  /-- Field of `Camera` with type `∀ i, (r.tray i).Band`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.leaf`. -/
  band : ∀ i, (r.tray i).Band
  /-- Field of `Camera` with type `∀ i, Fin (r.tray i).n → Triple`. See `FundamentalCurve.Spindle.Camera.inkG`, `FundamentalCurve.Spindle.Camera.label`. -/
  g : ∀ i, Fin (r.tray i).n → Triple
  /-- Field of `Camera` with type `I → C`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.tip`. -/
  Y : I → C
  /-- Field of `Camera` with type `∀ i, Grading (X i) (Y i) (Fin (r.tray i).n)`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.tuned`. -/
  G : ∀ i, Grading (X i) (Y i) (Fin (r.tray i).n)
  unit (i) : len C (X i) = 1
  fair : Fair U r τ band g
  fits (i) : Fits (r.tray i) (G i)
  stove : Furnace H

namespace Camera
variable {U : UFrame I} {Λ : Type} {H : S.Horizons}
variable (a : Camera U Λ H)

/-- In camera, `row` denotes `a.r.tray i`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.good`. -/
abbrev row (i) := a.r.tray i

/-- In camera, `base` denotes `⟨(a.row i).s,a.G i,(a.row i).slope⟩`. See `FundamentalCurve.Spindle.Camera.left`, `FundamentalCurve.Spindle.Camera.right`. -/
abbrev base (i) : Drum S (Fin (a.row i).n) (a.X i) (a.Y i) :=
  ⟨(a.row i).s,a.G i,(a.row i).slope⟩

/-- In camera, `spool` denotes `(a.base i).word w`. See `FundamentalCurve.Spindle.Camera.leaf`, `FundamentalCurve.Spindle.Camera.left`. -/
abbrev spool (w) (i) := (a.base i).word w

/-- In camera, `drum` denotes `(a.spool w i).col c`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.good`. -/
abbrev drum (w c) (i) := (a.spool w i).col c

/-- Construction for camera used in `FundamentalCurve.Spindle.Camera.spoolScroll`. -/
def rowScroll (i) : Scroll (a.base i) where
  n := (a.row i).n
  F := (a.row i).F
  k := Equiv.refl _
  lo := (a.fits i).ker
  hi := (a.fits i).dom

/-- Construction for camera used in `FundamentalCurve.Spindle.Camera.spooler`. -/
def spoolScroll (w) (i) : Scroll (a.spool w i) :=
  match w with
  | .leaf => a.rowScroll i
  | .pair _ _ => .regular _

/-- In camera, `dial` denotes `.regular _`. See `FundamentalCurve.Spindle.Camera.lit`, `FundamentalCurve.Spindle.Camera.record_eq`. -/
def dial (w c) (i) : Scroll (a.drum w c i) := .regular _

/-- In camera, `spooler` denotes `(a.spoolScroll w i).wrap`. See `FundamentalCurve.Spindle.Camera.valid`, `FundamentalCurve.Spindle.Camera.due_spool`. -/
abbrev spooler (w i) := (a.spoolScroll w i).wrap

/-- In camera, `roll` denotes `(a.dial w c i).wrap`. See `FundamentalCurve.Spindle.Camera.due`, `FundamentalCurve.Spindle.Camera.heat`. -/
abbrev roll (w c i) := (a.dial w c i).wrap

/-- In camera, `send` denotes `signal (a.row i) (a.band i) w (d.probe i x)`. See `FundamentalCurve.Spindle.Camera.due`, `FundamentalCurve.Spindle.Camera.lit`. -/
abbrev send {w} (d : Drift M I w) (x : w.channel → ℝ) (i : I) :
    M.Probe (a.spool w i).s.slot :=
  signal (a.row i) (a.band i) w (d.probe i x)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

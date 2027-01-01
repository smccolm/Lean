-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Camera.CameraGood
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.CameraSend
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sleeve.Lined.Rent

/-!
# Beams and angles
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

open Entangle Filter Topology
attribute [local instance_reducible] Sheet.col

/-- Conditions for beam with fields `ax`. See `FundamentalCurve.Spindle.Camera.budget`, `FundamentalCurve.Spindle.Camera.e_cold`. -/
class Axial (S : Stage M N C) [Booth S] : Prop where
  ax : S.RealAX Booth.laws

variable {I : Type}

/-- Moving phase and scale. -/
structure Angle (M : ModeAlg) (U : UFrame I) (w : Tree) extends Drift M I w where
  /-- Field of `Angle` with type `Phase M w`. See `FundamentalCurve.Spindle.Camera.Harbor.image`, `FundamentalCurve.Spindle.Camera.Harbor.eval_limit`. -/
  p : Phase M w
  follows : toDrift.Follows U p

/-- A fixed selection of channels at some angle. -/
structure Beam (M : ModeAlg) (U : UFrame I) (w : Tree) (J : Type) where
  /-- Field of `Beam` with type `Angle M U w`. See `FundamentalCurve.Spindle.Camera.frame`. -/
  angle : Angle M U w
  /-- Field of `Beam` with type `(J → ℝ) →ₗ[ℝ] w.channel → ℝ`. See `FundamentalCurve.Spindle.Camera.frame`. -/
  aim : (J → ℝ) →ₗ[ℝ] w.channel → ℝ

variable {U : UFrame I} {Λ : Type} {H : S.Horizons} {w : Tree} {J : Type}

/-- In beam, `still` denotes `⟨_,p,Drift.follows_still U p⟩`. See `FundamentalCurve.Spindle.still_sub`, `FundamentalCurve.Spindle.Camera.still_tip`. -/
def still (U : UFrame I) (p : Phase M w) : Angle M U w :=
  ⟨_,p,Drift.follows_still U p⟩

/-- In beam, `beam` denotes `⟨t, LinearMap.id⟩`. See `FundamentalCurve.Spindle.Camera.tip`, `FundamentalCurve.Spindle.Camera.ticket`. -/
abbrev Angle.beam (t : Angle M U w) : Beam M U w w.channel :=
  ⟨t, LinearMap.id⟩

namespace Camera
variable (a : Camera U Λ H)

/-- In beam, `slot` denotes `(a.spool w i).s.slot`. See `FundamentalCurve.Spindle.Camera.aim_pos`, `FundamentalCurve.Spindle.Camera.aim_sub`. -/
abbrev slot (w i) := (a.spool w i).s.slot

/-- Construction for beam used in `FundamentalCurve.Spindle.Camera.frame`, `FundamentalCurve.Spindle.Camera.shine`. -/
def ray (t : Angle M U w) (i) : Frame M w.channel (a.slot w i) where
  toFun x := a.send t.toDrift x i
  map_add' x y := by
    funext k
    simp [send,signal, Drift.probe,Phase.probe, add_smul,Finset.sum_add_distrib]
  map_smul' r x := by
    funext k
    simp [send,signal, Drift.probe,Phase.probe, mul_smul,smul_comm _ r]

/-- In beam, `frame` denotes `(a.ray b.angle i).comp b.aim`. See `FundamentalCurve.Spindle.Camera.aim`, `FundamentalCurve.Spindle.Camera.low`. -/
abbrev frame (b : Beam M U w J) (i) : Frame M J (a.slot w i) :=
  (a.ray b.angle i).comp b.aim

/-- In beam, `fields` denotes `(a.roll w c i).Fields`. See `FundamentalCurve.Spindle.Camera.dry_eq`, `FundamentalCurve.Spindle.Camera.low_ax`. -/
abbrev fields (w c i) := (a.roll w c i).Fields

variable [Fintype J] (b : Beam M U w J)

/-- In beam, `aim` denotes `M.focus (a.frame b i) A`. See `FundamentalCurve.Spindle.Camera.income`, `FundamentalCurve.Spindle.Camera.aim_pos`. -/
abbrev aim (A : Test J) (i) := M.focus (a.frame b i) A

lemma aim_pos {A} (h : A ∈ tests J) (i) : M.PSD (a.aim b A i) :=
  M.psd_focus _ h

variable (c : Col)

/-- In beam, `pre` denotes `(a.lined w c i).mount (a.frame b i)`. See `FundamentalCurve.Spindle.Camera.income`, `FundamentalCurve.Spindle.Camera.pre_ax`. -/
abbrev pre (i) := (a.lined w c i).mount (a.frame b i)

/-- In beam, `high` denotes `(a.lined w c i).high (a.frame b i)`. See `FundamentalCurve.Spindle.Camera.high_ax`, `FundamentalCurve.Spindle.Camera.high_fee`. -/
abbrev high (i) : Chart (a.fields w c i) J := (a.lined w c i).high (a.frame b i)
/-- In beam, `low` denotes `(a.lined w c i).low (a.frame b i)`. See `FundamentalCurve.Spindle.Camera.low_ax`, `FundamentalCurve.Spindle.Camera.w_cold`. -/
abbrev low (i) : Chart (a.fields w c i) J := (a.lined w c i).low (a.frame b i)

/-- In beam, `rentH` denotes `(a.lined w c i).rentH (a.frame b i)`. See `FundamentalCurve.Spindle.Camera.net_eq`, `FundamentalCurve.Spindle.Camera.pre_ax`. -/
abbrev rentH (i) := (a.lined w c i).rentH (a.frame b i)
/-- In beam, `rentL` denotes `(a.lined w c i).rentL (a.frame b i)`. See `FundamentalCurve.Spindle.Camera.e_cold`, `FundamentalCurve.Spindle.Camera.low_ax`. -/
abbrev rentL (i) := (a.lined w c i).rentL (a.frame b i)

lemma qualified (i) : (a.pre b c i).Good (a.roll w c i).F :=
  (a.lined ..).qualifies _ (a.thick ..) a.stove.pin

variable [Axial S] [EnergyTheory.{0}]

lemma pre_ax (i) : AX (a.pre b c i) M.kappa (a.rentH b c i) :=
  (a.lined ..).ax_mount _ Axial.ax

lemma high_ax (i) : AX (a.high b c i) M.kappa (a.rentH b c i) :=
  (a.lined ..).ax_high _ Axial.ax (a.qualified b c i)

lemma low_ax (i) : AX (a.low b c i) M.kappa (a.rentL b c i) :=
  (a.lined ..).ax_low _ Axial.ax (a.qualified b c i)

end Camera

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClockDefs

/-!
# Scanner chassis

The chassis is immutable through all the changes of colors, folds,
donors, poses etc. It includes the static layout of clocks, the
real axes and the matrix entries for Lie measurement.
-/

@[expose] public section

noncomputable section

open Real

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {Leg : Type}

namespace ClockData

variable (c : ClockData Leg)

/-- Real summands (none = W). -/
abbrev Summand := Option c.Aux

/-- Which summand reads this panel? -/
abbrev reads : c.Panel → c.Summand :=
  Sum.elim (fun _ => none) some

/-- Oscillator index: one per local parameter. -/
abbrev Osc := Σ i : c.Panel, Fin (c.dim i)

lemma card_osc [Fintype Leg] :
    Fintype.card c.Osc = c.totalDim := by
  simp [Osc, totalDim]

end ClockData

/-- Static chassis for all measurements.

Each summand (including W in particular) has its own nonempty
set of axes: the real lattice lives in that coordinate space.
The chosen coordinates on the Lie algebra are matrix entries in
the W representation. -/
structure Chassis (c : ClockData Leg) where
  /-- Field of `Chassis` with type `c.Summand → Type`. See `LatticeModifications.Chassis.Axis`. -/
  Ax : c.Summand → Type
  [axFin : ∀ s, Fintype (Ax s)]
  [axDec : ∀ s, DecidableEq (Ax s)]
  [axNE : ∀ s, Nonempty (Ax s)]
  /-- Field of `Chassis` with type `ℕ`. See `LatticeModifications.Chassis.blur`, `LatticeModifications.Chassis.kick`. -/
  g : ℕ
  /-- Field of `Chassis` with type `ℝ`. -/
  haar : ℝ
  haar_pos : 0 < haar
  /-- Field of `Chassis` with type `Fin g → Ax none`. See `LatticeModifications.Chassis.kick`. -/
  src : Fin g → Ax none
  /-- Field of `Chassis` with type `Fin g → Ax none`. See `LatticeModifications.Chassis.blur`, `LatticeModifications.Chassis.smooth`. -/
  dst : Fin g → Ax none

attribute [instance] Chassis.axFin Chassis.axDec Chassis.axNE

end OAI.NumberTheory.Langlands.LatticeModifications

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Foundation
public import OAI.NumberTheory.Langlands.Fr.Degree
public import OAI.NumberTheory.Langlands.PrimeFact
public import Mathlib.Analysis.Matrix.Normed

/-!
# Inputs for physical trajectories

Each row of a scanner uses one such trajectory (unchanging over all duration tests).
The real lattice at rational bounds `g,b` and the digit lattices are read in common
coordinates. As usual `Λ.fin p` is a placeholder, not the trajectory at `p`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Matrix Digit Period
open scoped Matrix.Norms.Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- A basis with both it and its inverse bounded in sup operator norm. -/
def Period.Thick (Λ : Period ι) (K : ℝ) : Prop :=
  ∃ g : GL ι ℝ, Λ.ml.IsBasis (lin g) ∧ ‖g.val‖ ≤ K ∧ ‖(g⁻¹).val‖ ≤ K

/-- Data for traj defs with fields `Λ`, `M`. See `LatticeModifications.warped`, `LatticeModifications.restore`. -/
structure Traj (p : Nat.Primes) (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- Field of `Traj` with type `Period ι`. See `LatticeModifications.Traj.Env.rate_eq`, `LatticeModifications.Traj.Env.rate_log`. -/
  Λ : Period ι
  /-- Field of `Traj` with type `ℝ → Fr p ι`. See `LatticeModifications.Traj.See.test`, `LatticeModifications.Traj.Env.rate_eq`. -/
  M : ℝ → Fr p ι

namespace Traj

variable {p : Nat.Primes} (T T' : Traj p ι)

/-- Recut, moving clocks to the left. -/
def shift (j : ℝ) : Traj p ι := ⟨T.Λ, fun u ↦ T.M (u + j)⟩

/-- Calibration term, mean log covolume. -/
def mean : ℝ := Fr.height T.M + T.Λ.offVol p

/-- Conditions for traj defs with fields `step`, `mean`. -/
structure Sane : Prop where
  step : StepOn T.M (slit p)
  mean : T.mean = 0

/-- Bounds good through positive duration `D`. -/
def Test (D K : ℝ) : Prop :=
  ∃ g b : GL ι ℚ_[p.val], Fr.Bounds g b T.M D ∧
    (T.Λ.atP g).Thick K ∧ (T.Λ.atP b).Thick K

/-- In traj defs, `Bounded` denotes `∃ D > 0, T.Test D K`. See `LatticeModifications.Traj.See.bounded`, `LatticeModifications.Traj.Bounded.mono`. -/
def Bounded (K : ℝ) : Prop := ∃ D > 0, T.Test D K

/-- Agreement under the given rational change. -/
structure Warp (d : GL ι ℚ) (D : ℝ) : Prop where
  away : T.Λ.Away T'.Λ p d
  sub : Fr.SubTo D (fun u ↦ Fr.rat (castQ _ d) * T.M u) T'.M
  sup : Fr.SubTo D T'.M (fun u ↦ Fr.rat (castQ _ d) * T.M u)

/-- Agreement if `T`'s real coordinates are first moved by `h`. -/
def See (h : GL ι ℝ) (D : ℝ) : Prop :=
  ∃ d, T.Warp T' d D ∧ T.Λ.trans T'.Λ d = h

/-- In traj defs, `Fully` denotes `∀ D, T.See T' h D`. See `LatticeModifications.Traj.Fully.refl`, `LatticeModifications.Traj.Fully.symm`. -/
def Fully (h : GL ι ℝ) : Prop := ∀ D, T.See T' h D

end Traj
end OAI.NumberTheory.Langlands.LatticeModifications

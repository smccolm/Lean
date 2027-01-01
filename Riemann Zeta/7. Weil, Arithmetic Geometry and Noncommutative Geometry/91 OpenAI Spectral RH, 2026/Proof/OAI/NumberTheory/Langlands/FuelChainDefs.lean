-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FlagChain
public import OAI.NumberTheory.Langlands.FuelDefs

/-!
# Raw energy on chains and cells
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped ENNReal

variable {L : Type*} [CompleteLattice L] [Ranked L]

/-- In fuel chain defs, `cellFuel` denotes `fuel (fun x : RankIcc h => p x.val) (fun x => d x.val - d a)`. See `FlagChain.chainFuel`. -/
def cellFuel (p : L → Prop) (d : L → ℝ) {a b : L} (h : a ≤ b) : ℝ≥0∞ :=
  fuel (fun x : RankIcc h => p x.val) (fun x => d x.val - d a)

namespace FlagChain

variable {n : ℕ} (C : FlagChain L n)

/-- In fuel chain defs, `chainFuel` denotes `∑ i, cellFuel p d (C.le i)`. See `FlagChain.chainFuel_eq`, `FlagChain.fuel_add_bonus_le`. -/
def chainFuel (p : L → Prop) (d : L → ℝ) : ℝ≥0∞ :=
  ∑ i, cellFuel p d (C.le i)

/-- Layer extension of d. -/
def readout (d : L → ℝ) (s : Fin n → ℝ) : ℝ :=
  ∑ i, s i * (d (C.hi i) - d (C.lo i))

/-- Pairing degree bonus. -/
def bonus (s : Fin n → ℝ) (x : L) : ℝ :=
  C.readout (fun y => rk (x ⊓ y)) s

/-- In fuel chain defs, `normSq` denotes `∑ i, s i ^ 2 * C.mass i`. See `FlagChain.fuel_bonus`, `FlagChain.normSq_mul`. -/
def normSq (s : Fin n → ℝ) : ℝ :=
  ∑ i, s i ^ 2 * C.mass i

/-- In fuel chain defs, `reward` denotes `2 * C.readout d s - C.normSq s`. See `FlagChain.reward_le_fuel`, `FlagChain.integral_pulses`. -/
def reward (d : L → ℝ) (s : Fin n → ℝ) : ℝ :=
  2 * C.readout d s - C.normSq s

end OAI.NumberTheory.Langlands.FlagChain

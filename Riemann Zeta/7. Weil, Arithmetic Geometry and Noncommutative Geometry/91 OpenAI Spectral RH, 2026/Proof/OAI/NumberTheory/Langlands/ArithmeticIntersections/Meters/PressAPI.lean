-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press

/-!
# Press formation goal
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

/-- Rule assigning recoveries; can choose e.g. generated ones throughout. -/
abbrev Recover := ∀ {C : Ac.{0}} [Tensor C] [Rows C] {H : Charts C} (P : H.Price),
  P.Good → P.Recovery

/-- In press api, `basicRecover` denotes `fun P h => (RecoveryAPI.recovery P h).some`. -/
def basicRecover [RecoveryAPI.{0}] : Recover := fun P h => (RecoveryAPI.recovery P h).some

/-- In press api, `Credits` denotes `∃ b : d.Foyer, ∀ {p : Nat.Primes} (i : d.c.Sky p), b.k i = r _ (b.res i).good`. See `ArithmeticIntersections.Meters.Annual.hosted`. -/
def Press.Credits {f : UFrame ℕ} [RawFree f] [HaveSys] [Full B.R] (d : Press B) (r : Recover) :=
  ∃ b : d.Foyer, ∀ {p : Nat.Primes} (i : d.c.Sky p), b.k i = r _ (b.res i).good

/-- Conditions for press api with fields `presses`. See `ArithmeticIntersections.Meters.hasPresses`. -/
class HasPresses : Prop where
  presses (r : Recover) {rawFog : UFrame ℕ} [RawFree rawFog] [HaveSys] {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
      [Full B.R] {c : Conservatory B} (h : c.Calibrated) (O : Node.BaseFrame) (U : UFrame ℕ) :
    ∃ d : Press B, d.c = c ∧ d.outer = O ∧ d.U = U ∧ d.Ready ∧ d.Credits r

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

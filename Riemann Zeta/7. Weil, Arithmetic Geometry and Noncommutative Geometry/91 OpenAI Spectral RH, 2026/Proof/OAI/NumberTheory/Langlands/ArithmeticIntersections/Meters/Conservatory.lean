-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Harp.Harmonious
public import OAI.NumberTheory.Langlands.UFrame.Germ
public import OAI.NumberTheory.Langlands.UFrame.Measure

/-!
# A sequence of stations and its space of raw samples
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

/-- Data for conservatory with fields including `N`, `ap`. See `ArithmeticIntersections.Meters.Annual.hosted`, `ArithmeticIntersections.Meters.Conservatory.steam`. -/
structure Conservatory (B : Base) [SlopeTensor B.R] [∀ v : B.ground, v.val.Central] where
  /-- Field of `Conservatory` with type `Type`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.obs_pitch`. -/
  N : Type
  /-- Field of `Conservatory` with type `Apt N`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.harp`. -/
  ap : Apt N
  three : Nonempty (Fin 3 ↪ N)
  /-- Field of `Conservatory` with type `ℕ → PF.Roster B N`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.obs_pitch`. -/
  X : ℕ → PF.Roster B N
  /-- Field of `Conservatory` with type `∀ s, PF.Station (X s)`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Office.Orchestra.small`. -/
  S : ∀ s, PF.Station (X s)
  tuned (s) : ((X s).f.m : ℝ) = scale s

namespace Conservatory

variable (c : Conservatory B)

instance : Nontrivial c.N := ⟨c.ap.neg,c.ap.pos,c.ap.ne⟩

/-- In conservatory, `space` denotes `(c.X s).world p`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.bounded`. -/
abbrev space (p : Nat.Primes) (s : ℕ) : Type := (c.X s).world p
/-- In conservatory, `means` denotes `(c.X s).μ p`. See `ArithmeticIntersections.Meters.Conservatory.lift_ae`, `ArithmeticIntersections.Meters.Conservatory.mean_lim`. -/
abbrev means (p : Nat.Primes) (s) : Mean (c.space p s) := (c.X s).μ p

/-- In conservatory, `Sky` denotes `haze.Germ (c.space p)`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.bounded`. -/
abbrev Sky (p : Nat.Primes) := haze.Germ (c.space p)
/-- In conservatory, `law` denotes `haze.loeb (c.means p)`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.lift_ae`. -/
abbrev law (p : Nat.Primes) := haze.loeb (c.means p)

/-- In conservatory, `mean` denotes `(Mean.exists_extends (c.law p)).choose`. See `ArithmeticIntersections.Meters.Conservatory.steam`, `ArithmeticIntersections.Meters.Conservatory.to_mean`. -/
def mean (p : Nat.Primes) : Mean (c.Sky p) := (Mean.exists_extends (c.law p)).choose

lemma extends_law (p : Nat.Primes) : (c.mean p).Extends (c.law p) :=
  (Mean.exists_extends (c.law p)).choose_spec


/-- Construction for conservatory used in `ArithmeticIntersections.Meters.Conservatory.obs_pitch`, `ArithmeticIntersections.Meters.Conservatory.mean_pitch`. -/
@[instance_reducible] def harp (i : c.Sky p) : Harp B p c.N where
  X := c.X
  S := c.S
  tuned := c.tuned
  i := i.rep
  ap := c.ap

variable [Full B.R]

/-- Conditions for conservatory with fields `prices`. See `ArithmeticIntersections.Meters.Conservatory.Calibrated.harmonious`, `ArithmeticIntersections.Meters.Annual.hosted`. -/
structure Calibrated : Prop where
  prices (s) : (c.X s).Q.Calibration (scale s)

variable {c}

lemma Calibrated.harmonious (h : c.Calibrated) (i : c.Sky p) : (c.harp i).Harmonious :=
  ⟨h.prices⟩

end Conservatory
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

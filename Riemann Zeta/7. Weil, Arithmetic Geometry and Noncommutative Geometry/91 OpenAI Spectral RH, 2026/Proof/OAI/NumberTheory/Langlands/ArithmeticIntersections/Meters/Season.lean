-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Gala
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.MkRoster
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.OrdinaryAPI
public import OAI.NumberTheory.Langlands.OC.RealizationRank

/-!
# Ordinary equipment and a season's inputs
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Reel Directed
open scoped PF.PrimeCentral

/-- Inputs for a sequence of stations for one season. -/
structure Season (B : Base) [Full B.R] [SlopeTensor B.R]
    [∀ v : B.ground, v.val.Central] (T : PlaceTower) where
  /-- Field of `Season` with type `OC.Scale`. See `ArithmeticIntersections.Meters.Season.roster`, `ArithmeticIntersections.Meters.Season.archive`. -/
  s : OC.Scale
  /-- Field of `Season` with type `OC.Realization s B`. See `ArithmeticIntersections.Meters.Season.roster`, `ArithmeticIntersections.Meters.Season.archive`. -/
  d : OC.Realization s B
  /-- Field of `Season` with type `Nat.Primes) : OC.PrimeAct d p`. See `ArithmeticIntersections.Meters.Season.roster`, `ArithmeticIntersections.Meters.Season.archive`. -/
  I (p : Nat.Primes) : OC.PrimeAct d p
  prime (p) : (I p).Law T
  /-- Field of `Season` with type `Type`. See `ArithmeticIntersections.Meters.Season.roster`, `ArithmeticIntersections.Meters.Season.stations`. -/
  N : Type
  /-- Field of `Season` with type `Apt N`. See `ArithmeticIntersections.Meters.Season.stations`. -/
  ap : Apt N
  three : Nonempty (Fin 3 ↪ N)
  /-- Field of `Season` with type `ℕ → System B.ground N`. See `ArithmeticIntersections.Meters.Season.roster`. -/
  Q : ℕ → System B.ground N
  law (n) : (Q n).Law (scale n)
  cal (n) : (Q n).Calibration (scale n)

namespace Season

variable {B : Base} [Full B.R] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {T : PlaceTower} (r : Season B T)

instance : Nontrivial r.N := ⟨r.ap.neg,r.ap.pos,r.ap.ne⟩

/-- Archive for a whole season. -/
def archive : Archive B := fun p => install (r.I p)

lemma valid : r.archive.Valid := fun p => valid_install (r.prime p) (r.d.good ⊥).atom_rank

variable [B.Regular] [B.R.Grouping] [B.R.GroupingEval] [OC.HavePrimeAct]

/-- Construction for season used in `ArithmeticIntersections.Meters.Season.stations`. -/
@[instance_reducible] def roster (n : ℕ) : PF.Roster B r.N :=
  { PF.mkRoster r.d T ⟨n.factorial,n.factorial_pos⟩ (r.Q n) (scale_factorial n ▸ r.law n) with
    I := r.I
    primeAct := r.prime }

variable [PF.StationTheorem]

/-- Construction for season used in `ArithmeticIntersections.Meters.Season.hosts`, `ArithmeticIntersections.Meters.Season.calibrated`. -/
@[instance_reducible] def stations : Conservatory B where
  N := r.N
  ap := r.ap
  three := r.three
  X := r.roster
  S n := (PF.StationTheorem.station (r.roster n)).some
  tuned n := (scale_factorial n).symm

lemma hosts : r.stations.Hosts T r.archive := ⟨r.valid,fun _ _ => rfl,fun _ => rfl⟩

lemma calibrated : r.stations.Calibrated := ⟨r.cal⟩

end Season

lemma bindSeason [OrdinaryPricesAPI]
    {B : Base} [Full B.R] [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
    (k : Staff B) {T : PlaceTower}
    {s : OC.Scale} {d : OC.Realization s B} (I : ∀ p, OC.PrimeAct d p)
    (prime : ∀ p, (I p).Law T) :
    ∃ r : Season B T, r.archive = fun p => install (I p) := by
  have prices := OrdinaryPricesAPI.prices k.ordinary k.separation ⊥ (Fin 3)
  choose Q law cal using fun n => prices (scale n) (scale_pos n)
  exact ⟨⟨_,d,I,prime,Fin 3,⟨0,1,by decide⟩,⟨.refl _⟩,Q,law,cal⟩,rfl⟩

lemma season [OC.HavePrimeAct] [OrdinaryPricesAPI]
    (B : Base) [B.Regular] [Full B.R] (k : Staff B) (T : PlaceTower) :
    ∃ (_ : SlopeTensor B.R) (_ : ∀ v : B.ground, v.val.Central),
      Nonempty (Season B T) := by
  obtain ⟨s,_,⟨cent⟩⟩ := OrdinaryPricesAPI.equipment k.ordinary ⊥
  obtain ⟨_,⟨d⟩⟩ := k.ordinary
  choose I prime using fun p => OC.HavePrimeAct.exists_prime d T p
  obtain ⟨r,_⟩ := bindSeason k I prime
  exact ⟨s,cent,⟨r⟩⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

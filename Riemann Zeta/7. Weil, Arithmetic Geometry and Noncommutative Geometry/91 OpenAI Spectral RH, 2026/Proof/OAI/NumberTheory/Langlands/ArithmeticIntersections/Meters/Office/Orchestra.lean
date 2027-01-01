-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office.CastList
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Decks.Stereo
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.SolarCharge

/-!
# Circuit diagram using a speaker sequence
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison _root_.Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

variable [HaveSun]

namespace Office
open Decks

variable {o : Office d}

/-- In orchestra, `bundle` denotes `o.A.asB.bdl`. See `ArithmeticIntersections.Meters.Office.entry`, `ArithmeticIntersections.Meters.Office.of_plain`. -/
abbrev bundle (o : Office d) := o.A.asB.bdl
/-- In orchestra, `Lats` denotes `(B.prime p).Lat o.bundle`. See `ArithmeticIntersections.Meters.Office.of_plain`, `ArithmeticIntersections.Meters.Office.canon_good`. -/
abbrev Lats (o : Office d) (p : Nat.Primes) := (B.prime p).Lat o.bundle

/-- In orchestra, `spec` denotes `(B.prime p).canSpec`. -/
abbrev spec (B : Base) (p : Nat.Primes) := (B.prime p).canSpec

/-- In orchestra, `mesh` denotes `1 / (s+1 : ℝ)`. See `ArithmeticIntersections.Meters.Office.mesh_lim`, `ArithmeticIntersections.Meters.Office.mesh_pos`. -/
def mesh (s : ℕ) := 1 / (s+1 : ℝ)

/-- Data for orchestra with fields `T`. See `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Orchestra.small`. -/
structure Orchestra (o : Office d) where
  /-- Field of `Orchestra` with type `ℕ) : Speakers o.bundle`. See `ArithmeticIntersections.Meters.Office.Orchestra.lead`, `ArithmeticIntersections.Meters.Office.Orchestra.wires`. -/
  T (s : ℕ) : Speakers o.bundle

/-- Background arrow. -/
abbrev Circuit (o : Office d) :=
  ∀ s, (o.V.story.Word s × o.V.story.Word s) → Mor o.bundle.inB o.bundle.inB

/-- Construction for orchestra used in `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.heated`. -/
abbrev highpay (o : Office d) (J : ℝ) (s : ℕ) :=
  scale s * rayHeat (S := Generic B) o.f J

namespace Orchestra

variable (u : o.Orchestra)

/-- Conditions for orchestra with fields `sound`, `hit`. See `ArithmeticIntersections.Meters.Office.Orchestra.small`, `ArithmeticIntersections.Meters.Office.Orchestra.stable`. -/
structure Plays : Prop where
  sound (s) : (u.T s).Sound o.g.R
  hit (s) : Hits (spec B) (u.T s).s o.g.R (mesh s) o.f
  aim (s) : Hits (spec B) (u.T s).t o.g.R (mesh s) o.y

/-- Construction for orchestra used in `ArithmeticIntersections.Meters.Office.Orchestra.Plays.casts`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.finance`. -/
@[instance_reducible] def wires (c : o.Circuit) : d.c.Wires o.V.story :=
  fun J s =>
    let H := scale s * J
    { support := (u.T s).bass (d.c.S s) (c s) H
      long := (u.T s).plain (d.c.S s) (c s) H
      short := (u.T s).short (d.c.S s) (c s) H o.g.κ
      base := o.highpay J s }

variable (p : Nat.Primes)

/-- In orchestra, `bassLow` denotes `fun s => ⟨(u.T s).inlet p o.g.z, high ((u.T s).s.bass p o.g.z)⟩`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.low_bass`. -/
@[instance_reducible] def bassLow : o.StringSet p := fun s =>
  ⟨(u.T s).inlet p o.g.z, high ((u.T s).s.bass p o.g.z)⟩

/-- In orchestra, `bassHigh` denotes `fun s => ⟨low ((u.T s).t.bass p o.g.z), (u.T s).outlet p o.g.z⟩`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.high_bass`. -/
@[instance_reducible] def bassHigh : o.StringSet p := fun s =>
  ⟨low ((u.T s).t.bass p o.g.z), (u.T s).outlet p o.g.z⟩

/-- In orchestra, `lead` denotes `Crate.canonical ((u.T s).s.plain p h)`. See `ArithmeticIntersections.Meters.Office.Orchestra.priced`, `ArithmeticIntersections.Meters.Office.Orchestra.stable`. -/
@[instance_reducible] def lead (h : ℝ) (s : ℕ) := Crate.canonical ((u.T s).s.plain p h)

/-- In orchestra, `follow` denotes `Crate.canonical ((u.T s).t.plain p 1)`. See `ArithmeticIntersections.Meters.Office.Orchestra.priced`, `ArithmeticIntersections.Meters.Office.Orchestra.stable`. -/
@[instance_reducible] def follow (s : ℕ) := Crate.canonical ((u.T s).t.plain p 1)

/-- In orchestra, `plainLow` denotes `fun s => (u.lead p h s).reed`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.low`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.zero`. -/
@[instance_reducible] def plainLow (h : ℝ) : o.StringSet p := fun s =>
  (u.lead p h s).reed

/-- In orchestra, `plainHigh` denotes `fun s => (u.follow p s).reed`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.high`. -/
@[instance_reducible] def plainHigh : o.StringSet p := fun s =>
  (u.follow p s).reed

end Orchestra

/-- Conditions for orchestra with fields `inlet`, `outlet`. See `ArithmeticIntersections.Meters.Office.GoodSong`. -/
structure GoodReed {p : Nat.Primes} (r : Reed (Harp.port p o.A)) : Prop where
  inlet : Bundle.BoundedSlopes r.inlet.port
  outlet : Bundle.BoundedSlopes r.outlet.port

/-- Predicate for orchestra used in `ArithmeticIntersections.Meters.Office.of_plain`, `ArithmeticIntersections.Meters.Office.Side.cast`. -/
def GoodSong (r : o.StringSet p) (a : o.P) : Prop :=
  (∀ s, GoodReed (o := o) (r s)) ∧ Sings r a

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

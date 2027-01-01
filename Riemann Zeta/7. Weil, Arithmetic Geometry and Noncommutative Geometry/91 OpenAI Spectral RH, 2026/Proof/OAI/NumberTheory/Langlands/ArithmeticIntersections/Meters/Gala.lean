-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue.Dial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Console.Relay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Install
public import OAI.NumberTheory.Langlands.Base.Good

/-!
# Core arithmetic-realization API for assembly
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

section
variable {rawFog : UFrame ℕ} [RawFree rawFog]
open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes}

open Reel

omit [HaveSun] in
/-- Conditions for gala with fields `valid`, `install`. See `ArithmeticIntersections.Meters.Season.hosts`, `ArithmeticIntersections.Meters.Annual.hosted`. -/
structure Conservatory.Hosts (c : Conservatory B) (T : PlaceTower)
    (a : Archive B) : Prop where
  valid : a.Valid
  install (p) (s) : a p = Reel.install ((c.X s).I p)
  levels (s) : (c.X s).T = T

/-- A measured event. -/
structure Gala (B : Base) (E : Finset Nat.Primes) [SlopeTensor B.R]
    [∀ v : B.ground, v.val.Central] [Full B.R] where
  /-- Field of `Gala` with type `Press B`. See `ArithmeticIntersections.Meters.Gala.Pit.host`, `ArithmeticIntersections.Meters.Gala.Pit.lamp`. -/
  d : Press B
  /-- Field of `Gala` with type `Booth d E`. See `ArithmeticIntersections.Meters.Gala.Pit.host`, `ArithmeticIntersections.Meters.Gala.Pit.lamp`. -/
  b : Booth d E
  /-- Field of `Gala` with type `Venue b`. See `ArithmeticIntersections.Meters.Gala.Pit.host`, `ArithmeticIntersections.Meters.Gala.Pit.lamp`. -/
  v : Venue b
  /-- Field of `Gala` with type `v.Tour`. See `ArithmeticIntersections.Meters.Gala.Pit.lamp`, `ArithmeticIntersections.Meters.Gala.Pit.tends_m`. -/
  t : v.Tour

variable {d : Press B}

/-- A measured event over the specified world. -/
structure Soiree (d : Press B) (E : Finset Nat.Primes)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law] (W : World (d.raw E) L) where
  /-- Field of `Soiree` with type `Contract d E W`. See `ArithmeticIntersections.Meters.Soiree.gala`. -/
  deal : Contract d E W
  /-- Field of `Soiree` with type `Venue deal.booth`. See `ArithmeticIntersections.Meters.Soiree.gala`. -/
  v : Venue deal.booth
  /-- Field of `Soiree` with type `v.Tour`. See `ArithmeticIntersections.Meters.Soiree.gala`. -/
  t : v.Tour

/-- In gala, `gala` denotes `⟨_, _, y.v, y.t⟩`. See `ArithmeticIntersections.Meters.Performs`. -/
abbrev Soiree.gala {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    {W : World (d.raw E) L} (y : Soiree d E W) : Gala B E := ⟨_, _, y.v, y.t⟩

namespace Gala
variable [VerticalSystem] (g : Gala B E)

/-- In gala, `A` denotes `g.v.home`. See `ArithmeticIntersections.Meters.Gala.Pit.host`, `ArithmeticIntersections.Meters.Gala.Pit.lamp`. -/
abbrev A := g.v.home
/-- In gala, `dial` denotes `g.t.dial`. See `ArithmeticIntersections.Meters.Gala.sky`. -/
abbrev dial := g.t.dial

/-- Conditions for gala with fields `host`, `venue`. See `ArithmeticIntersections.Meters.Gala.Valid.air`, `ArithmeticIntersections.Meters.Gala.joint_of_hosts`. -/
structure Valid (S : Story.Schedule) (T : PlaceTower) (a : Archive B) : Prop where
  host : g.d.c.Hosts T a
  venue : g.v.Valid S
  regular : g.A.Regular
  broadcasts : g.dial.Broadcasting E T S

/-- No size bound on the problem; all point and flag requests realized. -/
structure FullHouse : Prop where
  all : g.v.Spacious
  owns (p : E) (s : Stock g.d.U) (x : Gleam p s) (hx : Affordable g.d.U x) (a) :
    g.dial.Recorded x a ↔ (g.v.sol.loc p).has (g.b.take p x) a

end Gala

end

open Reel

/-- Conditions for gala with fields `ordinary`, `separation`. See `ArithmeticIntersections.Meters.season`, `ArithmeticIntersections.Meters.bindSeason`. -/
structure Staff (B : Base) : Prop where
  ordinary : B.Ordinary
  separation : ∃ _ : LengthComplete B.R.N, Separating B.R.N

lemma Staff.of_valid (A : Base) [A.Valid] : Staff A := by
  obtain ⟨D,h⟩ := Base.Valid.exists_good (B := A)
  have := h.separatesAbove.complete
  exact ⟨A.ordinary, this, A.separating⟩

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

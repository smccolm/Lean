-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Booth
public import OAI.NumberTheory.Langlands.Base.Transport

/-!
# A venue for realization
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

open Node
variable [Full B.R] [HaveSun]
variable {E : Finset Nat.Primes} {d : Press B}

/-- Data for venue with fields `R`, `full`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
structure Venue (b : Booth d E) where
  /-- Field of `Venue` with type `Arith`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.dial_f`. -/
  R : Arith
  [full : Full R]
  /-- Field of `Venue` with type `Map B.R R`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.dial_f`. -/
  m : Map B.R R
  /-- Field of `Venue` with type `b.problem.Solution m`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.dial_f`. -/
  sol : b.problem.Solution m

namespace Press
variable (d : Press B)

/-- In venue, `lamp` denotes `d.lit j.m j.n j.ω`. See `ArithmeticIntersections.Meters.Press.Ready.ref`, `ArithmeticIntersections.Meters.Press.Ready.often`. -/
abbrev lamp {p : E} (j : (d.raw E).Ix p) := d.lit j.m j.n j.ω

/-- In venue, `draft` denotes `fun j => x (d.lamp j)`. See `ArithmeticIntersections.Meters.Press.Ready.eligible`, `ArithmeticIntersections.Meters.Booth.take`. -/
def draft (p : E) {s : (d.raw E).stack} (x : Gleam p s) : (d.raw E).Draft p s :=
  fun j => x (d.lamp j)

end Press

namespace Booth
variable (b : Booth d E)

/-- In venue, `take` denotes `b.W.take p s (d.draft p x)`. See `ArithmeticIntersections.Meters.Venue.Tour.records`, `ArithmeticIntersections.Meters.Venue.Tour.ownership`. -/
def take (p : E) {s : (d.raw E).stack} (x : Gleam p s) := b.W.take p s (d.draft p x)

end Booth

namespace Venue

attribute [instance] full

variable {b : Booth d E} (v : Venue b)

/-- In venue, `home` denotes `B.push v.m`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
abbrev home := B.push v.m

instance : Full v.home.R := v.full

/-- Conditions for venue with fields `covers`, `realizes`. See `ArithmeticIntersections.Meters.Venue.Tour.ownership`, `ArithmeticIntersections.Meters.Booth.Valid.spacious`. -/
structure Spacious : Prop where
  covers (p A) (x : b.W.T p A) : v.sol.Covers p x
  realizes {s X c} (h : b.req.cap s X c) : v.sol.Realizes X c


variable [VerticalSystem]

/-- Conditions for venue with fields including `booth`, `strong`. See `ArithmeticIntersections.Meters.Venue.Tour.valid`, `ArithmeticIntersections.Meters.Venue.Valid.tour`. -/
structure Valid (S : Story.Schedule) : Prop where
  booth : b.Valid S
  strong : v.m.Strong
  trimmed : Trimmed v.R
  scripts (p : E) (s : (d.raw E).stack) (x : Scripts p s) :
    v.sol.Covers p (b.take p (Scripts.project x))
  ticket (s : (d.raw E).stack) (g : Grant s) (hl : g.Listed) (c)
      (h : b.req.cap s (b.ray s (d.path E g) c) c) :
    v.sol.Realizes (b.ray s (d.path E g) c) c

end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

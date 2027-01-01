-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Playbill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Node.RealizationAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.QAPI

/-!
# The Q problem made from world budget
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

/-- In booth, `places` denotes `B.prime p`. See `ArithmeticIntersections.Meters.Gala.Pit.lamp`, `ArithmeticIntersections.Meters.Venue.Tour.snow`. -/
abbrev places (B : Base) (E : Finset Nat.Primes) (p : E) := B.prime p

/-- Data for booth with fields `e`, `req`. See `ArithmeticIntersections.Meters.Press.Good.booth`, `ArithmeticIntersections.Meters.Contract.booth`. -/
structure Contract (d : Press B) (E : Finset Nat.Primes)
    {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    (W : World (d.raw E) L) where
  /-- Field of `Contract` with type `(Press.Generic B).Embedding ((W.M p).pull L.inclR)`. See `ArithmeticIntersections.Meters.Booth.problem`. -/
  e (p) : (Press.Generic B).Embedding ((W.M p).pull L.inclR)
  /-- Field of `Contract` with type `Requests L W.M`. See `ArithmeticIntersections.Meters.Booth.req`. -/
  req : Requests L W.M
  /-- Field of `Contract` with type `(d.raw E).Path s) (c : ℝ) (p) : W.M p (L.sensorRow s)`. See `ArithmeticIntersections.Meters.Booth.ray`. -/
  ray (s) (x : (d.raw E).Path s) (c : ℝ) (p) : W.M p (L.sensorRow s)

/-- Data for booth with fields `L`, `law`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
structure Booth (d : Press B) (E : Finset Nat.Primes) where
  /-- Field of `Booth` with type `LabelCat B.R.Bs (d.raw E).stack`. See `ArithmeticIntersections.Meters.Gala.Pit.lamp`, `ArithmeticIntersections.Meters.Venue.Tour.snow`. -/
  L : LabelCat B.R.Bs (d.raw E).stack
  [law : L.Law]
  /-- Field of `Booth` with type `World (d.raw E) L`. See `ArithmeticIntersections.Meters.Gala.Pit.lamp`, `ArithmeticIntersections.Meters.Venue.Tour.snow`. -/
  W : World (d.raw E) L
  /-- Field of `Booth` with type `Contract d E W`. See `ArithmeticIntersections.Meters.Booth.ray`, `ArithmeticIntersections.Meters.Booth.req`. -/
  deal : Contract d E W

/-- In booth, `booth` denotes `⟨_, _, c⟩`. See `ArithmeticIntersections.Meters.Press.Good.booth`, `ArithmeticIntersections.Meters.Soiree.gala`. -/
abbrev Contract.booth {L : LabelCat B.R.Bs (d.raw E).stack} [L.Law]
    {W : World (d.raw E) L} (c : Contract d E W) : Booth d E := ⟨_, _, c⟩

namespace Booth

attribute [instance] law

variable (b : Booth d E)

/-- In booth, `req` denotes `b.deal.req`. See `ArithmeticIntersections.Meters.Booth.problem`. -/
abbrev req := b.deal.req
/-- In booth, `ray` denotes `b.deal.ray`. -/
abbrev ray := b.deal.ray

/-- Construction for booth used in `ArithmeticIntersections.Meters.Gala.Pit.lamp`, `ArithmeticIntersections.Meters.Venue.Tour.snow`. -/
@[instance_reducible] def problem : QProblem b.L (places B E) where
  T := b.W.T
  M := b.W.M
  old := b.W.old
  e := b.deal.e
  sun := b.W.solar
  q := b.req

variable [VerticalSystem]

/-- A ready press with a valid menu. -/
structure _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Good (d : Press B)
    (E : Finset Nat.Primes) (S : Story.Schedule) : Prop where
  ready : d.Ready
  sound : (d.raw E).Sound
  nonempty : E.Nonempty
  menu : (d.menu S E).Valid


/-- Conditions for booth with fields including `press`, `world`. See `ArithmeticIntersections.Meters.Booth.Valid.small`, `ArithmeticIntersections.Meters.Booth.Valid.spacious`. -/
structure Valid (S : Story.Schedule) : Prop where
  press : d.Good E S
  world : b.W.Good
  problem : b.problem.Good
  offers {s x c} (h : (d.menu S E).cap s x c) :
    b.req.cap s (b.ray s x c) c
  spoke {s x c} (h : (d.menu S E).cap s x c) (p) (t : ℝ) (ht : 0 ≤ t) :
    b.W.solar p (dilate t (b.ray s x c p)) =
      b.W.take p s (fun j => x p j.n j.ω j.m t)

end Booth
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Venue

/-!
# Navigation to each evaluation of a measured prime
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

variable {b : Booth d E}

namespace Venue

variable (v : Venue b)

/-- In tour, `hall` denotes `v.home.prime p`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
abbrev hall (p : Nat.Primes) := v.home.prime p

/-- Browser aimed at a particular evaluation after realization. -/
abbrev Reader (p : E) (e : (v.hall p).Eval) :=
  b.W.Browser p (v.sol.loc p) (v.hall p).sections e

/-- Data for tour with fields `read`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
structure Tour where
  /-- Field of `Tour` with type `E) (e : (v.hall p).Eval) : v.Reader p e`. See `ArithmeticIntersections.Meters.Venue.Tour.snow`, `ArithmeticIntersections.Meters.Venue.Tour.shows`. -/
  read (p : E) (e : (v.hall p).Eval) : v.Reader p e

/-- In tour, `image` denotes `v.m.bundleR.row A.asB`. See `ArithmeticIntersections.Meters.Venue.Reader.old_pitch`, `ArithmeticIntersections.Meters.Venue.Reader.reads_old`. -/
abbrev image (A : Row B.R.Bs) := v.m.bundleR.row A.asB

/-- Browser index. -/
abbrev _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Step (d : Press B) {E} (p : ↥(E : Finset Nat.Primes)) :=
  (d.raw E).Ix p

end Venue
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

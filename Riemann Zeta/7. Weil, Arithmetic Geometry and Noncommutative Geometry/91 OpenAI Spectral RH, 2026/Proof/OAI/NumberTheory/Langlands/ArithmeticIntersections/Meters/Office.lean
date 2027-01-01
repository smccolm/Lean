-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Playbill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Conservatory.Dividend

/-!
# A box office request: single comparison in one drawer
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Entropy.Comparison Filter
open scoped PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]

variable [Full B.R] {d : Press B}

open Press
variable {p : Nat.Primes}

/-- One comparison request (no path, just a visa). -/
structure Office (d : Press B) where
  /-- Field of `Office` with type `Show`. See `ArithmeticIntersections.Meters.Office.Rpos`, `ArithmeticIntersections.Meters.Office.κpos`. -/
  g : Show
  /-- Field of `Office` with type `ℕ`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.chain`. -/
  n : ℕ
  /-- Field of `Office` with type `Bank n`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.entry`. -/
  X : Bank n
  /-- Field of `Office` with type `Visa X.flat`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.entry`. -/
  V : Visa X.flat
  /-- Field of `Office` with type `Row B.R.Bs`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.chain`. -/
  A : Row B.R.Bs
  /-- Field of `Office` with type `Generic B A`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.low`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.low_bass`. -/
  f : Generic B A
  /-- Field of `Office` with type `Generic B A`. See `ArithmeticIntersections.Meters.Office.Orchestra.Plays.high`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.high_bass`. -/
  y : Generic B A
  /-- Field of `Office` with type `Row.Iso ((d.L n).cell A X) ((d.L n).cell A X)`. See `ArithmeticIntersections.Meters.Office.Side.fuse_main`, `ArithmeticIntersections.Meters.Office.Orchestra.priced`. -/
  e : Row.Iso ((d.L n).cell A X) ((d.L n).cell A X)

namespace Office

variable (o : Office d)

/-- In office, `E` denotes `o.g.E`. See `ArithmeticIntersections.Meters.Office.Side.Cast.deposit`, `ArithmeticIntersections.Meters.Office.Side.Tame`. -/
abbrev E := o.g.E
/-- In office, `P` denotes `Generic B o.A`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.of_plain`. -/
abbrev P := Generic B o.A
/-- In office, `K` denotes `d.L o.n`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.chain`. -/
abbrev K := d.L o.n

/-- Construction for office used in `ArithmeticIntersections.Meters.Office.plus_bound`, `ArithmeticIntersections.Meters.Office.Orchestra.Plays.low_bass`. -/
def plus (a : o.P) : o.P :=
  dilate (o.g.z / o.g.R)
    (coneAdd (show o.P from o.A.asB.ofScore o.A.asB.bdl.degree.hn2)
      (dilate o.g.R a))

/-- A side of the comparison. -/
structure Side where
  /-- Field of `Side` with type `ℝ`. See `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Side.Cast.deposit`. -/
  h : ℝ
  /-- Field of `Side` with type `ℝ`. See `ArithmeticIntersections.Meters.Office.Side.ply`, `ArithmeticIntersections.Meters.Office.Side.band`. -/
  u : ℝ
  /-- Field of `Side` with type `o.P`. See `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Side.Cast`. -/
  a : o.P
  /-- Field of `Side` with type `o.P`. See `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Side.Cast`. -/
  b : o.P

/-- In office, `lhs` denotes `⟨o.g.z, o.g.z, o.plus o.f, o.plus o.y⟩`. See `ArithmeticIntersections.Meters.Office.Authorized.left_balanced`, `ArithmeticIntersections.Meters.Office.Dividends`. -/
@[instance_reducible] def lhs : o.Side :=
  ⟨o.g.z, o.g.z, o.plus o.f, o.plus o.y⟩

/-- In office, `rhs` denotes `⟨o.g.κ, 1, dilate o.g.κ o.f, o.y⟩`. See `ArithmeticIntersections.Meters.Office.Authorized.right_balanced`, `ArithmeticIntersections.Meters.Office.Dividends`. -/
@[instance_reducible] def rhs : o.Side :=
  ⟨o.g.κ, 1, dilate o.g.κ o.f, o.y⟩

/-- In office, `r` denotes `(d.c.harp i).r`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.Side.Tame`. -/
abbrev r (i : d.c.Sky p) := (d.c.harp i).r
/-- In office, `k` denotes `d.k o.n i`. See `ArithmeticIntersections.Meters.Office.S`, `ArithmeticIntersections.Meters.Office.ray`. -/
abbrev k (i : d.c.Sky p) := d.k o.n i
/-- In office, `S` denotes `(o.k i).S`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.ray_rank`. -/
abbrev S (i : d.c.Sky p) := (o.k i).S

namespace Side
variable {o} (t : o.Side)

/-- In office, `a0` denotes `dilate t.h o.f`. See `ArithmeticIntersections.Meters.Office.Side.Cast`, `ArithmeticIntersections.Meters.Office.Side.score`. -/
abbrev a0 : o.P := dilate t.h o.f

variable [VerticalSystem]

/-- In office, `strip` denotes `o.V.showAt (r i) (d.listener i).e t.u z`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.Side.part`. -/
abbrev strip (i : d.c.Sky p) (z) :=
  o.V.showAt (r i) (d.listener i).e t.u z

/-- In office, `lower` denotes `t.strip i t.h`. See `ArithmeticIntersections.Meters.Office.Side.low`, `ArithmeticIntersections.Meters.Office.Side.Tame`. -/
abbrev lower (i : d.c.Sky p) := t.strip i t.h
/-- In office, `upper` denotes `t.strip i 0`. See `ArithmeticIntersections.Meters.Office.Side.Tame`, `ArithmeticIntersections.Meters.Office.Side.high`. -/
abbrev upper (i : d.c.Sky p) := t.strip i 0

/-- In office, `low` denotes `d.mark o.n i o.X (t.lower i)`. See `ArithmeticIntersections.Meters.Office.Side.score`. -/
abbrev low (i : d.c.Sky p) := d.mark o.n i o.X (t.lower i)
/-- In office, `high` denotes `d.mark o.n i o.X (t.upper i)`. See `ArithmeticIntersections.Meters.Office.Side.score`. -/
abbrev high (i : d.c.Sky p) := d.mark o.n i o.X (t.upper i)

/-- Predicate for office in terms of `UFrame`, `ArithmeticIntersections.Meters.RawFree`. -/
def Tame : Prop :=
  ∀ p ∈ o.E, ∀ i : d.c.Sky p,
    (r i).Tame Epoch.norming (t.lower i) ∧ (r i).Tame Epoch.norming (t.upper i)

end Side

variable [VerticalSystem]

/-- Conditions for office with fields including `f`, `y`. See `ArithmeticIntersections.Meters.Office.Side.cast`, `ArithmeticIntersections.Meters.Office.Casts.dividends`. -/
structure Authorized : Prop where
  f : (Generic B).Split o.f
  y : (Generic B).Split o.y
  frank : rk o.f = 0
  yrank : rk o.y = 0
  left : o.lhs.Tame
  right : o.rhs.Tame

variable [HaveSun]

/-- In office, `ray` denotes `(d.c.harp i).spread o.K (o.k i) ((B.prime p).canSun a)`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.ray_rank`. -/
abbrev ray (i : d.c.Sky p) (a : o.P) : o.S i (o.K.inclR.row o.A) :=
  (d.c.harp i).spread o.K (o.k i) ((B.prime p).canSun a)

/-- Construction for office used in `ArithmeticIntersections.Meters.Office.Side.Cast.deposit`, `ArithmeticIntersections.Meters.Office.Dividends`. -/
def Side.score {o} (t : Side (d := d) o) (i : d.c.Sky p) : ℝ :=
  dist ((o.S i).mul (o.ray i t.a) (t.low i))
    ((o.S i).act o.e ((o.S i).mul (o.ray i t.b) (t.high i))) ^ 2 -
  dist ((o.S i).mul (o.ray i t.a0) (t.low i))
    ((o.S i).mul 0 (t.high i)) ^ 2

/-- In office, `Dividends` denotes `d.c.Dividend o.g o.V.story (fun _ => o.lhs.score) (fun _ => o.rhs.score)`. See `ArithmeticIntersections.Meters.Office.Casts.dividends`, `ArithmeticIntersections.Meters.Office.Returns`. -/
def Dividends : Prop :=
  d.c.Dividend o.g o.V.story (fun _ => o.lhs.score) (fun _ => o.rhs.score)

variable (d)

/-- Goal of the inner proof. -/
def Returns : Prop :=
  ∀ o : Office d, o.Authorized → o.Dividends

end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

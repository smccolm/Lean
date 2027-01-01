-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Office
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press.Screen

/-!
# A cast on the sky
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

variable [VerticalSystem] [HaveSun]

namespace Office

variable {o : Office d}

variable (o)
/-- In cast list, `row` denotes `o.K.cell o.A o.X`. See `ArithmeticIntersections.Meters.Office.hull`, `ArithmeticIntersections.Meters.Office.chain`. -/
abbrev row := o.K.cell o.A o.X
/-- In cast list, `star` denotes `o.K.inclR.row o.A`. See `ArithmeticIntersections.Meters.Office.Side.fan`, `ArithmeticIntersections.Meters.Office.Sings`. -/
abbrev star := o.K.inclR.row o.A
/-- In cast list, `mic` denotes `o.K.sensorRow o.X`. See `ArithmeticIntersections.Meters.Office.Side.part`, `ArithmeticIntersections.Meters.Office.Side.stage`. -/
abbrev mic := o.K.sensorRow o.X
/-- In cast list, `StringSet` denotes `ℕ → Reed (Harp.port p o.A)`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.Side.cast`. -/
abbrev StringSet (p : Nat.Primes) := ℕ → Reed (Harp.port p o.A)

variable {o}

/-- The requirements on one old leg. -/
def Sings (s : o.StringSet p) (a : o.P) : Prop :=
  ∃ v : d.Frame p o.star, ∀ i,
    (v i).strip = (d.c.harp i).string o.K s ∧ image v i = o.ray i a

namespace Side

variable (t : o.Side)

/-- Conditions for cast list with fields `pos`, `tame`. See `ArithmeticIntersections.Meters.Office.Side.Cast.deposit`, `ArithmeticIntersections.Meters.Office.Authorized.left_balanced`. -/
structure Balanced : Prop where
  pos : 0 < t.h
  tame : t.Tame
  rank (p : Nat.Primes) (i : d.c.Sky p) : rk (o.ray i t.a) = rk (o.ray i t.b)
  ref (p : Nat.Primes) (i : d.c.Sky p) : rk (o.ray i t.a0) = 0

/-- In cast list, `Strip` denotes `(d.screen o.n i).Strip o.row`. See `ArithmeticIntersections.Meters.Office.Side.part`. -/
abbrev Strip (i : d.c.Sky p) := (d.screen o.n i).Strip o.row

/-- Construction for cast list used in `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Office.Side.on_stage`. -/
@[instance_reducible] def part (k : ℝ) (s : o.StringSet p) (i : d.c.Sky p) : Strip (o := o) i :=
  ((d.c.harp i).string o.K s).mul ((d.w o.n i).slate o.mic (t.strip i k))

/-- In cast list, `bill` denotes `(t.part t.h s i).raw (aid _) ((t.part 0 s' i).act g)`. See `ArithmeticIntersections.Meters.Office.Side.bill_eq`, `ArithmeticIntersections.Meters.Office.Side.Cast`. -/
abbrev bill (s s' : o.StringSet p) (g : Row.Iso o.row o.row) (i) :=
  (t.part t.h s i).raw (aid _) ((t.part 0 s' i).act g)

/-- In cast list, `caption` denotes `(t.part t.h s i).raw (aid _) (t.part 0 s' i)`. See `ArithmeticIntersections.Meters.Office.Side.caption_eq`, `ArithmeticIntersections.Meters.Office.Side.Cast`. -/
abbrev caption (s s' : o.StringSet p) (i) :=
  (t.part t.h s i).raw (aid _) (t.part 0 s' i)

/-- Casting and the local equation, before taking limits. -/
def Cast (a : d.c.Fee p) : Prop :=
  ∃ s s' r r' : o.StringSet p, Sings s t.a ∧ Sings s' t.b ∧ Sings r t.a0 ∧ Sings r' 0 ∧
    ∀ (i : d.c.Sky p), ∀ J, 0 < J → ∀ᶠ n in haze.f,
      a J n (i.rep n) =
        t.bill s s' o.e i (t.h*J) n -
        t.caption r r' i (t.h*J) n

end Side
end Office
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

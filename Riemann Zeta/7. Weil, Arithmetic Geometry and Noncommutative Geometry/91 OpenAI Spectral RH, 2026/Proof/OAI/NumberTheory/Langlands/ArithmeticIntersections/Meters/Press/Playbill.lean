-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Press
public import OAI.NumberTheory.Langlands.Degree.HN2
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSun
public import OAI.NumberTheory.Langlands.LMS.PullMore

/-!
# The press menu. Paths can be totalized in any way, provided they are eventually the issued grants.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

variable {rawFog : UFrame ℕ} [RawFree rawFog]

open Arith Measurements Filter
open scoped Ac PF.PrimeCentral _root_.Topology

variable {B : Base} [SlopeTensor B.R] [∀ v : B.ground, v.val.Central]
variable {p : Nat.Primes}

open Node
variable [Full B.R] {E : Finset Nat.Primes}

namespace Press

variable (d : Press B)

variable [VerticalSystem] [HaveSun] (S : Story.Schedule)

/-- In playbill, `Generic` denotes `B.R.generic.pull B.R.bs.inclR`. See `ArithmeticIntersections.Meters.Press.lattice`, `ArithmeticIntersections.Meters.Press.sun_eval`. -/
abbrev Generic (B : Base) [Full B.R] : LMS B.R.Bs :=
  B.R.generic.pull B.R.bs.inclR

/-- In playbill, `listener` denotes `(d.c.harp i).ear.listener`. See `ArithmeticIntersections.Meters.Press.path`, `ArithmeticIntersections.Meters.Office.Side.strip`. -/
abbrev listener (i : d.c.Sky p) := (d.c.harp i).ear.listener
/-- In playbill, `mark` denotes `(d.w n i).mark (d.k n i)`. See `ArithmeticIntersections.Meters.Office.Side.on`, `ArithmeticIntersections.Meters.Press.path`. -/
abbrev mark (n) (i : d.c.Sky p) := (d.w n i).mark (d.k n i)

/-- In playbill, `path` denotes `fun _ n i M t => d.mark n i (s n) (g n (d.listener i) M t)`. See `ArithmeticIntersections.Meters.Press.offered`, `ArithmeticIntersections.Meters.Press.Echoes`. -/
def path (E) {s : (d.raw E).stack} (g : Grant s) : (d.raw E).Path s :=
  fun _ n i M t => d.mark n i (s n) (g n (d.listener i) M t)

/-- Predicate for playbill used in `ArithmeticIntersections.Meters.Press.Ready.good`, `ArithmeticIntersections.Meters.Press.Ready.echoes_mul`. -/
def Echoes {s : (d.raw E).stack} (x : (d.raw E).Path s) (g : Grant s) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∃ m : ℝ, ∀ᶠ n in d.U.f, ∀ (p : E) (i : d.c.Sky p) M, m ≤ M →
    x p n i M t = d.path E g p n i M t

/-- Construction for playbill used in `ArithmeticIntersections.Meters.Press.offered`, `ArithmeticIntersections.Meters.Press.hn_bound`. -/
@[instance_reducible] def menu (E) : (d.raw E).Menu where
  gen := Generic B
  ray p := (B.prime p).canSun.pull B.R.bs.inclR
  hn A := A.asB.ofScore A.asB.bdl.degree.hn2
  cap s x b := ∃ g : Grant s,
    d.Echoes x g ∧ g.Paid E S d.U.f b ∧ ∃ v, g.Sailed E d.U.f v


lemma offered {s : (d.raw E).stack} (g : Grant s) {v b : ℝ}
    (hs : g.Sailed E d.U.f v) (hp : g.Paid E S d.U.f b) :
    (d.menu S E).cap s (d.path E g) b :=
  ⟨g, (fun _ _ => ⟨0, .of_forall fun _ _ _ _ _ => rfl⟩), hp, v, hs⟩

end Press
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.DigitScale
public import OAI.NumberTheory.Langlands.Digit.Ordinary
public import OAI.NumberTheory.Langlands.Digit.PPower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.OnDigit.Model
public import OAI.NumberTheory.Langlands.PrimeFact
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Script

/-!
# Ordinary frames and ordinary digit labels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

open Digit Filter

variable (o : OrdFrame)

/-- In ordinary, `replica` denotes `Replica o.labScale.family`. See `ArithmeticIntersections.OrdFrame.digit_mass`, `ArithmeticIntersections.OrdFrame.finiteRate`. -/
abbrev replica := Replica o.labScale.family

lemma finiteRate (D : o.replica) :
    o.digitScale.FiniteRate (fun i => D.seq i) := by
  obtain ⟨c, hc⟩ := D.ok
  exact ⟨c, hc.mono fun i hi => (div_le_iff₀ (o.R_pos i)).mp hi⟩

/-- In ordinary, `digit` denotes `o.digitScale.geom p _`. See `ArithmeticIntersections.OrdFrame.digit_mass`, `ArithmeticIntersections.First.Disk.meet`. -/
abbrev digit (p : ℕ) [Fact p.Prime] (D : o.replica) :
    Geometry (OShell p (fun i => D.seq i)) :=
  o.digitScale.geom p _

lemma digit_mass (p : ℕ) [Fact p.Prime] (D : o.replica) :
    (o.digit p D).mass = o.labScale.rate D.obj.lab := rfl

end OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame

/-!
# Ordinary digit model
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Filter

/-- Data for ordinary with fields `read`. See `ArithmeticIntersections.Meters.OrdinaryModel.Valid.emit`, `ArithmeticIntersections.Meters.OrdinaryModel.Valid.grades`. -/
structure OrdinaryModel (o : OrdFrame) (p : Nat.Primes) (G : Geo o.kit) where
  /-- Field of `OrdinaryModel` with type `o.replica) : OShell p (fun i => D.seq i) → State G D.obj.lab`. See `ArithmeticIntersections.Meters.OrdinaryModel.Valid.emit`, `ArithmeticIntersections.Meters.OrdinaryModel.Valid.grades`. -/
  read (D : o.replica) : OShell p (fun i => D.seq i) → State G D.obj.lab

/-- Conditions for ordinary with fields including `pos`, `rate`. See `ArithmeticIntersections.Meters.OrdinaryModel.Valid.emit`, `ArithmeticIntersections.Meters.OrdinaryModel.Valid.grades`. -/
structure OrdinaryModel.Valid {o p G} (M : OrdinaryModel o p G) (w : ℝ) : Prop where
  pos : 0 < w
  rate (A) : G.rate A = w * o.labScale.rate A
  laws (D : o.replica) [∀ i, PPower p (D.seq i)] : OnDigit w (o.digit p D) (M.read D)
  direct (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p E).valid V →
      M.read (D.prod E) (fun i => Digit.direct (U i) (V i)) = M.read D U ⊗ₑ M.read E V
  project (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
      (f : ∀ i, D.seq i →+ E.seq i) (e : Gate D.obj.lab E.obj.lab) {U} :
    D.obj.lab.Reps E.obj.lab e (fun i => f i) →
    (∀ᶠ i in o.U.f, Function.Bijective (f i)) →
    (o.digit p D).valid U →
      M.read E (fun i => Digit.project (f i) (U i)) = push e (M.read D U)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

/-!
# Scripts for ordinary digits with arbitrary shots
-/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Digit EN Lab Filter

namespace Ordinary

/-- Data for ordinary with fields `D`, `U`. See `ArithmeticIntersections.Meters.Ordinary.Name.ok`, `ArithmeticIntersections.Meters.Ordinary.samples`. -/
structure Name (o : OrdFrame) (p : Nat.Primes) where
  /-- Field of `Name` with type `o.replica`. See `ArithmeticIntersections.Meters.Ordinary.Name.ok`, `ArithmeticIntersections.Meters.Ordinary.samples`. -/
  D : o.replica
  /-- Field of `Name` with type `OShell p (fun i => D.seq i)`. See `ArithmeticIntersections.Meters.Ordinary.Name.ok`, `ArithmeticIntersections.Meters.Ordinary.samples`. -/
  U : OShell p (fun i => D.seq i)

/-- In ordinary, `ok` denotes `(∀ i, PPower p (n.D.seq i)) ∧ (o.digit p n.D).valid n.U`. See `ArithmeticIntersections.Meters.Ordinary.samples`. -/
def Name.ok {o p} (n : Name o p) : Prop :=
  (∀ i, PPower p (n.D.seq i)) ∧ (o.digit p n.D).valid n.U

variable (o : OrdFrame)

open Classical in
/-- Construction for ordinary used in `ArithmeticIntersections.Meters.Ordinary.stencil_le`, `ArithmeticIntersections.Meters.Ordinary.OT`. -/
@[instance_reducible] def samples : Samples o.kit where
  Name := Name o
  lab i := i.D.obj.lab
  sq {p} i :=
    let g := o.digit p i.D
    if i.ok then g.dSq i.U g.std else 0
  lon {p} i := if i.ok then (o.digit p i.D).cost i.U else 0

variable (Y : Shots o.kit)

/-- In ordinary, `OT` denotes `Term (samples o) Y p`. See `ArithmeticIntersections.Meters.Ordinary.read`, `ArithmeticIntersections.First.Serial`. -/
abbrev OT (p : Nat.Primes) := Term (samples o) Y p

/-- Construction for ordinary in terms of `ArithmeticIntersections.OrdFrame`, `ArithmeticIntersections.Meters.Shots`. -/
abbrev read {p : Nat.Primes} (D : o.replica) (U : OShell p (fun i => D.seq i)) :
    OT o Y p D.obj.lab :=
  .sample (S := samples o) (p := p) ⟨D, U⟩

/-- Test in the construction of ordinary. See `ArithmeticIntersections.Meters.Ordinary.script`. -/
inductive Test {p : Nat.Primes} :
    ∀ {A}, OT o Y p A → OT o Y p A → ℝ → Prop where
  | dist (D : o.replica) [∀ i, PPower p (D.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p D).valid V →
    Test (p := p) (read o Y D U) (read o Y D V) ((o.digit p D).dSq U V)
  | direct (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)] {U V} :
    (o.digit p D).valid U → (o.digit p E).valid V →
    Test (p := p)
      (read o Y (D.prod E) (fun i => Digit.direct (U i) (V i)))
      (.tens (read o Y D U) (read o Y E V)) 0
  | project (D E : o.replica) [∀ i, PPower p (D.seq i)] [∀ i, PPower p (E.seq i)]
      (f : ∀ i, D.seq i →+ E.seq i) (e : Gate D.obj.lab E.obj.lab) {U} :
    D.obj.lab.Reps E.obj.lab e (fun i => f i) →
    (∀ᶠ i in o.U.f, Function.Bijective (f i)) →
    (o.digit p D).valid U →
    Test (p := p) (read o Y E (fun i => Digit.project (f i) (U i)))
      (.push e (read o Y D U)) 0

/-- Data for ordinary with fields `test`. See `ArithmeticIntersections.Meters.Ordinary.strong_valid`, `ArithmeticIntersections.Meters.Ordinary.stencil_valid`. -/
structure Extra where
  /-- Field of `Extra` with type `Nat.Primes} {A} : Condition → OT o Y p A → OT o Y p A → ℝ → Prop`. See `ArithmeticIntersections.Meters.Ordinary.script`. -/
  test {p : Nat.Primes} {A} : Condition → OT o Y p A → OT o Y p A → ℝ → Prop

/-- Construction for ordinary used in `ArithmeticIntersections.Meters.Ordinary.strong_valid`, `ArithmeticIntersections.Meters.Ordinary.stencil_valid`. -/
@[instance_reducible] def script (E : Extra o Y) : Script o.kit where
  samples := samples o
  shots := Y
  test c x y r := (c = .always ∧ Test o Y x y r) ∨ E.test c x y r

variable {o Y}

/-- In ordinary, `model` denotes `P.sample ⟨D, U⟩`. See `ArithmeticIntersections.Meters.Ordinary.valid_of_laws`. -/
def model {E p} {G : Geo o.kit} (P : Acting (script o Y E) p (State G)) :
    OrdinaryModel o p G where
  read D U := P.sample ⟨D, U⟩

end Ordinary

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

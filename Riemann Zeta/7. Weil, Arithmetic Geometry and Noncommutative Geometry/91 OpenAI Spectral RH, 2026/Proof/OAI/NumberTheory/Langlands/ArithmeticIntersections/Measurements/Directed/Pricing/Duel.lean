-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing.RankCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Deck

/-!
# Dueling junction, clock form

Interface between finite synchronizing plan and consumers (feedback and
pair-price arguments). See paper 1 `measurements:D:separate`. Specialization
to just two directed junctions, in opposite directions. **Packed:** slack
labels instead of matrix blocks.

* Junctions connect x and y. A: x-input port, B: x-output port.
* Each junction attaches its own catalyst baths. A single junction takes
  a `Channel` from initial catalyst plus wire, to final catalyst plus wire.
* `identity` lets any biadditive operation evaluate both plain connections,
  in terms of the cases given by the bins. Plus one low-rank error term.
* Each bin has both junctions proceed x-then-y (or both y-then-x), using one
  slack label for both junctions on the x-step, and an independent slack label
  for the y-step. Testing summed independently over both.
* `HasDuels` is the plan existence assumption in this form.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

open Filter Real
open scoped Ac Topology

/-- Family of catalyst baths. -/
structure Tank (I V : Type) where
  /-- Field of `Tank` with type `I → V`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.fat`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_xy`. -/
  obj : I → V
  /-- Field of `Tank` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.bills`, `ArithmeticIntersections.Measurements.Directed.Pricing.Tank.Valid`. -/
  energy : I → ℝ

variable {I : Type} {C : Ac.{0}} [Tensor C]

/-- In duel, `Valid` denotes `Healthy t k X.obj X.energy`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Send.tank`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.fat`. -/
abbrev Tank.Valid (t : Timer I) (k : Kit C) (X : Tank I C) :=
  Healthy t k X.obj X.energy

/-- Exponential rank bounds (for non-zero rank ports). -/
structure PortBounds (t : Timer I) (k : Kit C) (A : I → C) : Prop where
  stable : Stable t k A
  logs : ∃ M, ∀ᶠ i in t.fl, 0 < k.rank (A i) ∧ |log (k.rank (A i))| ≤ M * t.N i

namespace Duel

/-- In duel, `Channel` denotes `Mor (U ⊗ₒ W) (V ⊗ₒ W)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Session.splice_through`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.across`. -/
abbrev Channel (W U V : C) :=
  Mor (U ⊗ₒ W) (V ⊗ₒ W)

/-- Emit, then consume, with the emissions surviving as final output. -/
def across {U M V W : C} (f : Mor U (M ⊗ₒ W)) (g : Mor (M ⊗ₒ W) V) :
    Channel W U V :=
  f ▷ₐ W ≫ₐ (tAssoc ..).hom ≫ₐ M ◁ₐ (tBraid W W).hom ≫ₐ (tAssoc ..).inv ≫ₐ g ▷ₐ W

/-- Data for duel with fields `a`, `b`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Movement.src`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Movement.tgt`. -/
structure Duo (I V : Type) where
  /-- Field of `Duo` with type `Tank I V`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.bills`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_xy`. -/
  a : Tank I V
  /-- Field of `Duo` with type `Tank I V`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.bills`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_xy`. -/
  b : Tank I V

/-- In duel, `energy` denotes `U.a.energy + U.b.energy`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.sourced`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.vol_size`. -/
abbrev Duo.energy (U : Duo I C) : I → ℝ := U.a.energy + U.b.energy

/-- Data for duel with fields `emit`, `take`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.separate`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.branch_xy`. -/
structure XStep (S : Label I) (A B : I → C) (U V : Duo I C) where
  /-- Field of `XStep` with type `I) : S i → Mor (U.a.obj i) (V.a.obj i ⊗ₒ A i)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.XStep.left`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.run`. -/
  emit (i : I) : S i → Mor (U.a.obj i) (V.a.obj i ⊗ₒ A i)
  /-- Field of `XStep` with type `I) : S i → Mor (U.b.obj i ⊗ₒ B i) (V.b.obj i)`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.XStep.right`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.run`. -/
  take (i : I) : S i → Mor (U.b.obj i ⊗ₒ B i) (V.b.obj i)

/-- Data for duel with fields `take`, `emit`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.branch_xy`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.branch_yx`. -/
structure YStep (S : Label I) (A B : I → C) (U V : Duo I C) where
  /-- Field of `YStep` with type `I) : S i → Mor (U.a.obj i ⊗ₒ A i) (V.a.obj i)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_xy`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_yx`. -/
  take (i : I) : S i → Mor (U.a.obj i ⊗ₒ A i) (V.a.obj i)
  /-- Field of `YStep` with type `I) : S i → Mor (U.b.obj i) (V.b.obj i ⊗ₒ B i)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_xy`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.play_yx`. -/
  emit (i : I) : S i → Mor (U.b.obj i) (V.b.obj i ⊗ₒ B i)

/-- Bin in the construction of duel. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.branch_shut`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.bills`. -/
inductive Bin (S : Label I) (A B : I → C) (U V : Duo I C)
  | xy (M : Duo I C) (x : XStep S A B U M) (y : YStep S A B M V)
  | yx (M : Duo I C) (x : XStep S A B M V) (y : YStep S A B U M)

variable {A B : I → C} {U V : Duo I C} {S : Label I}

/-- Effective channels. Label s used at x, l at y. -/
def Bin.chanA (b : Bin S A B U V) (i : I) (s l : S i) :
    Channel (A i) (U.a.obj i) (V.a.obj i) :=
  match b with
  | .xy _ x y => across (x.emit i s) (y.take i l)
  | .yx _ x y => y.take i l ≫ₐ x.emit i s

/-- Construction for duel used in `ArithmeticIntersections.Measurements.Directed.Junction.Rig.Schedule.cBxy`, `ArithmeticIntersections.Measurements.Directed.Junction.Rig.Schedule.cByx`. -/
def Bin.chanB (b : Bin S A B U V) (i : I) (s l : S i) :
    Channel (B i) (U.b.obj i) (V.b.obj i) :=
  match b with
  | .xy _ x y => x.take i s ≫ₐ y.emit i l
  | .yx _ x y => across (y.emit i l) (x.take i s)

/-- Conditions for duel with fields including `srcA`, `srcB`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Movement.src`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Movement.tgt`. -/
structure Movement (t : Timer I) (k : Kit C) (U V : Duo I C) (r : ℝ) : Prop where
  srcA : U.a.Valid t k
  srcB : U.b.Valid t k
  tgtA : V.a.Valid t k
  tgtB : V.b.Valid t k
  rateA : Rate t (V.a.energy - U.a.energy) (-r)
  rateB : Rate t (V.b.energy - U.b.energy) r
  balance : U.energy = V.energy

/-- Data for duel with fields `free`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.XStep.Valid.left`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.XStep.Valid.right`. -/
structure XStep.Valid (t : Timer I) (k : Kit C) (x : XStep S A B U V) (r : ℝ) : Prop
    extends Movement t k U V r where
  free : ∀ᶠ i in t.fl, ∀ s, k.Free (x.emit i s) ∧ k.Free (x.take i s)

/-- Data for duel with fields `free`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.YStep.Valid.shut`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.YStep.Valid.toMovement`. -/
structure YStep.Valid (t : Timer I) (k : Kit C) (y : YStep S A B U V) (r : ℝ) : Prop
    extends Movement t k U V r where
  free : ∀ᶠ i in t.fl, ∀ s, k.Free (y.take i s) ∧ k.Free (y.emit i s)

/-- Construction for duel used in `ArithmeticIntersections.Measurements.Directed.PairTest.Split.bills`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.stable`. -/
def Bin.Valid (t : Timer I) (k : Kit C) : Bin S A B U V → Prop
  | .xy _ x y => ∃ r, x.Valid t k r ∧ y.Valid t k (-r)
  | .yx _ x y => ∃ r, x.Valid t k r ∧ y.Valid t k (-r)

/-- Data for duel with fields including `bins`, `fin`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.identity`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`. -/
structure Plan (A B : I → C) where
  /-- Field of `Plan` with type `Type`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.uniform`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.estimate`. -/
  bins : Type
  [fin : Finite bins]
  /-- Field of `Plan` with type `Label I`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.uniform`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.estimate`. -/
  S : Label I
  /-- Field of `Plan` with type `Duo I C`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.uniform`. -/
  src : Duo I C
  /-- Field of `Plan` with type `Duo I C`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.uniform`. -/
  tgt : Duo I C
  /-- Field of `Plan` with type `Arr src.a.obj tgt.a.obj`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.identity`. -/
  qa : Arr src.a.obj tgt.a.obj
  /-- Field of `Plan` with type `Arr src.b.obj tgt.b.obj`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.identity`. -/
  qb : Arr src.b.obj tgt.b.obj
  /-- Field of `Plan` with type `bins → Bin S A B src tgt`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.uniform`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.estimate`. -/
  bin : bins → Bin S A B src tgt
  /-- Field of `Plan` with type `I) : Channel (A i) (src.a.obj i) (tgt.a.obj i)`. See `ArithmeticIntersections.Measurements.Directed.PairTest.Split.identity`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Identity`. -/
  err (i : I) : Channel (A i) (src.a.obj i) (tgt.a.obj i)

attribute [instance] Plan.fin

/-- Predicate for duel used in `ArithmeticIntersections.Measurements.Directed.PairTest.Split.identity`, `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Beam.identity`. -/
def Plan.Identity (p : Plan A B) (i : I) : Prop :=
  ∀ {G : Type} [AddCommGroup G]
    (f : Channel (A i) (p.src.a.obj i) (p.tgt.a.obj i) →
      Channel (B i) (p.src.b.obj i) (p.tgt.b.obj i) → G),
    (∀ x x' y, f (x+x') y = f x y + f x' y) →
    (∀ x y y', f x (y+y') = f x y + f x y') →
    f (p.qa i ▷ₐ _) (p.qb i ▷ₐ _) =
      (∑ᶠ b, ∑ᶠ s, ∑ᶠ l, f ((p.bin b).chanA i s l) ((p.bin b).chanB i s l))
        + f (p.err i) (p.qb i ▷ₐ _)

/-- Boundary connector, clean and seeing a substantial rank. -/
structure Witness (t : Timer I) (k : Kit C) (o : Observation I C)
    (X Y : Tank I C) (q : Arr X.obj Y.obj) : Prop where
  src : X.Valid t k
  tgt : Y.Valid t k
  balance : X.energy = Y.energy
  free : ∀ᶠ i in t.fl, k.Free (q i)
  atom (c) : ∀ᶠ j in o.fl,
    let i := o.proj j
    k.rank (X.obj i) / 2 ≤
      ((o.read j).law (.leaf _ c) (.leaf _ c) (q i)).real {0}

/-- Conditions for duel with fields including `slack`, `qa`. See `ArithmeticIntersections.Measurements.Directed.Pricing.Duel.Plan.Valid.spark`, `ArithmeticIntersections.Measurements.Directed.PairTest.Split.win`. -/
structure Plan.Valid (t : Timer I) (k : Kit C) (o : Observation I C)
    (p : Plan A B) (ε T : ℝ) : Prop where
  slack : Small t p.S ε
  qa : Witness t k o p.src.a p.tgt.a p.qa
  qb : Witness t k o p.src.b p.tgt.b p.qb
  valid b : (p.bin b).Valid t k
  identity : ∀ᶠ i in t.fl, p.Identity i
  through : ∀ᶠ i in t.fl,
    Through k (p.err i) (k.rank (p.src.a.obj i) * exp (-T*t.N i))

end Duel

/-- Predicate for duel used in `ArithmeticIntersections.Measurements.Directed.Pricing.issued`, `ArithmeticIntersections.Measurements.Directed.Pricing.calibrate`. -/
def HasDuels (t : Timer I) (k : Kit C) (o : Observation I C) : Prop :=
  ∀ {A B}, PortBounds t k A → PortBounds t k B →
    ∀ {ε T}, 0 < ε → 0 < T →
    ∃ p : Duel.Plan A B, p.Valid t k o ε T

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Pricing

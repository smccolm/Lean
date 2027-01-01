-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template.Regular
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal.Input
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Arrow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Scene.Record
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Blur
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Reel.Stretch

/-!
# Price interpolation with literal matrices

Criterion (Paper 1 §64). At a finite price sample, interpolate recipes
for probes and literal frames together. The result used is weak
subharmonicity for a supremum using **blurred** choices of literal frames.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open BLine OC Filter
open scoped Ac Topology

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]

namespace Reel.Request

variable (r : Request p)

/-- In bill, `wire` denotes `.leaf (r.block.space s r.a)`. See `ArithmeticIntersections.Measurements.Template.Splicing.propagate`, `ArithmeticIntersections.Reel.Request.act`. -/
abbrev wire (s : Scale) : Wire s :=
  .leaf (r.block.space s r.a)

variable (I : Incarnation s C (QpBar p))

/-- In bill, `act` denotes `I.map (r.wire s) (r.wire s) (F.hom.stretch s r.a)`. See `ArithmeticIntersections.Reel.Request.printSet`. -/
abbrev act (F : Twist p r.block r.block) :=
  I.map (r.wire s) (r.wire s) (F.hom.stretch s r.a)

/-- In bill, `printSet` denotes `r.act I '' r.blur δ z`. -/
def printSet (δ : ℝ) (z : Ground p) : Set (Mor (I.obj (r.wire s)) (I.obj (r.wire s))) :=
  r.act I '' r.blur δ z

end Reel.Request

namespace Measurements.Template

open Reel _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator

variable (I : Incarnation s C (QpBar p))

/-- Family of sets of possible frames (realized arrows). -/
abbrev Prints (W : Wire s) := Ground p → Set (Mor (I.obj W) (I.obj W))

variable {I} {S : StudyOf p} {U V : Region p} {W W' : Wire s}


/-- In bill, `pair` denotes `fun z => Set.image2 (· ⊗ₐ ·) (P z) (P' z)`. See `ArithmeticIntersections.Measurements.Template.Prints.Poster.pair`, `ArithmeticIntersections.Patchwork.CameraEye.Flash.prod`. -/
def Prints.pair (P : Prints I W) (P' : Prints I W') : Prints I (W.pair W') :=
  fun z => Set.image2 (· ⊗ₐ ·) (P z) (P' z)

/-- Admissible frame families. -/
inductive Shows (I : Incarnation s C (QpBar p)) (S : StudyOf p) (U : Region p) :
    ∀ W, Prints I W → Prop
  | id (W : Wire s) : Shows I S U W (fun _ => {aid _})
  | pair {W W' : Wire s} {P : Prints I W} {P' : Prints I W'} : Shows I S U W P → Shows I S U W' P' →
      Shows I S U (W.pair W') (P.pair P')
  | blur {r : Request p} {δ} : r.Good S U → 0 < δ → δ ≤ r.f.radius →
      Shows I S U (r.wire s) (r.printSet I δ)

namespace Shows

variable {P : Prints I W} (h : Shows I S U W P)
include h

lemma mono (i : V ⊆ U) : Shows I S V W P := by
  induction h with
  | id => exact .id _
  | pair _ _ ih ih' => exact .pair ih ih'
  | blur h a b => exact .blur (h.mono i) a b

lemma nonempty {z} (hz : pt z ∈ U) : (P z).Nonempty := by
  induction h with
  | id => exact Set.singleton_nonempty _
  | pair _ _ ih ih' => exact ih.image2 ih'
  | blur h a _ => exact (h.blur_nonempty a hz).image _

lemma eventually_eq {z} (hz : pt z ∈ U) : ∀ᶠ x in 𝓝 z, P x = P z := by
  induction h with
  | id => exact .of_forall fun _ => rfl
  | pair _ _ ih ih' =>
    filter_upwards [ih, ih'] with _ a b using congrArg₂ (Set.image2 _) a b

  | blur h a _ =>
    filter_upwards [h.blur_local a hz] with _ e using congrArg (Set.image _) e

end Shows

variable {good : C → Prop} {N : Type}

/-- Bill recipe with controller score and possibly correlated frame choices. -/
structure Bill (q : Scene C (RayStar N) good) (I : Incarnation s C (QpBar p)) where
  /-- Field of `Bill` with type `Wire s`. See `ArithmeticIntersections.Measurements.Template.Bill.lot_price`, `ArithmeticIntersections.Measurements.Template.Bill.stake_price`. -/
  W : Wire s
  /-- Field of `Bill` with type `C`. See `ArithmeticIntersections.Measurements.Template.Bill.game`, `ArithmeticIntersections.Measurements.Template.Bill.stake`. -/
  Z : C
  /-- Field of `Bill` with type `ℝ`. See `ArithmeticIntersections.Measurements.Template.Bill.game`, `ArithmeticIntersections.Measurements.Template.Bill.stake`. -/
  height : ℝ
  /-- Field of `Bill` with type `Type`. See `ArithmeticIntersections.Measurements.Template.Bill.game_pay`, `ArithmeticIntersections.Measurements.Template.Bill.lot_price`. -/
  L : Type
  [finL : Finite L]
  /-- Field of `Bill` with type `Type`. See `ArithmeticIntersections.Measurements.Template.Bill.lot_price`, `ArithmeticIntersections.Measurements.Template.Bill.game`. -/
  Tag : Type
  [finTag : Finite Tag]
  /-- Field of `Bill` with type `Type`. See `ArithmeticIntersections.Measurements.Template.Bill.game_pay`, `ArithmeticIntersections.Measurements.Template.Bill.lot_price`. -/
  Color : Type
  [finColor : Finite Color]
  /-- Field of `Bill` with type `L → Tag`. See `ArithmeticIntersections.Measurements.Template.Bill.game`, `ArithmeticIntersections.Measurements.Template.Bill.stake`. -/
  ctrl : L → Tag
  /-- Field of `Bill` with type `Tag → Color`. See `ArithmeticIntersections.Measurements.Template.Bill.game_pay`, `ArithmeticIntersections.Measurements.Template.Bill.game`. -/
  color : Tag → Color
  /-- Field of `Bill` with type `Ground p → Tag → ℝ`. See `ArithmeticIntersections.Measurements.Template.Bill.game_pay`, `ArithmeticIntersections.Measurements.Template.Bill.lot_price`. -/
  score : Ground p → Tag → ℝ
  /-- Field of `Bill` with type `Color → Prints I W`. See `ArithmeticIntersections.Measurements.Template.Bill.lot_price`, `ArithmeticIntersections.Measurements.Template.Bill.stake_price`. -/
  prints : Color → Prints I W
  /-- Field of `Bill` with type `Ground p → Probe q.data L`. See `ArithmeticIntersections.Measurements.Template.Bill.background`, `ArithmeticIntersections.Measurements.Template.Bill.stake_price`. -/
  Y : Ground p → Probe q.data L
  /-- Field of `Bill` with type `L → Mor (I.obj W) Z`. See `ArithmeticIntersections.Measurements.Template.Bill.game`, `ArithmeticIntersections.Measurements.Template.Bill.stake`. -/
  arrow : L → Mor (I.obj W) Z

attribute [instance] Bill.finL Bill.finTag Bill.finColor

variable {q : Scene C (RayStar N) good}
  {f : Frame s} {r : Reader s (QpBar p) N q.data}


namespace Bill

variable (b : Bill q I)

/-- In bill, `Mix` denotes `b.Color → Mor (I.obj b.W) (I.obj b.W)`. See `ArithmeticIntersections.Measurements.Template.Bill.lot_price`, `ArithmeticIntersections.Measurements.Template.Bill.stake_mono`. -/
abbrev Mix := b.Color → Mor (I.obj b.W) (I.obj b.W)

/-- Construction for bill used in `ArithmeticIntersections.Measurements.Template.Bill.lot_price`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.token_price`. -/
def token (z : Ground p) (m : b.Mix) : Probe q.data b.L :=
  q.arrow (.leaf (I.obj b.W) 0) (.leaf b.Z b.height)
    (fun l => m (b.color (b.ctrl l)) ≫ₐ b.arrow l) *
      (b.Y z * q.score (0, 0) b.ctrl (b.score z))

/-- In bill, `price` denotes `⨆ m : b.Mix, ⨆ _ : ∀ c, m c ∈ b.prints c z, (b.token z m).price`. See `ArithmeticIntersections.Measurements.Template.Bill.upper`, `ArithmeticIntersections.Measurements.Template.Bill.lot_price`. -/
def price (z : Ground p) : EReal :=
  ⨆ m : b.Mix, ⨆ _ : ∀ c, m c ∈ b.prints c z, (b.token z m).price

/-- Conditions for bill with fields including `height`, `target`. See `ArithmeticIntersections.Measurements.Template.Bill.tests`, `ArithmeticIntersections.Measurements.Template.Bill.upper`. -/
structure Valid (R : Reserve f r) (S : StudyOf p) (U : Region p) : Prop where
  height : 0 ≤ b.height
  target : good b.Z
  score (t) : HarmOn U (fun z => b.score z t)
  shows (c) : Shows I S U b.W (b.prints c)
  informed : R.Informed S U b.Y

end Bill

/-- Conditions for bill with fields `law`, `compatible`. See `ArithmeticIntersections.Measurements.Template.Tuned.inc`, `ArithmeticIntersections.Measurements.Template.Bill.upper`. -/
structure Tuned (I : Incarnation s C (QpBar p)) (R : Reserve f r) : Prop where
  law : R.Law
  compatible : Compatible q.toPrice good (localBudget f p) I
  read : ∀ {L : Type} [Finite L] (A B : Slots s) (T : Tag N) (M),
    Valid (localBudget f p) (.ofSlots A) (.ofSlots B) T (L := L) M →
    let u := fun l i => I.map A.wire B.wire (M l i)
    Legal good (A.ports I.atom) (B.ports I.atom) T.fmt T.score u ∧
      r.read _ _ _ M = q.token (A.ports I.atom) (B.ports I.atom) T.fmt T.score u

/-- Conditions for bill with fields `interpolate`. See `ArithmeticIntersections.Patchwork.mkAtomAPI`, `ArithmeticIntersections.Patchwork.Camera.sample_test`. -/
class BillInterpolation : Prop where
  interpolate {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
      {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
      {I : Incarnation s C (QpBar p)} {f : Frame s} {r : Reader s (QpBar p) N q.data}
      {R : Reserve f r} {S : StudyOf p} {U : Region p} {b : Bill q I} :
    Tuned I R → S.Admissible → IsOpen U → U ⊆ S.region → b.Valid R S U →
    ∀ (d : EReal) (g : Ground p → ℝ),
      (∀ z, pt z ∈ U → (g z : EReal) = max d (b.price z)) →
      (∀ x ∈ U, ∃ c, ∀ᶠ z in x.cn, |g z| ≤ c) → WPSHOn U g

end Measurements.Template
end OAI.NumberTheory.Langlands.ArithmeticIntersections

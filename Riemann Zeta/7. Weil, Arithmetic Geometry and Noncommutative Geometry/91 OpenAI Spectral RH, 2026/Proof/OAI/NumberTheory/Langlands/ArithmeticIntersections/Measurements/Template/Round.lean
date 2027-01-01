-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bill
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PrimeMatch

/-!
# Round and settlement

A round aims to lower-bound the bill at a center point: read a licensed
deck, combine with a frame and a scored control tag, and price this
against cash. It can be fought with *offers* — licenses and frames
(e.g. originating from boundary points), quoting an upper bound.

Settlement criterion: Given recovery of deck values at the level of
*polynomials* (after plugging signals but before extraction), via
legal decks for these offers and composing frames, bound the round
price by the quotes and costs of recovery. Recovery uses also a register,
which the resulting sum must preserve.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

open OC Filter _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Literal Oscillator
open scoped Ac

variable {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
  {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
  {I : Incarnation s C (QpBar p)}
  {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}

theorem Tuned.inc (t : Tuned I R) : I.Law Mat.Small := by
  have e : @(localBudget f p).Matrix = @Mat.Small _ _ _ := by
    funext _ _ _
    exact propext (localBudget_matrix_iff f)
  rw [← e]
  exact t.compatible.incarnation

/-- In round, `Stock` denotes `T → Mat W.space W.space (QpBar p)`. See `ArithmeticIntersections.Measurements.Template.Round.Stocks`, `ArithmeticIntersections.Measurements.Template.Bill.GameStock`. -/
abbrev Stock (p : ℕ) [Fact p.Prime] (W : Wire s) (T : Type) :=
  T → Mat W.space W.space (QpBar p)

/-- Data for round with fields including `L`, `labels`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.streams`. -/
structure Round (I : Incarnation s C (QpBar p)) (_R : Reserve f r) where
  /-- Field of `Round` with type `Type`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.both_mul`. -/
  L : Type
  [labels : Finite L]
  /-- Field of `Round` with type `Cap s p N L`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.pair_accept`. -/
  cap : Cap s p N L
  /-- Field of `Round` with type `cap.Signal`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.pair`. -/
  z : cap.Signal
  /-- Field of `Round` with type `cap.Pack`. See `ArithmeticIntersections.Measurements.Template.Round.Tape.goal_pair`, `ArithmeticIntersections.Measurements.Template.Round.Tape.track_pair`. -/
  g : cap.Pack
  /-- Field of `Round` with type `Trial (RayStar N) good L`. See `ArithmeticIntersections.Measurements.Template.Round.cash_pair`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.Within.tiles`. -/
  cash : Trial (RayStar N) good L
  /-- Field of `Round` with type `Type`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.pay_pair`. -/
  T : Type
  [tags : Finite T]
  /-- Field of `Round` with type `L → T`. See `ArithmeticIntersections.Measurements.Template.Round.Valid.center`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.Within.before`. -/
  ctrl : L → T
  /-- Field of `Round` with type `T → ℝ`. See `ArithmeticIntersections.Measurements.Template.Round.stamps`, `ArithmeticIntersections.Measurements.Template.Round.Valid.center`. -/
  score : T → ℝ
  /-- Field of `Round` with type `Slots s`. See `ArithmeticIntersections.Measurements.Template.Round.pay_pair`, `ArithmeticIntersections.Measurements.Template.Round.Valid.runnable`. -/
  Y : Slots s
  /-- Field of `Round` with type `Stock p Y.wire T`. See `ArithmeticIntersections.Measurements.Template.Round.Bids`, `ArithmeticIntersections.Measurements.Template.Round.pair`. -/
  stock : Stock p Y.wire T
  /-- Field of `Round` with type `Ports C`. See `ArithmeticIntersections.Measurements.Template.Round.Valid.runnable`, `ArithmeticIntersections.Measurements.Template.Round.pay`. -/
  V : Ports C
  /-- Field of `Round` with type `L → Mor (I.obj Y.wire) V.obj`. See `ArithmeticIntersections.Measurements.Template.Round.run`, `ArithmeticIntersections.Measurements.Template.Round.pair`. -/
  post : L → Mor (I.obj Y.wire) V.obj

attribute [instance] Round.labels Round.tags

namespace Round

variable (a : Round I R)

/-- In round, `Stocks` denotes `Stock p a.Y.wire a.T`. See `ArithmeticIntersections.Measurements.Template.Round.pay_pair`, `ArithmeticIntersections.Measurements.Template.Round.Valid.runnable`. -/
abbrev Stocks := Stock p a.Y.wire a.T

/-- In round, `run` denotes `I.map a.Y.wire a.Y.wire (M (a.ctrl l)) ≫ₐ a.post l`. See `ArithmeticIntersections.Measurements.Template.Round.Valid.runnable`, `ArithmeticIntersections.Measurements.Template.Round.pay`. -/
abbrev run (M : a.Stocks) (l : a.L) :=
  I.map a.Y.wire a.Y.wire (M (a.ctrl l)) ≫ₐ a.post l

/-- In round, `pay` denotes `q.arrow (a.Y.ports I.atom) a.V (a.run M) * (y * q.score (0, 0) a.ctrl score)`. See `ArithmeticIntersections.Measurements.Template.Round.pay_pair`, `ArithmeticIntersections.Measurements.Template.Bill.game_pay`. -/
def pay (M : a.Stocks) (score : a.T → ℝ) (y : Probe q.data a.L) :=
  q.arrow (a.Y.ports I.atom) a.V (a.run M) * (y * q.score (0, 0) a.ctrl score)

/-- In round, `probe` denotes `a.pay a.stock a.score (q.ofTrial a.cash * a.cap.read r a.z a.g)`. See `ArithmeticIntersections.Measurements.Template.Round.price_pair`, `ArithmeticIntersections.Measurements.Template.Round.Valid.start`. -/
def probe :=
  a.pay a.stock a.score (q.ofTrial a.cash * a.cap.read r a.z a.g)

/-- Conditions for round with fields including `played`, `legal`. See `ArithmeticIntersections.Measurements.Template.Round.pay_pair`, `ArithmeticIntersections.Measurements.Template.Round.after_post`. -/
structure Valid : Prop where
  played : a.cap.Valid f a.z a.g
  legal : a.g.Legal f a.cap.weight
  small (t) : (a.stock t).Small
  now (i) : a.Y.time i = 0
  later (i) : 0 ≤ a.V.time i
  good : a.V.Good good

/-- Sites covering this round, including recovery registers at time 0. -/
structure Covers (w : Finset (Book N)) : Prop where
  zero : (0, 0) ∈ w
  input : (a.cap.input.ports I.atom).On w
  output : (a.cap.output.ports I.atom).On w
  tag : a.cap.tag.fmt.On w
  target : a.V.On w
  cashIn : a.cash.A.On w
  cashOut : a.cash.B.On w
  cashTag : a.cash.F.On w

/-- A valid round whose center deck also comes with a license. -/
structure Licensed : Prop extends a.Valid where
  license : ∃ u v, R.accept a.cap a.z u v

/-- Data for round with fields including `z`, `stock`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.Valid.pair`, `ArithmeticIntersections.Measurements.Template.Round.Bids`. -/
structure Offer where
  /-- Field of `Offer` with type `a.cap.Signal`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.spun`. -/
  z : a.cap.Signal
  /-- Field of `Offer` with type `a.Stocks`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`, `ArithmeticIntersections.Measurements.Template.Round.Bids`. -/
  stock : a.Stocks
  /-- Field of `Offer` with type `a.T → ℝ`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`, `ArithmeticIntersections.Measurements.Template.Round.Offer.delta`. -/
  score : a.T → ℝ
  /-- Field of `Offer` with type `Probe q.data a.L`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`. -/
  credit : Probe q.data a.L
  /-- Field of `Offer` with type `Probe q.data a.L`. See `ArithmeticIntersections.Measurements.Template.Round.Rotor.Within.tiles`, `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`. -/
  fund : Probe q.data a.L
  /-- Field of `Offer` with type `ℝ`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.pair`, `ArithmeticIntersections.Measurements.Template.Round.Tape.goal`. -/
  rate : ℝ

variable {a}

/-- Conditions for round with fields `small`, `credit`. See `ArithmeticIntersections.Measurements.Template.Round.Offer.Valid.pair`. -/
structure Offer.Valid (o : a.Offer) : Prop where
  small (t) : (o.stock t).Small
  credit : q.ofTrial a.cash ≤ o.credit
  license : R.accept a.cap o.z o.credit o.fund
  price : (a.pay o.stock o.score o.fund).price ≤ o.rate

/-- Controller score change after expenses. -/
def Offer.delta (o : a.Offer) (budget : ℝ) (t) := a.score t - o.score t - budget

/-- Register. -/
abbrev wheel (s : Scale) : Space s where
  grade := 1
  basis i := Fin (s.K i)
  bound := ⟨1, .of_forall fun _ => by simp⟩

/-- In round, `reg` denotes `.leaf (wheel s) 0`. See `ArithmeticIntersections.Measurements.Template.Round.wheel_one`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.before_entry`. -/
abbrev reg (s : Scale) : Slots s := .leaf (wheel s) 0

/-- In round, `slots` denotes `a.Y.pair ((reg s).pair a.g.slots)`. See `ArithmeticIntersections.Measurements.Template.Round.SlotsMat`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.deck`. -/
abbrev slots (a : Round I R) := a.Y.pair ((reg s).pair a.g.slots)
/-- In round, `SlotsMat` denotes `Mat a.slots.wire.space a.slots.wire.space (Poly p a.cap.Var)`. -/
abbrev SlotsMat (a : Round I R) :=
  Mat a.slots.wire.space a.slots.wire.space (Poly p a.cap.Var)

/-- Data for round with fields `offer`, `budget`. See `ArithmeticIntersections.Measurements.Template.Round.after_post`, `ArithmeticIntersections.Measurements.Template.Round.after_extraction`. -/
structure Rotor (a : Round I R) where
  /-- Field of `Rotor` with type `a.Offer`. See `ArithmeticIntersections.Measurements.Template.Round.Rotor.Within.tiles`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.tag`. -/
  offer : a.Offer
  /-- Field of `Rotor` with type `ℝ`. See `ArithmeticIntersections.Measurements.Template.Round.Rotor.tag`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.deck`. -/
  budget : ℝ
  /-- Field of `Rotor` with type `a.g.Flag → a.T → a.SlotsMat`. See `ArithmeticIntersections.Measurements.Template.Round.Rotor.deck`, `ArithmeticIntersections.Measurements.Template.Round.Rotor.spun`. -/
  gate : a.g.Flag → a.T → a.SlotsMat

/-- Construction for round in terms of `OC.Scale`, `Ac`. -/
abbrev Rotor.deck (e : a.Rotor) : a.cap.Pack where
  Flag := a.g.Flag × a.T
  score j := a.g.score j.1 + e.offer.delta e.budget j.2
  slots := a.slots
  val j := e.gate j.1 j.2

/-- Valid rotor costing (all-in) at most P. -/
structure Rotor.Within (e : a.Rotor) (P : ℝ) : Prop where
  valid : e.offer.Valid
  legal : e.deck.Legal f a.cap.weight
  bound : e.offer.rate + e.budget ≤ P

/-- Recovery polynomial after application of frame. -/
def Rotor.spun (e : a.Rotor) (j t i y x h k v u) :=
  ∑ z, e.offer.stock t i y z •
    a.cap.plug e.offer.z (e.gate j t i (z, h, v) (x, k, u))

/-- Predicate for round used in `ArithmeticIntersections.Measurements.Template.Round.after_post`, `ArithmeticIntersections.Measurements.Template.Round.Tape.recovers`. -/
def Recovers {J : Type} [Fintype J] (e : J → a.Rotor) : Prop :=
  ∀ᶠ i in s.U, ∀ j t y x h k v u,
    (a.stock t i y x * Mat.id (wheel s) i h k) • a.cap.plug a.z (a.g.val j i v u) =
      ∑ b, (e b).spun j t i y x h k v u

theorem Valid.runnable (t : Tuned I R) (h : a.Valid) (M : a.Stocks) :
    Runnable good (a.Y.ports I.atom) a.V (a.run M) := by
  refine ⟨?_, h.good, fun _ => .forward fun i j => (h.now i).le.trans (h.later j)⟩
  intro i
  change good (a.Y.wire.objects I.atom i)
  rw [Wire.objects_apply]
  exact t.compatible.good _

end Round

/-- Settlement in the construction of round. See `ArithmeticIntersections.Measurements.Template.amplifier`, `ArithmeticIntersections.Measurements.Template.settlement`. -/
class Settlement : Prop where
  bound
      {p : ℕ} [Fact p.Prime] {s : Scale} {C : Ac.{0}} [Tensor C]
      {good : C → Prop} {N : Type} {q : Scene C (RayStar N) good}
      {I : Incarnation s C (QpBar p)}
      {f : Frame s} {r : Reader s (QpBar p) N q.data} {R : Reserve f r}
      {a : Round I R} {w : Finset (Book N)} {J : Type} [Fintype J]
      {e : J → a.Rotor} {P : ℝ} :
    Tuned I R → a.Valid → a.Covers w → (∀ b, (e b).Within P) → Round.Recovers e →
      a.probe.price ≤ ((P + q.width w * Real.log (Nat.card J) : ℝ) : EReal)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Template

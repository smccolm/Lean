-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Mix.Scene.SceneEdge
public import OAI.NumberTheory.Langlands.ED.Mix.Income
public import OAI.NumberTheory.Langlands.SlotsSetup
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.RunSetup.Setup

/-! # Estimates to prove on the jet edge model -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith

namespace Scene

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

variable (D : Scene s)

/-- In scene api, `full` denotes `R.rank (D.high z).obj = u ∧ D.deck.d (D.high z) ≤ d`. See `ED.Mix.Scene.Exact`. -/
def full (z) (u d : ℝ) :=
  R.rank (D.high z).obj = u ∧ D.deck.d (D.high z) ≤ d

/-- In scene api, `budget` denotes `IntervalBudget D.deck (D.low z) (D.high z)`. See `ED.Mix.Scene.Cost`. -/
def budget (z) :=
  IntervalBudget D.deck (D.low z) (D.high z)

variable (l w g)

/-- In scene api, `fits` denotes `D.jetLow l w g ≤ D.jetHigh l w g`. See `ED.Mix.swing`, `ED.Mix.Scene.Cost`. -/
def fits := D.jetLow l w g ≤ D.jetHigh l w g

/-- In scene api, `rank` denotes `R.rank (D.jetHigh l w g).obj`. See `ED.Mix.Scene.Cost`, `ED.Mix.Scene.Exact`. -/
def rank := R.rank (D.jetHigh l w g).obj

/-- In scene api, `d` denotes `(D.deck.tensor (l.slots.slot w g)).d (D.jetHigh l w g)`. See `ED.Mix.Scene.Cost`, `ED.Mix.Scene.Exact`. -/
def d := (D.deck.tensor (l.slots.slot w g)).d (D.jetHigh l w g)

variable (s) in
/-- Predicate for scene api used in `ED.Mix.exactLow`, `ED.Mix.RealField.exact_forecast`. -/
def Exact : Prop :=
  ∀ D : Scene s, D.fits l w g →
    ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
      (∀ z ∈ tsupport g, D.full z u (f z)) →
      D.rank l w g = t.mult * g.mass * u →
      D.d l w g ≤ ↑(u * (l.slots.slot w g).deg + t.mult * income g f)

variable (s) in
/-- Predicate for scene api used in `ED.Mix.costLow`, `ED.Mix.RealField.cost_forecast`. -/
def Cost (k : TimeGroup G → ℝ) (p : ℝ) : Prop :=
  ∀ D : Scene s, D.fits l w g →
    ∀ {u : ℝ} {f : TimeGroup G → ℝ}, 0 ≤ u → Continuous f →
      (∀ z ∈ tsupport g, D.budget z (k z) u (f z)) →
      D.rank l w g ≤ t.mult * g.mass * u ∧
        D.d l w g ≤ ↑(u * (l.slots.slot w g).deg + t.mult * income g f +
          p * (t.mult*g.mass*u - D.rank l w g))

end Scene

/-- Scene api in the construction of scene api. See `ED.Mix.ofScene`, `ED.Mix.sceneProof`. -/
class SceneAPI : Prop where
  exact_bound
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SecondCountableTopology G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
      (h : SlotSetup l s) (w : ℝ) {g : Profile G} (ok : l.SlotOK 0 g) :
    Scene.Exact l s w g
  cost_bound
      {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
      [IsCompactLie G]
      {R : Arith} [Ambient R]
      {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {m : PrimeMotion P G}
      (h : l.UnitPhase m) (w : ℝ) {g : Profile G} (ok : l.SlotOK 0 g) :
    ∃ C : ℝ, ∀ c n : ℝ, 0 ≤ n →
      Scene.Cost l m.sample (w + c) g (fun z => n + z.scale * c) (n+C)

end OAI.NumberTheory.Langlands.ED.Mix

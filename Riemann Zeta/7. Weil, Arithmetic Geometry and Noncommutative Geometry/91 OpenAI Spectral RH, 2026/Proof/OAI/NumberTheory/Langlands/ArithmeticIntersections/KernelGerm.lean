-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.MeasureTheory.Langlands.InMeasureFilter
public import OAI.MeasureTheory.Langlands.MapOrZero
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.HorizonLaw

/-!
# Return germs

Paper 1, §23.7 `transfer:germ`. We allow the ultrafilter on *all*
prime-evaluation pairs, then impose retention/selection by an eventual
condition. The `good` property exactly discards events as specified in
the manuscript (see `OAI.MeasureTheory.Langlands.inMeasureFilter.le_iff`).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory TimeGroup
open scoped Topology ENNReal

/-- Evaluation spaces over primes. -/
class HasPrimeEvals (α : Type*) where
  /-- Space of evaluations of the given object at the prime `p`. -/
  PEval (P : α) (p : Nat.Primes) : Type
  space (P : α) (p : Nat.Primes) : MeasurableSpace (PEval P p)
  /-- Measure on the prime evaluation space. -/
  pLaw (P : α) (p : Nat.Primes) : @Measure (PEval P p) (space P p)

export HasPrimeEvals (PEval pLaw)
attribute [instance_reducible, instance] HasPrimeEvals.space

variable {α : Type*} [HasPrimeEvals α]

/-- Probability condition. -/
class ProbEvals (P : α) : Prop where
  isProb (p : Nat.Primes) : IsProbabilityMeasure (pLaw P p)

attribute [instance] ProbEvals.isProb

/-- Prime-evaluation pairs. -/
abbrev PPoint (P : α) := Σ p, PEval P p

/-- Base measure on prime-evaluation pairs. -/
def pBeta (P : α) : Measure (PPoint P) :=
  Measure.sum fun p => ENNReal.ofReal (deltaPrime p) •
    Measure.map (Sigma.mk p) (pLaw P p)

/-- Indices (shift, prime, evaluation). -/
abbrev PIndex (P : α) := ℝ × PPoint P

/-- Return time. -/
def pTime {P : α} (i : PIndex P) : ℝ := logPrime i.2.1 - i.1

/-- A return germ. -/
structure ReturnGerm (P : α) where
  /-- Field of `ReturnGerm` with type `Ultrafilter (PIndex P)`. See `ArithmeticIntersections.ReturnGerm.base`, `ArithmeticIntersections.ReturnGerm.filter`. -/
  ultra : Ultrafilter (PIndex P)
  tendsto_atTop : Tendsto Prod.fst ultra.toFilter atTop
  /-- Field of `ReturnGerm` with type `ℝ`. See `ArithmeticIntersections.ReturnGerm.theta`. -/
  time : ℝ
  tendsto_time : Tendsto pTime ultra.toFilter (𝓝 time)
  good : ultra.toFilter ≤ inMeasureFilter (ultra.map Prod.fst) (fun _ => pBeta P)

namespace ReturnGerm

variable {P : α}

/-- In kernel germ, `filter` denotes `γ.ultra.toFilter`. See `ArithmeticIntersections.PrimeMotion.selected_sample`, `ArithmeticIntersections.ReturnGerm.lim`. -/
abbrev filter (γ : ReturnGerm P) := γ.ultra.toFilter
/-- In kernel germ, `base` denotes `γ.ultra.map Prod.fst`. -/
abbrev base (γ : ReturnGerm P) := γ.ultra.map Prod.fst

/-- Limit of an observable (used in compact or bounded settings). -/
def lim (γ : ReturnGerm P) {X : Type*} [TopologicalSpace X] [Nonempty X]
    (f : PIndex P → X) : X := limUnder γ.filter f

end ReturnGerm

/-- Motion and selected event. -/
structure Sample (P : α) (G : Type*) where
  /-- Field of `Sample` with type `Nat.Primes) : PEval P p → G`. See `ArithmeticIntersections.Sample.IsMeasurable.law_eq_smul_map`, `ArithmeticIntersections.PrimeMotion.sample_h`. -/
  h (p : Nat.Primes) : PEval P p → G
  /-- Field of `Sample` with type `Nat.Primes) : Set (PEval P p)`. See `ArithmeticIntersections.Sample.IsMeasurable.law_eq_smul_map`, `ArithmeticIntersections.PrimeMotion.mem_sample_sel`. -/
  sel (p : Nat.Primes) : Set (PEval P p)

variable {P : α} {G : Type*}

namespace Sample

/-- In kernel germ, `event` denotes `{q | q.2 ∈ s.sel q.1}`. See `ArithmeticIntersections.PrimeMotion.mem_sample_event`, `ArithmeticIntersections.ReturnGerm.Selected`. -/
def event (s : Sample P G) : Set (PPoint P) := {q | q.2 ∈ s.sel q.1}

/-- In kernel germ, `uses` denotes `{p | (s.sel p).Nonempty}`. See `ArithmeticIntersections.PrimeMotion.sample_uses`. -/
def uses (s : Sample P G) : Set Nat.Primes := {p | (s.sel p).Nonempty}

/-- In kernel germ, `theta` denotes `(Multiplicative.ofAdd (pTime i), s.h i.2.1 i.2.2)`. -/
def theta (s : Sample P G) (i : PIndex P) : TimeGroup G :=
  (Multiplicative.ofAdd (pTime i), s.h i.2.1 i.2.2)

variable [MeasurableSpace G]

/-- Scaled selected motion law at a prime. -/
def law (s : Sample P G) (scale : ℝ) (p : Nat.Primes) : Measure G :=
  ENNReal.ofReal scale • mapOrZero (s.h p) ((pLaw P p).restrict (s.sel p))

/-- Conditions for kernel germ with fields `measurable_h`, `measurable_sel`. See `ArithmeticIntersections.Sample.IsHorizon.toIsMeasurable`, `ArithmeticIntersections.Sample.IsMeasurable.law_eq_smul_map`. -/
structure IsMeasurable (s : Sample P G) : Prop where
  measurable_h (p : Nat.Primes) : Measurable (s.h p)
  measurable_sel (p : Nat.Primes) : MeasurableSet (s.sel p)

theorem IsMeasurable.law_eq_smul_map {s : Sample P G} (h : s.IsMeasurable)
    (scale : ℝ) (p : Nat.Primes) :
    s.law scale p =
      ENNReal.ofReal scale • ((pLaw P p).restrict (s.sel p)).map (s.h p) := by
  rw [law, mapOrZero_eq_map (h.measurable_h p).aemeasurable]

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]

/-- Horizon law (measure part only; no arithmetic place requirements). -/
structure IsHorizon (s : Sample P G) (scale : ℝ) : Prop extends s.IsMeasurable where
  pos : 0 < scale
  horizon : HorizonLaw (s.law scale)

end Sample

namespace ReturnGerm

/-- In kernel germ, `Selected` denotes `∀ᶠ i in γ.filter, i.2 ∈ s.event`. See `ArithmeticIntersections.PrimeMotion.selected_sample`, `ArithmeticIntersections.Sample.Matching`. -/
def Selected (γ : ReturnGerm P) (s : Sample P G) : Prop :=
  ∀ᶠ i in γ.filter, i.2 ∈ s.event

/-- In kernel germ, `theta` denotes `(Multiplicative.ofAdd γ.time, γ.lim fun i => s.h i.2.1 i.2.2)`. See `ArithmeticIntersections.Sample.Matching`. -/
def theta (γ : ReturnGerm P) [TopologicalSpace G] [Nonempty G] (s : Sample P G) :
    TimeGroup G :=
  (Multiplicative.ofAdd γ.time, γ.lim fun i => s.h i.2.1 i.2.2)

end ReturnGerm

end OAI.NumberTheory.Langlands.ArithmeticIntersections

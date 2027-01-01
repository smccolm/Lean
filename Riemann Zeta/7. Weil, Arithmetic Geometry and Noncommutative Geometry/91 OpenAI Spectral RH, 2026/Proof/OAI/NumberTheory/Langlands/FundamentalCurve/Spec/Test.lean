-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Rotation
public import OAI.NumberTheory.Langlands.CocycleBasic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Deviation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Frame calibration: input data

Upstream hypotheses for metric rigidity and calibration. The frame cocycle is on a neutral spectator; it
calibrates **products** of elliptic families ("tests") indexed by
finite lists of marks that carry both labels and a commutation with
this cocycle.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections Arith ED MeasureTheory
open scoped Ac

variable {R : Arith} {P : R.B}

/-- In test, `Clear` denotes `∀ E, MeasurableSet E → Bundle.Clear A (m.cell E)`. See `FundamentalCurve.Spec.clear_all`, `FundamentalCurve.Spec.Clear.post`. -/
def Clear {Y : Type} [MeasurableSpace Y] {A : R.B} (m : Label A Y) : Prop :=
  ∀ E, MeasurableSet E → Bundle.Clear A (m.cell E)

/-- Conditions for test with fields `neutral`, `cocycle`. See `FundamentalCurve.Spec.Edge.post`, `FundamentalCurve.Spec.Edge.weak`. -/
structure Edge {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (r : Label (P ⊗ₒ P) G) : Prop where
  neutral : Bundle.Neutral P
  cocycle : (wires R).IsCocycle P r
  clear : Clear r

/-- Integer mark row applied to columns. -/
def combo {d V : Type} [Fintype d] [AddCommGroup V] (x : d → ℤ) (y : d → V) : V :=
  ∑ i, x i • y i

variable [Division] {d d' : Type} [Fintype d] [Fintype d']
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (s : Scalar R) (r : Label (P ⊗ₒ P) (Rotation V))

/-- Framed list labelled by one column per mark. -/
abbrev Test (P : R.B) (d V : Type) [Fintype d] [MeasurableSpace V] :=
  FramedList P d (d → V)

/-- The real diagonal price condition on a woven pair. -/
def HasMetric (F : Test P d V) (F' : Test P d' V) : Prop :=
  ∀ (x : d → ℤ) (x' : d' → ℤ) E, MeasurableSet E →
    let z : d ⊕ d' → ℂ := fun i => (Sum.elim x x' i : ℤ)
    (F.crossPrice s F' r z z E).re =
      ∫ y in E, ‖combo x y.1.1 + y.2 (combo x' y.1.2)‖ ^ 2 ∂(F.weave F' r).law

/-- Conditions for test with fields `valid`, `compact`. See `FundamentalCurve.Spec.Partner.post`, `FundamentalCurve.Spec.Setting.rigid`. -/
structure Partner (F : Test P d V) (B : Test P d' V) : Prop where
  valid : F.Valid s r
  compact : ∃ K, IsCompact K ∧ ∀ᵐ y ∂F.m.law, y ∈ K
  neutral : Bundle.Neutral (F.full 0)
  metric : HasMetric s r F B

/-- Data for test with fields `spans`. See `FundamentalCurve.Spec.Setting.surj`, `FundamentalCurve.Spec.GoodSlot.corr`. -/
structure Reference (F : Test P d V) : Prop extends Partner s r F F where
  spans : ∀ᵐ y ∂F.m.law, Submodule.span ℝ (Set.range y) = ⊤

/-- Test width corresponding to a square. -/
def theta (q : ℚ) (x : d → ℤ) : Width d :=
  q • Width.sq (fun i => (x i : GaussRat))

/-- In test, `score` denotes `q * ‖combo x y‖ ^ 2`. See `FundamentalCurve.Spec.latent_eq`, `FundamentalCurve.Spec.Model.ae_score`. -/
def score (q : ℚ) (x : d → ℤ) (y : d → V) : ℝ :=
  q * ‖combo x y‖ ^ 2

/-- Exact calibration in calls. -/
def Firm (F : Test P d V) : Prop :=
  ∀ q x t,
    Bundle.dPlus (F.full (theta q x)) t =
      brank (F.full 0) * ∫ y, max (score q x y - t) 0 ∂F.m.law

/-- Upper call bound. -/
def VisibleCall (F : Test P d V) (x : d → ℤ) (t : ℝ) : Prop :=
  Bundle.dPlus (F.full (theta (-2) x)) t ≤
    brank (F.full 0) * ∫ y, max (score (-2) x y - t) 0 ∂F.m.law

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

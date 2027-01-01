-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Requests
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Stack.GermSG
public import OAI.NumberTheory.Langlands.LMS.Section
public import OAI.NumberTheory.Langlands.Mean.Mass
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Node input: raw systems and requests

Paper 1 realization F, "Changing the origin and comparing the two scales" and
"The height bound from the price inequality". This file is an interface for making
the second-limit step; first-limit systems are `Raw`. These are unrebased metric
systems. Rebasing is determined by a section `heat`. Sample probabilities can be
just finitely additive (`Mean`). We ask only for `spread` of **scalar bounded**
old points, a raw evaluation.

Raw requests (`menu`) are a predicate on data at all places etc., including the
claimed cost. `Valid` requires a comparison inequality at two scales,
**already after replacing the prices by distances**, but not yet using agreement
of measured asymptotics with their reparametrizations (base zM versus M).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

open MeasureTheory ProbabilityTheory Filter Meters LMS
open scoped Topology SG

variable {I : Type} {C : Ac.{0}} [Tensor C] [Rows C]

/-- Any free filter frame for the outer (baseline) limit. -/
structure BaseFrame where
  /-- Field of `BaseFrame` with type `UFrame ℕ`. See `ArithmeticIntersections.Node.Raw.V`. -/
  filter : UFrame ℕ
  free : filter.f ≤ atTop

/-- In raw, `standard` denotes `⟨UFrame.omega,UFrame.omega_le_atTop⟩`. -/
def BaseFrame.standard : BaseFrame := ⟨UFrame.omega,UFrame.omega_le_atTop⟩

/-- Raw samples (finite stages of the node limit). -/
structure Raw (I : Type) (C : Ac.{0}) [Tensor C] [Rows C] where
  /-- Field of `Raw` with type `BaseFrame`. See `ArithmeticIntersections.Node.Raw.V`. -/
  outer : BaseFrame
  /-- Field of `Raw` with type `UFrame ℕ`. See `ArithmeticIntersections.Node.Raw.big_stage`, `ArithmeticIntersections.Node.Raw.tendsto_stage`. -/
  U : UFrame ℕ
  /-- Field of `Raw` with type `I → LMS C`. See `ArithmeticIntersections.Node.Raw.Menu.castRay`, `ArithmeticIntersections.Node.World.Budget`. -/
  O : I → LMS C
  /-- Field of `Raw` with type `I → ℕ → Type`. See `ArithmeticIntersections.Node.Raw.seed_ae`, `ArithmeticIntersections.Node.Raw.Reads.integral`. -/
  Ω : I → ℕ → Type
  /-- Field of `Raw` with type `∀ i n, Mean (Ω i n)`. See `ArithmeticIntersections.Node.Raw.μ'`, `ArithmeticIntersections.Node.Raw.Menu.Comparison`. -/
  μ : ∀ i n, Mean (Ω i n)
  /-- Field of `Raw` with type `ℕ → SG.{0,0}`. See `ArithmeticIntersections.Node.Raw.old`, `ArithmeticIntersections.Node.Raw.Path`. -/
  G : ℕ → SG.{0,0}
  /-- Field of `Raw` with type `∀ n, LabelCat C (G n)`. See `ArithmeticIntersections.Node.Raw.old`, `ArithmeticIntersections.Node.Raw.Path`. -/
  K : ∀ n, LabelCat C (G n)
  [law : ∀ n, (K n).Law]
  /-- Field of `Raw` with type `Ω i n) : LMS (K n).cat`. See `ArithmeticIntersections.Node.Raw.old`, `ArithmeticIntersections.Node.Raw.Path`. -/
  S (i n) (ω : Ω i n) : LMS (K n).cat
  /-- Field of `Raw` with type `ℝ → (S i n ω).Section`. See `ArithmeticIntersections.Node.Raw.base`, `ArithmeticIntersections.Node.Raw.Ix.ref`. -/
  heat (i n ω) : ℝ → (S i n ω).Section
  /-- Field of `Raw` with type `O i A → (S i n ω).pull (K n).inclR A`. See `ArithmeticIntersections.Node.Raw.Menu.castRay`. -/
  spread (i n ω) {A} : O i A → (S i n ω).pull (K n).inclR A

namespace Raw
attribute [instance] law
variable (P : Raw I C)

/-- In raw, `old` denotes `(P.S i n ω).pull (P.K n).inclR`. -/
abbrev old (i n ω) := (P.S i n ω).pull (P.K n).inclR
/-- In raw, `stack` denotes `Stack.sg P.U P.G`. See `ArithmeticIntersections.Node.Raw.Path`, `ArithmeticIntersections.Node.Raw.base`. -/
abbrev stack := Stack.sg P.U P.G

/-- Conditions for raw with fields including `zero`, `act`. -/
structure Spreads (i n ω) : Prop where
  zero (A) : P.spread i n ω (0 : P.O i A) = 0
  act {A B} (e : Row.Iso A B) (x : P.O i A) (hx : IsScalarBound 0 x) :
    P.spread i n ω ((P.O i).act e x) = (P.old i n ω).act e (P.spread i n ω x)
  shift {A} (x : P.O i A) (hx : IsScalarBound 0 x) (r : ℝ) :
    P.spread i n ω (shift x r) = shift (P.spread i n ω x) r
  sum {A B} (h : Row.Same A B) (x : P.O i A) (y : P.O i B)
      (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    P.spread i n ω ((P.O i).sum h x y) =
      (P.old i n ω).sum h (P.spread i n ω x) (P.spread i n ω y)
  mul {A B} (x : P.O i A) (y : P.O i B) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    P.spread i n ω ((P.O i).mul x y) = (P.old i n ω).mul (P.spread i n ω x) (P.spread i n ω y)

/-- Conditions for raw with fields including `pure`, `heat_rk`. -/
structure Sound : Prop where
  pure (i n ω) : (P.S i n ω).Pure
  heat_rk (i n ω M A) : rk (P.heat i n ω M A) = 0
  heat_old (i n ω M A) : P.heat i n ω M ((P.K n).inclR.row A) = 0
  spreads (i n ω) : P.Spreads i n ω
  mean (i n) {A} (x y : P.O i A) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    P.μ i n (fun ω => dist (P.spread i n ω x) (P.spread i n ω y) ^ 2) = dist x y ^ 2

/-- In raw, `sensor` denotes `(P.K n).sensorRow (s n)`. See `ArithmeticIntersections.Node.Raw.Path`, `ArithmeticIntersections.Node.Raw.base`. -/
abbrev sensor (s : P.stack) (n) := (P.K n).sensorRow (s n)
/-- In raw, `Path` denotes `∀ i n ω, ℝ → ℝ → P.S i n ω (P.sensor s n)`. See `ArithmeticIntersections.Node.Raw.PathGood`, `ArithmeticIntersections.Node.Raw.Menu.score`. -/
abbrev Path (s : P.stack) := ∀ i n ω, ℝ → ℝ → P.S i n ω (P.sensor s n)
/-- In raw, `base` denotes `P.heat i n ω M (P.sensor s n)`. See `ArithmeticIntersections.Node.Raw.PathGood`, `ArithmeticIntersections.Node.Raw.Menu.score`. -/
abbrev base (s : P.stack) (i n ω M) := P.heat i n ω M (P.sensor s n)

/-- In raw, `Moves` denotes `∃ c : ℝ, ∀ a b : ℝ, m ≤ a → m ≤ b → dist (f a) (f b) ^ 2 = c * (a - b)^2`. See `ArithmeticIntersections.Node.Raw.PathGood`. -/
def Moves {X : Type} [Dist X] (f : ℝ → X) (m : ℝ) : Prop :=
  ∃ c : ℝ, ∀ a b : ℝ, m ≤ a → m ≤ b → dist (f a) (f b) ^ 2 = c * (a - b)^2

/-- Path tests: regularity, geodesic in temperature and time. -/
def PathGood {s} (x : P.Path s) : Prop :=
  ∃ v : ℕ → ℝ, (∃ v₀ : ℝ, Tendsto v P.U.f (𝓝 v₀)) ∧
    ∀ t u : ℝ, 0 ≤ t → 0 ≤ u → ∃ m : ℝ, ∀ᶠ n in P.U.f, ∀ i ω,
      Moves (fun M => x i n ω M t) m ∧
      ∀ M, m ≤ M →
      x i n ω M 0 = P.base s i n ω M ∧
      rk (x i n ω M t) = 0 ∧
      displacement (P.base s i n ω M) (x i n ω M t) =
        gaussianReal 0 (dist (P.base s i n ω M) (x i n ω M t) ^ 2).toNNReal ∧
      dist (x i n ω M t) (x i n ω M u)^2 = v n * (t-u)^2

/-- Arithmetic-free budget data and request predicate. -/
structure Menu where
  /-- Field of `Menu` with type `LMS C`. See `ArithmeticIntersections.Node.Raw.Menu.score`, `ArithmeticIntersections.Node.Raw.Menu.castRay`. -/
  gen : LMS C
  [cone : gen.Cone]
  /-- Field of `Menu` with type `I) : gen.Solar (P.O i)`. See `ArithmeticIntersections.Node.Raw.Menu.castRay`, `ArithmeticIntersections.Node.World.Budget`. -/
  ray (i : I) : gen.Solar (P.O i)
  /-- Field of `Menu` with type `∀ A, gen A`. See `ArithmeticIntersections.Node.Raw.Menu.Comparison`, `ArithmeticIntersections.Node.World.Budget`. -/
  hn : ∀ A, gen A
  /-- Field of `Menu` with type `P.stack) : P.Path s → ℝ → Prop`. See `ArithmeticIntersections.Node.Raw.Menu.Comparison`, `ArithmeticIntersections.Node.World.Budget`. -/
  cap (s : P.stack) : P.Path s → ℝ → Prop

attribute [instance] Menu.cone

/-- In raw, `RowAut` denotes `∀ n, Row.Iso ((P.K n).cell A (s n)) ((P.K n).cell A (s n))`. See `ArithmeticIntersections.Node.Raw.Menu.score`, `ArithmeticIntersections.Node.Raw.Menu.Comparison`. -/
abbrev RowAut (A) (s : P.stack) :=
  ∀ n, Row.Iso ((P.K n).cell A (s n)) ((P.K n).cell A (s n))

namespace Menu
variable {P} (q : P.Menu)

/-- In raw, `castRay` denotes `P.spread i n ω (q.ray i f)`. See `ArithmeticIntersections.Node.Raw.Menu.score`. -/
abbrev castRay (i n ω) {A} (f : q.gen A) := P.spread i n ω (q.ray i f)

variable {s : P.stack} {A : Row C} in

/-- Excess squared distance against identity comparison. -/
def score (x : P.Path s) (g : P.RowAut A s)
    (a b a₀ : q.gen A) (M t : ℝ) (i n) (ω : P.Ω i n) : ℝ :=
  let S := P.S i n ω
  let X := x i n ω M t
  let o := P.base s i n ω M
  dist (S.mul (q.castRay i n ω a) X) (S.act (g n) (S.mul (q.castRay i n ω b) o)) ^ 2 -
    dist (S.mul (q.castRay i n ω a₀) X) (S.mul 0 o) ^ 2

variable [Fintype I]

/-- Two-scale comparison, after converting `pf` to a distance bound. -/
def Comparison : Prop :=
  let R : ℝ := Fintype.card I
  ∀ {s} (x : P.Path s) (c), q.cap s x c →
    ∀ {A} (f y : q.gen A), q.gen.Split f → rk f = 0 → q.gen.Split y → rk y = 0 →
    ∀ (g : P.RowAut A s) (i : I) (t ε : ℝ), 0 < t → 0 < ε →
    ∃ L : ℝ, 0 < L ∧
      ∀ z : ℝ, 0 < z →
      ∀ᶠ M : ℝ in atTop, ∀ᶠ n in P.U.f, ∀ᶠ ω in (P.μ i n).ae,
        R / (2 * z^2 * L) * q.score x g
            (dilate (z / R) (coneAdd (q.hn A) (dilate (R * L) f)))
            (dilate (z / R) (coneAdd (q.hn A) (dilate R y)))
            (dilate (z * L) f)
            (z * M) (z * L) i n ω -
          1 / (2 * t) * ∑ j, P.μ j n (q.score x g (dilate t f) y (dilate t f) M t j n)
        ≤ c + ε

/-- Conditions for raw with fields including `hn_bound`, `ray_dist_zero`. -/
structure Valid : Prop where
  hn_bound (A) : IsScalarBound 0 (q.hn A)
  ray_dist_zero (i n ω) {A} (x : q.gen A) (hx : IsScalarBound 0 x) :
    dist (q.castRay i n ω x) 0 = dist x 0
  ray_dist (i n ω) {A} (x y : q.gen A) (hx : IsScalarBound 0 x) (hy : IsScalarBound 0 y) :
    dist (q.castRay i n ω x) (q.castRay i n ω y) ≤ dist x y
  good {s x c} (h : q.cap s x c) : P.PathGood x
  zero (s) : q.cap s (fun i n ω M _ => P.base s i n ω M) 0
  scale {s x c} (h : q.cap s x c) (r : ℝ) (hr : 0 < r) :
    q.cap s (fun i n ω M t => x i n ω M (r * t)) (r * c)
  mul {s s' x y c d} (h : q.cap s x c) (h' : q.cap s' y d) :
    q.cap (s ⋄₉ s') (fun i n ω M t =>
      (P.S i n ω).act ((P.K n).sensorMul (s n) (s' n))
        ((P.S i n ω).mul (x i n ω M t) (y i n ω M t))) (c + d)
  comparison : q.Comparison

end Menu
end Raw
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Node

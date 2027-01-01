-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Sigma.Order
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Stop and round: accounting

Part of Lemma fc:alignment:array (second point); see also the cited BSDRank
chapter on "Stopping and rounding". Two blocks of degree tests, a finite
grading carrying label means, an Euler discrepancy e and two variance ledgers.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

/-- In card, `Plane` denotes `Fin 2 → ℝ`. See `FundamentalCurve.Spindle.wave_sq`, `FundamentalCurve.Spindle.cast_add`. -/
abbrev Plane := Fin 2 → ℝ

/-- Coefficients on `x²`, `y²`, `(x+y)²`. -/
abbrev Triple := Fin 3 → ℝ

/-- In card, `form` denotes `g 0 * x 0 * y 0 + g 1 * x 1 * y 1 + g 2 * (x 0 + x 1) * (y 0 + y 1)`. See `FundamentalCurve.Spindle.diag`. -/
def form (g : Triple) (x y : Plane) : ℝ :=
  g 0 * x 0 * y 0 + g 1 * x 1 * y 1 + g 2 * (x 0 + x 1) * (y 0 + y 1)

/-- In card, `diag` denotes `form g x x`. See `FundamentalCurve.Spindle.qReal_duo`, `FundamentalCurve.Spindle.Coupon.back`. -/
def diag (g : Triple) (x : Plane) : ℝ := form g x x

/-- In card, `det` denotes `t 0 * t 1 + (t 0 + t 1) * t 2`. See `FundamentalCurve.Spindle.Coupon.penny`, `FundamentalCurve.Mirror.Letterpress.expand`. -/
def det (t : Triple) : ℝ := t 0 * t 1 + (t 0 + t 1) * t 2

/-- In card, `isZ` denotes `∀ j, ∃ z : ℤ, (z : ℝ) = t j`. See `FundamentalCurve.Spindle.SparkWalk.mint`, `FundamentalCurve.Spindle.SparkWalk.harden`. -/
def isZ (t : Triple) : Prop := ∀ j, ∃ z : ℤ, (z : ℝ) = t j

/-- One filtration choice. Ranks and averages are in rank-one units. -/
structure Card where
  /-- Field of `Card` with type `Type`. See `FundamentalCurve.Spindle.etch`, `FundamentalCurve.Spindle.Draw.avg`. -/
  Ω : Type
  [fin : Fintype Ω]
  [ord : LinearOrder Ω]
  /-- Field of `Card` with type `Ω → ℝ`. See `FundamentalCurve.Spindle.Card.avg`, `FundamentalCurve.Spindle.Card.tree`. -/
  r : Ω → ℝ
  /-- Field of `Card` with type `Ω → Triple`. See `FundamentalCurve.Spindle.Coupon.back`, `FundamentalCurve.Spindle.SparkWalk.g_add`. -/
  g : Ω → Triple
  /-- Field of `Card` with type `Ω → Triple`. See `FundamentalCurve.Spindle.Draw.tree`, `FundamentalCurve.Spindle.Draw.scale`. -/
  t : Ω → Triple
  /-- Field of `Card` with type `Plane → Plane → ℝ`. See `FundamentalCurve.Spindle.Card.tree`, `FundamentalCurve.Spindle.Card.scale`. -/
  e : Plane → Plane → ℝ
  /-- Field of `Card` with type `Plane → ℝ`. See `FundamentalCurve.Spindle.Card.tree`, `FundamentalCurve.Spindle.Card.scale`. -/
  v : Plane → ℝ
  /-- Field of `Card` with type `Plane → ℝ`. See `FundamentalCurve.Spindle.Draw.tree`, `FundamentalCurve.Spindle.Draw.scale`. -/
  w : Plane → ℝ

attribute [instance] Card.fin Card.ord

namespace Card

/-- In card, `avg` denotes `∑ i, C.r i * f i`. See `FundamentalCurve.Spindle.Draw.avg`, `FundamentalCurve.Spindle.Coupon.back`. -/
def avg (C : Card) (f : C.Ω → ℝ) : ℝ := ∑ i, C.r i * f i

/-- Conditions for card with fields `nn`, `mass`. See `FundamentalCurve.Spindle.Draw.legal`, `FundamentalCurve.Spindle.Etching.replace`. -/
structure Legal (C : Card) : Prop where
  nn (i : C.Ω) : 0 ≤ C.r i
  mass : ∑ i, C.r i = 1
  g (j) : C.avg (fun i => C.g i j) = 0
  t (j) : C.avg (fun i => C.t i j) = 0

/-- In card, `dt` denotes `C.avg fun i => det (C.t i)`. See `FundamentalCurve.Spindle.SparkWalk.dt_tree`, `FundamentalCurve.Spindle.SparkWalk.dt_scale`. -/
def dt (C : Card) : ℝ := C.avg fun i => det (C.t i)

/-- In card, `cross` denotes `C.avg fun i => diag (C.g i) x * diag (C.t i) y`. See `FundamentalCurve.Spindle.SparkWalk.cross_tree`, `FundamentalCurve.Spindle.SparkWalk.cross_scale`. -/
def cross (C : Card) (x y : Plane) : ℝ := C.avg fun i => diag (C.g i) x * diag (C.t i) y

/-- In card, `gpow` denotes `C.avg fun i => (C.g i j)^n`. See `FundamentalCurve.Spindle.SparkWalk.mint`, `FundamentalCurve.Spindle.SparkWalk.harden`. -/
def gpow (C : Card) (j : Fin 3) (n : ℕ) : ℝ := C.avg fun i => (C.g i j)^n
/-- In card, `tpow` denotes `C.avg fun i => (C.t i j)^n`. See `FundamentalCurve.Spindle.SparkWalk.active`, `FundamentalCurve.Spindle.SparkWalk.t2_tree`. -/
def tpow (C : Card) (j : Fin 3) (n : ℕ) : ℝ := C.avg fun i => (C.t i j)^n

/-- Construction for card used in `FundamentalCurve.Spindle.scale_box`, `FundamentalCurve.Spindle.Draw.scale`. -/
def scale (C : Card) (a b : ℝ) : Card :=
  { C with
    g := fun i => a • C.g i
    t := fun i => b • C.t i
    e := a^2 • C.e
    v := a^2 • C.v
    w := b^2 • C.w }

/-- Tensoring, second choice can depend on first outcome. -/
def tree (C : Card) (d : C.Ω → Card) : Card where
  Ω := Lex ((i : C.Ω) × (d i).Ω)
  r z := C.r (ofLex z).1 * (d (ofLex z).1).r (ofLex z).2
  g z := C.g (ofLex z).1 + (d (ofLex z).1).g (ofLex z).2
  t z := C.t (ofLex z).1 + (d (ofLex z).1).t (ofLex z).2
  e x y := C.e x y + C.avg fun i => (d i).e x y
  v x := C.v x + C.avg fun i => (d i).v x
  w x := C.w x + C.avg fun i => (d i).w x

/-- Conditions for card with fields `t`, `e`. See `FundamentalCurve.Spindle.Coupon.back`, `FundamentalCurve.Spindle.SparkWalk.run`. -/
structure Back (C : Card) : Prop where
  t : C.t = 0
  e : C.e = 0
  v : C.v = 0
  w : C.w = 0

end Card

/-- A bank is an ensemble of equipment boxes. All cards in a box run on
the same equipment (carrier, probes). -/
abbrev Bank := Set (Set Card)

/-- A unit coin. The idle option and the two-point option. -/
structure Move (C : Card) (s : Triple) : Prop where
  g : C.g = 0
  e : C.e = 0
  v : C.v = 0
  w : C.w = 0
  t (i : C.Ω) : C.t i = s ∨ C.t i = -s

/-- Conditions for card with fields `legal`, `coin`. See `FundamentalCurve.Spindle.store_open`, `FundamentalCurve.Spindle.SparkWalk.run`. -/
structure OpenBank (B : Bank) : Prop where
  legal : ∀ X ∈ B, ∀ C ∈ X, C.Legal
  coin (j : Fin 3) : ∃ X ∈ B, (∃ C ∈ X, Move C 0) ∧ (∃ C ∈ X, Move C (Pi.single j 1))
  scale : ∀ X ∈ B, ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
    ∃ Y ∈ B, ∀ C ∈ X, C.scale a b ∈ Y
  tree : ∀ X ∈ B, ∀ Y ∈ B, ∃ Z ∈ B, ∀ C ∈ X,
    ∀ d : C.Ω → Card, (∀ i, d i ∈ Y) → C.tree d ∈ Z

open Filter Topology

/-- Desired limiting relations. -/
structure Target {I : Type} (L : Filter I) (C : I → Card) (a : ℝ) : Prop where
  v (x) : Tendsto (fun i => (C i).v x) L (𝓝 0)
  w (x) : Tendsto (fun i => (C i).w x) L (𝓝 0)
  e (x y) : Tendsto (fun i => (C i).e x y) L (𝓝 0)
  dt : Tendsto (fun i => (C i).dt) L (𝓝 0)
  cross (x y) : Tendsto (fun i => (C i).cross x y) L (𝓝 (a * dotProduct x y ^ 2))

/-- Criteria for starting a stopped walk. -/
def Start (B : Bank) : Prop :=
  ∃ (I : Type) (L : Filter I) (_ : L.NeBot) (C D : I → Card) (a : ℝ), 0 < a ∧
  Target L C a ∧
  (∀ i, (D i).Back ∧ ∃ X ∈ B, C i ∈ X ∧ D i ∈ X) ∧
  ∃ M : ℝ, ∀ᶠ i in L, ∀ j, (C i).gpow j 2 ≤ M ∧ (C i).tpow j 2 ≤ M ∧ (D i).gpow j 2 ≤ M

/-- Conclusion. Matrix labels `m` approximate the t labels uniformly,
are bounded and integral; hence lie in a finite set. -/
def Result (B : Bank) (a : ℝ) : Prop :=
  ∃ (I : Type) (L : Filter I) (_ : L.NeBot) (C : I → Card) (m : ∀ i, (C i).Ω → Triple),
  Target L C a ∧
  (∀ i, ∃ X ∈ B, C i ∈ X) ∧
  ∃ M : ℝ, (∀ i, ∀ j, (C i).gpow j 4 ≤ M) ∧
    (∀ i z, isZ (m i z) ∧ ‖m i z‖ ≤ M) ∧
    (∀ ε > 0, ∀ᶠ i in L, ∀ z, ‖m i z - (C i).t z‖ < ε)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

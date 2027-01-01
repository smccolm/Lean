-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Alg
public import OAI.NumberTheory.Langlands.RankedDegree
public import OAI.NumberTheory.Langlands.FuelDefs
public import OAI.NumberTheory.Langlands.FlagChain

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin

open scoped ENNReal

/-- Centered grade data. Horizontal degree `h` on `finite`. Vertical degree
for the PD tester on `reg` is `v`. Vertical degree at the horizontal probe
is just `h` restricted to `reg`. -/
structure Bench (L : Type) where
  /-- Field of `Bench` with type `L → Prop`. See `FundamentalCurve.Var.Pin.Bench.sprout`, `FundamentalCurve.Var.Pin.Bench.branches`. -/
  finite : L → Prop
  /-- Field of `Bench` with type `L → ℝ`. See `FundamentalCurve.Var.Pin.Bench.tax`, `FundamentalCurve.Var.Pin.Bench.cap_read`. -/
  h : L → ℝ
  /-- Field of `Bench` with type `L → Prop`. See `FundamentalCurve.Var.Pin.Bench.tax`, `FundamentalCurve.Var.Pin.Bench.budget`. -/
  reg : L → Prop
  /-- Field of `Bench` with type `L → ℝ`. See `FundamentalCurve.Var.Pin.Bench.Ready.good`, `FundamentalCurve.Var.Pin.Bench.inc_raised`. -/
  v : L → ℝ

/-- Carrier as far as needed for horizontal comparison.
Probe `x` fixed. Euler input `e` already curried at that probe.
`D` a real constant ≥ a. -/
structure Room (M : ModeAlg) (ι L : Type) [CompleteLattice L] [Ranked L] where
  /-- Field of `Room` with type `L → Prop`. See `FundamentalCurve.Var.Pin.Room.Valid.dict`, `FundamentalCurve.Var.Pin.Room.Valid.finite`. -/
  reg : L → Prop
  /-- Field of `Room` with type `L → M.Sq ι`. See `FundamentalCurve.Var.Pin.Room.mass_mean`, `FundamentalCurve.Var.Pin.Room.d`. -/
  g : L → M.Sq ι
  /-- Field of `Room` with type `M.Probe ι`. See `FundamentalCurve.Var.Pin.Room.X`. -/
  x : M.Probe ι
  /-- Field of `Room` with type `Degree L`. See `FundamentalCurve.Var.Pin.Room.Valid.finite`, `FundamentalCurve.Spindle.Ad.retail`. -/
  h : Degree L
  /-- Field of `Room` with type `M.Sq ι → ℝ`. See `FundamentalCurve.Var.Pin.Room.residualEuler`. -/
  e : M.Sq ι → ℝ
  /-- Field of `Room` with type `ℝ`. See `FundamentalCurve.Var.Pin.Room.Valid.D_one`, `FundamentalCurve.Var.Pin.Room.Valid.residual_leaves`. -/
  D : ℝ

namespace Bench

variable {L J : Type} [Lattice L] [BoundedOrder L] [Ranked L] (b : Bench L)

/-- In api, `w` denotes `fuel b.reg b.v`. See `FundamentalCurve.Var.Pin.Bench.tax`, `FundamentalCurve.Var.Pin.Bench.Dict.w`. -/
def w := fuel b.reg b.v
/-- In api, `wH` denotes `fuel b.finite b.h`. See `FundamentalCurve.Var.Pin.Room.wH`. -/
def wH := fuel b.finite b.h

/-- In api, `pin` denotes `b.h V - T * rdist V C`. See `FundamentalCurve.Var.Pin.Bench.Dict.pin`, `FundamentalCurve.Var.Pin.Bench.pin_total`. -/
def pin (T : ℝ) (V C : L) : ℝ := b.h V - T * rdist V C

/-- Centered tilt at a cut. -/
def tilt (B : ℝ) (C U : L) : ℝ :=
  b.v U + B * (rk (U ⊓ C) - rk C / rk (⊤ : L) * rk U)

/-- In api, `residual` denotes `2 * rawProfit b.reg (b.tilt B C) 0 + (fuel b.reg (b.tilt B C)).toReal / B`. See `FundamentalCurve.Var.Pin.Bench.Dict.residual`, `FundamentalCurve.Var.Pin.Bench.residual_bound`. -/
def residual (B : ℝ) (C : L) : ℝ :=
  2 * rawProfit b.reg (b.tilt B C) 0 +
    (fuel b.reg (b.tilt B C)).toReal / B

variable [Fintype J]

/-- In api, `charged` denotes `b.h U + ∑ j, t j * rk (U ⊓ K j)`. See `FundamentalCurve.Var.Pin.Bench.cap_read`, `FundamentalCurve.Var.Pin.Bench.charge_raw`. -/
def charged (t : J → ℝ) (K : J → L) (U : L) : ℝ :=
  b.h U + ∑ j, t j * rk (U ⊓ K j)

/-- Gain of a horizontal competitor above vertical supremum. -/
def gain (t : J → ℝ) (K : J → L) (p : ℝ) (V : L) : ℝ :=
  b.charged t K V - p * rk V - rawProfit b.reg (b.charged t K) p

end Bench

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] {n : ℕ}

namespace Room

variable (r : Room M ι L)

/-- In api, `X` denotes `M.square r.x`. See `FundamentalCurve.Var.Pin.Room.Valid.step`, `FundamentalCurve.Var.Pin.Room.Valid.raw_X`. -/
def X := M.square r.x
/-- In api, `d` denotes `M.eval (r.g U) Y`. See `FundamentalCurve.Var.Pin.Room.eval_mean`, `FundamentalCurve.Var.Pin.Room.bench`. -/
def d (Y : M.Sq ι) (U : L) : ℝ := M.eval (r.g U) Y

/-- In api, `regular` denotes `∀ k, r.reg (G.cut k)`. See `FundamentalCurve.Var.Pin.Room.Valid.dict`, `FundamentalCurve.Var.Pin.Room.Valid.step`. -/
def regular (G : FlagChain L n) : Prop := ∀ k, r.reg (G.cut k)

/-- In api, `mean` denotes `(G.mass i)⁻¹ • (r.g (G.hi i) - r.g (G.lo i))`. See `FundamentalCurve.Var.Pin.Room.v_rate`, `FundamentalCurve.Var.Pin.Room.eval_mean`. -/
def mean (G : FlagChain L n) (i : Fin n) : M.Sq ι :=
  (G.mass i)⁻¹ • (r.g (G.hi i) - r.g (G.lo i))

/-- In api, `residualEuler` denotes `r.e Y - ∑ i, G.mass i * M.cost (r.mean G i) r.X Y`. See `FundamentalCurve.Var.Pin.Room.Valid.e_add`, `FundamentalCurve.Var.Pin.Room.Valid.residual_leaves`. -/
def residualEuler (G : FlagChain L n) (Y : M.Sq ι) : ℝ :=
  r.e Y - ∑ i, G.mass i * M.cost (r.mean G i) r.X Y

/-- Construction for api used in `FundamentalCurve.Var.Pin.Room.v_rate`, `FundamentalCurve.Var.Pin.Room.Valid.dict`. -/
def bench (G : FlagChain L n) (Y : M.Sq ι) (i : Fin n) : Bench (G.Cell i) where
  finite U := r.h U.val ≠ ⊥
  h U := (r.h U.val).toReal - (r.h (G.lo i)).toReal - M.eval (r.mean G i) r.X * rk U
  reg U := r.reg U.val
  v U := r.d Y U.val - r.d Y (G.lo i) - M.eval (r.mean G i) Y * rk U

/-- Vertical variance. -/
def w (G : FlagChain L n) (Y : M.Sq ι) : ℝ≥0∞ :=
  ∑ i, (r.bench G Y i).w

/-- Horizontal variance. -/
def wH (G : FlagChain L n) : ℝ≥0∞ :=
  ∑ i, (r.bench G r.X i).wH

/-- In api, `Weak` denotes `r.wH G ≠ ∞ ∧ (r.wH G).toReal ≤ r.D ^ 2 * (r.w G Y).toReal - 2 * r.D * r.residualEuler G Y`. See `FundamentalCurve.Spindle.Sleeve.Thick.compare`, `FundamentalCurve.Var.Kite.Weak`. -/
def Weak (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  r.wH G ≠ ∞ ∧
  (r.wH G).toReal ≤ r.D ^ 2 * (r.w G Y).toReal - 2 * r.D * r.residualEuler G Y

/-- Predicate for api used in `FundamentalCurve.Var.Kite.Play.chip`. -/
def Chip (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  ∀ B T : ℝ, 0 < B → 0 < T →
  ∀ V C : (i : Fin n) → G.Cell i, (∀ i, r.h (V i).val ≠ ⊥) → (∀ i, r.reg (C i).val) →
    r.residualEuler G Y + B * ∑ i, (r.bench G Y i).pin T (V i) (C i) ≤
      8 * B / T * (r.D ^ 2 * (r.w G Y).toReal - 2 * r.D * r.residualEuler G Y) +
      T * ∑ i, (r.bench G Y i).residual B (C i)

/-- Conditions for api with fields including `D_ge`, `e_linear`. See `FundamentalCurve.Var.Pin.Room.Valid.dict`, `FundamentalCurve.Var.Pin.Room.Valid.step`. -/
structure Valid : Prop where
  D_ge : M.a ≤ r.D
  e_linear : ∀ A B (u : ℝ), r.e (A + u • B) = r.e A + u * r.e B
  herm : ∀ U, r.reg U → (r.g U).IsHermitian
  agree : ∀ U, r.reg U → r.h U = (r.d r.X U : EReal)
  closed : ∀ Y, M.PD Y → ∃ D : Degree L,
    (∀ U, r.reg U → D U = (r.d Y U : EReal)) ∧ (∀ U, D U ≠ ⊥ → r.reg U)
  weak : ∀ {n} (G : FlagChain L n) (Y : M.Sq ι), M.PD Y → M.PD (Y - r.X) →
    r.regular G → r.w G Y ≠ ∞ → r.Weak G Y
  chip : ∀ {n} (G : FlagChain L n) (Y : M.Sq ι), M.PD Y → M.PD (Y - r.X) →
    r.regular G → r.w G Y ≠ ∞ → r.Chip G Y

/-- Explicit error term independent of horizontal competitor, targets, and prices. -/
def error (G : FlagChain L n) (Y : M.Sq ι) (B T : ℝ) : ℝ :=
  (r.D * (r.w G Y).toReal - r.residualEuler G Y) / B +
  8 / T * (r.D ^ 2 * (4 * (r.w G Y).toReal + 6 * B ^ 2 * rk (⊤ : L)) -
    2 * r.D * r.residualEuler G Y)

end Room

/-- In api, `rangeCost` denotes `|p| + ∑ j, t j`. See `FundamentalCurve.Var.Pin.extra_lip`, `FundamentalCurve.Var.Pin.Room.HC`. -/
def rangeCost {J : Type} [Fintype J] (p : ℝ) (t : J → ℝ) : ℝ :=
  |p| + ∑ j, t j

/-- Quantitative comparison conclusion. -/
def Room.HC (r : Room M ι L) (G : FlagChain L n) (Y : M.Sq ι) : Prop :=
  ∀ B T : ℝ, 0 < B → 0 < T →
  ∀ V C : (i : Fin n) → G.Cell i, (∀ i, r.h (V i).val ≠ ⊥) → (∀ i, r.reg (C i).val) →
  ∀ p : Fin n → ℝ, ∀ {J : Type} [Fintype J] (t : J → ℝ), (∀ j, 0 ≤ t j) →
  ∀ K : (i : Fin n) → J → G.Cell i, (∀ i j, r.reg (K i j).val) →
    ∑ i, (r.bench G Y i).gain t (K i) (p i) (V i) ≤
    r.error G Y B T + ∑ i, (
      (T + rangeCost (p i) t + r.D * B) * rdist (V i) (C i) +
      ((G.mass i) * rangeCost (p i) t ^ 2 -
        ∑ j, t j * (r.bench G Y i).v (K i j)) / B)

/-- Interface for the comparison theorem (`comparisonTheorem` in
`OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.Comparison`). -/
def ComparisonTheorem : Prop :=
  ∀ {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L] [CutOK L]
    (r : Room M ι L), r.Valid →
    ∀ {n} (G : FlagChain L n), r.regular G →
    (∃ Z, M.PD Z ∧ r.w G Z ≠ ∞) → r.w G r.X ≠ ∞ →
      r.Weak G r.X ∧ r.HC G r.X

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin

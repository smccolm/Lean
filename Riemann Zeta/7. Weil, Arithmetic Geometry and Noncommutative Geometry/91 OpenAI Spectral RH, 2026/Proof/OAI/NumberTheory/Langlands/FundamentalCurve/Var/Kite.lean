-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Pin.API
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Charged
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.MatrixDefs

/-!
# Certificate criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

/-- Horizontal degrees for every probe, all vertical degrees, Euler pairing. -/
structure Kite (M : ModeAlg) (ι L : Type) [CompleteLattice L] [Ranked L] where
  /-- Field of `Kite` with type `M.Probe ι → Degree L`. See `FundamentalCurve.Var.Kite.Laws.fit`, `FundamentalCurve.Var.Kite.Laws.hon`. -/
  h : M.Probe ι → Degree L
  /-- Field of `Kite` with type `L → Prop`. See `FundamentalCurve.Var.Kite.idle`, `FundamentalCurve.Var.Kite.clamp`. -/
  reg : L → Prop
  /-- Field of `Kite` with type `L → M.Sq ι`. See `FundamentalCurve.Var.Kite.d`, `FundamentalCurve.Var.Kite.room`. -/
  g : L → M.Sq ι
  /-- Field of `Kite` with type `M.Sq ι → M.Sq ι → ℝ`. See `FundamentalCurve.Var.Kite.View.ax`, `FundamentalCurve.Var.Kite.noSteps`. -/
  e : M.Sq ι → M.Sq ι → ℝ

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

open scoped ENNReal
open Slide

variable {M : ModeAlg} {ι L : Type} [Fintype ι] [CompleteLattice L] [Ranked L]
variable (K : Kite M ι L) {n : ℕ}


/-- Construction for kite used in `FundamentalCurve.Var.Kite.Play.chip`, `FundamentalCurve.Var.Kite.charge_center`. -/
def room (x : M.Probe ι) : Pin.Room M ι L where
  reg := K.reg
  g := K.g
  x := x
  h := K.h x
  e := K.e (M.square x)
  D := M.a

/-- In kite, `d` denotes `M.eval (K.g U) Y`. See `FundamentalCurve.Var.Kite.clamp`, `FundamentalCurve.Var.Kite.cross`. -/
def d (Y : M.Sq ι) (U : L) := M.eval (K.g U) Y

/-- Support estimate. -/
structure Bounded (A : ℝ) : Prop where
  nonneg : 0 ≤ A
  pos (x) : (K.h x).profit (A * ‖x‖^2) = 0
  neg (x) : (K.h x).profit (-(A * ‖x‖^2)) =
    (K.h x).total + A * ‖x‖^2 * rk (⊤ : L)

/-- Conditions for kite with fields including `e_sym`, `e_add`. See `FundamentalCurve.Var.Kite.idle`, `FundamentalCurve.Var.Kite.spots`. -/
structure Laws : Prop where
  e_sym (X Y) : K.e X Y = K.e Y X
  e_add (X Y Z) : K.e X (Y+Z) = K.e X Y + K.e X Z
  e_smul (X Y) (r : ℝ) : K.e X (r • Y) = r * K.e X Y
  herm {U} : K.reg U → (K.g U).IsHermitian
  bot : K.reg ⊥
  top : K.reg ⊤
  agree (x) {U} : K.reg U → K.h x U = K.d (M.square x) U
  closed {Y} : M.PD Y → ∃ D : Degree L,
    (∀ U, K.reg U → D U = (K.d Y U : EReal)) ∧ (∀ U, D U ≠ ⊥ → K.reg U)

variable (G : FlagChain L n)

/-- In kite, `regular` denotes `∀ j, K.reg (G.cut j)`. See `FundamentalCurve.Var.Kite.idle`, `FundamentalCurve.Var.Kite.clamp`. -/
def regular : Prop := ∀ j, K.reg (G.cut j)

/-- In kite, `mean` denotes `(K.room 0).mean G i`. See `FundamentalCurve.Var.Kite.Laws.mean_herm`, `FundamentalCurve.Var.Kite.View.probe_cost`. -/
def mean (i) := (K.room 0).mean G i

/-- In kite, `slope` denotes `M.eval (K.mean G i) Y`. See `FundamentalCurve.Var.Kite.Cap.pin`, `FundamentalCurve.Var.Kite.Play.av`. -/
def slope (Y) (i) := M.eval (K.mean G i) Y

/-- In kite, `cell` denotes `K.d Y U.val - K.d Y (G.lo i)`. See `FundamentalCurve.Var.Kite.Play.fit`, `FundamentalCurve.Var.Kite.Play.finite`. -/
def cell (Y) (i) (U : G.Cell i) := K.d Y U.val - K.d Y (G.lo i)

/-- In kite, `total` denotes `K.cell G Y i ⊤`. See `FundamentalCurve.Var.Kite.total_eq`, `FundamentalCurve.Var.Kite.Play.tilt_total`. -/
def total (Y) (i) := K.cell G Y i ⊤

/-- In kite, `W` denotes `G.pressure (K.h x)`. See `FundamentalCurve.Var.Kite.slack`, `FundamentalCurve.Var.Kite.Cap.pin`. -/
def W (x : M.Probe ι) : Price n → ℝ := G.pressure (K.h x)

variable (Y : M.Sq ι) (B : ℝ) (C : ∀ i, G.Cell i)

/-- Calls on each charged vertical cell. -/
def call (i : Fin n) : ℝ → ℝ :=
  rawProfit (fun U : G.Cell i => K.reg U.val)
    (fun U => K.cell G Y i U + B * rk (U ⊓ C i))

/-- Value for a competitor: cell profit less ℓ/2 times distance. -/
def fee (i : Fin n) (x : M.Probe ι) (s ℓ : ℝ) (U : G.Cell i) :=
  (K.h x U.val).toReal - (K.h x (G.lo i)).toReal - s * rk U - ℓ/2 * rdist U (C i)

/-- In kite, `pin` denotes `⨆ V : {U : G.Cell i // K.h x U.val ≠ ⊥}, K.fee G C i x s ℓ V`. See `FundamentalCurve.Var.Kite.Cap.pin`, `FundamentalCurve.Var.Kite.Laws.le_pin`. -/
def pin (i : Fin n) (x : M.Probe ι) (s ℓ : ℝ) : ℝ :=
  ⨆ V : {U : G.Cell i // K.h x U.val ≠ ⊥}, K.fee G C i x s ℓ V

/-- In kite, `penalty` denotes `pinPenalty (K.W G) G.mass (fun i x => K.slope G (M.square x) i) B (fun i => rk (C i)) (K.pin G C)`. See `FundamentalCurve.Var.Kite.zero_tick`, `FundamentalCurve.Var.Kite.Cap.penalty`. -/
def penalty :=
  pinPenalty (K.W G) G.mass (fun i x => K.slope G (M.square x) i)
    B (fun i => rk (C i)) (K.pin G C)

/-- Variation estimate to check on every regular grading, PD vertical test,
nonnegative charge size and regular charging cuts. -/
def Flying (A : ℝ) : Prop :=
  ∀ {n} (G : FlagChain L n), K.regular G →
  ∀ (Y : M.Sq ι), M.PD Y →
  ∀ (B : ℝ), 0 ≤ B →
  ∀ (C : ∀ i, G.Cell i), (∀ i, K.reg (C i).val) →
    Certificate (K.W G)
      (fun v => M.a * M.eval (M.inv Y) (M.square v))
      (fun x => K.e (M.square x) Y)
      (K.total G Y) (K.call G Y B C) A (K.penalty G B C)

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Kite

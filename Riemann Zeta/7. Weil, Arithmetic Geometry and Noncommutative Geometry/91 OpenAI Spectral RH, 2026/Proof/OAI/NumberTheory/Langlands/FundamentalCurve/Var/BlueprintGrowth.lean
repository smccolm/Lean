-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Jewel

/-!
# Two rates of expansion

After processing fast rate (`Meter`), estimates for slow rate.
Core (anchors and green pins) may vary arbitrarily, but prescribed
residuals after its elimination. We require two estimates:

* Without more spread pins, for N individual leaves per packet
  and identical scalar response at packet level:
  ranks approach corresponding determinant; critical exits
  to head lengths have small kernel (and hence cokernel).
* With extra spread pins, one per packet, coupled to the individual
  packets according to a certain 2×2 positive definite model:
  exiting those spread pins at critical length (conditioned on the
  individuals) has small kernel.

All these estimates uniform over varying cores after normalization.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Matrix Filter

namespace ModeAlg

variable (M : ModeAlg) {ι κ : Type} {n : ℕ}

/-- In blueprint growth, `fan` denotes `(Real.sqrt n)⁻¹ • (M.entry (fun i => (e i).1))ᴴ`. See `FundamentalCurve.Var.ModeAlg.fan_apply`, `FundamentalCurve.Var.ModeAlg.fan_isometry`. -/
def fan (e : ι ≃ κ × Fin n) : M.Rect ι κ :=
  (Real.sqrt n)⁻¹ • (M.entry (fun i => (e i).1))ᴴ

/-- In blueprint growth, `stepLen` denotes `MatrixVolume.exitLength M.a (M.strip (s • M.eye Unit)) n j`. See `FundamentalCurve.Var.Facet.step_le`, `FundamentalCurve.Var.Facet.step_pos`. -/
def stepLen (s : ℝ) (n j : ℕ) : ℝ :=
  MatrixVolume.exitLength M.a (M.strip (s • M.eye Unit)) n j

/-- In blueprint growth, `steps` denotes `fun i => .inr (0, M.stepLen s n (e i).2.val)`. See `FundamentalCurve.Var.Facet.crop`, `FundamentalCurve.Var.Facet.single`. -/
def steps (e : ι ≃ κ × Fin n) (s : ℝ) : ι → Portion M :=
  fun i => .inr (0, M.stepLen s n (e i).2.val)

/-- In blueprint growth, `crop` denotes `s ^ (M.a * Fintype.card κ)`. See `FundamentalCurve.Var.Facet.crop`, `FundamentalCurve.Var.Arc.reel_len`. -/
def crop (κ : Type) [Fintype κ] (s : ℝ) : ℝ :=
  s ^ (M.a * Fintype.card κ)

variable [Fintype κ]

/-- In blueprint growth, `bed` denotes `M.eye _ + (s-1) • (M.fan e * (M.fan e)ᴴ)`. See `FundamentalCurve.Var.Facet.single`, `FundamentalCurve.Var.Facet.bed_buds`. -/
def bed (e : ι ≃ κ × Fin n) (s : ℝ) : M.Sq ι :=
  M.eye _ + (s-1) • (M.fan e * (M.fan e)ᴴ)


/-- In blueprint growth, `duplex` denotes `M.attach (M.bed e (r+ε)) ((t*r) • M.fan e) ((t^2*r) • M.eye _)`. See `FundamentalCurve.Var.Facet.duplex`, `FundamentalCurve.Var.Facet.duplex_buds`. -/
def duplex (e : ι ≃ κ × Fin n) (r ε t : ℝ) : M.Sq (ι ⊕ κ) :=
  M.attach (M.bed e (r+ε)) ((t*r) • M.fan e) ((t^2*r) • M.eye _)

end ModeAlg

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
  [Abel N] [Tensor N] [Measured N] [TensorMeasured N]

namespace Meter

/-- Conditions for blueprint growth with fields including `step_pos`, `step_bound`. See `FundamentalCurve.Var.Facet.growth`. -/
structure Growth (L : Meter M P) (S : Scene P) : Prop where
  step_pos {s : ℝ} (hs : 0 < s) {n j} : j < n → 0 < M.stepLen s n j
  step_bound {s : ℝ} (hs : 0 < s) :
    ∀ᶠ n in atTop, ∀ j < n, M.stepLen s n j ≤ 1 + 2 * M.a * s / n
  crop {n : ℕ} (hn : 0 < n) {s : ℝ} (hs : 0 < s) {J : Type} [Fintype J]
      {A : Shape} {c : Loom P A} {e : c.pos ≃ J × Fin n} :
    L.Individual c → (∀ i, L.InRange (c.lab i).stamp (M.steps e s i)) →
    len N (L.batch c (M.steps e s)).code = M.crop J s
  single (J : Type) [Fintype J] {s η : ℝ} (hs : 0 < s) (hη : 0 < η) :
    ∀ᶠ n in atTop, ∀ {m : Machine P} {c : Loom P m.A} {e : c.pos ≃ J × Fin n},
      L.Green m → L.Individual c →
      L.sheetOver c (L.cov m) = M.bed e s →
      (∀ i, L.InRange (c.lab i).stamp (M.steps e s i)) →
      |S.total (m.take c) - S.total m * M.crop J s| ≤ η * S.total m ∧
      L.defect S m c (M.steps e s) ≤ η * S.total m
  duplex (J : Shape) {r ε t η : ℝ} (hr : 0 < r) (hε : 0 < ε) (ht : 0 < t) (hη : 0 < η) :
    let s := t^2 * r * ε / (r+ε)
    s ≤ 1 →
    ∀ᶠ n in atTop,
      ∀ {m : Machine P} {c : Loom P m.A} {d : J.pos → Plug P m.A} {e : c.pos ≃ J.pos × Fin n},
      let p : Loom P m.A := ⟨J,d⟩
      L.Green m → L.Individual c → L.AllSpread p →
      L.sheetOver (c.pair p) (L.cov m) = M.duplex e r ε t →
      L.defect S (m.take c) p (fun _ => .inl (s • M.eye Unit)) ≤
        η * S.total m * L.bonuses p

end Meter

/-- Conditions for blueprint growth with fields `result`. See `FundamentalCurve.Var.finish`, `FundamentalCurve.Var.Arc.thresh`. -/
class GrowthTheorem : Prop where
  result {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
      [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
      {L : Meter M P} {S : Scene P} :
    L.Sound S → L.Jewel S ∧ L.Growth S

end OAI.NumberTheory.Langlands.FundamentalCurve.Var

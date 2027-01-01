-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Moment compatibility at one place -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

open scoped Ac Topology
open Filter MeasureTheory
noncomputable section

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}

/-- Data for moments with fields including `A`, `B`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Measurements.Directed.bdd_probe`. -/
structure Probe (p : Passage U R S) (v : ∀ i, (R i).Place) where
  /-- Field of `Probe` with type `∀ i, (R i).Bundle`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Measurements.Directed.bdd_probe`. -/
  A : ∀ i, (R i).Bundle
  /-- Field of `Probe` with type `S.Bundle`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Arith.PlaceBridge.Probe.win`. -/
  B : S.Bundle
  /-- Field of `Probe` with type `Bridge p A B`. See `ArithmeticIntersections.Arith.PlaceBridge.Probe.win`. -/
  q : Bridge p A B
  /-- Field of `Probe` with type `ℝ`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Measurements.Directed.bdd_probe`. -/
  a : ℝ
  /-- Field of `Probe` with type `ℝ`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Measurements.Directed.bdd_probe`. -/
  b : ℝ
  /-- Field of `Probe` with type `∀ i, Sb ((v i).reduce a b (A i).obj)`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Measurements.Directed.bdd_probe`. -/
  X : ∀ i, Sb ((v i).reduce a b (A i).obj)

/-- In moments, `win` denotes `br.win P.q P.a P.b P.X`. See `ArithmeticIntersections.Arith.PlaceBridge.multi`, `ArithmeticIntersections.Arith.PlaceBridge.Moments`. -/
def Probe.win (P : Probe p v) (br : PlaceBridge p v w) : Sb (w.reduce P.a P.b P.B.obj) :=
  br.win P.q P.a P.b P.X

/-- Predicate for moments used in `ArithmeticIntersections.Arith.PlaceBridge.moments`, `ArithmeticIntersections.Measurements.Directed.sea_exists`. -/
def Moments (br : PlaceBridge p v w) : Prop :=
  ∀ l : List (Probe p v),
    Tendsto
      (fun i ↦ ∫ e : (v i).Eval, (l.map fun P ↦ e.len (P.X i).obj).prod ∂(v i).law)
      U.f
      (𝓝 (∫ e : w.Eval, (l.map fun P ↦ e.len (P.win br).obj).prod ∂w.law))

end

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PlaceBridge

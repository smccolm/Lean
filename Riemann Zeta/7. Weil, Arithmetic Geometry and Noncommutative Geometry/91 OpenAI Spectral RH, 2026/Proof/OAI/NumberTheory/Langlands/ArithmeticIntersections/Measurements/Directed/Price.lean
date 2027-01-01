-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Ports
public import OAI.NumberTheory.Langlands.Tensor.Format
public import Mathlib.Algebra.Order.Ring.WithTop

/-!
# Directed prices: core interface

Paper 1, section "Directed tensor prices".

Data only. Throughout, the site space is a horizontal space H times a line (time).
The rules interface accounts for which inputs are priced (port quality, that
the flat entries run, and that scores are sums of local functions).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac NNReal
open Tensor (Format)

/-- Directed prices on an additive symmetric monoidal category. -/
structure Price (C : Ac.{0}) [Tensor C] (H : Type) where
  /-- Field of `Price` with type `Ports C) {L : Type} [Finite L] (F : Format (H × ℝ) L) (s : L → ℝ)`. See `ArithmeticIntersections.Measurements.Directed.Price.Law.pad`, `ArithmeticIntersections.Measurements.Directed.Price.Move.eq`. -/
  val (A B : Ports C) {L : Type} [Finite L] (F : Format (H × ℝ) L) (s : L → ℝ)
    (f : L → Mor A.obj B.obj) : WithBot ℝ
  /-- Field of `Price` with type `Finset (H × ℝ) → ℝ`. See `ArithmeticIntersections.Measurements.Directed.Price.reprice_width`, `ArithmeticIntersections.Measurements.Directed.Price.width_apt_reprice`. -/
  width : Finset (H × ℝ) → ℝ

variable {C : Ac.{0}} [Tensor C] {H : Type}

namespace Price

variable (p : Price C H)

/-- Cost with no small legs. -/
abbrev cost (A B : Ports C) (f : Mor A.obj B.obj) :=
  p.val A B .triv 0 (fun _ : Unit => f)

/-- Log size of an arrow. -/
abbrev size (c d : ℝ≥0) {X Y : C} (f : Mor X Y) :=
  p.cost (.leaf X 0 c) (.leaf Y 0 d) f

/-- Log size of a scalar. -/
abbrev scalar (f : Mor (tUnit C) (tUnit C)) :=
  p.cost .one .one f

end Price

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

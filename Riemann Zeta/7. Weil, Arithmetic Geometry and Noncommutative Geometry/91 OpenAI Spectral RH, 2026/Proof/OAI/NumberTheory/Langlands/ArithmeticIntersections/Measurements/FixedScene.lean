-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.LocalScene

/-!
`FixedScene` is `LocalScene` with the frame (and scale) specified.
We repeat the fields here rather than refactoring `LocalScene` to avoid
disruption and more nested projections.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open OC
open scoped Ac

open Classical in
/-- Data for fixed scene with fields including `C`, `tensor`. See `ArithmeticIntersections.Measurements.PF.Station.fixed`, `ArithmeticIntersections.Measurements.PF.Placement.read`. -/
structure FixedScene {s : Scale} (frame : Oscillator.Frame s) (p : ℕ) [Fact p.Prime] (N : Type) where
  /-- Model for prices. -/
  C : Ac.{0}
  [tensor : Tensor C]
  [qLinear : QLinear C]
  /-- Field of `FixedScene` with type `C → Prop`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.raw_blend`. -/
  good : C → Prop
  /-- Field of `FixedScene` with type `Scene C (RayStar N) good`. See `ArithmeticIntersections.Measurements.PF.Engine.Split.blend`, `ArithmeticIntersections.Measurements.PF.Engine.Plan.Valid.raw_blend`. -/
  D : Scene C (RayStar N) good
  bookLaw : D.toPrice.BookLaw good
  cheap : ∀ q : ℚ, q ≠ 0 → D.scalar (q • aid (tUnit C)) = 0
  /-- Field of `FixedScene` with type `Literal.Reader s (QpBar p) N D.data`. See `ArithmeticIntersections.Measurements.FixedScene.toLocalScene`, `ArithmeticIntersections.Measurements.PF.Placement.read`. -/
  reader : Literal.Reader s (QpBar p) N D.data
  readerLaw : reader.Law (localBudget frame p)
  blends : reader.Blends D (localBudget frame p)
  read_tag {L : Type} [Finite L] (T : Literal.Tag N) (u : L → T.Val) :
    reader.read .one .one T (fun l i _ _ _ => if u l = i then 1 else 0) =
    D.tag T.fmt T.score u
  read_vertical {L : Type} [Finite L] {A B T} (t : ℝ) {f : Literal.Entries (QpBar p) L A B T}
    (h : Literal.Valid (localBudget frame p) A B T f)
    (h' : Literal.Valid (localBudget frame p) (A.vertical t) (B.vertical t)
      (T.map (higher t)) f) :
    reader.read (A.vertical t) (B.vertical t) (T.map (higher t)) f =
    D.vert t (reader.read A B T f)

attribute [instance] FixedScene.tensor FixedScene.qLinear

variable {s : Scale} {f : Oscillator.Frame s} {p : ℕ} [Fact p.Prime] {N : Type}

/-- Construction for fixed scene used in `ArithmeticIntersections.Measurements.PF.Framed.samples`, `ArithmeticIntersections.Measurements.PF.Station.samples`. -/
abbrev FixedScene.toLocalScene (x : FixedScene f p N) : LocalScene p N :=
  { x with s, frame := f }

/-- In fixed scene, `toFixedScene` denotes `{ x with }`. -/
abbrev LocalScene.toFixedScene (x : LocalScene p N) : FixedScene x.frame p N :=
  { x with }

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

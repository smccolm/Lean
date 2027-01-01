-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Mix.WindowCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.GradeJet
public import OAI.CategoryTheory.Langlands.SwapRight

/-!
# Field test in ambient coordinates
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix
open ArithmeticIntersections FundamentalCurve Arith
open scoped Ac

variable {R : Arith}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {P : PrimePlaces R} {L : ℝ} {t : Tape P L} {l : t.Label G} {s : Sample P G}
  {w : ℝ} {g : Profile G}

/-- Data for scene with fields including `C`, `E`. See `ED.Mix.swing`, `ED.Mix.Scene.edge`. -/
structure Scene (s : Sample P G) where
  /-- Field of `Scene` with type `R.Bundle`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.low`. -/
  C : R.Bundle
  /-- Field of `Scene` with type `R.Bundle`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.low`. -/
  E : R.Bundle
  /-- Field of `Scene` with type `R.Bundle`. See `ED.Mix.Scene.low`, `ED.Mix.Scene.raw`. -/
  Y : R.Bundle
  /-- Field of `Scene` with type `C.Cut`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.low`. -/
  x : C.Cut
  /-- Field of `Scene` with type `(C.tensor E).Cut`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.both`. -/
  a : (C.tensor E).Cut
  /-- Field of `Scene` with type `(E.tensor Y).Cut`. See `ED.Mix.Scene.high`, `ED.Mix.Scene.jetHigh`. -/
  b : (E.tensor Y).Cut
  xc : s.Core C x
  ac : s.Core (C.tensor E) a

namespace Scene

open CategoryTheory.Langlands

variable (D : Scene s)

/-- In scene, `deck` denotes `(D.C.tensor D.E).tensor D.Y`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.display`. -/
def deck := (D.C.tensor D.E).tensor D.Y

section
variable (z : TimeGroup G)

/-- In scene, `low` denotes `fringe (s.act D.C z D.x) _ _`. See `ED.Mix.Scene.edge`, `ED.Mix.swing`. -/
def low : D.deck.Cut := fringe (s.act D.C z D.x) _ _

/-- In scene, `high` denotes `crosscut (s.act D.C z D.x) (s.act (D.C.tensor D.E) z D.a) D.b`. See `ED.Mix.Scene.edge`, `ED.Mix.swing`. -/
def high : D.deck.Cut :=
  crosscut (s.act D.C z D.x) (s.act (D.C.tensor D.E) z D.a) D.b
end

variable (l w g)
local notation "S" => l.slots.slot w g

/-- In scene, `raw` denotes `((D.C.tensor S).tensor D.E).tensor D.Y`. See `ED.Mix.Scene.display`, `ED.Mix.Scene.rawLow`. -/
def raw := ((D.C.tensor S).tensor D.E).tensor D.Y

/-- In scene, `left` denotes `l.seedJet s w g D.C D.x`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.jetLow`. -/
def left : (D.C.tensor S).Cut :=
  l.seedJet s w g D.C D.x

/-- In scene, `both` denotes `l.seedJet s w g (D.C.tensor D.E) D.a`. See `ED.Mix.Scene.edge`, `ED.Mix.Scene.jetHigh`. -/
def both : ((D.C.tensor D.E).tensor S).Cut :=
  l.seedJet s w g (D.C.tensor D.E) D.a

/-- In scene, `rawLow` denotes `fringe (D.left l w g) _ _`. See `ED.Mix.Scene.display`. -/
def rawLow : (D.raw l w g).Cut :=
  fringe (D.left l w g) _ _

/-- In scene, `rawHigh` denotes `crosscut (D.left l w g) ((tSwapRight ..).hom.push (D.both l w g)) D.b`. See `ED.Mix.Scene.display`. -/
def rawHigh : (D.raw l w g).Cut :=
  crosscut (D.left l w g) ((tSwapRight ..).hom.push (D.both l w g)) D.b

end Scene

end OAI.NumberTheory.Langlands.ED.Mix

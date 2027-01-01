-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.WireSys.DoubleSpec
public import OAI.NumberTheory.Langlands.WireSys.WireFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Kite

/-!
# The literal center identity, on a panel of objects

A panel with a center, two wings, and a gate. Add also two
spectators. Feed flags from the wings, watch how they move under
the gate and form their pairwise positive spans.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open scoped Ac

/-- A center C, wings X and Y packed into Z, whole panel
packed into M, gate on M. -/
structure Panel {K : Ac} [Tensor K] (C X Y Z M : K) where
  /-- Field of `Panel` with type `IsoA (X ⊗ₒ Y) Z`. See `ArithmeticIntersections.Measurements.Panel.moveL`, `ArithmeticIntersections.Measurements.Panel.moveR`. -/
  pair : IsoA (X ⊗ₒ Y) Z
  /-- Field of `Panel` with type `IsoA (C ⊗ₒ Z) M`. See `ArithmeticIntersections.Measurements.Panel.into`, `ArithmeticIntersections.Measurements.Panel.laser`. -/
  roof : IsoA (C ⊗ₒ Z) M
  /-- Field of `Panel` with type `IsoA M M`. See `ArithmeticIntersections.Measurements.Panel.into`, `ArithmeticIntersections.Measurements.Panel.laser`. -/
  gate : IsoA M M

namespace Panel

variable {K : Ac} [Tensor K] {C X Y Z M H : K}
  (p : Panel C X Y Z M) (W : WireSys K)

open Kite

/-- Left-wing injection onto doubly spectated panel (both spectators H). -/
def lhs (H : K) :
    RankHom (W.pred (H ⊗ₒ X)) (W.pred ((H ⊗ₒ H) ⊗ₒ Z)) :=
  (W.rankIso ((IsoA.refl _).tensor p.pair)).comp
    ((W.rkCyl12 Y).comp (W.fore H))

/-- In panel, `rhs` denotes `(W.rankIso ((IsoA.refl _).tensor p.pair)).comp ((W.rkCyl13 X).comp (W.aft H))`. See `ArithmeticIntersections.Measurements.Panel.swap`, `ArithmeticIntersections.Measurements.Panel.moveR`. -/
def rhs (H : K) : RankHom (W.pred (H ⊗ₒ Y)) (W.pred ((H ⊗ₒ H) ⊗ₒ Z)) :=
  (W.rankIso ((IsoA.refl _).tensor p.pair)).comp
    ((W.rkCyl13 X).comp (W.aft H))

/-- In panel, `up` denotes `(W.rankIso ((IsoA.refl _).tensor p.roof)).comp (W.rkCyl13 C)`. See `ArithmeticIntersections.Measurements.Panel.moveL`, `ArithmeticIntersections.Measurements.Panel.moveR`. -/
def up (A : K) : RankHom (W.pred (A ⊗ₒ Z)) (W.pred (A ⊗ₒ M)) :=
  (W.rankIso ((IsoA.refl _).tensor p.roof)).comp (W.rkCyl13 C)

variable [W.Complete]

/-- Construction for panel used in `ArithmeticIntersections.Measurements.Panel.into`, `ArithmeticIntersections.Measurements.Panel.laser`. -/
def beam {A : K} (z : W.Silk (A ⊗ₒ Z)) (a : Weights) : W.Silk (A ⊗ₒ M) :=
  let f := (p.up W _).mapScore2 z
  ray f (W.slide ((IsoA.refl _).tensor p.gate) f) a

/-- In panel, `left` denotes `p.beam W ((p.lhs W _).mapScore2 x)`. See `ArithmeticIntersections.Measurements.Panel.laserL`, `ArithmeticIntersections.Measurements.Literal.left`. -/
def left (x : W.Silk (H ⊗ₒ X)) := p.beam W ((p.lhs W _).mapScore2 x)
/-- In panel, `right` denotes `p.beam W ((p.rhs W _).mapScore2 y)`. See `ArithmeticIntersections.Measurements.Panel.laserR`, `ArithmeticIntersections.Measurements.Literal.right`. -/
def right (y : W.Silk (H ⊗ₒ Y)) := p.beam W ((p.rhs W _).mapScore2 y)

/-- The interchange law. -/
def Splits (H : K) : Prop :=
  ∀ (x x' : W.Silk (H ⊗ₒ X)) (y y' : W.Silk (H ⊗ₒ Y)) (a a' b b' : Weights),
    (p.left W x a + p.right W y b) + (p.left W x' a' + p.right W y' b') =
      (p.left W x a + p.left W x' a') + (p.right W y b + p.right W y' b')

end Panel
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

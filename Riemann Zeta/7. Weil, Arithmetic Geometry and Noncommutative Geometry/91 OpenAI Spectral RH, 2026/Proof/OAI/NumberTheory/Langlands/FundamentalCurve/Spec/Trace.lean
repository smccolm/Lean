-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AF.Scales.ScalesScore
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleCat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured

/-!
# Trace of arithmetic in a generic tensor category
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open scoped Ac

/-- Data for trace with fields `path`, `scales`. See `FundamentalCurve.Spec.Trace.point_apply`, `FundamentalCurve.Spec.Trace.point_tensor`. -/
structure Trace (C E : Ac) [Tensor C] [Abel C] [Measured C]
    [Tensor E] [Abel E] [Measured E] where
  /-- Field of `Trace` with type `TFun C E`. See `FundamentalCurve.Spec.Trace.point_apply`, `FundamentalCurve.Spec.Trace.point_tensor`. -/
  path : TFun C E
  scales : path.toAF.Scales 1

namespace Trace

variable {C E : Ac} [Tensor C] [Abel C] [Measured C]
  [Tensor E] [Abel E] [Measured E] (T : Trace C E)
  {X Y : C} {B D : E}

/-- In trace, `point` denotes `i.rankHom.comp (T.scales.rankHom X)`. See `FundamentalCurve.Spec.Trace.point_apply`, `FundamentalCurve.Spec.Trace.point_tensor`. -/
def point (i : IsoA (T.path X) B) : RankHom (Sb X) (Sb B) :=
  i.rankHom.comp (T.scales.rankHom X)

theorem point_apply (i : IsoA (T.path X) B) (x : Sb X) :
    T.point i x = i.sub (T.path.toAF.sub x) := rfl

/-- In trace, `tensor` denotes `(T.path.mul X Y).symm.trans (i.tensor j)`. See `FundamentalCurve.Spec.Trace.point_tensor`, `FundamentalCurve.Spec.Trace.pair`. -/
def tensor (i : IsoA (T.path X) B) (j : IsoA (T.path Y) D) :
    IsoA (T.path (X ⊗ₒ Y)) (B ⊗ₒ D) :=
  (T.path.mul X Y).symm.trans (i.tensor j)

end Trace

open ArithmeticIntersections

variable {S : Arith} {E : Ac} [Tensor E] [Abel E] [Measured E]
    (T : Trace S.G E)

/-- In trace, `Place` denotes `IsoA (T.path (S.gen X)) B`. See `FundamentalCurve.Vistas.send_pre`, `FundamentalCurve.Vistas.Scene.pos`. -/
abbrev Trace.Place (X : S.B) (B : E) := IsoA (T.path (S.gen X)) B


variable {X Y : S.B} {B D : E}

/-- In trace, `pair` denotes `T.tensor i j`. See `FundamentalCurve.Down.Panorama.right`, `FundamentalCurve.Down.Panorama.product`. -/
def Trace.pair (i : T.Place X B) (j : T.Place Y D) : T.Place (X ⊗ₒ Y) (B ⊗ₒ D) :=
  T.tensor i j

/-- In trace, `pre` denotes `(T.path.toAF.iso (S.gen.iso e)).trans i`. See `FundamentalCurve.Vistas.send_pre`, `FundamentalCurve.Down.FilmCan.same`. -/
def Trace.pre (i : T.Place X B) (e : IsoA Y X) : T.Place Y B :=
  (T.path.toAF.iso (S.gen.iso e)).trans i

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec

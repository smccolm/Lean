-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.Tower
public import OAI.NumberTheory.Langlands.ED.Origin

/-! # Width lines on the division tower -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ED

open CategoryTheory AG

/-- Origin of the tower. -/
noncomputable def TE.origin [Curve] (d : Type) : TE d (CommAlgCat.of K0 K0) := fun _ => 0

/-- Width-indexed lines, rigidified at the origin. -/
class LineData [Curve] [OriginData] where
  /-- Field of `LineData` with type `Type} [Fintype d] (W : Width d) : QC.Line (TE d)`. See `ED.gen_sq`, `ED.powers`. -/
  L {d : Type} [Fintype d] (W : Width d) : QC.Line (TE d)
  /-- Field of `LineData` with type `Type} [Fintype d] (W : Width d) : (L W).Frame (TE.origin d)`. See `ED.Eval.axis_to`, `ED.Eval.cast_to`. -/
  frame {d : Type} [Fintype d] (W : Width d) : (L W).Frame (TE.origin d)
  /-- Field of `LineData` with type `Type) [Fintype d] : QC.unit (TE d) ≅ (L (0 : Width d)).sheaf`. See `ED.app_section`, `ED.Fiber.one_def`. -/
  unitIso (d : Type) [Fintype d] : QC.unit (TE d) ≅ (L (0 : Width d)).sheaf
  /-- Field of `LineData` with type `Type} [Fintype d] (W V : Width d) :`. See `ED.global_mul`, `ED.Fiber.mul_def`. -/
  mulIso {d : Type} [Fintype d] (W V : Width d) :
    (L W).sheaf.tensor (L V).sheaf ≅ (L (W + V)).sheaf
  /-- Field of `LineData` with type `Type} [Fintype d] (x : d → GaussRat) :`. See `ED.LineData.axisIso`. -/
  evalIso {d : Type} [Fintype d] (x : d → GaussRat) :
    (QC.pull (TE.eval x)).obj theta.sheaf ≅ (L (Width.sq x)).sheaf
  /-- Field of `LineData` with type `Type} [Fintype d] [Fintype d'] (T : Matrix d d' GaussRat) (W : Width d) :`. -/
  pullIso {d d' : Type} [Fintype d] [Fintype d'] (T : Matrix d d' GaussRat) (W : Width d) :
    (QC.pull (TE.change T)).obj (L W).sheaf ≅ (L (W.pull T)).sheaf
  /-- Field of `LineData` with type `Type} [Fintype d] [Fintype d'] (W : Width d) (V : Width d') :`. See `ED.DivisionProof.pairUnit`. -/
  boxIso {d d' : Type} [Fintype d] [Fintype d'] (W : Width d) (V : Width d') :
    QC.tensor
      ((QC.pull (TE.restrict (d' := d ⊕ d') Sum.inl)).obj (L W).sheaf)
      ((QC.pull (TE.restrict (d' := d ⊕ d') Sum.inr)).obj (L V).sheaf) ≅
    (L (W.sum V)).sheaf

end OAI.NumberTheory.Langlands.ED

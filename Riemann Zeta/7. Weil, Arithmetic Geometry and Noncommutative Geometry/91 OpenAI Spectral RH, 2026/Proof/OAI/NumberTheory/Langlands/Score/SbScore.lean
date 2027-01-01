-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Sb.SbPair
public import OAI.NumberTheory.Langlands.IndepPair.ScoreTensor

/-!
# Tensor of flags in a measured tensor category

Use `IndepPair` API on `Sb.pair X Y` for `tensor`; the cylinders
are exactly the action of the exact functors on scores.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {X Y : C}

/-- In sb score, `tensor` denotes `(Sb.pair X Y).tensor F G`. See `Score.gt_tensor`, `Score.tensor_def`. -/
abbrev tensor (F : Score (Sb X)) (G : Score (Sb Y)) : Score (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).tensor F G

/-- In sb score, `cyl` denotes `(Sb.pair X Y).leftHom.mapScore F`. See `Score.ge_cyl`, `Score.tensor_def`. -/
abbrev cyl (F : Score (Sb X)) (Y : C) : Score (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).leftHom.mapScore F

/-- In sb score, `lcyl` denotes `(Sb.pair X Y).rightHom.mapScore G`. See `Score.tensor_def`. -/
abbrev lcyl (X : C) (G : Score (Sb Y)) : Score (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).rightHom.mapScore G

theorem ge_cyl (F : Score (Sb X)) (Y : C) (t : ℝ) : (F.cyl Y).ge t = (F.ge t).cyl Y := rfl

theorem tensor_def (F : Score (Sb X)) (G : Score (Sb Y)) :
    F.tensor G = F.cyl Y + G.lcyl X := rfl

end OAI.NumberTheory.Langlands.Score

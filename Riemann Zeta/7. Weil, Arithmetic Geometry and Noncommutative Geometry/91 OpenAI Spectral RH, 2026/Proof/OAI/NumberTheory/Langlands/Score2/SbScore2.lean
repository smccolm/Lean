-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Score.SbScore
public import OAI.NumberTheory.Langlands.ScoreTensorSpace

/-! # Tensor of square-integrable flags -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Score2
open scoped Ac

variable {C : Ac} [Abel C] [Tensor C] [Measured C] [TensorMeasured C] [LengthComplete C]
variable {X Y : C}

/-- In sb score2, `tensor` denotes `(Sb.pair X Y).tensor2 F G`. See `Score2.tensor_def`, `Score2.mean_tensor`. -/
abbrev tensor (F : Score2 (Sb X)) (G : Score2 (Sb Y)) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).tensor2 F G

/-- In sb score2, `cyl` denotes `(Sb.pair X Y).leftHom.mapScore2 F`. See `Score2.tensor_def`. -/
abbrev cyl (F : Score2 (Sb X)) (Y : C) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).leftHom.mapScore2 F

/-- In sb score2, `lcyl` denotes `(Sb.pair X Y).rightHom.mapScore2 G`. See `Score2.tensor_def`. -/
abbrev lcyl (X : C) (G : Score2 (Sb Y)) : Score2 (Sb (X ⊗ₒ Y)) :=
  (Sb.pair X Y).rightHom.mapScore2 G

theorem toScore_tensor (F : Score2 (Sb X)) (G : Score2 (Sb Y)) :
    (F.tensor G).toScore = F.toScore.tensor G.toScore := rfl

theorem tensor_def (F : Score2 (Sb X)) (G : Score2 (Sb Y)) :
    F.tensor G = F.cyl Y + G.lcyl X := rfl

end OAI.NumberTheory.Langlands.Score2

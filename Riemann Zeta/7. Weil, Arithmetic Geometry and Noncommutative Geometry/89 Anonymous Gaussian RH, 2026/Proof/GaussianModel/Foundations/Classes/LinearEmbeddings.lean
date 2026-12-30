-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.PartialEmbeddings
import GaussianModel.Foundations.Ultralimits.Basic

noncomputable section
namespace GaussianFoundations
variable {L L' : Lin} {ι : Type} [Finite ι] {X : L.Sub ι}

namespace Class
variable (P : Class L)

open Classical in
/-- Construction for linear embeddings used in `Class.retract_apply`, `Class.retractEmb_apply`. -/
def retract : PHom P P.lin where
  toFun X := if h : P X then P.toLin X h else ⊥
  map_inf h h' := by simp only [h, h', P.inf h h', dite_true]; rfl
  map_map f _ h := by simp only [h, P.map h, dite_true]; rfl
  map_comap f _ h := by simp only [h, P.comap h, dite_true]; rfl

@[simp] theorem retract_apply (h : P X) : P.retract X = P.toLin X h := by simp only [retract, h, dite_true]

variable [Ranked L]

/-- Construction for linear embeddings used in `Class.retractEmb_apply`, `Limit.Power.move`. -/
def retractEmb : PartialRankEmbedding P P.lin := ⟨P.retract, fun h => by simp [h]⟩

@[simp] theorem retractEmb_apply : P.retractEmb X = P.retract X := rfl

end Class

variable {P : Class L} [Ranked L] [Ranked L']

/-- Construction for linear embeddings used in `PartialRankEmbedding.toEmb_apply`. -/
def PartialRankEmbedding.toEmb (φ : PartialRankEmbedding P L') : Emb P.lin L' := φ.compEmb P.emb fun _ _ => P.incl_mem

@[simp] theorem PartialRankEmbedding.toEmb_apply (φ : PartialRankEmbedding P L') (X : P.lin.Sub ι) : φ.toEmb X = φ (P.incl X) := rfl

end GaussianFoundations

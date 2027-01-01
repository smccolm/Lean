-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LMS.Family

/-!
# Completion of local metric systems
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u

/-- Data for completion api with fields `space`, `emb`. See `LMS.Embedding.completion`. -/
structure Completion {C : Ac} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) where
  /-- Field of `Completion` with type `LMS C`. -/
  space : LMS C
  /-- Field of `Completion` with type `S.Embedding space`. -/
  emb : S.Embedding space
  dense (A) : DenseRange (emb.toFun (A := A))

/-- Conditions for completion api with fields `exists_completion`. See `LMS.completionTheory`, `Charts.Price.recoveryAPI`. -/
class CompletionTheory : Prop where
  exists_completion {C : Ac.{u}} [Tensor C] [Rows C] {t : Bool} (S : LMS C t) :
    Nonempty S.Completion

end OAI.NumberTheory.Langlands.LMS

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms

namespace GaussianFoundations
open Lin.Sub

/-- Predicate for factor exchange used in `Class.ExactSwaps.hasSwaps`, `exists_factor`. -/
def Class.HasSwaps {L : Lin} [Sited L] (P : Class L) : Prop :=
  ∀ (g : Equiv.Perm Site) (R : Set Site), R.Countable → (∀ s ∈ R, g s = s) → ∀ {ι : Type} [Finite ι] (X : L.Sub ι), ∀ ε > 0,
    ∃ (θ : L.M ≃+ L.M) (G : L.Sub (Unit ⊕ Unit)) (Y : L.Sub ι), P G ∧ On Rᶜ G ∧ (∀ x, x ∈ G ↔ x (.inr ()) = θ (x (.inl ()))) ∧
      (∀ x, x ∈ X ↔ (fun i => θ (x i)) ∈ Y) ∧ dist Y (perm g X) < ε

end GaussianFoundations

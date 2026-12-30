-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Defs
import GaussianModel.Foundations.Flag.Sum

namespace GaussianFoundations.Statement
open Equiv MeasureTheory

/-- Structure for charged category with fields including `gate`, `gate_one`, `gate_mul`, `graph`. See `TestsBoundedBy.Action.exists_bits`. -/
structure BitPermutationGraphs (L : Lin) [World L] where
  /-- Field of `BitPermutationGraphs` with values in `Perm (Site → Bool) → AddMonoid.End L.M`. -/
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  /-- Field of `BitPermutationGraphs` with values in `Perm (Site → Bool) → L.Sub (Unit ⊕ Unit)`. -/
  graph : Perm (Site → Bool) → L.Sub (Unit ⊕ Unit)
  mem_graph (γ x) : x ∈ graph γ ↔ gate γ (x (.inl ())) = x (.inr ())
  const_graph {I : Finset Site} {γ} : IsGate ↑I γ → On I (graph γ) ∧ Bdl (graph γ) ∧ ht (graph γ) = 0
  gatePreservesOfSupportedCompl {ι : Type} [Finite ι] {I : Finset Site} {γ} {X : L.Sub ι} : IsGate ↑I γ → On (↑I)ᶜ X → ∀ x ∈ X, (fun i => gate γ (x i)) ∈ X
  perm_graph {I : Finset Site} {γ δ} (g : Perm Site) : IsGate ↑I γ → (∀ x, δ x ∘ g = γ (x ∘ g)) → perm g (graph γ) = graph δ
  /-- Field of `BitPermutationGraphs` with values in `(Site →₀ ℝ) → Flag (L.Sub Unit)`. -/
  q : (Site →₀ ℝ) → Flag (L.Sub Unit)
  const_q (ξ t) : On ξ.support (q ξ t) ∧ Bdl (q ξ t) ∧ ht (q ξ t) = 0
  perm_q (g : Perm Site) (ξ t) : perm g (q ξ t) = q (ξ.equivMapDomain g) t
  q_add (ξ η) : q (ξ + η) = q ξ + q η
  mean_q (ξ) : (q ξ).mean = 0
  pair_q (ξ η) : (q ξ).pair (q η) = ξ.sum fun s x => x * η s
  gate_q {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q ξ t
  move_q {I : Finset Site} {g : Perm Site} {γ : Perm (Site → Bool)} (ξ t) : (∀ s ∉ I, g s = s) → (∀ x, γ x ∘ g = x) →
    ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q (ξ.equivMapDomain g) t

/-- Predicate for charged category used in `Main.chargedBitModelWithMatricesExists_holds`, `TestsBoundedBy.chargedBitModelWithMatricesExists_of_initial`. -/
def BitModelWithMatricesExists : Prop := ∀ (K : Type) [Field K] [NumberField K],
  ∃ (L : Lin) (_ : World L), Nonempty (LargeMatrices K L) ∧ Nonempty (BitPermutationGraphs L)

end GaussianFoundations.Statement

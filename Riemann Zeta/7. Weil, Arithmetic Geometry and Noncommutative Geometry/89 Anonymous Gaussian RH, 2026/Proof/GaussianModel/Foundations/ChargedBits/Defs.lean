-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.LargeMatrices
import GaussianModel.Foundations.Defs.FactorExchange
import GaussianModel.Foundations.Flag.Defs

noncomputable section
namespace GaussianFoundations
open Equiv MeasureTheory
variable {β : Type}

/-- Conditions for charged bits with fields `writes`, `reads`. See `FirstWorld.gate_map_mul`. -/
structure IsGate (I : Set β) (γ : Perm (β → Bool)) : Prop where
  writes (x) : ∀ b ∉ I, γ x b = x b
  reads (x y) : (∀ b ∈ I, x b = y b) → ∀ b ∈ I, γ x b = γ y b

/-- Structure for charged bits with fields including `gate`, `gate_one`, `gate_mul`, `isBundle_gate`. See `Theta.Marks.isEmb`. -/
structure Charges (L : Lin) [World L] [Fintype β] (site : β → Site) (C : ℝ) where
  /-- Field of `Charges` used by `Theta.Marks.gate_side_q_eq_self`, `Theta.Marks.gate_side_gate_act_comp`. -/
  gate : Perm (β → Bool) → Emb L L
  gate_one {ι : Type} [Finite ι] (X : L.Sub ι) : gate 1 X = X
  gate_mul {ι : Type} [Finite ι] (γ δ) (X : L.Sub ι) : gate (γ * δ) X = gate γ (gate δ X)
  isBundle_gate {ι : Type} [Finite ι] (γ) {X : L.Sub ι} : Bdl X → Bdl (gate γ X)
  height_gate {ι : Type} [Finite ι] (γ) {X : L.Sub ι} : Bdl X → ht (gate γ X) = ht X
  gate_fix {ι : Type} [Finite ι] {I γ} {X : L.Sub ι} : IsGate I γ → On (site '' I)ᶜ X → gate γ X = X
  on_gate {ι : Type} [Finite ι] {I γ S} {X : L.Sub ι} : IsGate I γ → site '' I ⊆ S → On S X → On S (gate γ X)
  /-- Field of `Charges` used by `Theta.Marks.q_add`, `Theta.Marks.norm_q`. -/
  q : (β → ℝ) → Flag (L.Sub Unit)
  on_q (ξ t) : On (site '' Function.support ξ) (q ξ t)
  isBundle_family (ξ t) : Bdl (q ξ t)
  ht_q (ξ t) : ht (q ξ t) = 0
  mean_q (ξ) : (q ξ).mean = 0
  pair_q (ξ η) : (q ξ).pair (q η) = ∑ b, ξ b * η b
  integrable_q (ξ) : Integrable (fun x => x ^ 4) (q ξ).law
  fourth_q (ξ) : ∫ x, x ^ 4 ∂(q ξ).law ≤ C * (∑ b, ξ b ^ 2) ^ 2
  gate_q {I γ ξ} (t) : IsGate I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) → gate γ (q ξ t) = q ξ t
  move_q {γ : Perm (β → Bool)} (σ : Perm β) (ξ t) : (∀ x, γ x = x ∘ σ) → gate γ (q ξ t) = q (ξ ∘ σ) t

/-- Conditions for charged bits with fields `out`. See `Theta.weilBound`. -/
class ChargedBitModelsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    ∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)

/-- Conditions for charged bits with fields `out`. -/
class ChargedBitModelsWithSwapsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : World L) (_ : LargeMatrices K L) (C : ℝ),
    (∀ (β : Type) [Fintype β] (site : β → Site), site.Injective → Nonempty (Charges L site C)) ∧
      ∀ P : Class L, (∀ G : L.Sub (Unit ⊕ Unit), Bdl G ∧ ht G = 0 → P G) → P.HasSwaps

end GaussianFoundations

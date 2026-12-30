-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ChargedBits.Defs

noncomputable section
namespace GaussianFoundations
open Equiv MeasureTheory Filter

/-- Predicate for initial action in terms of `Lin`, `Ranked`. -/
def IsMorphism {L : Lin} [Ranked L] [Degrees L] (a : AddMonoid.End L.M) (D : L.Div) : Prop :=
  ∃ G : L.Sub (Unit ⊕ Unit), (∀ x, x ∈ G ↔ a (x (.inl ())) = x (.inr ())) ∧ Bdl G ∧ 0 ≤ deg (Sum.elim (fun _ => 0) fun _ => D) G

/-- Structure for initial action with fields including `mat`, `mat_congr`, `mat_morphism`, `mat_mat`. See `FirstWorld.compl`. -/
structure FirstWorld (K : Type) [Field K] [NumberField K] (L : Lin) [Ranked L] [Degrees L] extends PrimeDivisors L (Spot K) where
  /-- Field of `FirstWorld` with values in `Site → Large K →+* AddMonoid.End L.M`. -/
  mat : Site → Large K →+* AddMonoid.End L.M
  mat_congr (s) {a b : Large K} : (∀ᶠ n in atTop, a.1 n = b.1 n) → mat s a = mat s b
  mat_morphism (s) {a : Large K} {D} : SizeLe a.1 D → IsMorphism (mat s a) (Finsupp.linearCombination ℝ div D)
  mat_mat {s t} (a b) : s ≠ t → Commute (mat s a) (mat t b)
  /-- Field of `FirstWorld` used by `FirstWorld.index_mul'`, `FirstWorld.index_proj`. -/
  index : Perm Site → AddMonoid.End L.M
  index_one : index 1 = 1
  index_mul {I : Finset Site} {σ τ : Perm Site} : (∀ s ∉ I, σ s = s) → (∀ s ∉ I, τ s = s) → index (σ * τ) = index σ * index τ
  index_morphism {I : Finset Site} {σ : Perm Site} : (∀ s ∉ I, σ s = s) → IsMorphism (index σ) 0
  index_mat {I : Finset Site} {σ : Perm Site} (s a) : (∀ s ∉ I, σ s = s) → index σ * mat s a = mat (σ s) a * index σ
  /-- Field of `FirstWorld` used by `FirstWorld.gate_map_mul`, `FirstWorld.commute_gate_index`. -/
  gate : Perm (Site → Bool) → AddMonoid.End L.M
  gate_one : gate 1 = 1
  gate_mul {I : Finset Site} {γ δ} : IsGate ↑I γ → IsGate ↑I δ → gate (γ * δ) = gate γ * gate δ
  isMorphismGate {I : Finset Site} {γ} : IsGate ↑I γ → IsMorphism (gate γ) 0
  commuteGateMatrix {I : Finset Site} {γ} (s a) : IsGate ↑I γ → Commute (gate γ) (mat s a)
  commuteGateIndex {I : Finset Site} {γ} {σ : Perm Site} : IsGate ↑I γ → (∀ s ∉ I, σ s = s) → Commute (gate γ) (index σ)
  /-- Field of `FirstWorld` used by `FirstWorld.proj_q`, `FirstWorld.proj_eq`. -/
  q : (Site →₀ ℝ) → Flag (L.Sub Unit)
  neutral_q (ξ t) : Bdl (q ξ t) ∧ ht (q ξ t) = 0
  pair_q : ∃ c > (0 : ℝ), ∀ ξ η, (q ξ).pair (q η) = c * ξ.sum fun s x => x * η s
  integrable_q (s) : Integrable (fun x => x ^ 4) (q (.single s 1)).law
  mat_q (s a ξ t) : ∀ x ∈ q ξ t, (fun i => mat s a (x i)) ∈ q ξ t
  index_q {I : Finset Site} {σ : Perm Site} (ξ t) : (∀ s ∉ I, σ s = s) → ∀ x ∈ q ξ t, (fun i => index σ (x i)) ∈ q ξ t
  gate_q {I : Finset Site} {γ} {ξ : Site →₀ ℝ} (t) : IsGate ↑I γ → (∀ a ∈ I, ∀ b ∈ I, ξ a = ξ b) →
    ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q ξ t
  move_q {I : Finset Site} {σ : Perm Site} {γ : Perm (Site → Bool)} {ξ η : Site →₀ ℝ} (t) : (∀ s ∉ I, σ s = s) → (∀ x, γ x = x ∘ σ) →
    (∀ s, η s = ξ (σ s)) → ∀ x ∈ q ξ t, (fun i => gate γ (x i)) ∈ q η t

/-- Conditions for initial action with fields `out`. See `Cube.initialChargedBitModelsExist_of_seedClaim`. -/
class FirstChargedBitModelsExist : Prop where
  out (K : Type) [Field K] [NumberField K] : ∃ (L : Lin) (_ : Ranked L) (_ : Complete L) (_ : Degrees L), Nonempty (FirstWorld K L)

end GaussianFoundations

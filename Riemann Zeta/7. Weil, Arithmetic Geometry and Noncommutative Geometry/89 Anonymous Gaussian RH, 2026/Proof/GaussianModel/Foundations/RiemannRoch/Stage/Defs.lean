-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.SubquotientSlopes
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
variable {L : Lin} [World L] {ι : Type} [Finite ι]

/-- Construction for stage used in `RiemannRochFamily.hull_le`, `RiemannRochFamily.le_hull`. -/
def hull (a : ℝ) (R : L.Sub ι) : ℝ := sInf ((fun K => Nat.card ι - rk K + a * exc K R) '' {K | Neutral K})

/-- Structure for stage with fields including `le_s`, `D_pos`, `D_le`, `le_M`. See `RiemannRochFamily.Stage.map_E`. -/
structure Stage (L : Lin) [World L] (c ε : ℝ) (m : ℕ) where
  /-- Parameters of `Stage` shared by the fields that follow. -/
  (s D M u price : ℝ)
  le_s : m + 1 ≤ s
  D_pos : 0 < D
  D_le : D ≤ ε
  le_M : s / D ≤ M
  u_pos : 0 < u
  price_pos : 0 < price
  /-- Parameters of `Stage` shared by the fields that follow. -/
  (sites base : Set Site)
  /-- Field of `Stage` used by `RiemannRochFamily.Tower.point_subset`, `RiemannRochFamily.Stage.map`. -/
  point : ℕ → Set Site
  countable : sites.Countable
  base_subset : base ⊆ sites
  point_subset (i) : point i ⊆ sites
  disjoint (i) : Disjoint base (point i)
  pairwise : Pairwise fun i j => Disjoint (point i) (point j)
  /-- Field of `Stage` used by `RiemannRochFamily.Tower.on_R`, `RiemannRochFamily.Tower.le_cod`. -/
  R : L.Sub Unit
  isBundle_R : Bdl R
  on_R : On base R
  slopes_R : SlopesLe 0 R ⊤ (c * s)
  /-- Field of `Stage` used by `RiemannRochFamily.Tower.on_I`, `RiemannRochFamily.Tower.off_I`. -/
  I : ℕ → L.Sub Unit
  isBundle_I (i) : Bdl (I i)
  on_I (i) : On (point i) (I i)
  slopes_I (i) : SlopesLe 0 (I i) ⊤ (c * M)
  ht_I (i) : ht (I i) ≤ c * (2 * D)
  alike (i j) : ∃ g : Equiv.Perm Site, g '' point i = point j ∧ perm g (I i) = I j
  block (d : Finset ℕ) : d.card * D ≤ 2 * s → s * rk (step ⊥ (d.inf I) (c * (ε - d.card * D))) ≤ ε
  /-- Field of `Stage` used by `RiemannRochFamily.Tower.on_K₀`, `RiemannRochFamily.Tower.val_K₀`. -/
  K₀ : L.Sub Unit
  neutral_K₀ : Neutral K₀
  on_K₀ : On sites K₀
  rk_K₀ : 1 - rk K₀ ≤ u * (s + ε)
  mul_excess_K0_le : M ^ m * price * exc K₀ R ≤ u
  /-- Field of `Stage` used by `RiemannRochFamily.Tower.on_K`, `RiemannRochFamily.Tower.val_K`. -/
  K : ℕ → L.Sub Unit
  neutral_K (i) : Neutral (K i)
  on_K (i) : On sites (K i)
  K₀_le (i) : K₀ ≤ K i
  K_ne_top (i) : K i ≠ ⊤
  rk_K (i) : 1 - rk (K i) ≤ u * D * (1 + ε / s)
  exc_K (i) : M ^ m * price * exc (K i) (R ⊔ I i) ≤ u
  le_hull : u * (s - ε) ≤ hull price R
  le_hull_I (i) : u * D * (1 - ε) ≤ hull price (R ⊔ I i)

/-- Predicate for stage used in `RiemannRochFamily.Stage.Resolves.map`, `RiemannRochFamily.exists_stage`. -/
def Stage.Resolves {c ε : ℝ} {m : ℕ} (P : Stage L c ε m) (A : L.Sub Unit) : Prop :=
  ∀ g, On P.sitesᶜ (perm g A) → ∃ B X : L.Sub Unit, Bdl B ∧ (∀ S, On S (perm g A) → On S B) ∧ dist B (perm g A) ≤ ε ∧ ht B ≤ ht A ∧
    Neutral X ∧ 1 - rk X ≤ P.u * P.D * (1 - rk A + ε) ∧ P.M ^ m * P.price * exc X (P.R ⊔ P.I 0 ⊔ B) ≤ P.u

end GaussianFoundations.RiemannRochFamily

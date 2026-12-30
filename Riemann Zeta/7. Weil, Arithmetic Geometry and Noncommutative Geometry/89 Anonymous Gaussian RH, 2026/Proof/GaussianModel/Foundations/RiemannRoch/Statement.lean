-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Defs
import GaussianModel.Foundations.Limit.Swaps
import GaussianModel.Foundations.Flow.Defs

noncomputable section
namespace GaussianFoundations
open Filter
variable {Z : Flow}

/-- Construction for statement used in `Cat.Solved.kernels`, `Probe.Rich.solution`. -/
def ModelUltralimit.constants {𝒰 L c L'} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') : Constants L' :=
  ⟨Λ.Strict, Λ.ample_strict, fun h => Λ.strict_le h⟩

namespace RiemannRochFamily

/-- Structure for statement with fields `L`, `A`. See `RiemannRochFamily.Family.Solution.derived`. -/
structure Family (Z : Flow) where
  /-- Field of `Family` used by `RiemannRochFamily.Family.Obeys.ht_pos`, `RiemannRochFamily.Family.Obeys.le_ht_self`. -/
  L : Lin
  [world : World L]
  /-- Field of `Family` used by `RiemannRochFamily.Family.Obeys.ht_pos`, `RiemannRochFamily.Family.Obeys.le_ht_self`. -/
  A : Z → L.Sub Unit

attribute [instance] Family.world

/-- Conditions for statement with fields including `bdl`, `rk_eq`, `uniformContinuous`, `ht_le`. See `RiemannRochFamily.Family.Linear.obeys`. -/
structure Family.Linear (F : Family Z) : Prop where
  bdl (z) : Bdl (F.A z)
  rk_eq (z) : rk (F.A z) = rk (F.A 1)
  uniformContinuous : UniformContinuous F.A
  ht_le : ∃ C, ∀ z, ht (F.A z) ≤ C * Z.exp z
  le_ht : ∃ a > 0, ∀ z X, Bdl X → dist X (F.A z) < a → a * Z.exp z ≤ ht X
  growth : ∃ S : Set Site, S.Countable ∧ (∀ z, On S (F.A z)) ∧ ∀ δ > (0 : ℝ), ∃ C : ℝ,
    ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ), Pairwise (fun k l => Disjoint (g k '' S) (g l '' S)) →
      0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) → ∃ K : F.L.Sub Unit, Neutral K ∧
        1 - rk K ≤ C * R * Real.exp (δ * s.card) * (1 - rk (F.A 1)) ^ s.card ∧
        exc K (s.sup fun k => perm (g k) (F.A (z k))) ≤ Real.exp (-(s.card / δ)) * (1 - rk (F.A 1)) ^ s.card

/-- Derived in the construction of statement. See `RiemannRochFamily.Family.Solution.derived`. -/
inductive Family.Derived (F : Family Z) : Family Z → Prop
  | refl : Derived F F
  | limit {𝒰 : Ultrafilter ℕ} (G : ℕ → Family Z) (H : Family Z) (ξ : ℕ → ℝ) (Λ : ModelUltralimit 𝒰 (fun n => (G n).L) (fun n => (ξ n).exp) H.L) :
    (∀ n, Derived F (G n)) → (∀ z, Λ.To (fun n => (G n).A (z * Z.real (ξ n))) (H.A z)) → Derived F H
  | extension (G H : Family Z) (φ : Ext G.L H.L) : Derived F G → φ.Conservative → (∀ z, φ (G.A z) = H.A z) → Derived F H

/-- Structure for statement with fields including `term`, `ξ`, `Λ`, `derived_term`. See `RiemannRochFamily.Family.Solution.derived`. -/
structure Family.Solution (F : Family Z) extends Family Z where
  /-- Field of `Solution` used by `Probe.Rich.solution`, `Code.exists_solution`. -/
  term : ℕ → Family Z
  /-- Field of `Solution` used by `Probe.Rich.solution`, `Code.exists_solution`. -/
  ξ : ℕ → ℝ
  /-- Field of `Solution` used by `Probe.Rich.solution`, `Code.exists_solution`. -/
  Λ : ModelUltralimit (hyperfilter ℕ) (fun n => (term n).L) (fun n => (ξ n).exp) L
  derived_term (n) : F.Derived (term n)
  to_A (z) : Λ.To (fun n => (term n).A (z * Z.real (ξ n))) (A z)
  swaps : (Neutral : Class F.L).HasSwaps → Λ.Strict.ExactSwaps
  sections [Sheaves L] : Nonempty (Sections Λ.constants A)

theorem Family.Solution.derived {F : Family Z} (G : F.Solution) : F.Derived G.toFamily := .limit _ _ _ G.Λ G.derived_term G.to_A

end RiemannRochFamily

/-- Conditions for statement with fields `out`. See `codesGiveCurves`. -/
class RiemannRoch : Prop where
  out {Z : Flow} (F : RiemannRochFamily.Family Z) : F.Linear → Nonempty F.Solution

end GaussianFoundations

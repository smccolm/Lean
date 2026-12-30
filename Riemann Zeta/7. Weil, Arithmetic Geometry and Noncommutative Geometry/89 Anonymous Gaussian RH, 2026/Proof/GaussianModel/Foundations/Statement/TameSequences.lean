-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.Category

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Statement

/-- `∫ s, max (s + w) 0 ∂slopes E`, as used in `Cat.h₀_mono`, `Cat.h₀_nonneg`. -/
def h₀ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (s + w) 0 ∂slopes E
/-- `∫ s, max (-s - w) 0 ∂slopes E`, as used in `Cat.h₁_eq`, `Cat.h₁_anti`. -/
def h₁ {C : Type} [Numbers C] (E : C) (w : ℝ) : ℝ := ∫ s, max (-s - w) 0 ∂slopes E

variable (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, Numbers (C n)]

/-- Construction for tame sequences used in `Cat.im_sum`, `Cat.Build.tails`. -/
def IsTame (ξ : ℕ → ℝ) : ObjectProperty (∀ n, C n) := fun E =>
  (∀ n, IsBundle (E n)) ∧ (∃ r, ∀ᶠ n in hyperfilter ℕ, rank (E n) ≤ r) ∧
    ∀ ε > 0, ∃ a, ∀ᶠ n in hyperfilter ℕ, h₀ (E n) (-(a * (ξ n).exp)) + h₁ (E n) (a * (ξ n).exp) ≤ ε * (ξ n).exp

/-- Construction for tame sequences used in `Cat.Sorts.rank_sum`, `Cat.areConstants_le`. -/
def AreConstants : ObjectProperty (∀ n, C n) := fun U => (∀ n, IsConstant (U n)) ∧ ∃ r, ∀ᶠ n in hyperfilter ℕ, rank (U n) ≤ r

/-- `(IsTame C ξ).FullSubcategory`, as used in `Cat.im_sum`, `Cat.Build.tails`. -/
abbrev TameSeq (ξ : ℕ → ℝ) := (IsTame C ξ).FullSubcategory
/-- `(AreConstants C).FullSubcategory`, as used in `Cat.Sorts.rank_sum`, `Cat.Frames.long_expr`. -/
abbrev ConstSeq := (AreConstants C).FullSubcategory

end GaussianFoundations.Cat

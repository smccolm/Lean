-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.Category
import GaussianModel.Foundations.Defs.Code

namespace GaussianFoundations.Statement
open CategoryTheory Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {Z : Flow} (π : Primes Z) (τ : Twists C π.P)
  {W : C} (A : Z → Subobject W)

/-- Conditions for categories and structures with fields including `constant`, `rank_one`, `subbundle`, `continuous`. See `Cat.Solved.kernels`. -/
structure IsCode : Prop where
  constant : IsConstant W
  rank_one : rank W = 1
  subbundle (z) : IsSubbundle (A z)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (A z) (A z') < ε
  height_le : ∃ c, ∀ z, height (A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

/-- Predicate for categories and structures used in `Cat.Solved.kernels`, `Bridge.exists_code`. -/
def IsLipschitz : Prop := ∃ c, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (A (z * π.cls p ^ j)) (A z) ≤ c * h

/-- `∀ u, Z.pos u = 0 → (∀ z, A (z * u) = A z) → u = 1`, as used in `Cat.Solved.kernels`, `Bridge.exists_code`. -/
def IsFaithful : Prop := ∀ u, Z.pos u = 0 → (∀ z, A (z * u) = A z) → u = 1

/-- Predicate for categories and structures used in `Main.same_codes`, `Main.enough_codes`. -/
def HasCode : Prop :=
  ∃ (C : Type) (_ : SmallCategory C) (_ : Abelian C) (_ : MonoidalCategory C) (_ : SymmetricCategory C) (_ : Numbers C) (_ : Rules C)
    (τ : Twists C π.P) (W : C) (A : Z → Subobject W), IsCode π τ A ∧ IsLipschitz π τ A ∧ IsFaithful A

/-- Predicate for categories and structures used in `Main.weil_categories`, `Bridge.categoriesGiveWeil`. -/
def CategoriesGiveWeil : Prop :=
  ∀ (C : Type) [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
    (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (τ : Twists C π.P) (W : C) (A : Z → Subobject W),
    Z.Lie → π.Independent → IsCode π τ A → IsLipschitz π τ A → IsFaithful A → π.WeilInequality

end GaussianFoundations.Statement

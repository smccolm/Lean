-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Statement
open CategoryTheory Limits MonoidalCategory MeasureTheory

/-- Structure for category with fields `rank`, `degree`, `slopes`. See `Cat.h₁_eq`. -/
class Numbers (C : Type) where
  rank : C → ℝ
  degree : C → ℝ
  slopes : C → Measure ℝ

export Numbers (rank degree slopes)
/-- Rank of an object, exported from `Numbers.rank`. -/
add_decl_doc rank
/-- Degree of an object, exported from `Numbers.degree`. -/
add_decl_doc degree
/-- Slope distribution of an object, exported from `Numbers.slopes`. -/
add_decl_doc slopes

variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [Numbers C] {W : C}

/-- `∀ T : Subobject E, rank (T : C) = 0 → T = ⊥`, as used in `Cat.h₁_eq`, `Cat.h₀_mono`. -/
def IsBundle (E : C) : Prop := ∀ T : Subobject E, rank (T : C) = 0 → T = ⊥

/-- `IsBundle (cokernel Y.arrow)`, as used in `Bridge.liouville`, `Cat.Sorts.sat_rep`. -/
def IsSubbundle (Y : Subobject W) : Prop := IsBundle (cokernel Y.arrow)

/-- `IsBundle E ∧ ∀ᵐ s ∂slopes E, s = 0`, as used in `Bridge.liouville`, `Cat.dgr_im_eq_zero`. -/
def IsConstant (E : C) : Prop := IsBundle E ∧ ∀ᵐ s ∂slopes E, s = 0

variable (C) in
/-- Conditions for category with fields including `rank_nonneg`, `rank_add`, `degree_add`, `length_pos`. See `Cat.h₁_eq`. -/
class Rules [SymmetricCategory C] : Prop where
  rank_nonneg (E : C) : 0 ≤ rank E
  rank_add {S : ShortComplex C} : S.ShortExact → rank S.X₂ = rank S.X₁ + rank S.X₃
  degree_add {S : ShortComplex C} : S.ShortExact → degree S.X₂ = degree S.X₁ + degree S.X₃
  length_pos {E : C} : rank E = 0 → ¬IsZero E → 0 < degree E
  exists_torsion (E : C) : ∃ T, IsGreatest {T : Subobject E | rank (T : C) = 0} T
  right_exact (E : C) : PreservesFiniteColimits (tensorLeft E)
  left_exact {E : C} : IsBundle E → PreservesFiniteLimits (tensorLeft E)
  bundle_unit : IsBundle (𝟙_ C)
  bundle_tensor {E F : C} : IsBundle E → IsBundle F → IsBundle (E ⊗ F)
  rank_tensor {E : C} (F : C) : IsBundle E → rank (E ⊗ F) = rank E * rank F
  degree_tensor {E : C} (F : C) : IsBundle E → degree (E ⊗ F) = rank E * degree F + rank F * degree E
  slopes_mass {E : C} : IsBundle E → slopes E .univ = .ofReal (rank E)
  slopes_moment {E : C} : IsBundle E → Integrable id (slopes E) ∧ ∫ s, s ∂slopes E = degree E
  slopes_max {E : C} (w : ℝ) : IsBundle E →
    IsGreatest (.range fun Y : Subobject E => degree (Y : C) + w * rank (Y : C)) (∫ s, max (s + w) 0 ∂slopes E)
  slopes_tensor {E F : C} : IsBundle E → IsBundle F → slopes (E ⊗ F) = slopes E ∗ slopes F
  exists_constant {r : ℝ} : 0 ≤ r → ∃ E : C, IsConstant E ∧ rank E = r

/-- `imageSubobject ((I.arrow ⊗ₘ Y.arrow) ≫ (λ_ W).hom)`, as used in `Converse.sub_twist`, `Bridge.ofSubobject_twist`. -/
def twist (I : Subobject (𝟙_ C)) (Y : Subobject W) : Subobject W := imageSubobject ((I.arrow ⊗ₘ Y.arrow) ≫ (λ_ W).hom)

variable (C) in
/-- Structure for category with fields `O`, `length`, `add`, `sup`. See `Bridge.liouville`. -/
structure Twists (P : Type) where
  /-- Field of `Twists` used by `Bridge.ideal_prime`, `Bridge.distance_eq_gap`. -/
  O : P → ℝ → Subobject (𝟙_ C)
  length (p) {Δ} : 0 < Δ → rank (cokernel (O p Δ).arrow) = 0 ∧ degree (cokernel (O p Δ).arrow) = Δ
  add (p) {Δ Δ'} : 0 < Δ → 0 < Δ' → twist (O p Δ) (O p Δ') = O p (Δ + Δ')
  sup {p q Δ Δ'} : p ≠ q → 0 < Δ → 0 < Δ' → O p Δ ⊔ O q Δ' = ⊤

/-- `-degree (Y : C)`, as used in `Cat.Family.le_height`, `Bridge.exists_ne_of_height`. -/
def height (Y : Subobject W) : ℝ := -degree (Y : C)

/-- Construction for category used in `Cat.distance_eq`, `Cat.distance_dist`. -/
def distance (Y Y' : Subobject W) : ℝ := rank ((Y ⊔ Y' : Subobject W) : C) - rank ((Y ⊓ Y' : Subobject W) : C)

/-- Construction for category used in `Cat.distance_le_add`, `Converse.distance_eq`. -/
def Twists.distance {P : Type} (τ : Twists C P) (p : P) (Δ : ℝ) (Y Y' : Subobject W) : ℝ :=
  let X := Y ⊔ twist (τ.O p Δ) ⊤
  let X' := Y' ⊔ twist (τ.O p Δ) ⊤
  (degree ((X ⊔ X' : Subobject W) : C) - degree ((X ⊓ X' : Subobject W) : C)) / Δ

end GaussianFoundations.Statement

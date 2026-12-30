-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.Sections
import GaussianModel.Foundations.CategoriesAndStructures.Defs
import GaussianModel.Foundations.Defs.GeneralCode

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory Filter Topology Statement
variable {Z : Flow}

/-- Structure for main theorems with fields `C`, `W`, `constant`, `A`. See `Cat.exists_second`. -/
structure Family (Z : Flow) where
  /-- Field of `Family` used by `Cat.Family.isAnyCode`, `Cat.Family.isCode_limit`. -/
  C : Type
  [category : SmallCategory C]
  [abelian : Abelian C]
  [monoidal : MonoidalCategory C]
  [symmetric : SymmetricCategory C]
  [numbers : Numbers C]
  [rules : Statement.Rules C]
  /-- Field of `Family` used by `Cat.Family.le_height`, `Cat.Family.isAnyCode`. -/
  W : C
  constant : IsConstant W
  /-- Field of `Family` used by `Cat.Family.isAnyCode`, `Cat.Family.le_height`. -/
  A : Z → Subobject W

namespace Family
attribute [instance] category abelian monoidal symmetric numbers rules
variable (F : Family Z)

/-- Conditions for main theorems with fields including `rank_one`, `subbundle`, `rank_eq`, `continuous`. See `Cat.Family.isAnyCode`. -/
structure IsAnyCode (π : AnyPrimes Z) (τ : Twists F.C π.P) : Prop where
  rank_one : rank F.W = 1
  subbundle (z) : IsSubbundle (F.A z)
  rank_eq (z) : rank (F.A z : F.C) = rank (F.A 1 : F.C)
  continuous : ∀ ε > 0, ∃ δ > 0, ∀ z z', dist z z' < δ → distance (F.A z) (F.A z') < ε
  height_le : ∃ c, ∀ z, Statement.height (F.A z) ≤ c * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z, τ.distance p (h * Z.exp z * Z.pos (π.cls p)) (F.A (z * π.cls p)) (F.A z) ≤ ε
  le_height : ∃ c > 0, ∀ z X, IsSubbundle X → distance X (F.A z) < c → c * Z.exp z ≤ Statement.height X

/-- Construction for main theorems used in `Cat.Family.IsAnyCode.spectator_strict_copies`, `Cat.Family.isCode_limit`. -/
abbrev copies : ConstSeq fun _ => F.C := ⟨fun _ => F.W, fun _ => F.constant, _, .of_forall fun _ => le_rfl⟩

/-- Structure for main theorems with fields including `ξ`, `Λ`, `constant`, `A`. See `Cat.Family.isCode_limit`. -/
structure RescaledLimit where
  /-- Field of `RescaledLimit` used by `Cat.exists_second`, `Cat.Family.isCode_limit`. -/
  ξ : ℕ → ℝ
  /-- Field of `RescaledLimit` used by `Cat.Family.isCode_limit`, `Cat.Family.IsAnyCode.subTo`. -/
  Λ : LimitCategory (fun _ => F.C) ξ
  constant : IsConstant (Λ.strict.obj F.copies)
  /-- Field of `RescaledLimit` used by `Cat.Family.isCode_limit`, `Cat.Family.IsAnyCode.subTo`. -/
  A : Z → Subobject (Λ.strict.obj F.copies)
  subbundle (z) : IsSubbundle (A z)
  to_A (z) : Λ.HasSubobjectLimit (fun n => F.A (z * Z.real (ξ n))) (A z)

/-- `{ C := G.Λ.D, W := _, constant := G.constant, A := G.A }`, as used in `Cat.exists_second`, `Cat.Family.Low.of_limit`. -/
abbrev RescaledLimit.family {F : Family Z} (G : F.RescaledLimit) : Family Z := { C := G.Λ.D, W := _, constant := G.constant, A := G.A }

end Family

/-- Predicate for main theorems used in `Cat.limitsExist`, `Cat.Family.Low.exists_limit`. -/
def LimitsExist : Prop := ∀ (C : ℕ → Type) [∀ n, SmallCategory (C n)] [∀ n, Abelian (C n)] [∀ n, MonoidalCategory (C n)]
  [∀ n, SymmetricCategory (C n)] [∀ n, Numbers (C n)] [∀ n, Statement.Rules (C n)] (ξ : ℕ → ℝ), Nonempty (LimitCategory C ξ)

/-- Predicate for main theorems used in `Cat.limitsAreCodes`, `Main.limits_categories`. -/
def LimitsAreCodes : Prop := ∀ (Z : Flow) (F : Family Z) (G : F.RescaledLimit),
  (∀ π τ, F.IsAnyCode π τ → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ G.family.IsAnyCode π τ') ∧
    ∀ π τ, IsCode π τ F.A → ∃ τ', G.Λ.TwistsTo (fun _ => τ) τ' ∧ IsCode π τ' G.A ∧
      (IsLipschitz π τ F.A → IsLipschitz π τ' G.A) ∧ (IsFaithful F.A → IsFaithful G.A)

/-- Predicate for main theorems used in `Cat.theoremA`, `Main.theoremA_categories`. -/
def CodeHasRescaledLimitWithSections : Prop := ∀ (Z : Flow) (π : AnyPrimes Z) (F : Family Z) (τ : Twists F.C π.P), F.IsAnyCode π τ →
  ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit), Nonempty (SectionSpaces H.Λ.strict H.A)

/-- Predicate for main theorems used in `Cat.theoremB`, `Main.theoremB_categories`. -/
def TheoremB : Prop := ∀ (Z : Flow) [IsMulCommutative Z] (π : Primes Z) (F : Family Z) (τ : Twists F.C π.P),
  Z.Lie → π.Independent → IsCode π τ F.A → IsLipschitz π τ F.A → IsFaithful F.A →
    ∃ (G : F.RescaledLimit) (H : G.family.RescaledLimit) (σ : SectionSpaces H.Λ.strict H.A) (κ : Kernels H.Λ.strict H.A σ.T),
      (∀ V ∈ 𝓝 (1 : Z), ∃ ψ, κ.IsBump ψ ∧ tsupport ψ ⊆ V) ∧ ∀ ψ, κ.IsBump ψ → π.Weil ψ

end GaussianFoundations.Cat

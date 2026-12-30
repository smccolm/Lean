import GaussianModel.Foundations.Assembly.RiemannHypothesis
import GaussianModel.Foundations.Assembly.HypothesisComparison
import GaussianModel.Foundations.Assembly.CriticalLine
import GaussianModel.Foundations.Assembly.GatesAndCharges
import GaussianModel.Foundations.Categories.Main

namespace GaussianFoundations.Main

theorem riemann : _root_.RiemannHypothesis := (Join.weilBound ℚ).zeta

theorem hecke : Statement.RiemannHypothesis := WeilBound.riemannHypothesis Join.weilBound

theorem hecke_ideles : Statement.IdelicRiemannHypothesis ∧ Statement.SameCharacters := ⟨WeilBound.idelic Join.weilBound, sameCharacters⟩

theorem hecke_line (K : Type) [Field K] [NumberField K] : Statement.CriticalLine K := hecke.criticalLine

theorem primeSums : Statement.PrimeSums := WeilBound.primeSums Join.weilBound

theorem chargedBitModelWithMatricesExists_holds : Statement.BitModelWithMatricesExists := TestsBoundedBy.chargedBitModelWithMatricesExists_of_initial

theorem limits : HasLimits := inferInstance

theorem first_theorem_on_codes : Statement.RiemannRochForLimitCode := Join.theoremA

theorem second_theorem_on_codes : Statement.TheoremB := Join.theoremB

theorem limits_categories : Cat.LimitsExist ∧ Cat.LimitsAreCodes := ⟨Cat.limitsExist, Cat.limitsAreCodes Cat.completionsExist⟩

theorem theoremA_categories : Cat.CodeHasRescaledLimitWithSections := Cat.theoremA

theorem theoremB_categories : Cat.TheoremB := Cat.theoremB

theorem weil_categories : Statement.CategoriesGiveWeil := Bridge.categoriesGiveWeil

theorem enough_codes {K : Type} [Field K] [NumberField K] (χ : Ideles.Class K →ₜ* Circle) :
    ∃ (Z : Flow) (q : Ideles.Onto K Z), IsMulCommutative Z ∧ Z.Lie ∧ Statement.HasCode (Theta.primes q (.refl _)) ∧
      (Theta.primes q (.refl _)).Independent ∧ ∃ ψ : Z →ₜ* Circle, ∀ u, ψ (q.map u) = χ u := Bridge.enough_codes χ

theorem same_codes {Z : Flow} (π : Primes Z) :
    Statement.HasCode π ↔ ∃ (L : Lin) (_ : World L) (c : Code L π), c.Lipschitz ∧ c.Faithful := Bridge.hasCode_iff

end GaussianFoundations.Main

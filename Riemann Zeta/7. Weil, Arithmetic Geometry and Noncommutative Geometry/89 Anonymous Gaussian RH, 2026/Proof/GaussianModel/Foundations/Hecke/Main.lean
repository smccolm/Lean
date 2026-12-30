import GaussianModel.Foundations.ArtinReciprocity.Main
import GaussianModel.Foundations.Hecke.Equidistribution
import GaussianModel.Foundations.Hecke.LFunctions.PrimeSums
import GaussianModel.Foundations.Hecke.AverageLowerBound
import GaussianModel.Foundations.Hecke.RealZeros
import GaussianModel.Foundations.Ideles.Main

namespace GaussianFoundations

theorem equidistribution (K : Type) [Field K] [NumberField K] : HeckeEquidistribution K := PrimeFacts.equidistribution

theorem sameCharacters : Statement.SameCharacters := HeckeCharacters₂.sameCharacters

namespace WeilBound

theorem dirichlet (W : WeilBound ℚ) (ψ : Statement.Hecke ℚ) : ψ.RiemannHypothesisForCharacter := ψ.riemannHypothesis_of_residue_eq_zero fun _ => W.residue_eq_zero HeckeCharacters₂.residue_rat ψ le_rfl

theorem zeta (W : WeilBound ℚ) : _root_.RiemannHypothesis := HeckeCharacters₂.zeta (W.dirichlet 1)

variable (W : ∀ (K : Type) [Field K] [NumberField K], WeilBound K)
include W

theorem riemannHypothesis : Statement.RiemannHypothesis := HeckeCharacters₂.riemannHypothesis W

theorem idelic : Statement.IdelicRiemannHypothesis := HeckeCharacters₂.idelic (riemannHypothesis W)

theorem primeSums : Statement.PrimeSums := Statement.Hecke.primeSums (riemannHypothesis W)

end WeilBound
end GaussianFoundations

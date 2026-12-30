import GaussianModel.Foundations.Assembly.CurveTheorems
import GaussianModel.Foundations.PlanarCrossing.Main
import GaussianModel.Foundations.Cube.Main
import GaussianModel.Foundations.ChargedBits.Main
import GaussianModel.Foundations.Theta.Main
import GaussianModel.Foundations.MovingDivisors.Main
import GaussianModel.Foundations.Fibres.Main
import GaussianModel.Foundations.Graphs.Main
import GaussianModel.Foundations.Hecke.Main
import GaussianModel.Foundations.CategoriesAndStructures.Example

namespace GaussianFoundations

instance : FirstChargedBitModelsExist := Cube.initialChargedBitModelsExist_of_seedClaim Seed.claim

instance : CurvesHaveGraphs := ⟨fun _ => ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

theorem Join.weilBound (K : Type) [Field K] [NumberField K] : WeilBound K := Theta.weilBound K

end GaussianFoundations

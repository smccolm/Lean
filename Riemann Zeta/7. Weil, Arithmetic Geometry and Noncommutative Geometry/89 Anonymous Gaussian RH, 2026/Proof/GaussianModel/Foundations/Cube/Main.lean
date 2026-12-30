import GaussianModel.Foundations.CostComplexityMeasures.Main
import GaussianModel.Foundations.Cube.Volumes.Main
import GaussianModel.Foundations.Cube.Centre.Main
import GaussianModel.Foundations.Cube.InfinitelyManySites.Main

namespace GaussianFoundations.Cube

theorem initialChargedBitModelsExist_of_seedClaim (seed : Seed.Claim) : FirstChargedBitModelsExist := ⟨fun K _ _ => by
  obtain ⟨C, D, hD, h⟩ := hasVolumes (Cost.nonempty_complexityMeasureFamily K seed).some (Filter.hyperfilter ℕ) Nat.factorial
  refine InfiniteSiteLimit.exists_initialChargedBitModel_of_fibres (C := C) hD fun T S l => ?_
  obtain ⟨G⟩ := h _ (coeffs T S) T _ (places S) rfl rfl (covers S) (by simpa using l)
  exact G.fibre (covers S) hD⟩

end GaussianFoundations.Cube

import GaussianModel.Foundations.Categories.LimitCategory.Main
import GaussianModel.Foundations.Categories.FirstLimit.Main
import GaussianModel.Foundations.Categories.RescaledCodes.Main
import GaussianModel.Foundations.Categories.Completion.Main
import GaussianModel.Foundations.Categories.Frames.Main
import GaussianModel.Foundations.Categories.StrictConstants.Main

namespace GaussianFoundations.Cat

theorem exists_second {Z π} {F : Family Z} {τ} (h : F.IsAnyCode π τ) (G : F.RescaledLimit) (ξ) : ∃ H : G.family.RescaledLimit, H.ξ = ξ := by
  obtain ⟨_, -, h⟩ := (limitsAreCodes completionsExist Z F G).1 π τ h
  obtain ⟨Λ⟩ := limitsExist (fun _ => G.family.C) ξ
  choose A b t using familiesHaveLimits Z G.family ξ Λ h.subbundle h.height_le
  exact ⟨⟨ξ, Λ, Λ.constant _, A, b, t⟩, rfl⟩

theorem theoremA : CodeHasRescaledLimitWithSections := fun Z π F τ h => by
  obtain ⟨G, r⟩ := rescaledLimitExists_of_limitsExist limitsExist Z π F τ h
  obtain ⟨L, _, K, s, w, l⟩ := limitsAreLinear completionsExist Z π F τ G h
  obtain ⟨R⟩ := completionsAreSolved Z _ L K s w (limitsAreSaturated Z F G L K) l (r L K s w)
  obtain ⟨H, e⟩ := exists_second h G R.ξ
  exact ⟨G, H, (solvedGivesSums Z _ L K R H (limitsAreSaturated Z F G L K) e).map (·.sections)⟩

theorem theoremB : TheoremB := fun Z _ π F τ lie ind c lip f => by
  obtain ⟨π', τ', h⟩ := codesAreAny Z π F τ c
  obtain ⟨G, r⟩ := rescaledLimitExists_of_limitsExist limitsExist Z π' F τ' h
  obtain ⟨L, _, K, s, w, l, k⟩ := limitsHaveTestObjects_holds completionsExist Z π F τ G lie ind c lip f
  obtain ⟨R⟩ := completionsAreSolved Z _ L K s w (limitsAreSaturated Z F G L K) l (r L K s w)
  obtain ⟨H, e⟩ := exists_second h G R.ξ
  obtain ⟨σ, h⟩ := solvedGivesKernels Z π _ L K R H (limitsAreSaturated Z F G L K) e (k R).some
  exact ⟨G, H, σ.sections, h⟩

end GaussianFoundations.Cat

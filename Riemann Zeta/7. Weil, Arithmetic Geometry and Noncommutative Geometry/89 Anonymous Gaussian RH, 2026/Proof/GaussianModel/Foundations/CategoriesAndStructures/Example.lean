import GaussianModel.Foundations.CategoriesAndStructures.Main
import GaussianModel.Foundations.Theta.Main

namespace GaussianFoundations.Bridge
open Theta Ideles

theorem enough_codes [ChargedBitModelsExist] {K : Type} [Field K] [NumberField K] (χ : Ideles.Class K →ₜ* Circle) :
    ∃ (Z : Flow) (q : Onto K Z), IsMulCommutative Z ∧ Z.Lie ∧ Statement.HasCode (primes q (.refl _)) ∧ (primes q (.refl _)).Independent ∧
      ∃ ψ : Z →ₜ* Circle, ∀ u, ψ (q.map u) = χ u :=
  let ⟨L, _, Z, q, c, comm, lie, l, f, h⟩ := Theta.enough_codes χ; ⟨Z, q, comm, lie, hasCode_iff.2 ⟨L, _, c, l, f⟩, h⟩

end GaussianFoundations.Bridge

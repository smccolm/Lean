-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

namespace GaussianFoundations.Artin
open NumberField Statement

/-- Conditions for artin reciprocity with fields `exists_hecke`. See `Artin.reciprocity`. -/
class Reciprocity : Prop where
  exists_hecke (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] [IsGalois F K]
    [IsCyclic Gal(K/F)] (χ : Gal(K/F) →* ℂ) :
    ∃ ψ : Hecke F, ψ.t = 0 ∧ ψ.Radial ∧ ∀ (P : Ideal (𝓞 K)) (g : Gal(K/F)), P.IsMaximal →
      IsCoprime (P.under (𝓞 F)) ψ.𝔪 → IsArithFrobAt (𝓞 F) g P → ψ.χ (P.under (𝓞 F)) = χ g

end GaussianFoundations.Artin

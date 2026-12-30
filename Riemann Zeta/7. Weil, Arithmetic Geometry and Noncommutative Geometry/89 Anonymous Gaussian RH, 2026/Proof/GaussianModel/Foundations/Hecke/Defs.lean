-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Defs

noncomputable section
namespace GaussianFoundations
open Ideles Filter Topology MeasureTheory

variable (K : Type) [Field K] [NumberField K]

/-- Predicate for hecke used in `equidistribution`, `HeckeCharacters₂.equidistribution`. -/
def HeckeEquidistribution : Prop := ∀ f : Class K → ℝ, Continuous f → HasCompactSupport f →
  Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (primeClass v.1 * z⁻¹)) (comap pos atTop) (𝓝 (∫ u, f u))

/-- The bound used to obtain the Hecke zero-free region and the ordinary Riemann hypothesis. -/
def WeilBound : Prop := ∀ (χ : Class K →ₜ* Circle) (ε : ℝ), 0 < ε → ∃ f : Class K → ℝ,
  Continuous f ∧ HasCompactSupport f ∧ 0 ≤ f ∧ f ≠ 0 ∧ (∀ u, f u ≠ 0 → ‖(χ u : ℂ) - 1‖ < ε ∧ |pos u| < ε) ∧
    ∃ C y : ℝ, ∀ z, y ≤ pos z → ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹) ≤
      Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2)

variable {K} in
/-- `∑ᶠ v ∈ S, Real.log (pnorm v.1) / pnorm v.1`, as used in `HeckeCharacters₂.primeMass_nonneg`, `HeckeCharacters₂.tendsto_primeMass`. -/
def primeMass (S : Set (DegOne K)) : ℝ := ∑ᶠ v ∈ S, Real.log (pnorm v.1) / pnorm v.1

/-- Conditions for hecke with fields including `equidistribution`, `tendsto_flow`, `tendsto_set`, `mertens`. See `Theta.exists_prime`. -/
class PrimeFacts : Prop where
  equidistribution : HeckeEquidistribution K
  tendsto_flow {Z : Flow} (q : Onto K Z) (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (q.map (primeClass v.1) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u))
  tendsto_set {Z : Flow} (q : Onto K Z) (O : Set Z) : Bornology.IsBounded O → volume (frontier O) = 0 →
    Tendsto (fun z => primeMass {v : DegOne K | q.map (primeClass v.1) * z⁻¹ ∈ O}) (comap Z.pos atTop) (𝓝 (volume.real O))
  mertens (ε : ℝ) : 0 < ε → ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Set.Ioc a b} - (b - a)| ≤ ε * (b - a + 1)
  chebyshev : ∃ C > 0, ∀ a b : ℝ, a ≤ b → primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Set.Icc a b} ≤ C * (b - a + 1)
  exists_prime (c : ℝ) : 1 < c → ∀ᶠ x : ℝ in atTop, ∃ v : DegOne K, x < pnorm v.1 ∧ pnorm v.1 ≤ c * x

theorem finite_pnorm_le (x : ℝ) : {v : DegOne K | pnorm v.1 ≤ x}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le ⌊x⌋₊).preimage
    (IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.comp Subtype.val_injective).injOn).subset fun _ h => Nat.le_floor h

theorem finite_log_le (y : ℝ) : {v : DegOne K | Real.log (pnorm v.1) ≤ y}.Finite :=
  (finite_pnorm_le K y.exp).subset fun _ => Real.le_exp_of_log_le

variable {K} in
theorem finite_support {M : Type*} [Zero M] {f : Class K → M} (h : HasCompactSupport f) (z : Class K) :
    {v : DegOne K | f (primeClass v.1 * z⁻¹) ≠ 0}.Finite := by
  obtain ⟨y, b⟩ := h.bddAbove_image continuous_pos.continuousOn
  exact (finite_log_le K (y + pos z)).subset fun v n => by simpa using b ⟨_, subset_tsupport _ n, rfl⟩

end GaussianFoundations

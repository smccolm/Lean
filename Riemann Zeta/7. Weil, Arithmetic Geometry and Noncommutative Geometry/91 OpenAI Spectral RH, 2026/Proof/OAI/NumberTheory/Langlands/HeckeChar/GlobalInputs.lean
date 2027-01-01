-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LocalTateAPI
public import OAI.NumberTheory.Langlands.GlobalTateAPI
public import OAI.NumberTheory.Langlands.LocalChar.StandardAPI
public import OAI.NumberTheory.Langlands.PureSB
public import OAI.NumberTheory.Langlands.AdeleMeasurableSpace

/-!
# Inputs from adelic Fourier analysis and Haar theory
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeChar

open _root_.MeasureTheory Filter

variable {F : Type} [Field F] [NumberField F]

/-- In global inputs, `TestFamily` denotes `(v : Place F) → v.Comp → ℂ`. See `HeckeChar.zeta_tensor`, `HeckeChar.goodTest_tensor`. -/
abbrev TestFamily (F : Type) [Field F] [NumberField F] :=
  (v : Place F) → v.Comp → ℂ

/-- In global inputs, `transform` denotes `fun v ↦ (stdCharacter v.Comp).fourier (f v)`. -/
@[expose] def TestFamily.transform (f : TestFamily F) : TestFamily F :=
  fun v ↦ (stdCharacter v.Comp).fourier (f v)

/-- Conditions for global inputs with fields `summable_left`, `summable_right`. See `HeckeChar.zetaExpr_eq`, `HeckeChar.periodize_small`. -/
structure PoissonPair (f g : Adele F → ℂ) : Prop where
  summable_left (x : Idele F) :
    Summable (fun a : F ↦ f (algebraMap F _ a * x))
  summable_right (x : Idele F) :
    Summable (fun a : F ↦ g (algebraMap F _ a * x))
  eqn (x : Idele F) :
    (∑' a : F, f (algebraMap F _ a * x)) =
      (Idele.modulus F x : ℝ)⁻¹ * ∑' a : F, g (algebraMap F _ a * (x⁻¹ : Idele F))

/-- Conditions for global inputs with fields including `nontrivial`, `eventually_conductor`. See `HeckeChar.exists_tateData`, `HeckeChar.GlobalProof.coe_root`. -/
class GlobalInputs (F : Type) [Field F] [NumberField F] : Prop where
  nontrivial (v : Place F) : stdCharacter v.Comp ≠ 1
  eventually_conductor :
    ∀ᶠ v : FinPlace F in cofinite, (stdCharacter v.Comp).conductor = 0
  discriminant : |(NumberField.discr F : ℝ)| =
    ∏ᶠ v : FinPlace F, (v.q : ℝ) ^ (stdCharacter v.Comp).conductor
  transform {f : TestFamily F} (hf : IsPureScalarSB f) : IsPureScalarSB f.transform
  poisson {f : TestFamily F} (hf : IsPureScalarSB f) :
    PoissonPair (Adele.tensorScalar f) (Adele.tensorScalar f.transform)

/-- Conditions for global inputs with fields `isHaar`, `integral`. See `HeckeChar.zeta_tensor`, `HeckeChar.exists_tateData`. -/
structure IsTensorMeasure (μ : Measure (Idele F)) : Prop where
  isHaar : μ.IsHaarMeasure
  integral (f : (v : Place F) → v.Compˣ → ℂ)
    (hf : ∀ v, Integrable (f v) (mulHaar _))
    (h1 : ∀ᶠ v in cofinite, ∀ x ∈ v.ringUnits, f v x = 1)
    (hm : Multipliable (fun v ↦ ∫ x, ‖f v x‖ ∂mulHaar _)) :
    Integrable (fun x : Idele F ↦ ∏' v, f v (x v)) μ ∧
      HasProd (fun v ↦ ∫ x, f v x ∂mulHaar _) (∫ x, ∏' v, f v (x v) ∂μ)

end OAI.NumberTheory.Langlands.HeckeChar

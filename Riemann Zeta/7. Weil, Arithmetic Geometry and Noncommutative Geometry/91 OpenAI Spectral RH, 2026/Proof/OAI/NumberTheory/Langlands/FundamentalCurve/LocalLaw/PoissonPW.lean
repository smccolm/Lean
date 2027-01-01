-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Row
public import OAI.NumberTheory.Langlands.SU2.Poisson
public import OAI.NumberTheory.Langlands.CompactBasic

/-!
# Projected Poisson densities: interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

open MeasureTheory.Langlands

open Set _root_.MeasureTheory
open scoped ENNReal Analysis.Langlands.Frobenius

/-- In poisson pw, `pDensity` denotes `SU2.poissonPush σ (Real.exp (-t/2)) x`. See `FundamentalCurve.LocalLaw.pMeasure`. -/
def pDensity {G : Type} (σ : SU2 → G) (t : ℝ) (x : G) :=
  SU2.poissonPush σ (Real.exp (-t/2)) x

/-- In poisson pw, `pRate` denotes `Real.exp (-((m-1 : ℝ)/2) * t) / m`. See `FundamentalCurve.LocalLaw.rate_eq`, `FundamentalCurve.LocalLaw.Horizon.source`. -/
def pRate (m : ℕ) (t : ℝ) := Real.exp (-((m-1 : ℝ)/2) * t) / m

variable {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
variable [MeasurableSpace G] [BorelSpace G]

/-- In poisson pw, `pMeasure` denotes `(haarProb G).withDensity (fun x => ENNReal.ofReal (pDensity σ t x))`. -/
def pMeasure (σ : SU2 → G) (t : ℝ) : Measure G :=
  (haarProb G).withDensity (fun x => ENNReal.ofReal (pDensity σ t x))

/-- Conditions for poisson pw with fields including `measurable`, `nonneg`. See `FundamentalCurve.LocalLaw.Kernel.Prime.law_on`, `FundamentalCurve.LocalLaw.PoissonPW`. -/
structure PoissonData (σ : SU2 → G) : Prop where
  measurable {t} (ht : 0 ≤ t) : Measurable (pDensity σ t)
  nonneg {t} (ht : 0 ≤ t) (x) : 0 ≤ pDensity σ t x
  bound {t} (ht : 0 < t) (x) : pDensity σ t x ≤ ((1 - Real.exp (-t/2))^2)⁻¹
  continuous {t} (ht : 0 < t) : Continuous (pDensity σ t)
  prob {t} (ht : 0 ≤ t) : IsProbabilityMeasure (pMeasure σ t)
  fourier {t} (ht : 0 ≤ t) (X : UDual G) : ∫ x, X.ρ x ∂pMeasure σ t = pRate X.dim t • 1

/-- Predicate for poisson pw used in `FundamentalCurve.LocalLaw.poissonPW`, `FundamentalCurve.LocalLaw.prime_slit`. -/
def PoissonPW : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
    [MeasurableSpace G] [BorelSpace G]
    {σ : SU2 →ₜ* G}, Function.Surjective σ → PoissonData σ

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide.Data

/-!
# A quote for a sensor group

This formula matches the secant comparison proof directly; we will
produce quotes giving rise to the final charges. As in `../Budget`, it
makes sense without field finiteness etc.; use in the valid setting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

open Meters

/-- Data for quote with fields `d`, `A`. See `ArithmeticIntersections.Measurements.PF.Wide.Quote.fee`, `ArithmeticIntersections.Measurements.PF.Wide.Quote.levy`. -/
structure Quote (I X K : Type) [Field K] extends Disk I X K where
  /-- Profile descent. -/
  d : I → ℝ
  /-- Head exposure bound. -/
  A : I → ℝ
  /-- Exponential-cost intercept. -/
  b : I → (K →+* ℂ) → X → ℝ

namespace Quote

variable {I J W X K : Type} [Field K] [Fintype I]
variable (o : Quote I X K) (m : Model I J W)

/-- In quote, `levy` denotes `∑ i, o.A i * favg (fun σ => o.b i σ l)`. -/
def levy (l : X) : ℝ :=
  ∑ i, o.A i * favg (fun σ => o.b i σ l)

/-- Construction for quote used in `ArithmeticIntersections.Measurements.PF.Wide.Quote.fee`. -/
def feeAt (i : I) : ℝ :=
  o.G i +
    o.A i * favg (fun σ => Psi.charge (o.Y i σ) (o.b i σ)) +
    m.exposure i * (favg (o.D i) - o.d i)⁺

/-- In quote, `fee` denotes `∑ i, o.feeAt m i`. -/
def fee : ℝ := ∑ i, o.feeAt m i

/-- Conditions for quote with fields `disk`, `aperture`. -/
structure Valid [Fintype J] (y : I → X → K) (E : Finset Nat.Primes) (γ : Nat.Primes → ℝ)
    : Prop where
  disk : o.toDisk.Valid m y E γ
  aperture : ∀ i, m.A i ≤ o.A i
  b_nonneg : ∀ i σ l, 0 ≤ o.b i σ l

end Quote

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.PF.Wide

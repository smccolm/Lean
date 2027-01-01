-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.ST.SplitTests
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
open Entangle MeasureTheory
open scoped Matrix.Norms.Elementwise

/-- Data for surface with fields `mean`, `call`. See `FundamentalCurve.Reactor.Audit.w`, `FundamentalCurve.Reactor.Desk.cap`. -/
structure Book where
  /-- Field of `Book` with type `Test₂ → ℝ`. See `FundamentalCurve.Reactor.Audit.mean`, `FundamentalCurve.Reactor.Book.put`. -/
  mean : Test₂ → ℝ
  /-- Field of `Book` with type `Test₂ → ℝ → ℝ`. See `FundamentalCurve.Reactor.Audit.call`, `FundamentalCurve.Reactor.Double.call_le`. -/
  call : Test₂ → ℝ → ℝ
  /-- Field of `Book` with type `ℝ`. See `FundamentalCurve.Reactor.Book.put`. -/
  mass : ℝ

namespace Book

/-- In surface, `put` denotes `b.call U t - (b.mean U - t*b.mass)`. See `FundamentalCurve.Reactor.Exchange.boosted`, `FundamentalCurve.Reactor.TrancheGrade.put`. -/
def put (b : Book) (U : Test₂) (t : ℝ) := b.call U t - (b.mean U - t*b.mass)

/-- In surface, `bill` denotes `b.call U t + b.put U (-t)`. See `FundamentalCurve.Reactor.City.L2`, `FundamentalCurve.Reactor.Desk.cap`. -/
def bill (b : Book) (U : Test₂) (t : ℝ) := b.call U t + b.put U (-t)

end Book

/-- Construction for surface used in `FundamentalCurve.Reactor.City.L2`, `FundamentalCurve.Reactor.City.bill`. -/
def incomeBook {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (h : Ω → Pay) : Book where
  mean U := ∫ ω, h ω U ∂μ
  call U t := ∫ ω, max (h ω U - t) 0 ∂μ
  mass := μ.real Set.univ

/-- Conditions for surface with fields including `nick_nn`, `nick_bound`. See `FundamentalCurve.Reactor.Exchange.trade`, `FundamentalCurve.Reactor.Engine.Trip.trade`. -/
structure Trade (σ : Bool) (p : ℝ) (X Y : Book) (τ : Pay) (nick : ℝ) : Prop where
  nick_nn : 0 ≤ nick
  nick_bound : p * nick ≤ 2 * Y.call (A σ) 0
  traceA : 0 ≤ τ (A σ)
  traceB : Y.mean (B σ) ≤ τ (B σ)
  forward {U} : U ∈ interior ST.K → ∀ ⦃t u⦄, |t| ≤ u →
    X.call U t + τ U ≤ Y.call U t + X.bill U u + 2*u*nick
  backward {U} : U ∈ interior ST.K → ∀ ⦃t u⦄, |t| ≤ u →
    Y.call U t + τ U - Y.mean U ≤ X.call U t + Y.bill U u + 2*u*nick
  capped {t} : |t| ≤ p → X.call (A σ) t ≤ Y.call (A σ) t
  boosted {t} : 0 ≤ t → t ≤ p →
    X.put (B σ) (- (t/2)) ≤ Y.put (B σ) (- (t/2)) + ST.δ * X.bill (y σ) t

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

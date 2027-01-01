-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.API

/-! # The machine after sealing -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle Filter Topology MeasureTheory
open scoped ENNReal Matrix.Norms.Elementwise

variable {Ω : Type} [MeasurableSpace Ω]

/-- Data for machine with fields including `s`, `S`. See `FundamentalCurve.Reactor.Aisle.leak`, `FundamentalCurve.Reactor.Aisle.rank`. -/
structure Machine {I : Type} (U : UFrame I)
    (β : ℝ) (σ : Bool) (μ : Measure Ω) (h : Ω → Pay) (cost : ℝ) where
  /-- Field of `Machine` with type `I → ℝ`. See `FundamentalCurve.Reactor.Machine.ker`, `FundamentalCurve.Reactor.Machine.rank_x`. -/
  s : I → ℝ
  /-- Field of `Machine` with type `I → Scene`. See `FundamentalCurve.Reactor.Machine.ker`, `FundamentalCurve.Reactor.Machine.rank_x`. -/
  S : I → Scene
  /-- Field of `Machine` with type `Fin 2 → ℝ`. See `FundamentalCurve.Reactor.Aisle.season`, `FundamentalCurve.Reactor.Engine.summer_exists`. -/
  κ : Fin 2 → ℝ
  coeff : κ 0 = β
  pos : ∀ i, 0 < s i
  rank : Tendsto (fun i => s i * rk (⊤ : (S i).X.obj)) U.f (𝓝 (μ.real Set.univ))
  valid : ∀ i, (S i).Valid
  /-- Field of `Machine` with type `I → Form Test₂`. See `FundamentalCurve.Reactor.Engine.summer_exists`. -/
  E : I → Form Test₂
  /-- Field of `Machine` with type `I → Form Test₂`. See `FundamentalCurve.Reactor.Aisle.season`, `FundamentalCurve.Reactor.Snapshot.desk`. -/
  e : I → Form Test₂
  ambient : ∀ i, AX (S i).L.c κ (E i)
  core : ∀ i, AX (S i).X.c κ (e i)
  ground : Floor U s E
  floor : Floor U s e
  euler : Tendsto (fun i => s i * e i (x σ + dummy) (y σ)) U.f (𝓝 cost)
  closed : ∀ i, (S i).X.c.Closed
  total (T) : Tendsto (fun i => s i * (S i).X.c.d T ⊤) U.f (𝓝 0)
  light : Light U s (fun i => (S i).X) (A σ)
  finite : ∀ i, (S i).chart.w (A σ) ≠ ∞
  bound : ∃ C, ∀ᶠ i in U.f, s i * ((S i).chart.w (A σ)).toReal ≤ C
  /-- Field of `Machine` with type `Plate`. See `FundamentalCurve.Reactor.Machine.arrive_mono`, `FundamentalCurve.Reactor.Machine.arrive_rank`. -/
  post : Plate
  /-- Field of `Machine` with type `Background U s S post`. See `FundamentalCurve.Reactor.Machine.arrive_mono`, `FundamentalCurve.Reactor.Machine.arrive_rank`. -/
  q : Background U s S post
  witness : Witness q
  /-- Field of `Machine` with type `∀ i, Incidence (S i).Z.obj`. See `FundamentalCurve.Reactor.Engine.Trip.beacons`. -/
  b : ∀ i, Incidence (S i).Z.obj
  /-- Field of `Machine` with type `∀ i, Flights (S i).L.obj`. See `FundamentalCurve.Reactor.Machine.ker`, `FundamentalCurve.Reactor.Machine.anchor`. -/
  f : ∀ i, Flights (S i).L.obj
  launch : ∀ i, Launch (S i).iZ (S i).x (b i) (f i)
  regG : ∀ i j, (S i).L.c.reg ((f i).G j)
  regH : ∀ i k, (S i).L.c.reg ((f i).H k)
  dG (j) : ∀ T ∈ tests (Fin 2), ∀ a < 0, ∀ᶠ i in U.f,
    a < s i * (S i).L.c.d T ((f i).G j)
  dH (k) : ∀ T ∈ tests (Fin 2), ∀ a < 0, ∀ᶠ i in U.f,
    a < s i * (S i).L.c.d T ((f i).H k)
  landed : Landed σ μ h post.c (Incidence.lim (arrive q) b)

end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

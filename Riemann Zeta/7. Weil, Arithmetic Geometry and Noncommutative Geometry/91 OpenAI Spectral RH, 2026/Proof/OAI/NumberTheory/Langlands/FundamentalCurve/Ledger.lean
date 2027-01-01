-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Arc
public import OAI.NumberTheory.Langlands.WireSys.Sub
public import Mathlib.Data.Nat.Prime.Defs

/-!
# Bookkeeping for families of window packets

A `Ledger` packages the common data of multiple window arcs on the
same tape. A `Page` is the jets belonging to a single request/profile,
for all widths where they ought to fit. This lets us reason separately
about:

* propagation of the laws for each individual page; and
* compatibility laws across requests, which come later.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve
open Filter
open scoped Ac Topology

variable {C : Ac.{0}} [Tensor C]

/-- Data for ledger with fields including `T`, `rad`. See `FundamentalCurve.Ledger.ready`, `FundamentalCurve.Ledger.packet`. -/
structure Ledger (S : WireSys C) where
  /-- Field of `Ledger` with type `NNReal → C`. See `FundamentalCurve.Ledger.ready`, `FundamentalCurve.Ledger.packet`. -/
  T : NNReal → C
  /-- Field of `Ledger` with type `Nat.Primes) (w u : NNReal) : Mor (T w) (T u)`. See `FundamentalCurve.Ledger.transport`, `FundamentalCurve.Ledger.Page.Travels.pre`. -/
  rad (p : Nat.Primes) (w u : NNReal) : Mor (T w) (T u)
  /-- Field of `Ledger` with type `Set Nat.Primes`. -/
  uses : Set Nat.Primes
  /-- Field of `Ledger` with type `ℝ`. See `FundamentalCurve.Ledger.Page.Holds.codim`, `FundamentalCurve.Ledger.Page.Holds.dist_le`. -/
  mult : ℝ
  /-- Field of `Ledger` with type `NNReal) {X} : S.pred X → S.pred (X ⊗ₒ T w)`. See `FundamentalCurve.Ledger.Page.cross_den`, `FundamentalCurve.Ledger.Page.Renders.eq`. -/
  sections (w : NNReal) {X} : S.pred X → S.pred (X ⊗ₒ T w)
  /-- Field of `Ledger` with type `S.Sub`. See `FundamentalCurve.Ledger.Page.den_post`, `FundamentalCurve.Ledger.Page.Holds.post`. -/
  H : S.Sub
  /-- Field of `Ledger` with type `S.pred X → ℝ → Prop`. See `FundamentalCurve.Ledger.Page.Renders.eq`, `FundamentalCurve.Ledger.Page.Holds.generated_eq`. -/
  lower {X} : S.pred X → ℝ → Prop

namespace Ledger
variable {S : WireSys C} (E : Ledger S)

/-- Conditions for ledger with fields including `pos`, `mass`. See `FundamentalCurve.Ledger.Page.Holds.toOK`. -/
structure OK : Prop where
  pos : 0 < E.mult
  mass (w) : S.mass (E.T w) = E.mult * w
  mono (w) {X} : Monotone (E.sections w (X := X))
  sections_mem (w) {X} (x : S.pred X) : E.H.mem (E.sections w x)
  clear (w) {X} {x : S.pred X} : E.H.mem x →
    E.sections w x = S.ten.cyl (E.T w) x
  zero {X} {x : S.pred X} : E.H.mem x → E.lower x 0
  dense {X} (x : S.pred X) :
    ∃ y : ℕ → S.pred X, Tendsto y atTop (𝓝 x) ∧ ∀ n, ∃ k, E.lower (y n) k

/-- In ledger, `BoundedBelowApprox` denotes `∀ ε > (0 : ℝ), ∃ y ≤ x, dist y x < ε ∧ ∃ k, E.lower y k`. See `FundamentalCurve.Ledger.Page.Holds.exhaust`. -/
def BoundedBelowApprox {X} (x : S.pred X) : Prop :=
  ∀ ε > (0 : ℝ), ∃ y ≤ x, dist y x < ε ∧ ∃ k, E.lower y k

/-- Data for ledger with fields `K`, `jet`. See `FundamentalCurve.Ledger.ready`, `FundamentalCurve.Ledger.packet`. -/
structure Page where
  /-- Field of `Page` with type `NNReal) : S.pred (E.T w)`. See `FundamentalCurve.Ledger.Page.cross`, `FundamentalCurve.Ledger.Page.den`. -/
  K (w : NNReal) : S.pred (E.T w)
  /-- Field of `Page` with type `NNReal) {X} : S.pred X → S.pred (X ⊗ₒ E.T w)`. See `FundamentalCurve.Ledger.Page.cross`, `FundamentalCurve.Ledger.Page.Holds.top`. -/
  jet (w : NNReal) {X} : S.pred X → S.pred (X ⊗ₒ E.T w)

namespace Page
variable {E} (a : E.Page)

/-- In ledger, `den` denotes `S.ten.lcyl X (a.K w)`. See `FundamentalCurve.Ledger.Page.cross`, `FundamentalCurve.Ledger.Page.den_post`. -/
def den (w) (X) := S.ten.lcyl X (a.K w)

/-- The generation formula, generically (`σ = id`) or under specialization. -/
def Renders (d : ℝ) {P : RawPP C} (σ : ∀ {X}, S.pred X → P.pred X) : Prop :=
  ∀ ⦃w : NNReal⦄, d ≤ w → ∀ {X} {x : S.pred X} {k}, E.lower x k → d ≤ w + k →
    σ (a.jet w x) = σ (E.sections w x) ⊔ σ (a.den w X)

/-- The transport formula. -/
def Travels (d : ℝ) {P : RawPP C} (σ : ∀ {X}, S.pred X → P.pred X) (p : Nat.Primes) : Prop :=
  ∀ ⦃w u : NNReal⦄, d ≤ w → w ≤ u → ∀ {X} (x : S.pred X),
    P.pre (X ◁ₐ E.rad p w u) (σ (a.jet u x)) = σ (a.jet w x)

/-- In ledger, `Clear` denotes `∀ ⦃w : NNReal⦄, d ≤ w → E.H.mem (a.K w) ∧ ∀ {X} (x : S.pred X), E.H.mem (a.jet w x)`. See `FundamentalCurve.Ledger.Page.clear_post`, `FundamentalCurve.Ledger.Page.Limit.clear`. -/
def Clear (d : ℝ) : Prop :=
  ∀ ⦃w : NNReal⦄, d ≤ w → E.H.mem (a.K w) ∧ ∀ {X} (x : S.pred X), E.H.mem (a.jet w x)

/-- Data for ledger with fields including `nonneg`, `rk_K`. See `FundamentalCurve.Ledger.Page.cross`, `FundamentalCurve.Ledger.Page.Holds.top`. -/
structure Holds (d : ℝ) : Prop extends E.OK where
  nonneg : 0 ≤ d
  rk_K {w : NNReal} (hw : d ≤ w) : rk (a.K w) = E.mult * (w - d)
  bot {w : NNReal} (hw : d ≤ w) (X) : a.jet w (⊥ : S.pred X) = a.den w X
  rank {w : NNReal} (hw : d ≤ w) {X} (x : S.pred X) :
    rk (a.jet w x) = E.mult * d * rk x + rk (a.den w X)
  inc {w : NNReal} (hw : d ≤ w) {X Y} (f : Mor X Y) {x y} :
    S.map f x ≤ y → S.map (f ▷ₐ E.T w) (a.jet w x) ≤ a.jet w y
  lcyl {w : NNReal} (hw : d ≤ w) (Y) {X} (x : S.pred X) :
    S.map (tAssoc Y X (E.T w)).hom (a.jet w (S.ten.lcyl Y x)) =
      S.ten.lcyl Y (a.jet w x)
  carry {w u : NNReal} (hw : d ≤ w) (h : w ≤ u)
      {p} (hp : p ∈ E.uses) {X} (x : S.pred X) :
    S.map (X ◁ₐ E.rad p w u) (a.jet w x) ≤ a.jet u x
  sections_le {w : NNReal} (hw : d ≤ w) {X} (x : S.pred X) :
    E.sections w x ≤ a.jet w x
  generated : a.Renders d id

end Page
end Ledger
end OAI.NumberTheory.Langlands.FundamentalCurve

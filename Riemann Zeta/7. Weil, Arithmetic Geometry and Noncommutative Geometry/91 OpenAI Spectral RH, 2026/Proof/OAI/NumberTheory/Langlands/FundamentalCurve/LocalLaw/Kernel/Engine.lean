-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.AngularAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Adaptive
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialAPI

/-!
# Infinitesimal rotations: theorem interface

Common target (U12). For a radial kernel, active types admitting wide
right witnesses yield angular equations on compact Lie quotients where
they separate points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open scoped RealInnerProductSpace Analysis.Langlands.Frobenius
attribute [local instance 100] LieRing.ofAssociativeRing

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A right witness whose support has ample slack at unit prices. -/
def Wide [IsTopologicalGroup G] [CompactSpace G] (K : Kernel D G) (X : UDual G) : Prop :=
  ∃ f : D → ℝ, Right 1 1 f ∧ (∀ a ∈ tsupport f, 8 ≤ scale a) ∧
    K.coeff X 1 1 f ≠ 0

variable (G) in
/-- A compact Lie quotient. -/
structure Cut where
  /-- Field of `Cut` with type `Type`. See `FundamentalCurve.LocalLaw.Kernel.Cut.Detected.span`, `FundamentalCurve.LocalLaw.Kernel.Cut.Detected.total`. -/
  H : Type
  [group : Group H]
  [top : TopologicalSpace H]
  [compactLie : IsCompactLie H]
  /-- Field of `Cut` with type `G →ₜ* H`. See `FundamentalCurve.LocalLaw.Horizon.cut_comp`, `FundamentalCurve.LocalLaw.Horizon.image_cut`. -/
  q : G →ₜ* H
  onto : Function.Surjective q

attribute [instance] Cut.group Cut.top Cut.compactLie

/-- A representation descending to this quotient. -/
structure OnCut (c : Cut G) (X : UDual G) where
  /-- Field of `OnCut` with type `c.H →* X.Mat`. See `FundamentalCurve.LocalLaw.Kernel.OnCut.jet`, `FundamentalCurve.LocalLaw.Horizon.spins_cut`. -/
  ρ : c.H →* X.Mat
  continuous : Continuous ρ
  eq (g) : ρ (c.q g) = X.ρ g

variable {c : Cut G} {X : UDual G}

/-- Construction for engine used in `FundamentalCurve.LocalLaw.Kernel.OnCut.diff`. -/
def OnCut.rep (o : OnCut c X) : URep c.H :=
  ⟨X.dim,o.ρ,o.continuous,fun h => by
    obtain ⟨g,rfl⟩ := c.onto h
    rw [o.eq]
    exact X.urep.unitary g⟩

/-- In engine, `diff` denotes `o.rep.diff`. See `FundamentalCurve.LocalLaw.Kernel.OnCut.skew`, `FundamentalCurve.LocalLaw.Horizon.off`. -/
def OnCut.diff (o : OnCut c X) : LieAlg c.H →ₗ⁅ℝ⁆ X.Mat :=
  o.rep.diff

/-- In engine, `Detected` denotes `∀ g : c.H, (∀ X, S X → ∀ o : OnCut c X, o.ρ g = 1) → g = 1`. See `FundamentalCurve.LocalLaw.Kernel.Cut.Detected.span`, `FundamentalCurve.LocalLaw.Kernel.Cut.Detected.total`. -/
def Cut.Detected (c : Cut G) (S : UDual G → Prop) : Prop :=
  ∀ g : c.H, (∀ X, S X → ∀ o : OnCut c X, o.ρ g = 1) → g = 1

/-- Predicate for engine in terms of `FundamentalCurve.LocalLaw.Kernel.Cut`, `UDual`. -/
def Quad (J : LieAlg c.H →ₗ[ℝ] (V →L[ℝ] V)) (o : OnCut c X) (d : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℝ (LieAlg c.H)) (v : V),
    ∑ i, ∑ j, ⟪J (b i) v, J (b j) v⟫ • (o.diff (b i) * o.diff (b j)) =
      (-(d*(d+1)) * ‖v‖^2) • 1

/-- Operators for all detected cuts, with compatibility. -/
structure Gear (S : UDual G → Prop) (d : UDual G → ℝ) where
  /-- Field of `Gear` with type `Type`. See `FundamentalCurve.LocalLaw.Horizon.off`, `FundamentalCurve.LocalLaw.Horizon.pair`. -/
  V : Type
  [normed : NormedAddCommGroup V]
  [inner : InnerProductSpace ℝ V]
  [complete : CompleteSpace V]
  [nontriv : Nontrivial V]
  /-- Field of `Gear` with type `Cut G) : LieAlg c.H →ₗ[ℝ] (V →L[ℝ] V)`. See `FundamentalCurve.LocalLaw.Horizon.off`, `FundamentalCurve.LocalLaw.Horizon.center`. -/
  j (c : Cut G) : LieAlg c.H →ₗ[ℝ] (V →L[ℝ] V)
  angular (c : Cut G) (h : c.Detected S) : Angular (j c)
  square (c : Cut G) (h : c.Detected S) (X : UDual G) (hv : S X) (o : OnCut c X) : Quad (j c) o (d X)
  natural {c b : Cut G} (hc : c.Detected S) (hb : b.Detected S)
    (f : c.H →ₜ* b.H) (p : ∀ g, f (c.q g) = b.q g)
    (x : LieAlg c.H) (y : LieAlg b.H)
    (dual : ∀ z, ⟪x,z⟫ = ⟪y,LieAlg.map f z⟫) :
    j c x = j b y

attribute [instance] Gear.normed Gear.inner Gear.complete Gear.nontriv

/-- Predicate for engine used in `FundamentalCurve.LocalLaw.Kernel.engine`, `FundamentalCurve.LocalLaw.Kernel.Prime.law`. -/
def Engine : Prop :=
  ∀ {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [RowPW G]
    (K : Kernel D G) (E : Experiments D) (d : UDual G → ℝ),
    K.Presents E → E.Ordinary → E.Adaptive → K.Recovery {1} →
    K.Radial d → Nonempty (Gear K.Wide d)

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

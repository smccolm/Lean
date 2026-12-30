-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.TensorSubobjectAxioms
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations
open Filter Topology
variable {Z : Flow}

/-- Structure for code with fields including `P`, `cls`, `pos_pos`, `tendsto_pos`. See `Code.rk_eq`. -/
structure Primes (Z : Flow) where
  /-- Field of `Primes` used by `Primes.weight_pos`, `Primes.finite_pos_le`. -/
  P : Type
  /-- Field of `Primes` used by `Primes.finite_pos_le`, `Primes.exists_window`. -/
  cls : P → Z
  pos_pos (p) : 0 < Z.pos (cls p)
  tendsto_pos : Tendsto (fun p => Z.pos (cls p)) cofinite atTop
  equidistributed (f : Z → ℝ) : Continuous f → HasCompactSupport f →
    Tendsto (fun z => ∑' p, Z.pos (cls p) / Z.exp (cls p) * f (cls p * z⁻¹)) (comap Z.pos atTop) (𝓝 (∫ z, f z))

/-- `∀ p q (m n : ℕ), 0 < m → π.cls p ^ m = π.cls q ^ n → p = q`, as used in `Curve.IsBump.weil`, `Main.enough_codes`. -/
def Primes.Independent (π : Primes Z) : Prop := ∀ p q (m n : ℕ), 0 < m → π.cls p ^ m = π.cls q ^ n → p = q

/-- Structure for code with fields `div`, `div_nonneg`, `divisorDegree_div`, `div_inf`. See `Orbits.markov`. -/
structure PrimeDivisors (L : Lin) [Ranked L] [Degrees L] (P : Type) where
  /-- Field of `PrimeDivisors` used by `Probe.distAt_div`, `Theta.exists_code`. -/
  div : P → L.Div
  div_nonneg (p) : 0 ≤ div p
  divisorDegree_div (p) : ddeg (div p) = 1
  div_inf {p q} : p ≠ q → div p ⊓ div q = 0

/-- Structure for code with fields including `A`, `bdl`, `uniformContinuous`, `ht_le`. See `Bridge.hasCode_iff`. -/
structure Code (L : Lin) [World L] (π : Primes Z) extends PrimeDivisors L π.P where
  /-- Field of `Code` used by `Code.rk_eq`, `Code.le_ht`. -/
  A : Z → L.Sub Unit
  bdl (z) : Bdl (A z)
  uniformContinuous : UniformContinuous A
  ht_le : ∃ C, ∀ z, ht (A z) ≤ C * Z.exp z
  congruent : ∀ ε > 0, ∃ h > 0, ∀ᶠ p in cofinite, ∀ z,
    distAt ((h * Z.exp z * Z.pos (π.cls p)) • div p) (A (z * π.cls p)) (A z) ≤ ε
  exists_ne : ∃ z z', A z ≠ A z'

variable {L : Lin} [World L] {π : Primes Z}

/-- Predicate for code used in `Code.exists_depth`, `Code.exists_windows`. -/
def Code.Lipschitz (c : Code L π) : Prop := ∃ C, ∀ h > 0, ∀ᶠ p in cofinite, ∀ z, ∀ j ≥ (1 : ℕ),
  distAt ((h * Z.exp z * Z.pos (π.cls p)) • c.div p) (c.A (z * π.cls p ^ j)) (c.A z) ≤ C * h

/-- `∀ u, Z.pos u = 0 → (∀ z, c.A (z * u) = c.A z) → u = 1`, as used in `Main.same_codes`, `Theta.exists_code`. -/
def Code.Faithful (c : Code L π) : Prop := ∀ u, Z.pos u = 0 → (∀ z, c.A (z * u) = c.A z) → u = 1

/-- Predicate for code used in `Curve.IsBump.weil`, `Primes.WeilInequality`. -/
def Primes.Weil (π : Primes Z) (ψ : Z → ℝ) : Prop := ∃ C, ∀ᶠ z in comap Z.pos atTop,
  ∑' p, Z.pos (π.cls p) * ∫ σ, Z.exp σ * ψ σ * ψ (σ * (π.cls p * z⁻¹)) ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z)

/-- Predicate for code used in `Curve.weilInequality`, `Theta.weilBound_of_flows`. -/
def Primes.WeilInequality (π : Primes Z) : Prop := ∀ V ∈ 𝓝 (1 : Z), ∃ ψ : Z → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ 0 ≤ ψ ∧
  tsupport ψ ⊆ V ∧ 0 < ∫ σ, ψ σ ∧ ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ ∧ π.Weil ψ

/-- Conditions for code with fields `out`. See `codesGiveWeil`. -/
class CodesGiveWeil : Prop where
  out {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {L : Lin} [World L] (c : Code L π) :
    Z.Lie → π.Independent → c.Lipschitz → c.Faithful → π.WeilInequality

end GaussianFoundations

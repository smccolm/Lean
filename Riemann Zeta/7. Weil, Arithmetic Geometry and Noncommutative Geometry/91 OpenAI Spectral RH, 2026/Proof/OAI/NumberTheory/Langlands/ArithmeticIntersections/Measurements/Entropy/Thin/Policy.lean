-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Desk.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy.Thin.API

/-!
# A stake is the reward to cover: comparison target minus total price and fee
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

namespace Thin
open PF Desk NumberField Filter
open scoped Topology
open Real (log)

set_option autoImplicit false

variable {I : Type}

/-- One task per bin of each request. -/
abbrev Tasks (r : I → Request) := Σ i, (r i).idx

/-- In policy, `Signals` denotes `∀ i, Signal (r i) X`. -/
abbrev Signals (r : I → Request) (X : Type) := ∀ i, Signal (r i) X

variable [VerticalSystem] {V : Venue}
    {r : I → Request} {E : Finset Nat.Primes}

/-- Data for policy with fields including `valid`, `X`. See `ArithmeticIntersections.Measurements.Entropy.Thin.Contest.stake`. -/
structure Contest (V : Venue) (E : Finset Nat.Primes) (r : I → Request) where
  valid i : (r i).Valid E
  /-- Field of `Contest` with type `Type`. -/
  X : Type
  [finite : Finite X]
  [nonempty : Nonempty X]
  /-- Field of `Contest` with type `Signals r X`. -/
  x : Signals r X
  /-- Field of `Contest` with type `ℝ → V.B.Pack X`. -/
  P : ℝ → V.B.Pack X
  /-- Field of `Contest` with type `ℝ → V.B.Pack X`. -/
  Q : ℝ → V.B.Pack X
  /-- Field of `Contest` with type `ℝ`. -/
  Δ : ℝ
  /-- Field of `Contest` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Thin.Contest.stake`. -/
  fee : ℝ
  tol : Tolerates V.B V.ap x P Δ
  link : V.M.Link E P Q (extensions V.B V.ap x) Δ fee
  /-- Field of `Contest` with type `∀ p, V.B.sample p → ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Thin.Contest.stake`. -/
  f : ∀ p, V.B.sample p → ℝ
  bounded : ∀ p ∈ E, HasBound (f p)
  dominates : ∀ p ∈ E, ∀ i, (read V.B V.ap x Q 1 p i).price ≤ f p i
  /-- Field of `Contest` with type `Nat.Primes`. -/
  p : Nat.Primes
  mem : p ∈ E
  /-- Field of `Contest` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Thin.Contest.stake`. -/
  z : ℝ
  pos : 0 < z
  /-- Field of `Contest` with type `ℝ`. See `ArithmeticIntersections.Measurements.Entropy.Thin.Contest.stake`. -/
  τ : ℝ
  mass : 0 < (V.B.mean p).mass {i | τ ≤ (read V.B V.ap x P z p i).price}

attribute [instance] Contest.finite Contest.nonempty

namespace Contest

variable (g : Contest V E r)

/-- In policy, `stake` denotes `E.card / g.z * g.τ - (∑ p ∈ E, V.B.mean p (g.f p)) - g.fee`. -/
def stake : ℝ := E.card / g.z * g.τ - (∑ p ∈ E, V.B.mean p (g.f p)) - g.fee
end Contest

end Thin

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

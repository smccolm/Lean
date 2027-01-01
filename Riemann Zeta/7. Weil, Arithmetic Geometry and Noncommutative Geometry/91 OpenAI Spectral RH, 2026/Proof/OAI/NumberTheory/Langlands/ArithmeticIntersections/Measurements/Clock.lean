-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.UFrame.NSABasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pure wires

P1 measurements (Definitions wires and charge). Clock, wires and basic operations.
No quotienting families; eventual relabelings handled by isomorphisms.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

open Filter

/-- A positive integer clock tending to infinity along an ultrafilter,
eventually divisible by each fixed positive integer. More general than the product
clock of P1. -/
structure Clock (I : Type) where
  /-- Field of `Clock` with type `UFrame I`. See `ArithmeticIntersections.Measurements.Clock.top_sq`, `ArithmeticIntersections.Measurements.Clock.top_real`. -/
  U : UFrame I
  /-- Field of `Clock` with type `I → ℕ`. See `ArithmeticIntersections.Measurements.Clock.top_sq`, `ArithmeticIntersections.Measurements.Clock.bits_one`. -/
  n : I → ℕ
  pos (i : I) : 0 < n i
  top : Tendsto n U.f atTop
  dvd (k : ℕ) : 0 < k → ∀ᶠ i in U.f, k ∣ n i

variable {I : Type} {c : Clock I}

/-- An array of controlled energy and bounded mass along the filter. -/
structure PureWire (c : Clock I) where
  /-- Field of `PureWire` with type `I → Type`. See `ArithmeticIntersections.Measurements.inv_proj`, `ArithmeticIntersections.Measurements.shelfMap_id`. -/
  idx : I → Type
  [finite : ∀ i, Finite (idx i)]
  /-- Field of `PureWire` with type `I → ℝ`. See `ArithmeticIntersections.Measurements.PureWire.exists_mass`, `ArithmeticIntersections.Measurements.PureWire.exists_short`. -/
  energy : I → ℝ
  bounded_energy : ∃ M : ℝ, ∀ᶠ i in c.U.f, energy i ∈ Set.Icc (-M) (M * (c.n i : ℝ)^2)
  bounded_mass : ∃ M : ℝ, ∀ᶠ i in c.U.f, Nat.card (idx i) * Real.exp (-energy i) ≤ M

attribute [instance] PureWire.finite

instance (c : Clock I) : c.U.CI := ⟨c.n, c.top⟩

/-- Construction for clock used in `ArithmeticIntersections.Measurements.Clock.mass_unit`, `ArithmeticIntersections.Measurements.Clock.duration_unit`. -/
def Clock.unit (c : Clock I) : PureWire c where
  idx _ := Unit
  energy _ := 0
  bounded_energy := ⟨0, .of_forall fun _ ↦ by simp⟩
  bounded_mass := ⟨1, .of_forall fun _ ↦ by simp⟩

namespace PureWire

variable (X Y : PureWire c)

/-- In clock, `size` denotes `Nat.card (X.idx i)`. See `ArithmeticIntersections.Measurements.PureWire.size_tensor`, `ArithmeticIntersections.Measurements.PureWire.massAt`. -/
def size (i : I) : ℕ := Nat.card (X.idx i)
/-- In clock, `massAt` denotes `X.size i * Real.exp (-X.energy i)`. See `ArithmeticIntersections.Measurements.PureWire.tendsto_mass`, `ArithmeticIntersections.Measurements.PureWire.massAt_nonneg`. -/
def massAt (i : I) : ℝ := X.size i * Real.exp (-X.energy i)

/-- In clock, `mass` denotes `limUnder c.U.f X.massAt`. See `ArithmeticIntersections.Measurements.PureWire.IsTime.mono`, `ArithmeticIntersections.Measurements.PureWire.exists_mass`. -/
def mass : ℝ := limUnder c.U.f X.massAt

/-- In clock, `duration` denotes `limUnder c.U.f fun i ↦ X.energy i / (c.n i : ℝ)^2`. See `ArithmeticIntersections.Measurements.PureWire.IsTime.mono`, `ArithmeticIntersections.Measurements.PureWire.exists_mass`. -/
def duration : ℝ := limUnder c.U.f fun i ↦ X.energy i / (c.n i : ℝ)^2

/-- In clock, `Matches` denotes `X.energy =ᶠ[c.U.f] Y.energy`. See `ArithmeticIntersections.Measurements.PureWire.Matches.refl`, `ArithmeticIntersections.Measurements.PureWire.Matches.symm`. -/
def Matches : Prop := X.energy =ᶠ[c.U.f] Y.energy

/-- Tensor product with product indexing. -/
def tensor : PureWire c where
  idx i := X.idx i × Y.idx i
  energy i := X.energy i + Y.energy i
  bounded_energy := by
    obtain ⟨M, h⟩ := X.bounded_energy
    obtain ⟨N, k⟩ := Y.bounded_energy
    use M + N
    filter_upwards [h, k] with i hi ki
    rw [add_mul, neg_add]
    exact ⟨add_le_add hi.1 ki.1, add_le_add hi.2 ki.2⟩
  bounded_mass := by
    obtain ⟨M, h⟩ := X.bounded_mass
    obtain ⟨N, k⟩ := Y.bounded_mass
    use M * N
    filter_upwards [h, k] with i hi ki
    rw [Nat.card_prod, Nat.cast_mul, neg_add, Real.exp_add, mul_mul_mul_comm]
    exact mul_le_mul hi ki (by positivity) (le_trans (by positivity) hi)

end PureWire

namespace Clock

theorem bitMass (k : ℕ) :
    Nat.card (Fin k → Bool) * Real.exp (-(k * Real.log 2)) = 1 := by
  rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by positivity : (0:ℝ)<2)]
  simp [Nat.card_eq_fintype_card]

/-- Array of mass one with `k i` bits. -/
def ofBits (c : Clock I) (k : I → ℕ)
    (h : ∃ M : ℝ, ∀ᶠ i in c.U.f, (k i : ℝ) ≤ M * (c.n i : ℝ)^2) : PureWire c where
  idx i := Fin (k i) → Bool
  energy i := k i * Real.log 2
  bounded_energy := by
    have hlog := Real.log_pos (by norm_num : (1:ℝ) < 2)
    obtain ⟨M, h⟩ := h
    use Real.log 2 * |M|
    filter_upwards [h] with i hi
    constructor
    · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
    rw [mul_comm _ (Real.log 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hi.trans (by gcongr; exact le_abs_self M)) hlog.le
  bounded_mass := ⟨1, .of_forall fun i ↦ (bitMass (k i)).le⟩

/-- Binary wire W₁, duration log 2. -/
def bit (c : Clock I) : PureWire c :=
  c.ofBits (fun i ↦ c.n i ^ 2) ⟨1, .of_forall fun i ↦ by simp⟩

end Clock

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements

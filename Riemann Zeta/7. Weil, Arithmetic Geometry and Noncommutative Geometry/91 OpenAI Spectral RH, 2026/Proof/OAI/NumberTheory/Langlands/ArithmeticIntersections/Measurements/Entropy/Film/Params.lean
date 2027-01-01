-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.Order.Ring.Int

/-!
# Fixed parameters in resolution

The coefficient ring `O` with integral basis. Fix also the powering prime 2 or 3
and ramification index (only meaningful at that prime).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy
namespace Film

/-- Data for params with fields `Index`, `fintype`. See `ArithmeticIntersections.Measurements.Entropy.Film.Frame.Bound.add`, `ArithmeticIntersections.Measurements.Entropy.Film.Frame.Bound.mul`. -/
structure Frame (O : Type) [CommRing O] where
  /-- Field of `Frame` with type `Type`. See `ArithmeticIntersections.Measurements.Entropy.Film.Frame.expansion`, `ArithmeticIntersections.Measurements.Entropy.Film.Frame.Small.unit`. -/
  Index : Type
  [fintype : Fintype Index]
  [nonempty : Nonempty Index]
  /-- Field of `Frame` with type `O ≃+ (Index → ℤ)`. See `ArithmeticIntersections.Measurements.Entropy.Film.Frame.expansion`, `ArithmeticIntersections.Measurements.Entropy.Film.Frame.coord_unit`. -/
  coord : O ≃+ (Index → ℤ)

attribute [instance] Frame.fintype Frame.nonempty

/-- Data for params with fields including `box`, `p`. -/
structure Params (O : Type) [CommRing O] where
  /-- Field of `Params` with type `Frame O`. -/
  box : Frame O
  /-- Field of `Params` with type `ℕ`. -/
  p : ℕ
  two_three : p = 2 ∨ p = 3
  /-- Field of `Params` with type `ℕ`. -/
  e : ℕ
  e_pos : 0 < e
  /-- Field of `Params` with type `O`. -/
  uu : O

namespace Frame
variable {O : Type} [CommRing O] (b : Frame O)

/-- Basis element. -/
def unit (i : b.Index) : O :=
  by classical exact b.coord.symm (Pi.single i 1)

/-- Bound on absolute coordinates. -/
def Small (x : O) (B : ℝ) : Prop := ∀ i, |(b.coord x i : ℝ)| ≤ B

/-- Box [0,N). -/
def InBox (N : ℕ) (x : O) : Prop := ∀ i, 0 ≤ b.coord x i ∧ b.coord x i < N

/-- Width bound in exponential units. -/
def Bound {Ω : Type*} (x : Ω → O) (B : ℝ) : Prop := ∀ w, b.Small (x w) B

end Frame


end Film

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Entropy

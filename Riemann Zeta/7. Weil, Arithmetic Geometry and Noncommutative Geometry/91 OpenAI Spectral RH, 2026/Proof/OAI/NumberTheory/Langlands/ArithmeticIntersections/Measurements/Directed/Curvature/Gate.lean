-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Rat.Cast.Defs

/-!
# Gates used for curvature

Our bit gates are permutations (ultimately involutive); we define the matrix for any
function so we can use function composition on registers without carrying proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

/-- Two-bit exchange. -/
def swap (x : Bool → Bool) (i : Bool) : Bool := x (!i)

lemma swap_involutive : Function.Involutive swap := by
  intro x
  ext i
  simp [swap]

/-- The star gate; center site indexed by `none`. -/
def starGate {ι : Type} (x : Option ι → Bool) : Option ι → Bool
  | none => x none
  | some i => x none ^^ x (some i)

lemma starGate_involutive {ι : Type} :
    Function.Involutive (starGate (ι := ι)) := by
  intro x
  ext (_|i) <;> simp [starGate]

/-- In gate, `Cells` denotes `ι → J → Bool`. See `ArithmeticIntersections.Measurements.Directed.Curvature.powers_permMatrix`, `ArithmeticIntersections.Measurements.Directed.Curvature.copies`. -/
abbrev Cells (ι J : Type) := ι → J → Bool

/-- In gate, `Gate` denotes `(ι → Bool) → ι → Bool`. See `ArithmeticIntersections.Measurements.Directed.Curvature.Wedge.charge`, `ArithmeticIntersections.Measurements.Directed.Curvature.RatCurve.curve`. -/
abbrev Gate (ι : Type) := (ι → Bool) → ι → Bool

variable {ι J : Type}

/-- Apply the gate in each position separately. -/
def copies (g : Gate ι) (x : Cells ι J) : Cells ι J :=
  fun i j => g (fun i' => x i' j) i

open Classical in
/-- In gate, `permMatrix` denotes `.of fun a b => if a = f b then 1 else 0`. See `ArithmeticIntersections.Measurements.Directed.Curvature.RatCurve.curve`, `ArithmeticIntersections.Measurements.Directed.Curvature.permMatrix_comp`. -/
def permMatrix (f : J → J) : Matrix J J ℚ :=
  .of fun a b => if a = f b then 1 else 0

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Curvature

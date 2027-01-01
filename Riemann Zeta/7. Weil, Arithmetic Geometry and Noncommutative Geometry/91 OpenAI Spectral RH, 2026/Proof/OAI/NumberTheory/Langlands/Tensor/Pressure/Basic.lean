-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Tensor.Ops

/-! # Scalar pressure tensor

One root and a finite family of legs. At each leg, as at the root,
one coordinate per natural number (degree/occupancy).
Arbitrary real scores on legs and root.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Pressure

variable {X K ι : Type} [Fintype ι]

/-- In basic, `Index` denotes `ℕ × (ι → ℕ)`. See `Tensor.Pressure.incl_box`, `Tensor.Pressure.cost_caps`. -/
abbrev Index (ι : Type) := ℕ × (ι → ℕ)

/-- In basic, `shape` denotes `(.prod (.single r σr) (.pi fun i => .single (x i) (σ i)))`. See `Tensor.Pressure.incl_box`, `Tensor.Pressure.shape_score`. -/
def shape (r : X) (x : ι → X) (σr : ℕ → ℝ) (σ : ι → ℕ → ℝ) :
    SFormat X (Index ι) :=
  (.prod (.single r σr) (.pi fun i => .single (x i) (σ i)))

theorem shape_score (r : X) (x : ι → X) (σr σ) (j) :
    (shape r x σr σ).score j = σr j.1 + ∑ i, σ i (j.2 i) :=
  congrArg _ (finsum_eq_sum_of_fintype _)

/-- In basic, `entry` denotes `if j.1 = ∑ i, j.2 i then 1 else 0`. See `Tensor.Pressure.cost_caps`, `Tensor.Pressure.sheet`. -/
def entry [Zero K] [One K] (j : Index ι) : K :=
  if j.1 = ∑ i, j.2 i then 1 else 0

/-- In basic, `sheet` denotes `Sheet.mk (shape r x σr σ) entry`. See `Tensor.Pressure.cost_caps`, `Tensor.Penalty.Amplify.cost_perturb`. -/
def sheet [Zero K] [One K] (r : X) (x : ι → X) (σr : ℕ → ℝ) (σ : ι → ℕ → ℝ) :
    Sheet X K :=
  Sheet.mk (shape r x σr σ) entry

end OAI.NumberTheory.Langlands.Tensor.Pressure

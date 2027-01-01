-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Probability.Langlands.Bipolar
public import Mathlib.Analysis.Real.Sqrt

/-!
# Alignment: two signs of samples
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Gap

open Probability.Langlands

open scoped BigOperators

/-- A sign sample with n columns. Read coordinates via `bipolar`. -/
abbrev Sample (I : Type*) (n : ℕ) :=
  (I × Fin n → Bool) × (I × Fin n → Bool)

variable {I S : Type*} {n : ℕ}

/-- In sample, `row` denotes `∑ k, bipolar (x (i,k)) * q k`. See `FundamentalCurve.Gap.SignedPerm.row_columns`, `FundamentalCurve.Gap.Match.charge`. -/
def row (x : I × Fin n → Bool) (i : I) (q : Fin n → ℝ) : ℝ :=
  ∑ k, bipolar (x (i,k)) * q k

/-- Matching readout, active positions on the left; the inactive edges are ignored.
The width still uses wire cost of the full permutation of bits including inactive
positions. -/
structure Match (I S : Type*) where
  /-- Field of `Match` with type `S → Equiv.Perm I`. See `FundamentalCurve.Gap.Match.dot`, `FundamentalCurve.Gap.Match.charge`. -/
  p : S → Equiv.Perm I
  /-- Field of `Match` with type `Finset I`. See `FundamentalCurve.Gap.Match.r`, `FundamentalCurve.Gap.Match.dot`. -/
  A : Finset I

namespace Match

variable (M : Match I S)

/-- In sample, `r` denotes `M.A.card`. See `FundamentalCurve.Gap.Match.dot`, `FundamentalCurve.Gap.Match.charge`. -/
def r : ℕ := M.A.card

/-- In sample, `charge` denotes `(∑ i ∈ M.A, row ω.1 i q * row ω.2 (M.p s i) q) / √M.r`. -/
def charge (ω : Sample I n) (q : Fin n → ℝ) (s : S) : ℝ :=
  (∑ i ∈ M.A, row ω.1 i q * row ω.2 (M.p s i) q) / √M.r

/-- In sample, `dot` denotes `(∑ i ∈ M.A, ∑ k, bipolar (ω.1 (i,k)) * bipolar (ω.2 (M.p s i,k))) / √(M.r * (n : ℝ))`. -/
def dot (ω : Sample I n) (s : S) : ℝ :=
  (∑ i ∈ M.A, ∑ k, bipolar (ω.1 (i,k)) * bipolar (ω.2 (M.p s i,k))) / √(M.r * (n : ℝ))

end Match

/-- Hyperoctahedral signed permutation. -/
abbrev SignedPerm (n : ℕ) := (Fin n → Bool) × Equiv.Perm (Fin n)

namespace SignedPerm

variable (σ : SignedPerm n)

/-- Route column k to σ(k) with sign indexed by k. -/
def columns : Equiv.Perm (I × Fin n → Bool) where
  toFun x ik := xor (x (ik.1, σ.2.symm ik.2)) (σ.1 (σ.2.symm ik.2))
  invFun y ik := xor (y (ik.1, σ.2 ik.2)) (σ.1 ik.2)
  left_inv x := funext fun ⟨_,_⟩ => by simp
  right_inv y := funext fun ⟨_,_⟩ => by simp

/-- In sample, `move` denotes `(σ.columns).prodCongr (σ.columns)`. -/
def move : Equiv.Perm (Sample I n) :=
  (σ.columns).prodCongr (σ.columns)

/-- In sample, `pull` denotes `bipolar (σ.1 k) * q (σ.2 k)`. See `FundamentalCurve.Gap.SignedPerm.row_columns`. -/
def pull (q : Fin n → ℝ) (k : Fin n) : ℝ :=
  bipolar (σ.1 k) * q (σ.2 k)

theorem bipolar_columns (x : I × Fin n → Bool) (i : I) (k : Fin n) :
    bipolar (σ.columns x (i,σ.2 k)) = bipolar (x (i,k)) * bipolar (σ.1 k) := by
  simp [columns]
  cases x (i,k) <;> cases σ.1 k <;> simp

theorem row_columns (x : I × Fin n → Bool) (i : I) (q : Fin n → ℝ) :
    row (σ.columns x) i q = row x i (σ.pull q) := by
  refine (Fintype.sum_equiv σ.2 _ _ (fun k => ?_)).symm
  simp [pull, bipolar_columns, mul_assoc]

end SignedPerm

end OAI.NumberTheory.Langlands.FundamentalCurve.Gap

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cost
open Filter

section Near
variable {α β R : Type} [Fintype α] [Fintype β] [CommRing R]

/-- `∀ i j, |(T i j : ℝ)| ≤ B`, as used in `Cost.Net.bdd`, `Cost.Bdd.mono`. -/
def Bdd {α β : Type} (B : ℝ) (T : Matrix α β ℤ) : Prop := ∀ i j, |(T i j : ℝ)| ≤ B

/-- `∑ i, ∑ j, (ℓ i j : R) * T i j`, as used in `Cost.Near`, `Cost.Batch.Gen.pairHom`. -/
def pair (ℓ : Matrix α β ℤ) (T : Matrix α β R) : R := ∑ i, ∑ j, (ℓ i j : R) * T i j

/-- `∀ ℓ, Bdd H ℓ → (∀ f ∈ F, pair ℓ f = 0) → pair ℓ T = 0`, as used in `Cost.Near.sel`, `Cost.Near.mono`. -/
def Near (H : ℝ) (F : Finset (Matrix α β ℤ)) (T : Matrix α β R) : Prop :=
  ∀ ℓ, Bdd H ℓ → (∀ f ∈ F, pair ℓ f = 0) → pair ℓ T = 0

end Near

/-- `Matrix (A' × B') (A × B) R`, as used in `Cost.Made.le`, `Cost.Net.one`. -/
abbrev Arr (A B A' B' R : Type) := Matrix (A' × B') (A × B) R

variable {A B A' B' C D C' D' R : Type} [CommRing R]

/-- Construction for ladders used in `Cost.tens_mul`, `Cost.Net.tens`. -/
def tens (T : Arr A B A' B' R) (S : Arr C D C' D' R) : Arr (A × C) (B × D) (A' × C') (B' × D') R :=
  .of fun i j => T (i.1.1, i.2.1) (j.1.1, j.2.1) * S (i.1.2, i.2.2) (j.1.2, j.2.2)

/-- Construction for ladders used in `Cost.power_one`, `Cost.power_mul`. -/
def power (k : ℕ) (T : Arr A B A' B' R) :
    Arr (Fin k → A) (Fin k → B) (Fin k → A') (Fin k → B') R :=
  .of fun i j => ∏ t, T (i.1 t, i.2 t) (j.1 t, j.2 t)

/-- `tens T 1`, as used in `Cost.spare_map`, `Cost.spare_ind`. -/
def spare (n : ℕ) (T : Arr A B A' B' R) : Arr (A × Fin n) (B × Fin n) (A' × Fin n) (B' × Fin n) R :=
  tens T 1

/-- Predicate for ladders used in `Cost.Net.rung`, `Cost.Ladder.intro`. -/
def HasTwoPartyFactorization (b : ℝ) (s : ℕ) (U : Arr A B A' B' ℤ) : Prop :=
  ∃ (f : Fin s → Matrix A' A ℤ) (g : Fin s → Matrix B' B ℤ), (∀ t, Bdd b (f t)) ∧
    (∀ t, Bdd b (g t)) ∧ ∀ i j, U i j = ∑ t, f t i.1 j.1 * g t i.2 j.2

/-- Predicate for ladders used in `Cost.Net.rung`, `Cost.Ladder.sum`. -/
def Ladder (b : ℝ) (p q s s' : ℕ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ (U : Arr A B (Fin p) (Fin q) ℤ) (O : Arr (Fin p) (Fin q) A' B' ℤ),
    HasTwoPartyFactorization b s U ∧ HasTwoPartyFactorization b s' O ∧ T = O * U

/-- Predicate for ladders used in `Cost.Net.one`, `Cost.Net.bdd`. -/
def Net (τ ρ ρ' b x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ p q s s' : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < s' ∧ (p * q * s * s' : ℝ) ≤ b ∧ Ladder b p q s s' T ∧
    τ * (Real.log p + Real.log q) + ρ * Real.log s + ρ' * Real.log s' ≤ x

variable [Fintype A] [Fintype B] [Fintype A'] [Fintype B']

/-- Predicate for ladders used in `Cost.HasComplexityLe.shot`, `Cost.IsBuiltFromBoundedLadders.uniform`. -/
def Shot (ρ ρ' b H d x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ n ≤ b ∧ ∃ F, Near H F (spare n T) ∧ F.card ≤ Real.exp d ∧
    ∀ f ∈ F, Net 1 ρ ρ' b (x + 2 * Real.log n + d) f

/-- Predicate for ladders used in `Cost.le_row`, `Cost.IsBuiltFromBoundedLadders.le`. -/
def IsBuiltFromBoundedLadders (ρ ρ' x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∀ᶠ k : ℕ in atTop,
    Shot ρ ρ' (Real.exp (C' * k)) (Real.exp (C * k)) (δ * k) (x * k) (power k T)

/-- Predicate for ladders used in `Cost.HasComplexityLe.rough`, `Cost.Batches`. -/
def Rough (ρ ρ' x : ℝ) (T : Arr A B A' B' ℤ) : Prop :=
  ∃ C' : ℝ, ∀ C : ℝ, ∀ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ᶠ k : ℕ in atTop,
    Shot ρ ρ' (Real.exp (C' * (Λ * k))) (Real.exp (C * (Λ * k))) (δ * k) (x * k) (power k T)

variable (X : Type) [DecidableEq X]

/-- Construction for ladders used in `Cost.le_row`, `Cost.le_swap`. -/
def swapArray : Arr X X X X ℤ := .of fun i j => if i = j.swap then 1 else 0

/-- Construction for ladders used in `Cost.FreeMerging`. -/
def mergeArray (n : ℕ) :
    Arr (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) (Fin n → X) (Fin n → X) (Fin n → X) ℤ :=
  .of fun i j => if Sum.elim i.1 i.2 = Sum.elim j.1.2 j.2 ∘ j.1.1 then 1 else 0

/-- Construction for ladders used in `Cost.le_row`, `Cost.FreeMerging`. -/
def partialSwapArray (n r : ℕ) :
    Arr ({Z : Finset (Fin n) // Z.card = r} × (Fin n → X)) (Fin n → X) (Fin n → X) (Fin n → X) ℤ :=
  .of fun i j => if ∀ t, (i.1 t, i.2 t) = if t ∈ j.1.1.1 then (j.2 t, j.1.2 t) else (j.1.2 t, j.2 t)
    then 1 else 0

/-- Predicate for ladders used in `Cost.exists_talk`, `Cost.exists_sizes`. -/
def SwapArrayLowerBound : Prop := ∃ c > (0 : ℝ), ∀ ρ₀ > (0 : ℝ), ∃ ρ ∈ Set.Ioo 0 ρ₀, ∀ x,
  IsBuiltFromBoundedLadders ρ ρ (2 * Real.log 2 + x) (swapArray Bool) → c * ρ ^ 2 ≤ x

/-- Predicate for ladders used in `Cost.exists_sizes`, `Cost.MonotoneAdditiveFunctionalsPrice.freeMerging`. -/
def FreeMerging : Prop := ∀ (n : ℕ), ∀ η > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ρ ∈ Set.Ioo 0 δ,
  ∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (r : ℕ) (y : ℝ), r ≤ n →
  IsBuiltFromBoundedLadders (4 * ρ) 0 (2 * n * Real.log (Fintype.card X) + δ) (mergeArray X n) →
  IsBuiltFromBoundedLadders ρ ρ (2 * Real.log (Fintype.card X) + y) (swapArray X) →
  IsBuiltFromBoundedLadders ρ ρ (2 * n * Real.log (Fintype.card X) + (r * y + η)) (partialSwapArray X n r)

/-- Predicate for ladders used in `Cost.exists_sizes`, `Cost.batches_holds`. -/
def Batches : Prop := ∀ (A B A' B' : Type) [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B'] (T : Arr A B A' B' ℤ) (ρ x x' : ℝ), 0 < ρ →
  Real.log (Fintype.card A') + Real.log (Fintype.card B') ≤ x → x < x' →
  Rough (2 * ρ) 0 x T → IsBuiltFromBoundedLadders ρ 0 x' T

end GaussianFoundations.Cost

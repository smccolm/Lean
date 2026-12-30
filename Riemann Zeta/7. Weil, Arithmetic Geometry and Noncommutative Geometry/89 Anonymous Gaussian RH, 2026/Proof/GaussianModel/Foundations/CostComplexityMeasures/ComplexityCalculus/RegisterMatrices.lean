-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LargeNumbers

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

/-- `Arr X Y X Y (Pol K)`, as used in `Cost.MLe.le`, `Cost.MLe.mul`. -/
abbrev Op (K X Y : Type) [Field K] := Arr X Y X Y (Pol K)

variable {K ι κ μ ν Y : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

/-- Construction for register matrices used in `Cost.flat_mul`, `Cost.MLe`. -/
def flat {X : Type} (m : Matrix ι κ (Op K X Y)) : Arr (κ × X) Y (ι × X) Y (Pol K) :=
  .of fun i j => m i.1.1 j.1.1 (i.1.2, i.2) (j.1.2, j.2)

variable [Fintype Y] [DecidableEq Y]

omit [CharZero K] [Fintype ι] [Fintype μ] [DecidableEq Y] in
lemma flat_mul {X : Type} [Fintype X] (m : Matrix ι κ (Op K X Y)) (m' : Matrix κ μ (Op K X Y)) :
    flat (m * m') = flat m * flat m' :=
  Matrix.ext fun _ _ => by simp [flat, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Construction for register matrices used in `Cost.OLe.row`, `Cost.OLe.merge`. -/
def row {X : Type} [DecidableEq X] (a : ℝ) (σ : Op K X Y) : Matrix Unit Bool (Op K X Y) :=
  .of fun _ b => if b then (single a 1 : Pol K) • σ else 1

lemma joins_holder {τ τ' : ℝ} (h : 0 ≤ τ) (h' : 0 ≤ τ') (ρ : ℝ) : Joins τ ρ ρ τ' ρ ρ (τ + τ') ρ ρ := by
  intro w _ _ w' _ _ _ _ _ _
  rcases le_total w w' with h | h
  · exact min_le_of_left_le (by nlinarith)
  · exact min_le_of_right_le (by nlinarith)

variable {Q : Base} {v : AbsoluteValue K ℝ} {τ τ' ρ ρ' x y : ℝ} {X : ℕ → Type} [∀ n, Fintype (X n)]
  {m m₁ : ∀ n, Matrix ι κ (Op K (X n) Y)} {σ : ∀ n, Op K (X n) Y}

variable (Q v τ ρ ρ' x) in
/-- Predicate for register matrices used in `Cost.MLe.le`, `Cost.MLe.mul`. -/
def MLe (m : ∀ n, Matrix ι κ (Op K (X n) Y)) : Prop :=
  HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (X n)) + log (card Y)) + x) fun n => flat (m n)

variable (Q v τ ρ ρ' x) in
/-- Predicate for register matrices used in `Cost.OLe.one`, `Cost.OLe.row`. -/
def OLe (σ : ∀ n, Op K (X n) Y) : Prop :=
  HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (X n)) + log (card Y)) + x) σ

omit [DecidableEq Y] in
omit [CharZero K] in
lemma MLe.le (h : MLe Q v τ ρ ρ' x m) (hx : x ≤ y) (hm : ∀ n, m n = m₁ n) : MLe Q v τ ρ ρ' y m₁ :=
  HasComplexityLe.le h (by simpa) (by simp [hm])

omit [DecidableEq Y] in
omit [CharZero K] in
lemma OLe.smul (h : OLe Q v τ ρ ρ' x σ) (a : ℝ) {c : K} (hc : v c = 1) :
    OLe Q v τ ρ ρ' (x - a) fun n => (single a c : Pol K) • σ n :=
  (HasComplexityLe.smul h a hc).le (fun _ => by linarith) fun _ => rfl

variable [Low Q X] [∀ n, DecidableEq (X n)]

omit [(n : ℕ) → DecidableEq (X n)] in
omit [DecidableEq Y] in
lemma MLe.mul {m' : ∀ n, Matrix κ μ (Op K (X n) Y)} {τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ}
    (h : MLe Q v τ₁ ρ₁ ρ₁' x m) (h' : MLe Q v τ₂ ρ₂ ρ₂' y m') (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ')
    (hτ : τ = τ₁ + τ₂) : MLe Q v τ ρ ρ' (x + y) fun n => m n * m' n :=
  (HasComplexityLe.mul h h' hj hτ).le (fun _ => by rw [hτ]; linarith) fun _ => (flat_mul ..).symm

omit [(n : ℕ) → DecidableEq (X n)] in
omit [DecidableEq Y] in
lemma MLe.holder {m' : ∀ n, Matrix κ μ (Op K (X n) Y)} (h : MLe Q v τ ρ ρ x m)
    (h' : MLe Q v τ' ρ ρ y m') (hτ : 0 ≤ τ := by positivity) (hτ' : 0 ≤ τ' := by positivity) :
    MLe Q v (τ + τ') ρ ρ (x + y) fun n => m n * m' n := h.mul h' (joins_holder hτ hτ' ρ) rfl

omit [(n : ℕ) → DecidableEq (X n)] in
omit [DecidableEq Y] in
lemma MLe.add (h : MLe Q v τ ρ ρ' x m) (h' : MLe Q v τ ρ ρ' y m₁) (hτ : 0 < τ := by positivity)
    (hρ : 0 ≤ ρ + ρ' := by positivity) :
    MLe Q v τ ρ ρ' (τ * log (exp (x / τ) + exp (y / τ)) + (ρ + ρ') * log 2) fun n => m n + m₁ n := by
  have e (x : ℝ) : x ≤ τ * log (exp (x / τ)) := by rw [Real.log_exp]; field_simp; rfl
  exact (HasComplexityLe.add (h.le (e x) fun _ => rfl) (h'.le (e y) fun _ => rfl) (by positivity) (by positivity)
    hτ.le hρ).le (fun _ => by linarith) fun _ => rfl

open Classical in
omit [DecidableEq Y] [(n : ℕ) → DecidableEq (X n)] in
omit [CharZero K] in
protected lemma MLe.pull {m' : ∀ n, Matrix μ ν (Op K (X n) Y)} (h : MLe Q v τ ρ ρ' x m) (P' : μ → Prop)
    (P : ν → Prop) (f' : μ → ι) (f : ν → κ)
    (hm : ∀ n i j, m' n i j = if P' i ∧ P j then m n (f' i) (f j) else 0) : MLe Q v τ ρ ρ' x m' :=
  HasComplexityLe.pull h fun n => ⟨(P ·.1), (P' ·.1), .map f id, id, .map f' id, id, Matrix.ext fun _ _ => by
    simp only [flat, pull, hm, Matrix.of_apply]; split_ifs <;> rfl⟩

omit [DecidableEq Y] [(n : ℕ) → DecidableEq (X n)] in
omit [CharZero K] in
protected lemma OLe.single [DecidableEq ι] [DecidableEq κ] (h : OLe Q v τ ρ ρ' x σ) (i : ι) (j : κ) :
    MLe Q v τ ρ ρ' x fun n => Matrix.single i j (σ n) :=
  HasComplexityLe.pull h fun n => ⟨(j = ·.1), (i = ·.1), Prod.snd, id, Prod.snd, id, Matrix.ext fun _ _ => by
    simp only [flat, pull, Matrix.single, Matrix.of_apply]; split_ifs <;> rfl⟩

variable [∀ n, Nonempty (X n)] [Nonempty Y]

variable (Q v τ ρ ρ' X Y) in
omit [CharZero K] in
lemma OLe.one : OLe Q v τ ρ ρ' 0 fun n => (1 : Op K (X n) Y) :=
  (HasComplexityLe.one X fun _ => Y).le (by simp) fun _ => rfl

protected lemma OLe.row (h : OLe Q v τ ρ ρ y σ) (hτ : 0 < τ) (hρ : 0 ≤ ρ) (a : ℝ) :
    MLe Q v τ ρ ρ (τ * exp ((y - a) / τ) + 2 * ρ) fun n => row a (σ n) := by
  refine (((h.smul a v.map_one).single () true).add ((OLe.one Y Q v τ ρ ρ X).single () false)).le ?_
    fun n => Matrix.ext (by simp [row, Matrix.single])
  have := Real.log_le_sub_one_of_pos (x := exp ((y - a) / τ) + 1) (by positivity)
  rw [zero_div, Real.exp_zero]
  nlinarith [Real.log_le_sub_one_of_pos two_pos]

lemma OLe.merge (h : OLe Q v τ ρ ρ y σ) (hτ : 0 < τ) (h1 : τ ≤ 1) (hρ : 0 ≤ ρ) (a : ℝ) :
    MLe Q v 1 ρ 0 (τ * exp ((y - a) / τ) + 2 * ρ) fun n => row a (σ n) := by
  have := ((OLe.one Y Q v (1 - τ) ρ ρ X).single () ()).holder (h.row hτ hρ a) (by linarith)
  rw [sub_add_cancel] at this
  refine HasComplexityLe.weaken this (fun δ hδ => by simp [hδ.le]) (.of_forall fun n => congrArg flat ?_) hρ
  exact Matrix.ext fun () _ => by simp

end GaussianFoundations.Cost

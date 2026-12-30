-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.IntegerArrayCostShort
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.RegisterMatrices

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ μ η x : ℝ}

lemma log_two_le : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]

lemma HasComplexityLe.sum {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
    {T : ℕ → Arr A B A' B' (Pol K)} {n : ℕ} (h : ∀ r ≤ n, HasComplexityLe Q v τ ρ ρ (fun _ => x) fun _ => T r)
    (hτ : 0 ≤ τ) (hρ : 0 ≤ ρ) : HasComplexityLe Q v τ ρ ρ (fun _ => x + 2 * ρ * n + τ * log (n + 1))
      fun _ => ∑ r ∈ .range (n + 1), T r := by
  induction n with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    exact (HasComplexityLe.add (x := fun _ => x + 2 * ρ * n) (b := 1) (ih fun r hr => h r (by omega))
      ((h _ le_rfl).le (fun _ => by simp; positivity) fun _ => rfl) (by positivity) one_pos hτ
      (by positivity)).le (fun _ => by push_cast; nlinarith [log_two_le])
      fun _ => (Finset.sum_range_succ _ _).symm

omit [CharZero K] in
lemma power_swap (X : Type) [DecidableEq X] (m : ℕ) :
    power m (intCastMatrix₃ K (swapArray X)) = intCastMatrix₃ K (swapArray (Fin m → X)) :=
  Matrix.ext fun _ _ => by simp [power, swapArray, Finset.prod_ite_zero, Prod.ext_iff, funext_iff, forall_and]

variable {X : Type} [Fintype X] [DecidableEq X] [Nonempty X]

variable (K Q v τ ρ X) in
lemma le_swap {δ : ℝ} (hδ : 0 < δ) :
    HasComplexityLe Q v τ ρ ρ (fun _ => (τ + ρ) * (2 * log (card X)) + δ) fun _ => intCastMatrix₃ K (swapArray X) := by
  refine (HasComplexityLe.trivial (fun _ => X × X) (fun _ g i j => if g = (i, j) then 1 else 0)
    (fun _ g i j => g = (j, i)) {0} 0 hδ (fun _ i j => ?_) (fun _ _ _ _ => ?_)
    fun δ hδ => .of_forall fun _ _ _ _ e => ?_).le (fun _ => ?_) fun _ => rfl
  · rw [Finset.sum_eq_single (j.2, i.2)] <;> simp +contextual [swapArray]
    simp [Prod.ext_iff, eq_comm]
  · split_ifs <;> simp [AddMonoidAlgebra.one_def]
  · split_ifs <;> by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, HasLogSizeLe, h, hδ.le]
  · simp [Real.log_mul]; linarith

lemma le_row {n : ℕ} (hn : 0 < n) (hρ : 0 ≤ ρ) (h : ∀ r ≤ n,
    IsBuiltFromBoundedLadders (9 * ρ) (9 * ρ) (2 * n * log (card X) + (r * (9 * μ) + 1)) (partialSwapArray X n r)) :
    MLe Q v (1 / 9) ρ ρ ((1 + log (n + 1)) / n + 2 * ρ) fun _ => row μ (intCastMatrix₃ K (swapArray X)) := by
  classical
  have h0 : OLe Q v (1 / 9) ρ ρ (ρ * (2 * log (card X)) + 1) fun _ => intCastMatrix₃ K (swapArray X) :=
    (le_swap K Q v _ ρ X one_pos).le (fun _ => by linarith) fun _ => rfl
  refine HasComplexityLe.le_of_le_power ?_ hn (h0.row (by simp) hρ μ)
  let W (a : Fin n → Bool × X) := Finset.univ.filter fun t => (a t).1
  have key := HasComplexityLe.sum (Q := Q) (v := v) (τ := 1 / 9) (ρ := ρ) (n := n)
    (x := 1 / 9 * (2 * n * log (card X) + 1)) (T := fun r => pull (fun a => (W a).card = r) ⊤ id id id id
      (power n (flat (row μ (intCastMatrix₃ K (swapArray X)))))) (fun r hr => ?_) (by simp) hρ
  · refine key.le (fun _ => ?_) fun _ => Matrix.ext fun i j => ?_
    · have : (n : ℝ) * ((1 + log (n + 1)) / n) = 1 + log (n + 1) := by field_simp
      have := Real.log_nonneg (show (1 : ℝ) ≤ n + 1 by simp)
      linarith
    · simp [Matrix.sum_apply, pull, card_finset_fin_le]
  obtain ⟨Z₀⟩ : Nonempty {Z : Finset (Fin n) // Z.card = r} :=
    Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos hr)
  have h := h r hr
  rw [show 9 * ρ = ρ / (1 / 9) by ring] at h
  refine (((h.le (by norm_num)).smul (r * μ) v.map_one).le (fun _ => by linarith) fun _ => rfl).pull
    fun _ => ⟨fun a => (W a).card = r, ⊤,
      fun a => (if h : (W a).card = r then ⟨_, h⟩ else Z₀, fun t => (a t).2), id,
      fun a t => (a t).2, id, Matrix.ext fun i j => ?_⟩
  by_cases e : (W j.1).card = r
  swap; · simp [pull, e]
  have (t : Fin n) : flat (row μ (intCastMatrix₃ K (swapArray X))) (i.1 t, i.2 t) (j.1 t, j.2 t) =
      (if t ∈ W j.1 then single μ 1 else 1) * if ((i.1 t).2, i.2 t) =
        if t ∈ W j.1 then (j.2 t, (j.1 t).2) else ((j.1 t).2, j.2 t) then 1 else 0 := by
    by_cases h : (j.1 t).1 <;> simp [flat, row, W, h, swapArray, Matrix.one_apply]
  simp only [pull, power, Matrix.of_apply, id, this, Finset.prod_mul_distrib, Finset.prod_ite_zero]
  simp [e, partialSwapArray]

theorem three_shears {σ : Op K X X} (hσ : σ * σ = 1) (hρ : 0 ≤ ρ) (hη : 0 ≤ η)
    (h : MLe Q v (1 / 9) ρ ρ η fun _ => row μ σ) :
    OLe Q v 1 ρ ρ (14 * μ ^ 2 + 3 * η + 18 * ρ) fun _ => σ := by
  have o := OLe.one X Q v (1 / 9) ρ ρ fun _ => X
  have hL := ((o.single false true).le hη fun _ => rfl).add (h.pull (m' := fun _ =>
    .of fun i j => if i then row μ σ () j else 0) (· = true) ⊤ (fun _ : Bool => ()) id (by simp))
  have D (a : ℝ) (c : K) (hc : v c = 1) (i j : Bool) :=
    (o.single (!i) (!j)).add ((o.smul a hc).single i j)
  have m1 : v (-1) = 1 := by simp
  have S (c c' : K) (hc : v c = 1) (hc' : v c' = 1) (i j : Bool) :=
    ((D (-μ) c hc i true).holder hL).holder (D μ c' hc' false j)
  have S' (c c' : K) (hc : v c = 1) (hc' : v c' = 1) (i j : Bool) :
      MLe Q v (1 / 9 + 1 / 9 + 1 / 9) ρ ρ (log 2 / 3 + 9 / 2 * μ ^ 2 + η + 6 * ρ) fun _ =>
        .of fun a b => if a = i then (single 0 c : Pol K) • if b = j then (single 0 c' : Pol K) • 1 else σ
          else if b = j then 0 else (1 : Op K X X) := by
    refine (S c c' hc hc' i j).le ?_ fun _ => Matrix.ext fun a b => ?_
    · have c := Real.cosh_le_exp_half_sq (9 * μ)
      have e : exp (9 * μ) * exp (-(9 * μ)) = 1 := by simp [← Real.exp_add]
      rw [Real.cosh_eq] at c
      have l : log ((1 + exp (9 * μ)) * (1 + exp (-(9 * μ)))) ≤ log (2 * 2 * exp ((9 * μ) ^ 2 / 2)) :=
        Real.log_le_log (by positivity) (by linarith [Real.one_le_exp (x := (9 * μ) ^ 2 / 2) (by positivity)])
      rw [← two_mul (exp _), zero_div, Real.exp_zero, show (0 - -μ) / (1 / 9) = 9 * μ by ring,
        show (0 - μ) / (1 / 9) = -(9 * μ) by ring]
      simp (disch := positivity) only [Real.log_mul, Real.log_exp] at l ⊢
      nlinarith [log_two_le]
    · cases i <;> cases j <;> cases a <;> cases b <;>
        simp [Matrix.mul_apply, row, smul_smul]
  have key := ((S' 1 (-1) v.map_one m1 true false).holder (S' 1 1 v.map_one v.map_one true true)).holder
    (S' (-1) (-1) m1 m1 false false)
  rw [show (1 / 9 + 1 / 9 + 1 / 9 + (1 / 9 + 1 / 9 + 1 / 9) + (1 / 9 + 1 / 9 + 1 / 9) : ℝ) = 1 by
    norm_num] at key
  have key := key.le (m₁ := fun _ => .of fun a b => if a = b then σ else 0) le_rfl
    fun _ => Matrix.ext fun a b => by
      cases a <;> cases b <;> simp [Matrix.mul_apply, ← AddMonoidAlgebra.one_def, hσ]
  refine HasComplexityLe.cancel (C := fun _ => Bool) (D := fun _ => Unit) (HasComplexityLe.pull key fun _ =>
    ⟨⊤, ⊤, Prod.swap, Prod.fst, Prod.swap, Prod.fst, Matrix.ext fun i j => ?_⟩) fun _ => ?_
  · by_cases h : i.1.2 = j.1.2 <;> simp [tens, pull, flat, Matrix.one_apply, h]
  · simp; nlinarith [sq_nonneg μ]

end GaussianFoundations.Cost

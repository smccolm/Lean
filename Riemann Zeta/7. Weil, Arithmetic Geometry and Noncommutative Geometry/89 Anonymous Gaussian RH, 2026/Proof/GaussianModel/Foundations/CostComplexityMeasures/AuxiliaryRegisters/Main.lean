-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.AuxiliaryRegisters.SingleStep

namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log exp)
open Filter

variable {A B A' B' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B'] [Nonempty A] [Nonempty B]

omit [Nonempty A] [Nonempty B] in
lemma exists_sizes (T : Arr A B A' B' ℤ) {ρ x x' : ℝ} (hρ : 0 < ρ)
    (hx : log (card A') + log (card B') ≤ x) (hx' : x ≤ x') :
    ∃ (c : ℕ) (e : ℝ), exp 1 ≤ c ∧ ∀ k : ℕ, Sizes ((Fin k → A) × Fin ((c ^ k) ^ 5))
      ((Fin k → B) × Fin ((c ^ k) ^ 5)) ((Fin k → A') × Fin ((c ^ k) ^ 5))
      ((Fin k → B') × Fin ((c ^ k) ^ 5)) T ρ x c k (x' * k + 2 * log ((c ^ k) ^ 5 : ℕ)) (exp (e * k)) := by
  have big (b : ℝ) : ∀ᶠ c : ℕ in atTop, b ≤ c := tendsto_natCast_atTop_atTop.eventually_ge_atTop b
  obtain ⟨c, h1, hA, hB, hA', hB', hT⟩ := ((big (exp 1)).and <| (big (card A)).and <|
    (big (card B)).and <| (big (card A')).and <| (big (card B')).and <|
    eventually_all.2 fun i => eventually_all.2 fun j => big |(T i j : ℝ)|).exists
  have c1 : (1 : ℝ) ≤ c := (Real.one_le_exp zero_le_one).trans h1
  have x0 : 0 ≤ x' := le_trans (by positivity) (hx.trans hx')
  obtain ⟨e, e1, e2⟩ := exists_ge_ge (x' + 10 * log c) ((x' + 10 * log c) / (2 * ρ))
  rw [div_le_iff₀ (by positivity)] at e2
  refine ⟨c, e, h1, fun k => ?_⟩
  replace e1 := mul_le_mul_of_nonneg_right e1 k.cast_nonneg
  replace e2 := mul_le_mul_of_nonneg_right e2 k.cast_nonneg
  have p1 : 0 ≤ x' * k := by positivity
  have p2 : 0 ≤ k * log c := by positivity
  have c0 : c ≠ 0 := by rintro rfl; norm_num at c1
  have lg {C : Type} [Fintype C] (h : card C ≤ (c : ℝ)) :
      log (card ((Fin k → C) × Fin ((c ^ k) ^ 5))) ≤ 6 * (k * log c) := by
    rcases (card ((Fin k → C) × Fin ((c ^ k) ^ 5))).eq_zero_or_pos with h0 | h0
    · rw [h0]; simpa
    refine (Real.log_le_log (y := (c ^ k) ^ 6) (Nat.cast_pos.2 h0) ?_).trans (by simp)
    rw [pow_succ' _ 5]; simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    push_cast; gcongr
  have le {C : Type} [Fintype C] (h : card C ≤ (c : ℝ)) :
      card ((Fin k → C) × Fin ((c ^ k) ^ 5)) ≤ exp (e * k) :=
    Real.le_exp_of_log_le (by linarith [lg h])
  refine ⟨hρ, c1, hA, hB, hA', hB', hT, Real.le_exp_of_log_le ?_, le hA, le hB, le hA', le hB', ?_, ?_,
    hx, ?_, ?_⟩ <;> simp only [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat, Real.log_exp] <;>
    linarith [lg hA, lg hB]

end Batch

open Real (log exp)
open Filter Batch

theorem batches_holds : Batches := by
  rintro A B A' B' _ _ _ _ _ _ _ _ T ρ x x' hρ hx hx' ⟨C₀, h⟩
  obtain ⟨c, e, hc, S⟩ := exists_sizes T hρ hx hx'.le
  obtain ⟨C₁, h01, h1⟩ := exists_ge_ge C₀ 1
  refine ⟨35 * e, fun C δ hδ => ?_⟩
  obtain ⟨η, hη, η1, η2⟩ : ∃ η > 0, η ≤ δ / 2 ∧ η ≤ (x' - x) / 2 :=
    ⟨_, lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨Λ, hΛ, h⟩ := h (|C + 14 * e| * (4 * C₁)) η hη
  obtain ⟨m, hm, m1, m2⟩ : ∃ m : ℕ, 0 < m ∧ C₁ * Λ ≤ m ∧ m ≤ 2 * (C₁ * Λ) :=
    ⟨_, Nat.ceil_pos.2 (by positivity), Nat.le_ceil _, Nat.ceil_le_two_mul (by nlinarith)⟩
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt (exp (7 * e)) one_lt_two
  have few := ((isLittleO_pow_exp_pos_mul_atTop (3 * m) (half_pos hδ)).const_mul_left
    (((D + 1 : ℕ) : ℝ) ^ (3 * m))).eventuallyLE
  filter_upwards [(Nat.tendsto_div_const_atTop hm.ne').eventually h, eventually_ge_atTop m,
    tendsto_natCast_atTop_atTop.eventually few,
    (tendsto_natCast_atTop_atTop.const_mul_atTop hη).eventually_ge_atTop
      (m * (2 * log 2) + ρ * log ((c ^ m) ^ 2))] with k ⟨n, hn, bn, hG⟩ hk few slack
  specialize S k
  have c1 := S.one
  have c0 : 0 < c := by exact_mod_cast c1
  have k0 := hm.trans_le hk
  have : NeZero ((c ^ k) ^ 5) := .of_pos (by positivity)
  have e1 := Nat.mod_add_div k m
  have e2 := Nat.mod_lt k hm
  have e3 := Nat.div_pos hk hm
  generalize k / m = κ at *
  generalize k % m = j at *
  have k1 : m * κ ≤ (k : ℝ) := by norm_cast; omega
  have k2 : (k : ℝ) ≤ 2 * (m * κ) := by norm_cast; nlinarith
  have k3 := mul_le_mul_of_nonneg_left k1 hη.le
  have b1 : exp (C₀ * (Λ * κ)) ≤ c ^ k :=
    calc _ ≤ exp (C₁ * Λ * κ) := by rw [mul_assoc]; gcongr
      _ ≤ exp k := by gcongr; exact le_trans (by gcongr) k1
      _ ≤ _ := by rw [← Real.exp_one_pow]; gcongr
  have D0 : (1 : ℝ) ≤ ((D + 1) * k : ℕ) := Nat.one_le_cast.2 (Nat.mul_pos D.succ_pos k0)
  refine ⟨(c ^ k) ^ 5, by positivity, ?_, (S.run (H := exp (C * k)) (D := (D + 1) * k) (j := j)
    (r := (c ^ m) ^ 2) (y := x * k + 2 * log ((c ^ k) ^ 5 : ℕ)) hn (bn.trans b1) (by positivity) ?_
    (one_le_mul_of_one_le_of_one_le (Real.one_le_exp (x := η * κ) (by positivity)) (one_le_pow₀ D0))
    (d := η * κ) (by positivity) (Gen.mono hG ?_ le_rfl fun f hf => hf.mono (b1.trans S.pow) le_rfl)
    (by gcongr; try exact c1) m e1.le ?_ ?_).mono le_rfl ?_ fun f hf => hf.mono ?_ ?_⟩
  · push_cast
    refine (S.up (n := 35) (pow_le_pow_left₀ (by positivity) S.pow 5)).trans ?_
    simp [← Real.exp_nat_mul, mul_assoc]
  · rw [pow_mul, show exp (e * k) ^ 7 = exp (7 * e) ^ k by simp [← Real.exp_nat_mul]; ring]
    exact pow_lt_pow_left₀ (hD.trans_le (pow_le_pow_right₀ one_le_two D.le_succ)) (by positivity) k0.ne'
  · rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    calc _ = (C + 14 * e) * k := by push_cast; ring
      _ ≤ |C + 14 * e| * (2 * (2 * (C₁ * Λ) * κ)) :=
        mul_le_mul (le_abs_self _) (k2.trans (by gcongr)) k.cast_nonneg (abs_nonneg _)
      _ = _ := by ring
  · rw [e1]
    classical
    exact ⟨(c ^ k) ^ 5, (c ^ k) ^ 5, 1, by positivity, by positivity, one_pos,
      ⟨1, 1, fun _ _ => abs_ite_le le_rfl, .one le_rfl, by rw [Matrix.one_mul, Matrix.mul_one]; rfl⟩,
      by rw [Nat.cast_one, Real.log_one]; linarith⟩
  · linarith [mul_le_mul_of_nonneg_right η2 k.cast_nonneg]
  · rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at few
    rw [mul_pow, ← pow_mul, Nat.cast_mul, mul_pow]
    refine (mul_le_mul_of_nonneg_left few (by positivity)).trans ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
    linarith [mul_le_mul_of_nonneg_right η1 k.cast_nonneg]
  · simp [← Real.exp_nat_mul]; linarith
  · exact le_add_of_nonneg_right (by positivity)

end GaussianFoundations.Cost

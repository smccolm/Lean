import GaussianModel.Foundations.PlanarCrossing.Packing.State

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} {P : Setup K} {x f : ℕ → ℕ} {i j c : ℕ}

lemma raw_lt_two_pow (H : Packed P.S (2 ^ P.h * P.V) f) {cn ci : ℕ → ℕ → ℕ} (hn : ∀ u < 2 ^ P.h ^ 3, cn u j < 2 ^ P.h ^ 2)
    (hc : ∀ a, P.S.valid a → ci a j < 2 ^ P.h ^ 2) (hi : i ≤ 2 ^ P.h) : P.raw x f cn ci i j < 2 ^ P.h ^ 3 := by
  have h1 := sum_le_card_nsmul (range i) (fun k => cn (input P.h x k) j) _ fun k _ => (hn _ (input_lt P x k)).le
  have h2 := sum_le_card_nsmul (range (i * P.V)) (fun p => opt (ci · j) (f p)) (2 ^ P.h ^ 2) fun p hp => by
    unfold opt; split_ifs with fp
    · positivity
    · exact (hc _ (H p ((mem_range.1 hp).trans_le (Nat.mul_le_mul_right _ hi)) fp).1).le
  simp only [card_range, smul_eq_mul] at h1 h2
  have := P.V_le'
  have := P.h_ge
  calc _ ≤ i * 1 * 2 ^ P.h ^ 2 + i * P.V * 2 ^ P.h ^ 2 := by rw [mul_one]; exact add_le_add h1 h2
    _ ≤ 2 ^ P.h * 2 ^ P.h * 2 ^ P.h ^ 2 + 2 ^ P.h * 2 ^ P.h * 2 ^ P.h ^ 2 := by gcongr; exact Nat.one_le_two_pow
    _ = 2 ^ (P.h ^ 2 + 2 * P.h + 1) := by ring
    _ < _ := Nat.pow_lt_pow_right one_lt_two (by nlinarith [Nat.mul_le_mul_right (P.h ^ 2) this])

lemma plus_lt (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) :
    ∀ j < P.h, P.raw x f P.S.node.plus P.S.item.plus i j < 2 ^ P.h ^ 3 := fun j hj =>
  raw_lt_two_pow H (fun u hu => (P.fits.node.count_lt u hu j hj).1) (fun a ha => (P.fits.item.count_lt a ha j hj).1) hi

lemma minus_lt (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) :
    ∀ j < P.h, P.raw x f P.S.node.minus P.S.item.minus i j < 2 ^ P.h ^ 3 := fun j hj =>
  raw_lt_two_pow H (fun u hu => (P.fits.node.count_lt u hu j hj).2) (fun a ha => (P.fits.item.count_lt a ha j hj).2) hi

lemma tally_eq (H : Packed P.S (2 ^ P.h * P.V) f) (hj : j < P.h) : P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j =
    fld (P.h ^ 3) (P.up x f (2 ^ P.h)) j - fld (P.h ^ 3) (P.down x f (2 ^ P.h)) j := by
  rw [up, down, fld_encode (plus_lt H le_rfl) hj, fld_encode (minus_lt H le_rfl) hj, raw, raw, ← H.sum_items_eq_sum_range,
    ← H.sum_items_eq_sum_range]
  simp [System.systemCounterSum, Report.count, hj]
  ring

lemma diff_eq (H : Packed P.S (2 ^ P.h * P.V) f) (hj : j < P.h)
    (h0 : 0 ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f)) : P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j =
    P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) j := by
  have : (0 : ℤ) ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) j := h0 j
  rw [tally_eq H hj] at this ⊢
  rw [diff]; omega

lemma final_iff_tally (H : Packed P.S (2 ^ P.h * P.V) f) : P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) ↔
    0 ≤ P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) ∧
      P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f) 0 ≤ (2 ^ P.h * P.T : ℕ) := by
  refine (and_congr_left' ?_).trans (and_congr_right fun h0 => ?_)
  · refine forall_congr' fun j => ?_
    by_cases hj : j < P.h
    · simp [tally_eq H hj, hj]
    · simp [System.systemCounterSum, Report.count, hj]
  · rw [diff_eq H (by linarith [P.h_ge]) h0, Nat.cast_le]

lemma size_le (H : Packed P.S (2 ^ P.h * P.V) f) {p : ℕ} (hp : p < 2 ^ P.h * P.V) : size P.S (f p) ≤ 2 * 2 ^ P.h := by
  unfold size opt; split_ifs with fp
  · positivity
  · have := P.fits.item.deg_le _ (H p hp fp).1
    have := P.V_le'; have := P.V_pos
    beta_reduce; omega

lemma state_le (H : Packed P.S (2 ^ P.h * P.V) f) (hi : i ≤ 2 ^ P.h) : P.state x f i c ≤ 2 ^ P.h ^ 4 := by
  have hh := P.h_ge
  have hV := P.V_le'
  have lt {p} (hp : p ∈ range (i * P.V)) := (mem_range.1 hp).trans_le (Nat.mul_le_mul_right _ hi)
  have d (a b j) : P.diff a b j ≤ 2 ^ P.h ^ 4 := (Nat.sub_le _ _).trans ((fld_lt _ _ _).le.trans
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega))))
  unfold state
  split_ifs
  · refine (sum_le_card_nsmul _ _ _ fun p hp => size_le H (lt hp)).trans ?_
    rw [card_range, smul_eq_mul]
    calc _ ≤ 2 ^ P.h * 2 ^ P.h * (2 * 2 ^ P.h) := by gcongr
      _ = 2 ^ (3 * P.h + 1) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.pow_le_pow_left hh 3])
  · refine Finset.sup_le fun p hp => ?_
    unfold rank opt; split_ifs with fp
    · positivity
    · exact (P.fits.valid_lt _ (H p (lt hp) fp).1).2
  · exact (encoding_lt_two_pow (plus_lt H hi)).le
  · exact (encoding_lt_two_pow (minus_lt H hi)).le
  · exact (Nat.sub_le _ _).trans (d _ _ _)
  · exact d _ _ _
  · positivity

lemma prod_state (H : Packed P.S (2 ^ P.h * P.V) f) (hF : P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h))) :
    ∏ i ∈ range (2 ^ P.h), (-1 : ℝ) ^ P.state x f i 5 * 2⁻¹ ^ min P.T (P.state x f i 4) =
      weight (P.S.systemCounterSum P.h x (items (2 ^ P.h * P.V) f)) := by
  have key (e J : ℕ) : ∑ i ∈ range J, min P.T (e - i * P.T) = min (J * P.T) e := by
    induction J with
    | zero => simp
    | succ J ih => rw [sum_range_succ, ih, Nat.succ_mul]; omega
  have h0 := ((final_iff_tally H).1 hF).1
  have := P.h_ge
  rw [prod_mul_distrib, prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, weight, ite_eq_left h0, diff_eq H (by omega) h0,
    diff_eq H (by omega) h0]
  simp [state, key, hF.2]

end GaussianFoundations.Seed.Pack.Setup

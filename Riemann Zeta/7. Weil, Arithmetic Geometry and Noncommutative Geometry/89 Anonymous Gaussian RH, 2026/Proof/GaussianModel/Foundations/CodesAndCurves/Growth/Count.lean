import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub
variable {L : Lin} [Tensor L] {α κ : Type*}

theorem excess_finsetSup_le_sum₄ (s : Finset α) (X : α → L.Sub Unit) (A : L.Sub Unit) : exc (s.sup X) A ≤ ∑ i ∈ s, exc (X i) A := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 bot_le).le
  | cons i s n h => rw [sup_cons, sum_cons]; linarith [excess_sup_le₂ (X i) (s.sup X) A]

theorem excess_finsetInf_le_sum₇ (s : Finset α) (X : L.Sub Unit) (K : α → L.Sub Unit) : exc X (s.inf K) ≤ ∑ i ∈ s, exc X (K i) := by
  induction s using Finset.cons_induction with
  | empty => exact (excess_eq_zero₂.2 le_top).le
  | cons i s n h => rw [inf_cons, sum_cons]; linarith [excess_inf_le₂ X (K i) (s.inf K)]

theorem excess_inf_sup_eq_mul₄ {S : Set Site} {X A Y B : L.Sub Unit} (hX : On S X) (hA : On S A) (hY : On Sᶜ Y) (hB : On Sᶜ B) :
    exc (X ⊓ Y) (A ⊔ B) = exc X A * exc Y B := by
  have e : X ⊓ Y ⊔ (A ⊔ B) = B ⊔ X ⊓ (Y ⊔ B) ⊔ A := by rw [Indep.inf_sup (by indep) (by indep)]; order
  have h := isProduct_inf.excess_layer₂ (a := X) (a' := A) (b := Y ⊔ B) (b' := B) (by indep) (by indep) (by indep) (by indep) le_sup_right
  rw [top_inf_eq, ← sup_inf_assoc_of_le A le_sup_right, excess_eq_rank_sub_rank_inf₂] at h
  rw [exc, e, show B ⊔ X ⊓ (Y ⊔ B) ⊔ A = B ⊔ X ⊓ (Y ⊔ B) ⊔ (B ⊔ A) by order, sup_comm A, ← exc, excess_eq_rank_sub_rank_inf₂, exc.eq_1 Y, ← h]
  congr 2; order

variable {S : κ → Set Site} (hS : Pairwise fun k l => Disjoint (S k) (S l)) {s : Finset κ} {X Y : κ → L.Sub Unit} {k : κ}
include hS

theorem on_others (hX : ∀ k, On (S k) (X k)) (n : k ∉ s) : ∀ l ∈ s, On (S k)ᶜ (X l) :=
  fun l m => On.compl (hX l) (hS (ne_of_mem_of_not_mem m n).symm)

theorem atLeast_cons (hX : ∀ k, On (S k) (X k)) (n : k ∉ s) (j : ℕ) :
    atLeast (cons k s n) X (j + 1) = (X k ⊔ atLeast s X (j + 1)) ⊓ atLeast s X j := by
  classical
  rw [cons_eq_insert, atLeast_insert_indep n fun l m => (On.indep_compl (hX k) (on_others hS hX n l m)).symm, sup_comm (X k),
    sup_inf_assoc_of_le _ (atLeast_antitone s X j.le_succ), inf_comm]

variable (hX : ∀ k, On (S k) (X k)) (hY : ∀ k, On (S k) (Y k)) (s : Finset κ)
include hX hY

theorem exc_finset_inf_sup_eq_prod : exc (s.inf X) (s.sup Y) = ∏ k ∈ s, exc (X k) (Y k) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s n h =>
    rw [inf_cons, sup_cons, prod_cons, ← h]
    exact excess_inf_sup_eq_mul₄ (hX k) (hY k) (Class.finsetInf _ (on_others hS hX n)) (Class.finsetSup _ (on_others hS hY n))

theorem exc_atLeast_sup_le_choose_mul_pow {η : ℝ} (h : ∀ k ∈ s, exc (X k) (Y k) ≤ η) (r : ℕ) :
    exc (atLeast s X r) (s.sup Y) ≤ (#s).choose r * η ^ r := by
  rw [← card_powersetCard, ← nsmul_eq_mul]
  refine (excess_finsetSup_le_sum₄ ..).trans (sum_le_card_nsmul _ _ _ fun t m => ?_)
  obtain ⟨l, rfl⟩ := mem_powersetCard.1 m
  refine (excess_mono₃ le_rfl (sup_mono l)).trans ?_
  rw [exc_finset_inf_sup_eq_prod hS hX hY, ← prod_const]
  gcongr with k m
  exacts [fun _ _ => exc_nonneg .., h k (l m)]

theorem pow_mul_exc_atLeast_le_prod {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (j : ℕ) :
    x ^ j * exc (s.inf X) (atLeast s Y j) ≤ x * ∏ k ∈ s, (exc (X k) (Y k) + x) := by
  have zero (s : Finset κ) : x ^ 0 * exc (s.inf X) (atLeast s Y 0) ≤ x * ∏ k ∈ s, (exc (X k) (Y k) + x) := by
    rw [atLeast_zero, excess_eq_zero₂.2 le_top, mul_zero]
    exact mul_nonneg h0 (prod_nonneg fun _ _ => add_nonneg (exc_nonneg ..) h0)
  induction s using Finset.cons_induction generalizing j with
  | empty =>
    obtain _ | j := j
    exacts [zero _, by simpa using pow_le_of_le_one h0 h1 j.succ_ne_zero]
  | cons k s n h =>
    obtain _ | j := j
    · exact zero _
    have e := (excess_inf_le₂ (X k ⊓ s.inf X) (Y k ⊔ atLeast s Y (j + 1)) (atLeast s Y j)).trans <| add_le_add
      (excess_inf_sup_eq_mul₄ (hX k) (hY k) (Class.finsetInf _ (on_others hS hX n)) (Class.atLeast _ (on_others hS hY n))).le
      (excess_mono₃ inf_le_right le_rfl)
    rw [inf_cons, prod_cons, atLeast_cons hS hY]
    linear_combination mul_le_mul_of_nonneg_left e (pow_nonneg h0 (j + 1)) + mul_le_mul_of_nonneg_left (h j) h0 +
      mul_le_mul_of_nonneg_left (h (j + 1)) (exc_nonneg (X k) (Y k))

theorem excess_atLeast_le {x γ θ : ℝ} (h0 : 0 < x) (h1 : x ≤ 1) (hθ : 0 ≤ θ) (h : ∀ k ∈ s, exc (X k) (Y k) ≤ γ) :
    exc (s.inf X) (atLeast s Y ⌈θ * #s⌉₊) ≤ (x ^ (-θ) * (γ + x)) ^ #s := by
  have a : x ^ (θ * #s + 1) ≤ x ^ ⌈θ * #s⌉₊ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge h0 h1 (Nat.ceil_lt_add_one (by positivity)).le
  have b : ∏ k ∈ s, (exc (X k) (Y k) + x) ≤ (γ + x) ^ #s := by
    rw [← prod_const]; gcongr with k m
    exacts [fun _ _ => add_nonneg (exc_nonneg ..) h0.le, h k m]
  have c := (mul_le_mul_of_nonneg_right a (exc_nonneg ..)).trans (pow_mul_exc_atLeast_le_prod hS hX hY s h0.le h1 _)
  rw [Real.rpow_add_one h0.ne', Real.rpow_mul_natCast h0.le, mul_comm _ x, mul_assoc] at c
  rw [mul_pow, Real.rpow_neg h0.le, inv_pow, le_inv_mul_iff₀ (by positivity)]
  exact (le_of_mul_le_mul_left c h0).trans b

end GaussianFoundations.Probe.Growth

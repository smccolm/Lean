import GaussianModel.Foundations.Theta.Marks.Bits
import GaussianModel.Foundations.Theta.Marks.ShortValue

noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag Finset
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {X X' : Line 𝓜} {a : K}
  {c ε B s δ γ : ℝ} {m : ℕ}

theorem le_sum_meanOn {Q : Flag (L.Sub Unit)} (on : ∀ t, On {𝓜.site}ᶜ (Q t)) (z : Q.mean = 0) (u : X.mark a = ⊤) (m : ℕ) {v : ℝ}
    (h : ∀ b, X.mark b ≠ ⊤ → v ≤ Q.meanOn (X.mark b)) : m * #(marked X).pts * v ≤ ∑ j ∈ range (m * #X.pts), Q.meanOn (X.step m a j) := by
  have i V : Integrates (fun t => exc (Q t) V - (if t ≤ 0 then 1 else 0) * (1 - rk V)) (-Q.meanOn V) :=
    (Q.integrates_mean.sub (Q.integrates_meanOn V)).congr (fun t => by split <;> simp [excess_eq_rank_sub_rank_inf₂]; ring) (by simp [z])
  have e : ∑ j ∈ range (m * #X.pts), (1 - rk (X.step m a j)) = m * ∑ b ∈ X.pts, (1 - rk (X.mark b)) := by
    rw [sum_sub_distrib, Lines.sum_rk_step X _ _ u, Lines.rk_sections X (by gcongr; omega)]; simp
  have := (Integrates.sum (range (m * #X.pts)) fun j => i (X.step m a j)).le ((Integrates.sum X.pts fun b => i (X.mark b)).mul m) fun t => by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, e]; linarith [Lines.sumExcessStep X m (m * #X.pts) u (on t)]
  simp only [sum_neg_distrib, mul_neg, neg_le_neg_iff] at this
  refine le_trans ?_ this
  rw [mul_assoc, ← nsmul_eq_mul _ v]; gcongr
  exact (card_nsmul_le_sum _ _ _ fun b k => h b (mem_marked.1 k)).trans
    (sum_subset (marked_subset X) fun b _ k => by simp [not_not.1 (mt mem_marked.2 k), z]).le

theorem sum_meanOn_le (W : Witness L {𝓜.site}ᶜ c ε B s) (u : X.mark a = ⊤) (h : ∀ b, X.mark b ≠ ⊤ → rk (X.mark b) = s) {D}
    (l : D ≤ m * #(marked X).pts) : ∑ j ∈ range (m * #X.pts), (W.Q.meanOn (X.step m a j) + W.R.meanOn (X.step m a j)) ≤
      m * #(marked X).pts * W.Φ + ε * (rk (X.sections m D) - D * (s - c)) := by
  have e : ∑ b ∈ X.pts, (1 - rk (X.mark b)) = ∑ _ ∈ (marked X).pts, (1 - s) := (sum_subset_zero_on_sdiff (marked_subset X)
    (fun b k => by simp [not_not.1 (mt mem_marked.2 (mem_sdiff.1 k).2)]) fun b k => by rw [h b (mem_marked.1 k)]).symm
  rw [← sum_subset (range_mono (Nat.mul_le_mul_left m (card_le_card (marked_subset X)))) fun j _ k => by
    simp [Lines.step_eq_top X (D := j) (m := m) u (by simpa [card_marked] using k), W.mean_Q, W.mean_R]]
  refine (sum_le_sum (g := fun j => W.Φ + W.t * (rk (X.step m a j) - s) + if j ∈ range D then ε * (rk (X.step m a j) - (s - c)) else 0)
    fun j _ => by split; exacts [W.strict _, by simpa using W.tangent _]).trans ?_
  rw [sum_add_distrib, sum_add_distrib, sum_ite_mem, inter_eq_right.2 (range_mono l), ← mul_sum, ← mul_sum, sum_sub_distrib, sum_sub_distrib,
    Lines.sum_rk_step X _ _ u, Lines.sum_rk_step X _ _ u, Lines.rk_sections X (by rw [card_marked]), e]
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_mul]; linarith

theorem abs_sum_value {f : L.Sub Unit → ℝ} {Λ : ℝ} (p : 0 ≤ Λ) (h : ∀ V W, f V ≤ f W + δ + Λ * dist V W) (u : a ∈ X.unmarkedPoints) (pm : 0 < m) :
    |(∑ j ∈ range (m * #X.pts), f (X.step m a j)) / (m * #X.pts) - 𝔼 i ∈ range m, f (X.value m a i)| ≤ δ + Λ / m := by
  have pn := card_pos.2 ⟨a, X.unmarkedPoints_subset u⟩
  have key k : |∑ j ∈ range (k * #X.pts), f (X.step m a j) - #X.pts * ∑ i ∈ range k, f (X.value m a i)| ≤
      #X.pts * (k * δ + Λ * rk (X.value m a k)) := by
    induction k with
    | zero => simpa using mul_nonneg (Nat.cast_nonneg _) (mul_nonneg p (rk_nonneg _))
    | succ k ih =>
      have := (abs_sum_le_sum_abs (fun j => f (X.step m a (k * #X.pts + j)) - f (X.value m a k)) (range #X.pts)).trans
        (sum_le_card_nsmul _ _ (δ + Λ * (rk (X.value m a (k + 1)) - rk (X.value m a k))) fun j l => by
          have d : Λ * dist (X.value m a k) (X.step m a (k * #X.pts + j)) ≤ Λ * (rk (X.value m a (k + 1)) - rk (X.value m a k)) := by
            rw [dist_of_le (a := X.value m a k) (Lines.step_mono X m a (by simp))]; gcongr
            exact Lines.step_mono X m a (by linarith [mem_range.1 l])
          rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
          exact ⟨(h _ (X.value m a k)).trans (by rw [dist_comm]; linarith), (h _ (X.step m a (k * #X.pts + j))).trans (by linarith)⟩)
      rw [Nat.succ_mul, sum_range_add, sum_range_succ]
      simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at this
      convert (abs_add_le ..).trans (add_le_add ih this) using 1 <;> push_cast <;> ring_nf
  have : |_| ≤ #X.pts * (m * δ + Λ * 1) := (key m).trans (by gcongr; exact rk_le_one _)
  rw [expect_eq_sum_div_card, card_range, div_sub' (by positivity), abs_div, abs_of_pos (a := (m * _ : ℝ)) (by positivity), div_le_iff₀ (by positivity)]
  convert this using 1 <;> field_simp

theorem separate (W : Witness L {𝓜.site}ᶜ c ε B s) (pε : 0 < ε) (pδ : 0 < δ) (pm : 0 < m) (big : B / δ / m ≤ δ)
    (u : a ∈ X.unmarkedPoints) (u' : a ∈ X'.unmarkedPoints) (h : ∀ b, X.mark b ≠ ⊤ → W.Φ - δ ≤ W.Q.meanOn (X.mark b))
    (h' : ∀ b, X'.mark b ≠ ⊤ → -δ ≤ W.R.meanOn (X'.mark b)) (r : ∀ b, X'.mark b ≠ ⊤ → rk (X'.mark b) = s) (short : Short X' m (s - c) γ)
    (near : |part X - part X'| ≤ δ) (gain : 9 * δ ≤ ε * γ * part X') : δ ≤ B / δ * 𝔼 i ∈ range m, dist (X'.value m a i) (X.value m a i) := by
  have cont := meanOn_le_add W.Q W.norm_Q pδ
  have p : 0 ≤ B / δ := div_nonneg ((sq_nonneg _).trans W.norm_Q) pδ.le
  have e (X : Line 𝓜) (v : ℝ) : m * #(marked X).pts * v / (m * #X.pts) = part X * v := by rw [part]; field_simp
  have le (X : Line 𝓜) : part X * δ ≤ δ :=
    mul_le_of_le_one_left pδ.le (div_le_one_of_le₀ (mod_cast card_le_card (marked_subset X)) (by positivity))
  have low := div_le_div_of_nonneg_right (le_sum_meanOn W.on_Q W.mean_Q (X.mem_unmarkedPoints.1 u).2 m h) (c := (m * #X.pts : ℝ)) (by positivity)
  have high : (∑ j ∈ range (m * #X'.pts), W.Q.meanOn (X'.step m a j)) / (m * #X'.pts) ≤ part X' * (W.Φ + δ - ε * γ) := by
    obtain ⟨D, l, k⟩ := short
    have := sum_meanOn_le W (X'.mem_unmarkedPoints.1 u').2 r l
    rw [sum_add_distrib] at this; rw [← e]; gcongr
    linarith [le_sum_meanOn W.on_R W.mean_R (X'.mem_unmarkedPoints.1 u').2 m h', mul_le_mul_of_nonneg_left k pε.le]
  have d := expect_le_expect (s := range m) fun i _ => cont (X.value m a i) (X'.value m a i)
  simp only [expect_add_distrib, expect_const (nonempty_range_iff.2 pm.ne'), ← mul_expect, dist_comm (X.value m a _)] at d
  have : |(part X - part X') * W.Φ| ≤ δ * 1 := by rw [abs_mul]; gcongr; exact W.abs_le
  linarith [(abs_le.1 (abs_sum_value p cont u pm)).2, (abs_le.1 (abs_sum_value p cont u' pm)).1, (abs_le.1 this).1, le X, le X', e X (W.Φ - δ)]

end GaussianFoundations.Theta.Marks

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.FreeMerging
import GaussianModel.Foundations.CostComplexityMeasures.ApproximateSpans.BohrTransference

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Finset Real

lemma exists_digits (D : ℕ) : ∃ c : Fin (D + 1) → ℤ, ∀ z : ℤ, -2 ^ D ≤ z ∧ z < 2 ^ D →
    ∃ β : Fin (D + 1) → Bool, z = ∑ i, c i * ind (β i) := by
  induction D with
  | zero => exact ⟨fun _ => -1, fun z h => ⟨fun _ => z = -1, by simp [ind_eq]; grind⟩⟩
  | succ D ih =>
    obtain ⟨c, ih⟩ := ih
    refine ⟨Fin.cons 1 fun i => 2 * c i, fun z h => ?_⟩
    obtain ⟨β, e⟩ := ih (z / 2) (by omega)
    refine ⟨Fin.cons (decide (z % 2 = 1)) β, ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc, ← mul_sum, ← e]
    simp [ind_eq]; grind

lemma Cyc.squares {n p q s s' D : ℕ} {N : ℝ} {f : (Fin 4 → Fin n) → ℤ}
    (h : Cyc (Fin p) (Fin q) (Fin s) (Fin s') N fun a b c d => f ![a, b, c, d]) (hN : N < 2 ^ D) (H : ℝ) :
    Spans H ((D + 1) ^ 4) (Seed.IsSquare s q s' p 1 1) f := by
  classical
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  obtain ⟨c, hc⟩ := exists_digits D
  have (z : ℤ) (h : |(z : ℝ)| ≤ N) := hc z (by
    have : |z| < 2 ^ D := by exact_mod_cast h.trans_lt hN
    exact ⟨(abs_lt.1 this).1.le, (abs_lt.1 this).2⟩)
  choose! β hβ using this
  let m (x : Fin 4 → Fin n) (w : Fin s × Fin q × Fin s' × Fin p) : Fin 4 → ℤ :=
    ![m₀ (x 0) (w.2.2.2, w.1), m₁ (x 1) (w.2.1, w.1), m₂ (x 2) (w.2.1, w.2.2.1), m₃ (x 3) (w.2.2.2, w.2.2.1)]
  let G (t : Fin 4 → Fin (D + 1)) (x : Fin 4 → Fin n) : ℤ := ∑ w, ind (∀ i, β (m x w i) (t i))
  have : f = ∑ t, (∏ i, c (t i)) • G t := by
    ext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, G, mul_sum, ind_forall, ← prod_mul_distrib]
    rw [sum_comm]
    trans ∑ w, ∏ i, m x w i
    · rw [show f x = f ![x 0, x 1, x 2, x 3] from congrArg f (FinVec.etaExpand_eq x).symm]
      refine (e _ _ _ _).trans ?_
      simp only [mul_sum, ← Fintype.sum_prod_type']
      exact Fintype.sum_equiv ⟨fun w => (w.2.1, w.2.2.1, w.2.2.2, w.1), fun w => (w.2.2.2, w.1, w.2.1, w.2.2.1),
        fun _ => rfl, fun _ => rfl⟩ _ _ fun w => by simp [m, Fin.prod_univ_four, mul_assoc]
    refine sum_congr rfl fun w _ => ?_
    rw [← Fintype.prod_sum fun i t => c t * ind (β (m x w i) t)]
    refine prod_congr rfl fun i _ => hβ _ ?_
    fin_cases i
    exacts [h₀ .., h₁ .., h₂ .., h₃ ..]
  refine ⟨univ.image G, (Nat.cast_le.2 card_image_le).trans (by simp), forall_mem_image.2 fun t _ => ?_,
    fun ℓ _ h => ?_⟩
  · refine ⟨fun x l i _ => β (m₀ x (l, i)) (t 0), fun x i j _ => β (m₁ x (j, i)) (t 1),
      fun x j k _ => β (m₂ x (j, k)) (t 2), fun x k l _ => β (m₃ x (l, k)) (t 3), fun x => ?_⟩
    simp only [G, Fintype.sum_prod_type, Fin.sum_univ_one, ind_eq]
    congr! 5
    simp [m, Fin.forall_fin_succ]
  · rw [this, dotProduct_sum]
    exact sum_eq_zero fun t ht => by rw [dotProduct_smul, h _ (mem_image_of_mem _ ht), smul_zero]

/-- `∃ u v : ℕ, From R (cyc u u v v) ∧ u + v ≤ x`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.thin`, `Cost.MonotoneAdditiveFunctionalsPrice.not_affords`. -/
def Thin (R : Stock (Fin 4)) (x : ℝ) : Prop := ∃ u v : ℕ, From R (cyc u u v v) ∧ u + v ≤ x

lemma thin : Tariff Thin := ⟨⟨0, 0, rules.one _, by simp⟩,
  fun ⟨_, _, h, e⟩ ⟨_, _, k, f⟩ => ⟨_, _, cyc_mul .. ▸ h.mul k, by push_cast; linarith⟩,
  fun ⟨_, _, h, e⟩ k => ⟨_, _, h, e.trans k⟩, fun R => let ⟨_, h⟩ := from_cyc R; ⟨_, _, _, h, le_rfl⟩⟩

lemma isThin {k u v : ℕ} {δ : ℝ} {F} (h : Seed.IsSquare (2 ^ v) (2 ^ u) (2 ^ v) (2 ^ u) 1 1 F) (hδ : 0 ≤ δ)
    (hk : 0 < k) (e : u + v ≤ (1 + δ) * k) : Seed.IsThin δ k F := by
  have k0 : (0 : ℝ) < k := by positivity
  have d0 : 0 ≤ δ * k := by positivity
  have u0 := u.cast_nonneg (α := ℝ)
  have key {n : ℕ} {y : ℝ} (h : n ≤ y) : ((2 ^ n : ℕ) : ℝ) ≤ 2 ^ y := by
    simpa using rpow_le_rpow_of_exponent_le one_le_two h
  refine ⟨min (k : ℝ) v / k, _, _, _, _, _, _, by positivity, (div_le_one k0).2 (min_le_left _ _), h, key ?_,
    key ?_, key ?_, key ?_, key (n := 0) (by simpa), key (n := 0) (by simpa)⟩ <;>
  simp only [add_mul, sub_mul, div_mul_cancel₀ _ k0.ne'] <;>
  rcases min_cases (k : ℝ) v with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

theorem not_affords (h : Seed.Claim) : ∃ γ > 0, ¬ Affords Builds Thin (bitWire 0 2 * bitWire 1 3) (1 + γ) := by
  by_contra! k
  refine h fun δ hδ C => ?_
  obtain ⟨m, hm, h⟩ := k _ (half_pos hδ)
  obtain ⟨𝓕, h1, -, b, hb, h⟩ := h.cut (𝓖 := {R | ∃ u v : ℕ, R = cyc u u v v ∧ u + v ≤ m * (1 + δ / 2)})
    fun R ⟨u, v, h, e⟩ => h.trans (rules.refl ⟨u, v, rfl, e⟩)
  obtain ⟨D, hD⟩ := pow_unbounded_of_one_lt b one_lt_two
  have hM : (1 : ℝ) < 2 ^ (δ / 4) := one_lt_rpow one_lt_two (by positivity)
  have hj := (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hm.ne')
  have hE : (1 : ℝ) ≤ max 16 (2 ^ C) := le_max_of_le_left (by norm_num)
  filter_upwards [hj.eventually (h ((max 16 (2 ^ C) * (3 * max 16 (2 ^ C)) ^ 7) ^ m) _ hM),
    hj.eventually (((tendsto_pow_const_div_const_pow_of_one_lt 4 hM).const_mul
      ((D + 1 : ℝ) ^ 4)).eventually_le_const (u := 1) (by simp)),
    eventually_gt_atTop 0, ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hδ)).eventually_ge_atTop
      (m * (1 + δ / 2))] with k h hp hk hk'
  have j1 : k ≤ m * (k / m + 1) := (Nat.lt_mul_div_succ k hm).le
  have j2 : m * (k / m + 1) ≤ k + m := Nat.add_le_add_right (Nat.mul_div_le k m) m
  have j3 : k / m + 1 ≤ 2 * k := by have := Nat.div_le_self k m; omega
  have j0 : 1 ≤ k / m + 1 := by simp
  simp only [Function.comp] at h hp
  generalize k / m + 1 = j at h hp j0 j1 j2 j3
  let T : Rel (Fin 4) := ⟨Fin (2 ^ k), fun x => x 0 = x 2 ∧ x 1 = x 3, ⟨0, rfl, rfl⟩⟩
  have hT : T.st ≤ ((bitWire 0 2 * bitWire 1 3) ^ m) ^ j := by
    rw [← pow_mul]
    refine le_trans (st_le (R := (Rel.equalityWire 0 2 (Fin (2 ^ k))).mul (.equalityWire 1 3 (Fin (2 ^ k))))
      (fun _ x => (x, x)) fun _ => Iff.rfl) (le_trans ?_ (Stock.pow_le _ j1))
    rw [← st_mul, mul_pow]
    gcongr <;> exact link_le_bitWire_pow _ _ _ (by simp)
  obtain ⟨F, f1, f2, f3⟩ := Spans.trans (I := Fin 4 → Fin (2 ^ k)) (𝒩' := Seed.IsThin δ k)
    (M' := ((D * j : ℕ) + 1) ^ 4) (h T hT) (by
      rintro f ⟨R, ⟨t, ht, e⟩, hR⟩
      obtain ⟨u, v, rfl, huv⟩ := h1 ht
      simp only [cyc_pow] at e
      refine ((hR.right (e.ge.trans (cyc_le _ _ _ _))).cyc.squares (D := D * j) ?_ _).mono le_rfl le_rfl
        fun F h => isThin h hδ.le hk ?_
      · rw [pow_mul]; gcongr
      · rify at j2; push_cast
        linear_combination (j : ℝ) * huv + (1 + δ / 2) * j2 + hk') (by positivity)
  refine ⟨F, f1.trans ?_, f2, ?_⟩
  · rw [← mul_div_assoc, div_le_one (by positivity), ← mul_pow] at hp
    grw [show ((D * j : ℕ) + 1 : ℝ) ≤ (D + 1) * j by rify at j0; push_cast; linarith, hp,
      ← pow_add, pow_le_pow_right₀ hM.le (add_le_add j3 j3)]
    rw [← rpow_mul_natCast zero_le_two]; push_cast; apply le_of_eq; ring_nf
  have hc : (Fintype.card (Fin 4 → Fin (2 ^ k)) : ℝ) ≤ max 16 (2 ^ C) ^ k := by
    grw [← le_max_left]; simp [pow_right_comm _ k]
  have mono : Seed.nearSpan ℚ (max 16 (2 ^ C) ^ k)⁻¹ F ≤ Seed.nearSpan ℚ (2 ^ (-(C * k))) F := by
    refine Submodule.span_mono (Set.image_mono ?_)
    refine fun Z ⟨u, hu, h⟩ => ⟨u, hu, fun i => (h i).trans ?_⟩
    rw [rpow_neg zero_le_two, rpow_mul_natCast zero_le_two]; gcongr; exact le_max_right _ _
  refine mono (Dual.Hull.mem_nearSpan (fun ℓ hl e => ?_) (one_le_pow₀ hE) hc)
  have := f3 ℓ ((mass_le hl).trans ?_) e
  · simp only [Seed.ofInt_apply, Seed.crossing, ← ind_eq]; exact_mod_cast this
  rw [← pow_mul _ m]
  refine le_trans ?_ (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hE (one_le_pow₀ (by linarith))) j1)
  rw [mul_pow _ _ k, pow_right_comm _ 7 k, mul_pow _ _ k]
  gcongr
  exact le_self_pow₀ (by norm_num) hk.ne'

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.CycleNetworks
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.Constructions

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Filter Fintype Real

section Grid
variable {P : Type} [Fintype P] [DecidableEq P]

lemma Made.nonempty {b H M : ℝ} {t : Stock P} {𝓡} (h : Made b H M t 𝓡) (hH : 1 ≤ H) : 𝓡.Nonempty := by
  classical
  obtain ⟨T, rfl⟩ := st_surj t
  obtain ⟨F, -, h, k⟩ := h T le_rfl
  obtain ⟨x, hx⟩ := T.ex
  by_contra e
  have : T.val x = 1 := by simp [Rel.val, ind, hx]
  simpa [dotProduct, ind_eq, this] using
    k _ ((mass_ind x).trans_le hH) fun f hf => (e ⟨_, (h f hf).choose_spec.1⟩).elim

lemma IsMonotoneAdditiveFunctionalOfPrice.grid {p : Stock P → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {J : Type} [Fintype J] (w : J → Stock P)
    {t : Stock P} {b D y : ℝ} (hb : 1 ≤ b) (h : ∀ H : ℝ, ∀ M > (1 : ℝ), ∀ᶠ k : ℕ in atTop,
      Made (b ^ k) (H ^ k) (M ^ k) (t ^ k) {r | ∃ h : J → ℕ, (∀ j, h j ≤ D * k) ∧
        ∑ j, h j * p (w j) ≤ y * k ∧ r = ∏ j, w j ^ h j}) : p t ≤ y := by
  classical
  have hw : 0 ≤ ∑ j, p (w j) := Finset.sum_nonneg fun _ _ => hp.nonneg _
  have hy : 0 ≤ y := by
    obtain ⟨k, h, hk⟩ := ((h 1 2 one_lt_two).and (eventually_gt_atTop 0)).exists
    obtain ⟨_, n, -, h, -⟩ := h.nonempty (by simp)
    exact nonneg_of_mul_nonneg_left ((Finset.sum_nonneg fun _ _ =>
      mul_nonneg (by positivity) (hp.nonneg _)).trans h) (by positivity)
  have hs (n : J → ℕ) (s : Finset J) : p (∏ j ∈ s, w j ^ n j) = ∑ j ∈ s, n j * p (w j) := by
    induction s using Finset.induction <;> simp [hp.one, hp.mul, hp.pow, *]
  have key (m : ℕ) (hm : 0 < m) : p (t ^ m) ≤ y * m + ∑ j, p (w j) := by
    refine hp.le (𝓗 := (fun n : J → ℕ => ∏ j, w j ^ n j) '' Set.Iic (fun _ => ⌈D⌉₊ * m + 1) ∩
      {r | p r ≤ y * m + ∑ j, p (w j)}) (by positivity) ?_ fun _ h => h.2
    refine ⟨_, le_rfl, ((Set.finite_Iic _).image _).inter_of_left _, b ^ m, one_le_pow₀ hb, fun H M hM => ?_⟩
    have h1 : 1 < M ^ (m : ℝ)⁻¹ := one_lt_rpow hM (by positivity)
    filter_upwards [(tendsto_id.const_mul_atTop' hm).eventually (h (|H| ^ (m : ℝ)⁻¹) _ h1),
      eventually_gt_atTop 0] with k h hk T hT
    simp only [id, pow_mul, rpow_inv_natCast_pow (by linarith : 0 ≤ M) hm.ne',
      rpow_inv_natCast_pow (abs_nonneg H) hm.ne'] at h
    refine (h.mono le_rfl le_rfl ?_ T hT).mono (abs_pow H k ▸ le_abs_self _) le_rfl fun _ h => h
    rintro _ ⟨n, h1, h2, rfl⟩
    refine ⟨∏ j, w j ^ ((n j / k + 1) * k), ⟨∏ j, w j ^ (n j / k + 1), ⟨⟨_, fun j => ?_, rfl⟩, ?_⟩,
      by simp only [pow_mul, Finset.prod_pow]⟩, ?_⟩
    · refine Nat.succ_le_succ (Nat.div_le_of_le_mul ((Nat.cast_le (α := ℝ)).1 ((h1 j).trans ?_)))
      push_cast; grw [← Nat.le_ceil D]; apply le_of_eq; ring
    · simp only [Set.mem_ofPred_eq, hs, Nat.cast_add, Nat.cast_one, add_mul, one_mul, Finset.sum_add_distrib]
      gcongr
      calc _ ≤ ∑ j, n j / (k : ℝ) * p (w j) := by gcongr; exacts [hp.nonneg _, Nat.cast_div_le]
        _ ≤ _ := by
          simp only [div_mul_eq_mul_div, ← Finset.sum_div]
          rw [div_le_iff₀ (by positivity)]; push_cast at h2; linarith
    · gcongr 1 with j
      exact Stock.pow_le _ (by rw [mul_comm]; exact (Nat.lt_mul_div_succ _ hk).le)
  by_contra! h
  obtain ⟨m, hm⟩ := exists_lt_nsmul (sub_pos.2 h) (∑ j, p (w j))
  have := key (m + 1) m.succ_pos
  rw [hp.pow] at this; rw [nsmul_eq_mul] at hm; push_cast at this; linarith

end Grid

section Near
variable {α β : Type} [Fintype α] [Fintype β] {H M : ℝ} {T : Matrix α β ℤ}

lemma spans_of_near {F} (h : Near H F T) (hF : F.card ≤ M) :
    Spans H M (fun f : α × β → ℤ => Matrix.of (fun a b => f (a, b)) ∈ F) fun x => T x.1 x.2 := by
  classical
  refine ⟨F.image fun (f : Matrix α β ℤ) (x : α × β) => f x.1 x.2, le_trans (by exact_mod_cast Finset.card_image_le) hF,
    Finset.forall_mem_image.2 fun _ h => h, fun ℓ hl k => ?_⟩
  simpa [pair, dotProduct, sum_prod_type] using h (.of fun a b => ℓ (a, b))
    (fun _ _ => (abs_le_mass ℓ _).trans hl) (by simpa [pair, dotProduct, sum_prod_type] using k)

lemma near_of_spans {𝒩 : Matrix α β ℤ → Prop}
    (h : Spans (card (α × β) * H) M (fun f : α × β → ℤ => 𝒩 (.of fun a b => f (a, b))) fun x => T x.1 x.2) :
    ∃ F, Near H F T ∧ F.card ≤ M ∧ ∀ f ∈ F, 𝒩 f := by
  classical
  obtain ⟨F, hF, h, k⟩ := h
  refine ⟨F.image fun f => .of fun a b => f (a, b), fun ℓ hl e => ?_,
    le_trans (by exact_mod_cast Finset.card_image_le) hF, Finset.forall_mem_image.2 h⟩
  simpa [pair, dotProduct, sum_prod_type] using k (fun x => ℓ x.1 x.2) (mass_le fun _ => hl _ _)
    (by simpa [pair, dotProduct, sum_prod_type] using e)

end Near

variable {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A] [Nonempty B]
  [Nonempty C] [Nonempty D] {r : D × C → A × B → Prop}

/-- Construction for functional comparison used in `Cost.MonotoneAdditiveFunctionalsPrice.IsMonotoneAdditiveFunctionalOfPrice.quad_le_log_bound`, `Cost.MonotoneAdditiveFunctionalsPrice.exists_spare`. -/
abbrev quad (r : D × C → A × B → Prop) (h : ∃ i j, r i j) : Rel (Fin 4) :=
  ⟨A × B × C × D, lift r, let ⟨i, j, h⟩ := h; ⟨fun _ => (j.1, j.2, i.2, i.1), h⟩⟩

lemma exists_spare {T : Arr A B D C ℤ} (hT : ∀ i j, T i j = ind (r i j)) (h : ∃ i j, r i j) (k n : ℕ)
    [NeZero n] : ∃ r' h', (∀ i j, spare n (power k T) i j = ind (r' i j)) ∧
      (quad r' h').st = link 0 3 (Fin n) * link 1 2 (Fin n) * (quad r h).st ^ k := by
  refine ⟨fun i j => (j.1.2 = i.1.2 ∧ j.2.2 = i.2.2) ∧ ∀ t, r (i.1.1 t, i.2.1 t) (j.1.1 t, j.2.1 t), ?_,
    fun i j => ?_, ?_⟩
  · obtain ⟨i, j, h⟩ := h
    exact ⟨((fun _ => i.1, 0), fun _ => i.2, 0), ((fun _ => j.1, 0), fun _ => j.2, 0), ⟨rfl, rfl⟩, fun _ => h⟩
  · rw [ind_and, ind_forall, mul_comm, ind_eq]
    simp [spare, tens, power, hT, Matrix.one_apply, eq_comm]
  · simp only [link, st_pow, st_mul]
    exact le_antisymm
      (st_le (fun p x => ((if p = 0 then x.1.2 else x.2.2.2.2, if p = 1 then x.2.1.2 else x.2.2.1.2),
        fun t => (x.1.1 t, x.2.1.1 t, x.2.2.1.1 t, x.2.2.2.1 t))) fun _ => Iff.rfl)
      (st_le (fun _ x => ((fun t => (x.2 t).1, x.1.1), (fun t => (x.2 t).2.1, x.1.2),
        (fun t => (x.2 t).2.2.1, x.1.2), (fun t => (x.2 t).2.2.2, x.1.1))) fun _ => Iff.rfl)

theorem IsMonotoneAdditiveFunctionalOfPrice.quad_le_log_bound {p : Stock (Fin 4) → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {T : Arr A B D C ℤ} {ρ ρ' x ℓ u v : ℝ}
    (h : IsBuiltFromBoundedLadders ρ ρ' x T) (hT : ∀ i j, T i j = ind (r i j)) (hr : ∃ i j, r i j) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ')
    (hl : 0 ≤ ℓ) (hu : 0 ≤ u) (hv : 0 ≤ v) (eu : p (bitWire 0 3) = ℓ + u) (ev : p (bitWire 1 2) = ℓ + v)
    (hs : p (bitWire 0 1) + u + v ≤ ℓ * ρ) (hs' : p (bitWire 3 2) ≤ ℓ * ρ') :
    p (quad r hr).st ≤ ℓ * (x / log 2) + u * lg A + v * lg B := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hδε⟩ := exists_pos_mul_lt (half_pos hε) ℓ
  obtain ⟨c, h⟩ := h
  obtain ⟨d, hd⟩ := exists_nat_ge (c / log 2)
  suffices p (cyc d d 0 0 * (quad r hr).st) ≤
      ℓ * (x / log 2) + u * lg A + v * lg B + ε + d * (2 * ℓ + u + v) by
    simp only [cyc, hp.mul, hp.pow, eu, ev, Nat.cast_zero] at this; linarith
  refine hp.grid ![bitWire 0 3, bitWire 1 2, bitWire 0 1, bitWire 3 2] (b := exp |c| ^ 27) (D := 5 * d + 4)
    (one_le_pow₀ (one_le_exp (abs_nonneg c))) fun H M hM => ?_
  filter_upwards [h |H| (min (log M) (δ * log 2)) (lt_min (log_pos hM) (by positivity)),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1,
    ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (half_pos hε)).eventually_ge_atTop
      (ℓ * (4 + ρ + ρ') + 2 * u + 2 * v)] with k ⟨n, hn, hnc, F, hF, hc, hN⟩ hk hk'
  have := NeZero.of_pos hn
  have n0 : (0 : ℝ) < n := by positivity
  obtain ⟨r', h', e, e'⟩ := exists_spare hT hr k n
  have hck : logb 2 (exp (c * k)) ≤ d * k := by rw [logb, log_exp, mul_div_right_comm]; gcongr
  obtain ⟨l, l0, l1, l3⟩ : ∃ l : ℕ, 2 ^ l ≤ n ∧ l ≤ logb 2 n ∧ logb 2 n < l + 1 := by
    have h4 := Nat.lt_floor_add_one (logb (2 : ℕ) n)
    rw [natFloor_logb_natCast] at h4
    exact ⟨_, Nat.pow_log_le_self 2 hn.ne', natLog_le_logb n 2, h4⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (show l ≤ d * k by
    exact_mod_cast l1.trans ((logb_le_logb_of_le one_lt_two n0 hnc).trans hck))
  have hm' : (d * k : ℝ) = m + l := by exact_mod_cast hm
  have hlg (X : Type) [Fintype X] [Nonempty X] : lg ((Fin k → X) × Fin n) = k * lg X + logb 2 n := by
    simp [lg, logb_mul, hn.ne', logb_pow]
  generalize h𝓖 : {r | ∃ h : Fin 4 → ℕ, (∀ j, (h j : ℝ) ≤ (5 * d + 4) * k) ∧ _} = 𝓖
  suffices Spans (H ^ k) (M ^ k) (IsNetworkOn (exp (c * k) ^ 27) {R | ∃ g ∈ 𝓖, cyc m m 0 0 * R ≤ g}) (quad r' h').val by
    refine ((this.made (by positivity)).mul (by positivity) (cyc m m 0 0)).mono ?_ ?_
      (by rintro _ ⟨R, h, rfl⟩; exact h)
    · rw [pow_right_comm, ← exp_nat_mul |c|, mul_comm]; gcongr; exact le_abs_self c
    · rw [e', mul_pow, ← mul_assoc, cyc_pow, hm, zero_mul, show cyc (m + l) (m + l) 0 0 = _ from
        (cyc_mul m m 0 0 l l 0 0).symm]
      gcongr
      simp only [cyc, pow_zero, mul_one]
      gcongr <;> exact bitWire_pow_le_link _ _ _ (by simpa)
  rw [show (quad r' h').val = lift (spare n (power k T)) from funext fun _ => (e _ _).symm]
  refine (((spans_of_near hF hc).mono ?_ ?_ fun _ h => h).pull (lift Prod.mk) fun f hf => ?_)
  · rw [mul_comm, exp_nat_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_pow]; gcongr; linarith [add_one_le_exp |H|]
  · grw [min_le_left]; rw [mul_comm, exp_nat_mul, exp_log (by linarith)]
  obtain ⟨a, b, s, s', R, h1, h2, h3, h4, h5, h6⟩ := res_of_net (hN _ hf) hρ hρ'
  refine ⟨R, ⟨cyc m m 0 0 * cyc a b s s', ?_, by gcongr⟩, h2⟩
  subst h𝓖
  have a0 := a.cast_nonneg (α := ℝ); have b0 := b.cast_nonneg (α := ℝ); have l4 := l.cast_nonneg (α := ℝ)
  have s0 := s.cast_nonneg (α := ℝ); have s0' := s'.cast_nonneg (α := ℝ)
  refine ⟨![m + a, m + b, s, s'], fun j => ?_, ?_, by rw [cyc_mul]; simp [cyc, Fin.prod_univ_four, mul_assoc]⟩
  · fin_cases j <;> simp <;> linarith
  simp only [Fin.sum_univ_four, Matrix.cons_val, eu, ev, Nat.cast_add]
  rw [hlg] at h4 h5
  grw [min_le_right] at h6
  rw [show (x * k + 2 * log n + δ * log 2 * k) / log 2 = x / log 2 * k + 2 * logb 2 n + δ * k by
    unfold logb; field_simp] at h6
  have h7 : m + logb 2 n ≤ d * k + 1 := by linarith
  linear_combination ℓ * h6 + u * h4 + v * h5 + (s : ℝ) * hs + (s' : ℝ) * hs' + (2 * ℓ + u + v) * h7 + hk' +
    (k : ℝ) * hδε.le

theorem isBuiltFromBoundedLadders_of_builds {T : Arr A B D C ℤ} {ρ x : ℝ} (hT : ∀ i j, T i j = ind (r i j))
    (hr : ∃ i j, r i j) {m l : ℕ} (hm : 0 < m) (h : Builds (cyc l l 0 0 * (quad r hr).st ^ m)
      {R | ∃ a b s s' : ℕ, R = cyc a b s s' ∧ a + b + ρ * s + ρ * s' ≤ m * x + 2 * l}) :
    IsBuiltFromBoundedLadders ρ ρ (x * log 2) T := by
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨F, h1, h2, b, hb, h⟩ := h
  choose! a₁ a₂ a₃ a₄ e₁ e₂ using h1
  obtain ⟨d, hd⟩ := (h2.image fun R => a₁ (a := R) + a₂ (a := R) + a₃ (a := R) + a₄ (a := R)).bddAbove
  refine ⟨2 * (b + 2 ^ d + 2 ^ l), fun c δ hδ => ?_⟩
  filter_upwards [((tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop hm.ne')).eventually
    (h ((card A * card B * card C * card D * exp |c|) ^ m * (2 ^ l) ^ 4) (exp (δ / 2)) (by simpa)),
    eventually_gt_atTop 0, ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hδ).eventually_ge_atTop
      (m * |x| * log 2)] with k h hk hk'
  have j1 : k ≤ m * (k / m + 1) := (Nat.lt_mul_div_succ k hm).le
  have j2 : m * (k / m + 1) ≤ k + m := Nat.add_le_add_right (Nat.mul_div_le k m) m
  have j3 : k / m + 1 ≤ 2 * k := by have := Nat.div_le_self k m; omega
  simp only [Function.comp] at h
  generalize k / m + 1 = j at h j1 j2 j3
  have hexp {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ b + 2 ^ d + 2 ^ l) : y ^ j ≤ exp (2 * (b + 2 ^ d + 2 ^ l) * k) := by
    rw [show 2 * (b + 2 ^ d + 2 ^ l) * k = (2 * k : ℕ) * (b + 2 ^ d + 2 ^ l) by push_cast; ring, exp_nat_mul]
    exact (pow_le_pow_left₀ h0 (by linarith [add_one_le_exp (b + 2 ^ d + 2 ^ l)]) j).trans
      (pow_le_pow_right₀ (one_le_exp (h0.trans hy)) j3)
  have d0 : (0 : ℝ) < 2 ^ d := by positivity
  have l0 : (0 : ℝ) < 2 ^ l := by positivity
  obtain ⟨r', h', e, e'⟩ := exists_spare hT hr k (2 ^ (l * j))
  refine ⟨2 ^ (l * j), by positivity, by push_cast; rw [pow_mul]; exact hexp l0.le (by linarith), near_of_spans ?_⟩
  have := h (quad r' h') (by
    rw [e', mul_pow, cyc_pow, ← pow_mul]
    refine mul_le_mul' ?_ (Stock.pow_le _ j1)
    simp only [cyc, zero_mul, pow_zero, mul_one]
    gcongr <;> exact link_le_bitWire_pow _ _ _ (by simp))
  obtain ⟨z⟩ := (quad r' h').inh
  simp only [e]
  refine (this.mono ?_ ?_ fun _ h => h).pull (J := (_ × _) × _ × _)
    (fun x => ![(x.2.1, z.2), (z.1, x.2.2, z.2.2), (z.1, z.2.1, x.1.2, z.2.2.2), (z.1, z.2.1, z.2.2.1, x.1.1)]) ?_
  · calc _ ≤ (card A * card B * card C * card D * exp |c|) ^ k * ((2 ^ l) ^ 4) ^ j := by
          grw [show exp (c * k) ≤ exp |c| ^ k by rw [← exp_nat_mul, mul_comm]; gcongr; exact le_abs_self c]
          simp only [card_prod, card_fun, Fintype.card_fin]; push_cast; apply le_of_eq; ring
      _ ≤ _ := by
        rw [mul_pow _ _ j, ← pow_mul _ m]; gcongr
        exact one_le_mul_of_one_le_of_one_le (by norm_cast; exact Nat.succ_le_of_lt (by positivity))
          (one_le_exp (abs_nonneg c))
  · rw [← exp_nat_mul]; grw [j3]; push_cast; apply le_of_eq; ring_nf
  rintro f ⟨R, ⟨t, ht, et⟩, hR⟩
  dsimp only at et
  rw [e₁ ht, cyc_pow] at et
  refine ⟨_, _, _, _, by positivity, by positivity, by positivity, by positivity, ?_,
    ((hR.right (et.ge.trans (cyc_le _ _ _ _))).mono (hexp (by linarith) (by linarith))).cyc.ladder
      (fun a => (a, z.2)) (fun a => (z.1, a, z.2.2)) (fun a => (z.1, z.2.1, a, z.2.2.2))
      (fun a => (z.1, z.2.1, z.2.2.1, a)), ?_⟩
  · push_cast
    simp only [← pow_add, ← add_mul]
    rw [pow_mul]
    exact hexp (by positivity) ((pow_le_pow_right₀ one_le_two (hd ⟨t, ht, rfl⟩)).trans (by linarith))
  · have : (m * j - k : ℝ) * x ≤ m * |x| := by
      rify at j1 j2
      nlinarith only [j1, j2, le_abs_self x, abs_nonneg x]
    simp only [Nat.cast_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat]
    linear_combination (j * log 2) * e₂ ht + hk' + log 2 * this

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

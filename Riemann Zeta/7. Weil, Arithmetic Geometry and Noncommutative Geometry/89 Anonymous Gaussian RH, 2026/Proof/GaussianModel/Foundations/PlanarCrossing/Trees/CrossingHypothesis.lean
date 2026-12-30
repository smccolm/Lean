-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Trees.NetworksOnWirings
import GaussianModel.Foundations.PlanarCrossing.ApproximateSpans

open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Trees

/-- Construction for crossing hypothesis used in `Seed.Trees.few_wired_cycle_of_isSquare`, `Seed.Trees.thin`. -/
def cycle (u v : ℕ) : Multiset (Sym2 (Fin 4)) :=
  .replicate u s(0, 1) + .replicate u s(2, 3) + (.replicate v s(1, 2) + .replicate v s(0, 3))

/-- `{F | ∃ u v, u + v = k ∧ IsNetworkOnWiring 0 (cycle u v) F}`, as used in `Seed.Trees.few_thin_of_isThin`, `Seed.Trees.CrossingIsThinCycleCombination`. -/
def thin (k : ℕ) : Set ((Fin 4 → Fin (2 ^ k)) → ℤ) := {F | ∃ u v, u + v = k ∧ IsNetworkOnWiring 0 (cycle u v) F}

lemma few_wired_cycle_of_isSquare {N ab bc cd da ac bd u v R : ℕ} {F : (Fin 4 → Fin N) → ℤ} (h : IsSquare ab bc cd da ac bd F)
    (h0 : ab ≤ R * 2 ^ u) (h1 : bc ≤ R * 2 ^ v) (h2 : cd ≤ R * 2 ^ u) (h3 : da ≤ R * 2 ^ v) (h4 : ac ≤ R)
    (h5 : bd ≤ R) : IsSumOfAtMost {G | IsNetworkOnWiring 0 (cycle u v) G} (R ^ 6) F := by
  classical
  obtain ⟨A, B, C, D, hF⟩ := h
  have emb {a u : ℕ} (h : a ≤ R * 2 ^ u) : Nonempty (Fin a ↪ Fin R × (Fin u → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  obtain ⟨e0⟩ := emb h0
  obtain ⟨e1⟩ := emb h1
  obtain ⟨e2⟩ := emb h2
  obtain ⟨e3⟩ := emb h3
  have e4 := Fin.castLEEmb h4
  have e5 := Fin.castLEEmb h5
  let I := (Fin u ⊕ Fin u) ⊕ (Fin v ⊕ Fin v)
  let test (ρ : Fin 6 → Fin R) (c : Fin 4) (x : Fin N) (z : I → Bool) : Prop :=
    let w0 := (ρ 0, fun i => z (.inl (.inl i)))
    let w1 := (ρ 1, fun i => z (.inr (.inl i)))
    let w2 := (ρ 2, fun i => z (.inl (.inr i)))
    let w3 := (ρ 3, fun i => z (.inr (.inr i)))
    ![∃ l i p, e3 l = w3 ∧ e0 i = w0 ∧ e4 p = ρ 4 ∧ A x l i p, ∃ i j q, e0 i = w0 ∧ e1 j = w1 ∧ e5 q = ρ 5 ∧ B x i j q,
      ∃ j k p, e1 j = w1 ∧ e2 k = w2 ∧ e4 p = ρ 4 ∧ C x j k p,
      ∃ k l q, e2 k = w2 ∧ e3 l = w3 ∧ e5 q = ρ 5 ∧ D x k l q] c
  refine .of_sum (f := fun ρ x => Nat.card {z // ∀ c, test ρ c (x c) z}) (fun ρ => ?_) (by simp) ?_
  · refine Tabled.wired (ends := (Sum.elim (Sum.elim (fun _ => s(0, 1)) fun _ => s(2, 3))
      (Sum.elim (fun _ => s(1, 2)) fun _ => s(0, 3)) : I → Sym2 (Fin 4))) (by simp [cycle])
      (tabled_card id (test ρ) fun c x z z' h => ?_)
    fin_cases c <;> simp [I] at h <;> simp [test, h]
  · ext x
    have : F x = Nat.card {w : Fin ab × Fin bc × Fin cd × Fin da × Fin ac × Fin bd //
        A (x 0) w.2.2.2.1 w.1 w.2.2.2.2.1 ∧ B (x 1) w.1 w.2.1 w.2.2.2.2.2 ∧ C (x 2) w.2.1 w.2.2.1 w.2.2.2.2.1 ∧
          D (x 3) w.2.2.1 w.2.2.2.1 w.2.2.2.2.2} := by
      simp only [hF, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, Fintype.sum_prod_type]
      push_cast; rfl
    rw [this, Finset.sum_apply, ← Nat.cast_sum, ← Nat.card_sigma,
      ← Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun ρ z => ∀ c, test ρ c (x c) z)]
    congr 1
    refine Nat.card_eq_of_bijective (fun ⟨(i, j, k, l, p, q), h⟩ =>
      ⟨(![(e0 i).1, (e1 j).1, (e2 k).1, (e3 l).1, e4 p, e5 q],
        Sum.elim (Sum.elim (e0 i).2 (e2 k).2) (Sum.elim (e1 j).2 (e3 l).2)), fun c => by
          fin_cases c
          exacts [⟨l, i, p, rfl, rfl, rfl, h.1⟩, ⟨i, j, q, rfl, rfl, rfl, h.2.1⟩, ⟨j, k, p, rfl, rfl, rfl, h.2.2.1⟩,
            ⟨k, l, q, rfl, rfl, rfl, h.2.2.2⟩]⟩) ⟨?_, ?_⟩
    · rintro ⟨⟨i, j, k, l, p, q⟩, h⟩ ⟨⟨i', j', k', l', p', q'⟩, h'⟩ e
      obtain ⟨e, e'⟩ := Prod.mk.inj (congrArg Subtype.val e)
      replace e' := (Sum.elim_eq_iff.1 e').imp Sum.elim_eq_iff.1 Sum.elim_eq_iff.1
      refine Subtype.ext (Prod.ext (e0.injective (Prod.ext (congrFun e 0) e'.1.1))
        (Prod.ext (e1.injective (Prod.ext (congrFun e 1) e'.2.1)) (Prod.ext (e2.injective (Prod.ext (congrFun e 2) e'.1.2))
        (Prod.ext (e3.injective (Prod.ext (congrFun e 3) e'.2.2))
        (Prod.ext (e4.injective (congrFun e 4)) (e5.injective (congrFun e 5)))))))
    · rintro ⟨⟨ρ, z⟩, h⟩
      obtain ⟨l, i, p, hl, hi, hp, hA⟩ := h 0
      obtain ⟨i', j, q, hi', hj, hq, hB⟩ := h 1
      obtain ⟨j', k, p', hj', hk, hp', hC⟩ := h 2
      obtain ⟨k', l', q', hk', hl', hq', hD⟩ := h 3
      obtain rfl := e0.injective (hi.trans hi'.symm)
      obtain rfl := e1.injective (hj.trans hj'.symm)
      obtain rfl := e2.injective (hk.trans hk'.symm)
      obtain rfl := e3.injective (hl.trans hl'.symm)
      obtain rfl := e4.injective (hp.trans hp'.symm)
      obtain rfl := e5.injective (hq.trans hq'.symm)
      refine ⟨⟨(i, j, k, l, p, q), hA, hB, hC, hD⟩, Subtype.ext (Prod.ext ?_ ?_)⟩
      · funext c; fin_cases c <;> simp [hi, hj, hk, hl, hp, hq]
      · funext c; rcases c with (c | c) | c | c <;> simp [hi, hj, hk, hl]

lemma few_thin_of_isThin {δ : ℝ} {k r : ℕ} {F} (h : IsThin δ k F) (hr : δ * k ≤ r) : IsSumOfAtMost (thin k) ((2 ^ (r + 1)) ^ 6) F := by
  obtain ⟨θ, ab, bc, cd, da, ac, bd, h0, h1, h, hab, hcd, hbc, hda, hac, hbd⟩ := h
  have hu := Nat.floor_le (show 0 ≤ θ * k by positivity)
  have hu' := Nat.lt_floor_add_one (θ * k)
  generalize ⌊θ * k⌋₊ = u at hu hu'
  obtain ⟨v, hv⟩ : ∃ v, u + v = k := Nat.le.dest (by exact_mod_cast hu.trans (mul_le_of_le_one_left k.cast_nonneg h1))
  have hv' : (u + v : ℝ) = k := by exact_mod_cast hv
  have key {a w : ℕ} {y : ℝ} (h : (a : ℝ) ≤ 2 ^ y) (hy : y ≤ r + 1 + w) : a ≤ 2 ^ (r + 1) * 2 ^ w := by
    rw [← pow_add]
    exact_mod_cast h.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hy)
  exact (few_wired_cycle_of_isSquare (u := u) (v := v) h (key hab (by linarith)) (key hbc (by linarith)) (key hcd (by linarith))
    (key hda (by linarith)) (by simpa using key (w := 0) hac (by push_cast; linarith))
    (by simpa using key (w := 0) hbd (by push_cast; linarith))).subset fun G hG => ⟨u, v, hv, hG⟩

/-- Predicate for crossing hypothesis used in `Seed.Trees.uncross`, `Seed.Trees.all_moves`. -/
def CrossingIsThinCycleCombination (k q s : ℕ) : Prop :=
  ∀ μ : ℤ, ∃ R Δ Z, IsSumOfAtMost {G | ∃ c : ℤ, ∃ F ∈ thin k, G = c • F} s R ∧ (∀ ξ, |Δ ξ| ≤ 2 ^ (3 * k)) ∧
    μ • crossing (2 ^ k) = R + Δ + q • Z

theorem uncross (H : CrossingBuilt) (t D : ℕ) :
    ∀ᶠ k in atTop, ∃ s, (s + 2) ^ (t + 1) ≤ 2 ^ k ∧ ∀ q, 0 < q → q ≤ 2 ^ (D * k) → CrossingIsThinCycleCombination k q s := by
  filter_upwards [H (14 * (t + 1) : ℕ)⁻¹ (by positivity) (D + 4), eventually_ge_atTop (28 * (t + 1))]
    with k ⟨𝓕, hc, hthin, hX⟩ hk
  obtain ⟨r, hr, hr'⟩ : ∃ r, k ≤ 14 * (t + 1) * r ∧ (7 * r + 7) * (t + 1) ≤ k :=
    ⟨k / (14 * (t + 1)) + 1, (Nat.lt_mul_div_succ _ (by omega)).le, by nlinarith [Nat.mul_div_le k (14 * (t + 1))]⟩
  replace hr : ((14 * (t + 1) : ℕ) : ℝ)⁻¹ * k ≤ r := by rw [inv_mul_le_iff₀ (by positivity)]; exact_mod_cast hr
  replace hc : 𝓕.card ≤ 2 ^ r := by exact_mod_cast hc.trans (Real.rpow_le_rpow_of_exponent_le one_le_two hr)
  have hs : (𝓕.card * (2 ^ (r + 1)) ^ 6 + 2) ^ (t + 1) ≤ 2 ^ k :=
    calc _ ≤ (2 ^ r * (2 ^ (r + 1)) ^ 6 + 2 ^ (7 * r + 6)) ^ (t + 1) := by
          gcongr; exact Nat.le_self_pow (by omega) 2
      _ = 2 ^ ((7 * r + 7) * (t + 1)) := by rw [pow_mul 2 (7 * r + 7)]; congr 1; ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos hr'
  have hF (F) (h : F ∈ 𝓕) := few_thin_of_isThin (hthin F h) hr
  generalize (2 ^ (r + 1)) ^ 6 = s at hs hF
  refine ⟨_, hs, fun q hq hqD μ => ?_⟩
  obtain ⟨Z, hZ⟩ := rounds_of_mem (by positivity) (ofInt_mem_nearSpan.2 hX) (μ / q)
  obtain ⟨c, hZ⟩ := near_iff.1 hZ
  refine ⟨∑ F ∈ 𝓕, ⌊q * c F⌋ • F, μ • crossing (2 ^ k) - ∑ F ∈ 𝓕, ⌊q * c F⌋ • F - q • Z, Z,
    .sum fun F h => (hF F h).map (zsmulAddGroupHom _) fun G hG => ⟨_, G, hG, rfl⟩, fun ξ => ?_, by abel⟩
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : |q * (μ / q * crossing (2 ^ k) ξ - Z ξ - ∑ F ∈ 𝓕, c F * F ξ)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hq']
    refine (mul_le_mul (show (q : ℝ) ≤ 2 ^ (D * k) by exact_mod_cast hqD) (hZ ξ) (abs_nonneg _) (by positivity)).trans ?_
    rw [Real.rpow_neg zero_le_two, ← mul_assoc, mul_inv_le_iff₀ (by positivity)]
    norm_cast; simp; exact le_of_eq (by ring)
  have h2 : |∑ F ∈ 𝓕, Int.fract (q * c F) * F ξ| ≤ 𝓕.card * (s * 2 ^ (2 * k)) := by
    rw [← nsmul_eq_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ fun F h => ?_)
    rw [abs_mul, Int.abs_fract]
    refine (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans ?_
    have := (hF F h).abs_le (E := 2 ^ (2 * k)) ξ fun G ⟨u, v, e, hG⟩ => (hG.abs_le ξ).trans (by
      simp [cycle]; exact pow_le_pow_right₀ one_le_two (by omega))
    exact_mod_cast this
  have h3 : 1 + 𝓕.card * (s * 2 ^ (2 * k)) ≤ 2 ^ (3 * k) := by
    have := Nat.mul_le_mul_right (2 ^ (2 * k)) ((Nat.le_self_pow (by omega) _).trans hs)
    rw [← pow_add, show k + 2 * k = 3 * k by ring] at this
    nlinarith [Nat.one_le_two_pow (n := 2 * k)]
  have h4 := ((abs_add_le _ _).trans (add_le_add h1 h2)).trans (show _ ≤ (2 : ℝ) ^ (3 * k) by exact_mod_cast h3)
  rw [← Int.cast_le (R := ℝ)]
  push_cast
  convert h4 using 2
  simp only [Int.fract, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp; field_simp; ring

end GaussianFoundations.Seed.Trees

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Trees.PlanarNetworks
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks

open Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Trees

/-- Construction for trees used in `Seed.Trees.neg_mem_terms`, `Seed.Trees.few_terms_onLegs`. -/
def terms (n ℓ K D : ℕ) : Set ({ys // Below (2 ^ n) ℓ ys} → ℤ) :=
  {T | ∃ (neg error : Bool) (ν k : ℕ) (N : _), Plane (2 ^ (40 * n)) k ℓ N ∧
    (if error then k ≤ K ∧ ν ≤ (K + 3) * n else k ≤ ℓ ∧ ν ≤ (K + D) * n) ∧ ∀ ys, T ys = (-1) ^ neg.toNat * 2 ^ ν * N ys.1}

lemma neg_mem_terms {n ℓ K D T} (h : T ∈ terms n ℓ K D) : -T ∈ terms n ℓ K D := by
  obtain ⟨neg, error, ν, k, N, h1, h2, h3⟩ := h
  exact ⟨!neg, error, ν, k, N, h1, h2, fun ys => by cases neg <;> simp [h3]⟩

/-- Construction for trees used in `Seed.Trees.few_terms_onLegs`, `Seed.Trees.Expanded.isSumOfAtMost_terms_smul`. -/
def onLegs (p n ℓ : ℕ) : ((Fin p → ℕ) → ℤ) →+ {ys // Below (2 ^ n) ℓ ys} → ℤ :=
  .mk' (fun T ys => T fun a => ys.1.getD a 0) fun _ _ => rfl

lemma Expanded.isSumOfAtMost_terms_smul {p m₀ m ℓ k s b n K D r : ℕ} {T : (Fin p → ℕ) → ℤ} (h : Expanded m₀ m ℓ k s b T) (h0 : 2 ^ n ≤ m₀)
    (h1 : m₀ ≤ m) (h2 : m ≤ 2 ^ (40 * n)) {c : ℤ} (hc : |c| ≤ (2 ^ r : ℕ)) (error : Bool)
    (hk : if error then k ≤ K ∧ b + r ≤ (K + 3) * n else k ≤ ℓ ∧ b + r ≤ (K + D) * n) :
    IsSumOfAtMost (terms n ℓ K D) (s * (r + 1)) (onLegs p n ℓ (c • T)) := by
  obtain ⟨ι, _, ν, N, rfl, hN, hT⟩ := h
  obtain ⟨neg, a, rfl⟩ : ∃ (neg : Bool) (a : ℕ), c = (-1) ^ neg.toNat * a := by
    obtain ⟨a, h | h⟩ := c.eq_nat_or_neg
    exacts [⟨false, a, by simpa⟩, ⟨true, a, by simpa⟩]
  replace hc : a ≤ 2 ^ r := by rw [abs_mul, abs_neg_one_pow, one_mul, Nat.abs_cast] at hc; exact_mod_cast hc
  convert IsSumOfAtMost.sum (u := univ) (s := 1) (S := terms n ℓ K D) (f := fun (i : ι × Fin (r + 1)) ys =>
    (a.testBit i.2).toNat * ((-1) ^ neg.toNat * 2 ^ (ν i.1 + i.2) * N i.1 ys.1)) (fun i _ => ?_) using 1
  · simp
  · ext ys
    change _ * T _ = _
    conv_lhs => rw [hT _ (ys.2.mono h0), ← sum_digits hc]
    push_cast
    simp only [Finset.sum_apply, Fintype.sum_prod_type, mul_sum, sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · cases a.testBit i.2
    · simp only [Bool.toNat_false, Nat.cast_zero, zero_mul]; exact .zero
    obtain ⟨G, hG, eG⟩ := (hN i.1).2.exists_widen h2
    refine .of_mem ⟨neg, error, ν i.1 + i.2, k, G, hG, ?_, fun ys => by simp [eG _ (ys.2.mono (h0.trans h1))]⟩
    have := (hN i.1).1
    split_ifs at hk ⊢ <;> omega

lemma eventually_poly_le (c e : ℕ) : ∀ᶠ n : ℕ in atTop, (c * n + 1) ^ e ≤ 2 ^ n := by
  filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (2 * e) one_lt_two).eventuallyLE,
    eventually_gt_atTop c] with n h hn
  have : n ^ (2 * e) ≤ 2 ^ n := by simp at h; exact_mod_cast h
  rw [pow_mul] at this
  exact (Nat.pow_le_pow_left (by nlinarith) e).trans this

lemma few_terms_onLegs (Q c : ℕ) : ∃ K, ∀ D, ∀ᶠ n in atTop, ∀ ℓ k, 1 ≤ ℓ → ℓ ≤ Q → k ≤ n →
    ∀ T ∈ pieces (Q + 2) ℕ (c * n) (10 * n) (2 ^ (D * n)) (2 ^ (3 * k)), IsSumOfAtMost (terms n ℓ K D) (2 ^ n) (onLegs _ n ℓ T) := by
  obtain ⟨K, hK, hK'⟩ := exists_ge_ge ((Q + 2) * (c + 40) * (Q + 1)) (4 * (Q + (Q + 2) + 1) * ((Q + 2) * (Q + 2) + 1))
  refine ⟨K, fun D => ?_⟩
  filter_upwards [eventually_poly_le (K + D + 3) (Q + 2 + 1)] with n hn
  rw [pow_succ _ (Q + 2)] at hn
  rintro ℓ k hℓ hQ hk _ ⟨a, W, N, hN, hW, rfl, h⟩
  have h0 : 2 ^ n ≤ 2 ^ (10 * n) := Nat.pow_le_pow_right two_pos (by omega)
  have h4 : (2 ^ (10 * n)) ^ 4 ≤ 2 ^ (40 * n) := le_of_eq (by ring)
  have b1 : (Q + 2) * (c * n + 40 * n) * ℓ ≤ K * n := by grw [← hK, hQ.trans Q.le_succ]; exact le_of_eq (by simp; ring)
  have b2 : (Q + 2) * (c * n + 40 * n) ≤ K * n := (Nat.le_mul_of_pos_right _ hℓ).trans b1
  have b3 : c * n * (Q + 2) ≤ K * n := le_trans (by rw [mul_comm]; gcongr; omega) b2
  have b4 : c * n ≤ K * n := (Nat.le_mul_of_pos_right _ (by omega)).trans b3
  rw [add_mul, add_mul] at hn
  rcases h with ⟨hflat, ha⟩ | ha
  · refine (((hN.isConstraintNetwork_of_network hW).tree hflat Nat.one_le_two_pow h4 hℓ hQ).isSumOfAtMost_terms_smul h0 (Nat.le_mul_self _) ?_ ha false
      (by rw [ite_eq_right (by simp), add_mul K]; omega)).le (le_trans (Nat.mul_le_mul
      (pow_le_pow (by omega) (by omega) (by omega)) (by omega)) hn)
    rw [← pow_add]; exact Nat.pow_le_pow_right two_pos (by omega)
  · exact (((hN.isConstraintNetwork_of_network hW).grid gridClaim Nat.one_le_two_pow hℓ).isSumOfAtMost_terms_smul h0 (Nat.le_self_pow (by omega) _) h4 ha true
      (by rw [ite_eq_left (by simp), add_mul K]; exact ⟨by grw [hQ, hK'], by omega⟩)).le
      (le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)) hn)

lemma few_terms_smul_sub (H : CrossingBuilt) (Q : ℕ) : ∃ K, ∀ D, ∀ᶠ n in atTop, ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F →
    ∃ T, (∀ ys, T ys = (F ys.1 : ℤ)) ∧ IsSumOfAtMost (terms n ℓ K D) (2 ^ (3 * n)) T ∧
      ∀ μ : ℤ, ∃ Y, IsSumOfAtMost (terms n ℓ K D) (2 ^ (3 * n)) (μ • T - (2 ^ (D * n) : ℕ) • Y) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (Q + 2) ^ 2 + 4 := ⟨_, rfl⟩
  have hA0 : 0 < A := by omega
  obtain ⟨t, ht⟩ : ∃ t, t = 40 * A * (Q + 2) ^ 3 := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ := few_terms_onLegs Q (t + 1)
  refine ⟨K, fun D => ?_⟩
  filter_upwards [hK D, (Nat.tendsto_div_const_atTop hA0.ne').eventually
    ((uncross H t (D * (2 * A))).and (eventually_ge_atTop 1))] with n hn ⟨⟨s, hs, hU⟩, hk⟩ ℓ F hℓ hF
  have k1 : n ≤ 2 * A * (n / A) := by nlinarith [Nat.lt_mul_div_succ n hA0]
  have k2 := Nat.mul_div_le n A
  have k3 := Nat.div_le_self n A
  generalize n / A = k at *
  specialize hn ℓ k hℓ (by obtain ⟨_, _, _, h, _⟩ := hF; omega) k3
  obtain ⟨W, T, hT, hW, eT⟩ := isNetworkOnWiring_of_isPatch hF (Nat.le_add_right Q 2)
  refine ⟨onLegs _ n ℓ T, fun ys => eT _ ys.2, (hn T ⟨1, W, T, hT.le (Nat.zero_le _), hW, by simp,
    .inr (by exact_mod_cast Nat.one_le_two_pow)⟩).le (Nat.pow_le_pow_right two_pos (by omega)), fun μ => ?_⟩
  have pot : (W.map len).sum ≤ t * k := by
    refine (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 fun e _ => len_le e)).trans ?_
    rw [Multiset.card_map, smul_eq_mul, ht]
    grw [hW.card_le, k1]
    exact le_of_eq (by ring)
  obtain ⟨R, hR, _, ⟨Y, rfl⟩, e⟩ := (all_moves (B := (t + 1) * n) (hU (2 ^ (D * n)) (by positivity)
    (by rw [mul_assoc]; gcongr)) (by positivity) (t + 1) hT hW (by linarith) (by simpa) μ).strip
  refine ⟨onLegs _ n ℓ Y, ?_⟩
  rw [← map_zsmul, ← map_nsmul, ← map_sub, e, nsmulAddMonoidHom_apply, add_sub_cancel_right]
  refine (hR.bind _ hn).le ?_
  rw [← hA, show 3 * n = n + n + n by ring, pow_add 2, pow_add 2]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hs.trans (Nat.pow_le_pow_right two_pos k3)) (Nat.pow_le_pow_right two_pos k2))

lemma exists_digits_few {M : Type} [AddCommGroup M] {S : Set M} {s L : ℕ} {T : M} (hS : ∀ a ∈ S, -a ∈ S) (hL : L ≠ 0)
    (h1 : IsSumOfAtMost S s T) (h : ∀ μ : ℤ, ∃ Y, IsSumOfAtMost S s (μ • T - (2 ^ L : ℕ) • Y)) :
    ∃ Z : Fin L → M, T = ∑ j, (2 ^ j.1 : ℕ) • Z j ∧ ∀ j, IsSumOfAtMost S (s + s + s) ((2 ^ L : ℕ) • Z j) := by
  have ex (j) : ∃ Y, IsSumOfAtMost S s ((2 ^ (L - j) : ℕ) • T - (2 ^ L : ℕ) • Y) ∧ (j = 0 → Y = T) ∧ (j = L → Y = 0) := by
    by_cases h0 : j = 0
    · exact ⟨T, by simpa [h0] using IsSumOfAtMost.zero, fun _ => rfl, by omega⟩
    by_cases h0' : j = L
    · exact ⟨0, by simpa [h0'], by omega, fun _ => rfl⟩
    obtain ⟨Y, hY⟩ := h (2 ^ (L - j) : ℕ)
    exact ⟨Y, by rwa [natCast_zsmul] at hY, by omega, by omega⟩
  choose Y hY e0 eL using ex
  refine ⟨fun j => Y j - 2 • Y (j + 1), ?_, fun j => ?_⟩
  · simp only [smul_sub, smul_smul, ← pow_succ]
    rw [← sum_range fun j => (2 ^ j : ℕ) • Y j - (2 ^ (j + 1) : ℕ) • Y (j + 1), sum_range_sub' fun j => (2 ^ j : ℕ) • Y j]
    simp [e0 0 rfl, eL L rfl]
  · convert ((hY (j + 1)).add (hY (j + 1))).add ((hY j).map negAddMonoidHom hS) using 1
    rw [show L - j = L - (j + 1) + 1 by omega, negAddMonoidHom_apply]
    module

lemma IsSumOfAtMost.exists_fin {M : Type} [AddCommMonoid M] {S : Set M} {s : ℕ} {T : M} (h : IsSumOfAtMost S s T) :
    ∃ c ≤ s, ∃ f : Fin c → M, (∀ i, f i ∈ S) ∧ ∑ i, f i = T := by
  obtain ⟨⟨l⟩, h1, h2, rfl⟩ := h
  exact ⟨l.length, h1, fun i => l[i.1], fun i => h2 _ (List.getElem_mem _), by simp⟩

theorem _root_.GaussianFoundations.Seed.treesClaim : TreesClaim := by
  refine fun H => ⟨40, by omega, fun Q => ?_⟩
  obtain ⟨K, hK⟩ := few_terms_smul_sub H Q
  refine ⟨K, fun B => ⟨K + 3 + B, ?_⟩⟩
  filter_upwards [hK (K + 3 + B), eventually_ge_atTop 1, eventually_poly_le (3 * (K + 3 + B)) 1] with n hn hn1 hn2 ℓ F hℓ hF
  obtain ⟨T, eT, h1, h2⟩ := hn ℓ F hℓ hF
  obtain ⟨Z, rfl, hZ⟩ := exists_digits_few (fun _ => neg_mem_terms) (by positivity) h1 h2
  choose c hc f hf ef using fun j => (hZ j).exists_fin
  choose neg error ν k N hN hν eN using hf
  let τ (i : Σ j, Fin (c j)) : Term :=
    ⟨i.1, ν i.1 i.2 - ((K + 3 + B) * n : ℕ), neg i.1 i.2, error i.1 i.2, k i.1 i.2, N i.1 i.2⟩
  have e := (Fintype.equivFin (Σ j, Fin (c j))).symm
  refine ⟨_, fun i => τ (e i), ?_, fun i => ?_, fun ys hy => ?_⟩
  · simp only [Fintype.card_sigma, Fintype.card_fin]
    refine (sum_le_card_nsmul _ _ _ fun j _ => hc j).trans
      (le_trans ?_ (Nat.pow_le_pow_right two_pos (show n + 3 * n ≤ _ by omega)))
    rw [card_fin, smul_eq_mul, pow_add]
    linarith [Nat.mul_le_mul_right (2 ^ (3 * n)) hn2, Nat.zero_le (2 ^ (3 * n))]
  · dsimp only
    obtain ⟨⟨j, i⟩, rfl⟩ := e.symm.surjective i
    simp only [e.apply_symm_apply]
    refine ⟨hN j i, j.2.le, by simp only [τ]; push_cast; omega, ?_⟩
    have := hν j i
    simp only [τ]
    split_ifs at this ⊢ <;> exact ⟨by omega, by push_cast; linarith [Int.ofNat_le.2 this.2]⟩
  have digit (j) : ∑ i, (τ ⟨j, i⟩).value ys = Z j ⟨ys, hy⟩ := by
    have := congrArg (Int.cast (R := ℝ)) (congrFun (ef j) ⟨ys, hy⟩)
    simp only [Finset.sum_apply, eN, Pi.smul_apply, nsmul_eq_mul] at this
    simp only [Term.value, τ, zpow_sub₀ (two_ne_zero' ℝ), zpow_natCast, ← mul_div_assoc, div_mul_eq_mul_div, ← sum_div]
    push_cast at this
    rw [this]; simp
  refine ⟨?_, fun j₀ => ⟨∑ j, if j.1 = j₀ then Z j ⟨ys, hy⟩ else 0, ?_⟩⟩
  · rw [e.sum_comp fun i => 2 ^ (τ i).j * (τ i).value ys, Fintype.sum_sigma, ← Int.cast_natCast, ← eT ⟨ys, hy⟩,
      Finset.sum_apply, Int.cast_sum]
    refine sum_congr rfl fun j _ => Eq.trans ?_ (mul_sum _ (fun i => (τ ⟨j, i⟩).value ys) (2 ^ j.1))
    simp [digit]
  · rw [sum_filter, e.sum_comp fun i => if (τ i).j = j₀ then (τ i).value ys else 0, Fintype.sum_sigma, Int.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    change ∑ i, (if j.1 = j₀ then (τ ⟨j, i⟩).value ys else 0) = _
    split_ifs <;> simp [digit]

end GaussianFoundations.Seed.Trees

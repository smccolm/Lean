import GaussianModel.Foundations.PlanarCrossing.Compression.InductionStep

open Classical Finset Filter

namespace GaussianFoundations.Seed.Round

lemma size_mono {P : CountedTileSet} {h w V V' : ℕ} (hP : P.Size h w V) (hV : V ≤ V') : P.Size h w V' :=
  fun x p hp h0 => (hP x p hp h0).trans (by gcongr)

lemma size_of_fits {P : CountedTileSet} {h w r n : ℕ} (hP : P.Fits (numLegs h w) r n) : P.Size h w (2 ^ r) := fun x p hp _ =>
  (sum_le_card_nsmul _ _ _ fun i _ => (hP.good _ _ (hp i)).1).trans (by simp)

lemma eventually_le_two_pow (K k : ℕ) : ∀ᶠ t : ℕ in atTop, (K * t) ^ k ≤ 2 ^ t := by
  filter_upwards [((isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) k one_lt_two).const_mul_left (K ^ k : ℝ)).eventuallyLE]
    with t ht
  simp only [norm_mul, norm_pow, Real.norm_natCast, Real.norm_ofNat, ← mul_pow] at ht
  exact_mod_cast ht

theorem compress (H : RoundClaim) (K : ℕ) : ∀ᶠ t : ℕ in atTop, ∀ (h w n : ℕ) (P : CountedTileSet), h = 16 ^ t → 2 ^ t ≤ n → n ≤ h →
    numLegs h w ≤ 2 ^ (K * t) → P.Fits (numLegs h w) (K * t) n →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) h (2 ^ t * n) ∧ P'.Size h w (h * numLegs h w) ∧
      ∀ x, Agree (1 / 10) (P'.value h w x) (P.value h w x) := by
  obtain ⟨C, H⟩ := H
  obtain ⟨c, c1, hc⟩ : ∃ c, 0 < c ∧ C ≤ 2 ^ c := ⟨C + 1, by omega, C.le_succ.trans Nat.lt_two_pow_self.le⟩
  obtain ⟨G, H⟩ := H (2 ^ (2 * K * c))
  filter_upwards [eventually_ge_atTop (c + C + G + 1), eventually_le_two_pow (3 * K + 5 + G) 3,
    eventually_le_two_pow 10 1] with t ht h3 h10 h w n P hh hn hnh hb hP
  have h16 : h = 2 ^ (4 * t) := by rw [hh, pow_mul]; rfl
  have htn : t ≤ n := Nat.lt_two_pow_self.le.trans hn
  have b1 : 1 ≤ numLegs h w := (Nat.one_le_pow 3 h (by omega)).trans (Nat.le_add_right ..)
  have hV : h ≤ h * numLegs h w := Nat.le_mul_of_pos_right _ b1
  obtain ⟨ρ, ρ1, ρ2⟩ : ∃ ρ, c * ρ ≤ t ∧ t ≤ 2 * c * ρ := by
    refine ⟨t / c, Nat.mul_div_le _ _, ?_⟩
    nlinarith only [Nat.div_pos (show c ≤ t by omega) c1, Nat.lt_mul_div_succ t c1, c1]
  have ρt : ρ ≤ t := (Nat.le_mul_of_pos_left _ c1).trans ρ1
  have key (i : ℕ) : ∀ j, i + j = ρ → ∃ P' : CountedTileSet, P'.Fits (numLegs h w) ((3 * K + 5) * t + G * i) (2 ^ (c * i) * n) ∧
      P'.Size h w ((2 ^ (2 * K * c)) ^ j * (h * numLegs h w)) ∧
      ∀ x, Agree (i * 2⁻¹ ^ t) (P'.value h w x) (P.value h w x) := by
    induction i with
    | zero =>
      intro j hj
      obtain rfl : j = ρ := by omega
      refine ⟨P, fits_mono hP (by nlinarith only [Nat.zero_le (K * t), Nat.zero_le t]) (by simp),
        size_mono (size_of_fits hP) (le_trans ?_ (Nat.le_mul_of_pos_right _ (by omega))), fun x => by simpa using .refl _⟩
      rw [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K ρ2])
    | succ i ih =>
      intro j hj
      obtain ⟨P₁, f1, s1, v1⟩ := ih (j + 1) (by omega)
      rw [pow_succ', mul_assoc _ (_ ^ j)] at s1
      have n1 : n ≤ 2 ^ (c * i) * n := Nat.le_mul_of_pos_left _ (by positivity)
      have ci : c * i ≤ t := le_trans (by gcongr; omega) ρ1
      have cj : c * j ≤ t := le_trans (by gcongr; omega) ρ1
      obtain ⟨P₂, f2, s2, v2⟩ := H h w _ _ _ P₁ (by omega) (by rw [add_mul]; omega)
        (le_trans (by rw [add_mul _ G]; gcongr; omega) (h3.trans (hn.trans n1)))
        (by grw [hnh, h16, ← pow_add]; exact Nat.pow_le_pow_right two_pos (by rw [add_mul]; omega))
        (le_trans (by gcongr; omega) (Nat.le_mul_of_pos_left (h * numLegs h w) (by positivity)))
        (le_trans (by omega) (Nat.le_mul_of_pos_left (h * numLegs h w) (by positivity)))
        (by grw [hb, h16, ← pow_mul, ← pow_add, ← pow_add]
            exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.mul_le_mul_left K cj, Nat.zero_le (G * i), Nat.zero_le t]))
        f1 s1
      refine ⟨P₂, fits_mono f2 (le_of_eq (by ring)) (by grw [hc]; exact le_of_eq (by ring)), s2, fun x =>
        ((v2 x).trans (v1 x)).mono ?_⟩
      push_cast
      linarith only [pow_le_pow_of_le_one (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (htn.trans n1)]
  obtain ⟨P', f, s, v⟩ := key ρ 0 rfl
  refine ⟨P', fits_mono f ?_ (by gcongr), by simpa using s, fun x => (v x).mono ?_⟩
  · grw [ρt, ← add_mul]; exact (Nat.le_self_pow three_ne_zero _).trans (by omega)
  · rw [inv_pow, mul_inv_le_iff₀ (by positivity)]
    linarith only [show (10 * ρ : ℝ) ≤ 2 ^ t by norm_cast; rw [pow_one] at h10; omega]

end GaussianFoundations.Seed.Round

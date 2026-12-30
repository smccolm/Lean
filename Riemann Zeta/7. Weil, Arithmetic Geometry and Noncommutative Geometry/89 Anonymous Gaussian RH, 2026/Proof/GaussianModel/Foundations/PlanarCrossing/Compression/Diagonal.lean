import GaussianModel.Foundations.PlanarCrossing.Compression.Main
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical Finset Filter

namespace GaussianFoundations.Seed.Round

variable {h n K K' V : ℕ}

lemma fast_mono {f} (H : Fast h n K f) (hK : K ≤ K') : Fast h n K' f := fun L hL h2 =>
  have := Nat.pow_le_pow_right (n := L) (by omega) hK
  ⟨fun v => ((H L hL h2).1 v).trans_le (Nat.pow_le_pow_right two_pos this),
    fun j => ((H L hL h2).2 j).imp fun _ h => ⟨h.1, h.2.1.trans this, h.2.2⟩⟩

lemma system_mono {S : System} (H : S.Fits h n K V) (hh : 0 < h) (hK : K ≤ K') : S.Fits h n K' V :=
  have R {R : Report} {dom} (H : R.Fits h n K V dom) : R.Fits h n K' V dom :=
    ⟨fast_mono H.1 hK, fast_mono H.2 hK, fast_mono H.3 hK, fast_mono H.4 hK, fast_mono H.5 hK, H.6, H.7, H.8⟩
  ⟨fast_mono H.1 hK, fast_mono H.2 hK, R H.3, R H.4, fun a ha =>
    ⟨(H.5 a ha).1.trans_le (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right hh hK)), (H.5 a ha).2⟩⟩

theorem exists_small_agreeing_with_system (hR : RoundClaim) (hM : MachineClaim) (hS : SortClaim) (hP : PackClaim) (K B : ℕ) :
    ∃ K' ≥ 1, ∀ᶠ t : ℕ in atTop, ∀ (h n : ℕ) (S : System) (half : Bool), h = 16 ^ t → 2 ^ t ≤ n → K' * n ≤ h →
      S.Fits h n K (h ^ B) → ∃ P : CountedTileSet, P.Fits (numLegs h (h ^ (B + 12))) h (2 ^ t * (K' * n)) ∧
        P.Size h (h ^ (B + 12)) (h ^ (B + 15)) ∧
        ∀ x, S.Small h (h ^ B) x → Agree (1 / 5) (P.value h (h ^ (B + 12)) x) (S.value h x + half.toNat / 2) := by
  obtain ⟨K₁, H₁⟩ := hP (K + B)
  obtain ⟨K₂, H₂⟩ := hS (K₁ + (B + 1))
  obtain ⟨K₃, H₃⟩ := hM (K₂ + (B + 12))
  refine ⟨K₃ + 1, by omega, ?_⟩
  filter_upwards [H₁, H₂, H₃, compress hR (K₃ + 4 * (B + 14)), eventually_ge_atTop 1]
    with t H₁ H₂ H₃ H₄ ht h n S half hh hn hnh hS
  have h16 : 16 ≤ h := hh ▸ Nat.le_self_pow (by omega) 16
  have h0 : 0 < h := by omega
  have n1 : n ≤ (K₃ + 1) * n := Nat.le_mul_of_pos_left _ (by omega)
  have G {M : Guess} {K K'} (H : M.Fits h n K) (hK : K ≤ K') : M.Fits h n K' :=
    have := Nat.pow_le_pow_right h0 hK
    ⟨H.1.trans this, fun a => (H.2 a).trans this, fast_mono H.3 hK, fast_mono H.4 hK⟩
  have legs : numLegs h (h ^ (B + 12)) ≤ h ^ (B + 14) := by
    have := Nat.pow_le_pow_right h0 (show 3 ≤ B + 13 by omega)
    rw [numLegs, mul_assoc, ← pow_succ', pow_succ h (B + 13)]
    nlinarith only [this, h16, Nat.zero_le (h ^ (B + 13))]
  obtain ⟨M₁, f1, v1⟩ := H₁ h n B S hh hn (by omega) (by omega) (system_mono hS h0 (by omega))
  obtain ⟨M₂, f2, v2⟩ := H₂ h n (B + 1) M₁ hh hn (by omega) (by omega)
    ⟨G f1.1 (by omega), fast_mono f1.2 (by omega), fast_mono f1.3 (by omega), fast_mono f1.4 (by omega), f1.5, f1.6⟩
  obtain ⟨P₃, f3, v3⟩ := H₃ h n (h ^ (B + 1 + 10)) (h ^ (B + 12)) M₂ half hh hn (by omega)
    (Nat.pow_lt_pow_right (by omega) (by omega)) (Nat.pow_le_pow_right h0 (by omega))
    ⟨G f2.1 (by omega), fast_mono f2.2 (by omega)⟩
  obtain ⟨P, f4, s4, v4⟩ := H₄ h (h ^ (B + 12)) ((K₃ + 1) * n) P₃ hh (by omega) hnh
    (legs.trans (by
      rw [hh, show 16 = 2 ^ 4 from rfl, ← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right two_pos (by nlinarith only [Nat.zero_le (K₃ * t)])))
    (fits_mono f3 (by gcongr; omega) (by gcongr; omega))
  refine ⟨P, f4, size_mono s4 (by grw [legs, ← pow_succ']), fun x hx => ?_⟩
  have := v4 x
  rw [v3, v2] at this
  exact (this.trans ((v1 x hx).add (.refl _))).mono (by norm_num)

theorem claim_of (hR : CrossingBuilt → RoundClaim) (hM : MachineClaim) (hS : SortClaim) (hP : PackClaim)
    (hU : UniversalClaim) (hN : NarrowClaim) : Claim := by
  intro hX
  obtain ⟨C, hU⟩ := hU
  obtain ⟨B, K, hN⟩ := hN (C + 30)
  obtain ⟨K', hU⟩ := hU (B + 15)
  obtain ⟨A₁, a1, H₁⟩ := exists_small_agreeing_with_system (hR hX) hM hS hP K' (B + 15 + C)
  obtain ⟨A₂, a2, H₂⟩ := exists_small_agreeing_with_system (hR hX) hM hS hP K B
  obtain ⟨t, hU, hN, H₁, H₂, ht⟩ := (hU.and (hN.and (H₁.and (H₂.and (eventually_ge_atTop (A₁ * A₂)))))).exists
  obtain ⟨h, hh⟩ : ∃ h, h = 16 ^ t := ⟨_, rfl⟩
  have h0 : 0 < h := by rw [hh]; positivity
  have n1 := Nat.le_mul_of_pos_left (2 ^ t) a1
  have n2 := Nat.le_mul_of_pos_left (A₁ * 2 ^ t) t.two_pow_pos
  have n3 := Nat.le_mul_of_pos_left (2 ^ t * (A₁ * 2 ^ t)) a2
  have n4 := Nat.le_mul_of_pos_left (A₂ * (2 ^ t * (A₁ * 2 ^ t))) t.two_pow_pos
  have n5 : 2 ^ t * (A₂ * (2 ^ t * (A₁ * 2 ^ t))) ≤ h :=
    calc _ = A₁ * A₂ * (2 ^ t) ^ 3 := by ring
      _ ≤ _ := by grw [ht.trans Nat.lt_two_pow_self.le, ← pow_succ', pow_right_comm, hh]; rfl
  obtain ⟨U, fU, hU⟩ := hU h (h ^ (B + 12)) hh (Nat.pow_le_pow_right h0 (by omega))
  obtain ⟨P₁, f1, s1, v1⟩ := H₁ h _ U true hh le_rfl (by omega) fU
  obtain ⟨S, fS, vS⟩ := hN h _ _ P₁ hh (by omega) (by omega) (Nat.pow_le_pow_right h0 (by omega)) f1
    (size_mono s1 (Nat.pow_le_pow_right h0 (by omega)))
  obtain ⟨P₂, f2, s2, v2⟩ := H₂ h _ S false hh (by omega) (by omega) fS
  obtain ⟨x, hx, e⟩ := hU P₂ (fits_mono f2 le_rfl n5) s2
  obtain ⟨z, hz⟩ := v1 x hx
  obtain ⟨z', hz'⟩ := v2 x (vS x).1
  rw [(vS x).2, ← e] at hz'
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.cast_one, Nat.cast_zero, abs_le] at hz hz'
  have b1 : (z + z' : ℝ) < 0 := by linarith only [hz.1, hz'.1]
  have b2 : (0 : ℝ) < z + z' + 1 := by linarith only [hz.2, hz'.2]
  norm_cast at b1 b2
  omega

end GaussianFoundations.Seed.Round

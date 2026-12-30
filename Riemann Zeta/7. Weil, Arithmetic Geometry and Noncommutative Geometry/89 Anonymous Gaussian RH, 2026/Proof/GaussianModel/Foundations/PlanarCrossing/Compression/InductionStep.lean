import GaussianModel.Foundations.PlanarCrossing.Compression.Digits
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Round

variable {T : Type} {b r r' n n' h w : ℕ} {P : CountedTileSet}

lemma fits_mono (hP : P.Fits b r n) (hr : r ≤ r') (hn : n ≤ n') : P.Fits b r' n' where
  good x R hR := ⟨(hP.good x R hR).1.trans (Nat.pow_le_pow_right two_pos hr), (hP.good x R hR).2⟩
  tight := hP.tight
  deg := hP.deg
  card := hP.card.trans (Nat.pow_le_pow_right two_pos hn)
  count_le t j := (hP.count_le t j).trans (pow_le_pow_right₀ one_le_two hr)
  start_le j := (hP.start_le j).trans (pow_le_pow_right₀ one_le_two hr)
  count_zero t j hj := hP.count_zero t j (hr.trans hj)
  start_zero j hj := hP.start_zero j (hr.trans hj)

lemma push_le {a b d e X Y : ℤ} {c : Counter} (hc : ∀ j, |c j| ≤ X) (ha : X + |a| ≤ Y) (hb : X + |b| ≤ Y) (hd : |d| ≤ Y)
    (he : |e| ≤ Y) : ∀ j, |push a b d e c j| ≤ Y
  | 0 => (abs_add_le _ _).trans (by linarith [hc 0])
  | 1 => (abs_add_le _ _).trans (by linarith [hc 1])
  | 2 => hd
  | 3 => he
  | j + 4 => (hc j).trans (by linarith [abs_nonneg a])

lemma push_eq_zero {a b d e : ℤ} {c : Counter} (hc : ∀ j, r ≤ j → c j = 0) (j : ℕ) (hj : r + 4 ≤ j) :
    push a b d e c j = 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
  exact hc j (by omega)

lemma exists_sized {V : ℕ} (hP : P.Fits b r n) (hV : P.Size h w V) (hr : V ≤ 2 ^ r) :
    ∃ P' : CountedTileSet, P'.Fits b (r + 4) n ∧ (∀ t, P'.count t 2 = -1) ∧ P'.start 2 = V ∧ ∀ x, P'.value h w x = P.value h w x := by
  have h1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have h2 : (V : ℤ) ≤ 2 ^ r := by exact_mod_cast hr
  refine ⟨⟨P.toBox, fun t => push 0 0 (-1) 0 (P.count t), push 0 0 V 0 P.start⟩,
    ⟨(fits_mono hP (Nat.le_add_right r 4) le_rfl).good, hP.tight, hP.deg, hP.card, fun t => ?_, ?_,
      fun t => push_eq_zero (hP.count_zero t), push_eq_zero hP.start_zero⟩, fun _ => rfl, rfl,
    fun x => finsum_mem_congr rfl fun p hp => ?_⟩
  · apply push_le (hP.count_le t) <;> simp only [abs_zero, abs_neg, abs_one, pow_add] <;> linarith
  · apply push_le hP.start_le <;> simp only [abs_zero, Nat.abs_cast, pow_add] <;> linarith
  · have := hV x p hp
    simp only [CountedTileSet.diagramCounter, sum_map_push, push_add, sum_push] at this ⊢
    generalize ∑ i, (P.start + ((p.2 i).map P.count).sum) = c at this ⊢
    simp only [weight, push_nonneg]
    refine if_congr (and_iff_left_of_imp fun h0 => ⟨by simpa using h0 0, by simpa using h0 1, ?_, by simp⟩)
      (by simp [push]) rfl
    have := this h0
    zify at this
    simpa [sum_add_distrib] using this

lemma card_counts (hP : P.Fits b r n) : #(univ.image P.count) ≤ 2 ^ ((r + 2) * r) := by
  refine (card_le_card_of_injOn (t := Fintype.piFinset fun _ : Fin r => Icc (-2 ^ r : ℤ) (2 ^ r))
    (fun c j => c j) ?_ ?_).trans ?_
  · rw [coe_image]; rintro _ ⟨t, -, rfl⟩
    exact Fintype.mem_piFinset.2 fun j => mem_Icc.2 (abs_le.1 (hP.count_le t j))
  · rw [coe_image]; rintro _ ⟨t, -, rfl⟩ _ ⟨t', -, rfl⟩ e
    ext j
    obtain hj | hj := lt_or_ge j r
    · exact congrFun e ⟨j, hj⟩
    · rw [hP.count_zero t j hj, hP.count_zero t' j hj]
  · rw [Fintype.card_piFinset_const, pow_mul, Int.card_Icc]
    gcongr
    have : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
    rw [Int.toNat_le]; push_cast; rw [pow_add]; linarith

lemma exists_digits (hT : TreesClaim) (hX : CrossingBuilt) : ∃ C ≥ 1, ∀ Q : ℕ, ∃ K ≥ 1, ∃ D : ℕ, ∀ B : ℕ, ∃ K' : ℕ,
    ∀ n ≥ K', ∀ ℓ F, 1 ≤ ℓ → IsPatch (2 ^ n) Q ℓ F → ∃ (s : ℕ) (τ : Fin s → Term), s ≤ 2 ^ (C * n) ∧
      (∀ i, Drawn (2 ^ n) (2 ^ (C * n)) (τ i).k ℓ (τ i).N ∧ (τ i).k ≤ K ∧ (τ i).k ≤ C * ℓ + K * (τ i).error.toNat ∧
        (τ i).j ≤ K' * n ∧ |(τ i).ν| ≤ K' * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → Digits τ ys (F ys) (2 ^ (B * n)) (2 ^ (D * n)) := by
  obtain ⟨C, hC1, hC⟩ := hT hX
  refine ⟨C, hC1, fun Q => ?_⟩
  obtain ⟨K, hK⟩ := hC Q
  refine ⟨C * Q + K + 1, by omega, C + K + C * (2 * (C * Q + K + 1)), fun B => ?_⟩
  obtain ⟨K', hK'⟩ := hK B
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hK'
  refine ⟨K' + K + n₀, fun n hn ℓ F hℓ hF => ?_⟩
  obtain ⟨s, τ, hs, hτ, hy⟩ := hn₀ n (by omega) ℓ F hℓ hF
  have hQ : C * ℓ ≤ C * Q := by obtain ⟨q, _, _, h, -⟩ := hF; gcongr; omega
  have hk (i) : (τ i).k ≤ C * Q + K + 1 ∧ (τ i).k ≤ C * ℓ + (C * Q + K + 1) * (τ i).error.toNat ∧
      (τ i).ν + (B * n * (τ i).error.toNat : ℕ) ≤ (K * n : ℕ) := by
    have := (hτ i).2.2.2
    have h0 : (0 : ℤ) ≤ K * n := by positivity
    cases e : (τ i).error <;> simp [e] at this ⊢ <;> omega
  refine ⟨s, τ, hs, fun i => ⟨⟨_, (hτ i).1, fun _ _ => rfl⟩, (hk i).1, (hk i).2.1, (hτ i).2.1.trans (by gcongr; omega), ?_⟩,
    fun ys h => ⟨(hy ys h).1, (hy ys h).2, ?_⟩⟩
  · have := (hτ i).2.2.1
    have := (hk i).2.2
    have : ((K' + K + n₀ : ℕ) * n : ℤ) = (K' * n : ℕ) + (K * n : ℕ) + (n₀ * n : ℕ) := by push_cast; ring
    rw [abs_le]; rw [← Nat.cast_mul] at *; omega
  · refine (sum_le_card_nsmul _ _ ((2 : ℝ) ^ (K * n) * (2 ^ (C * n)) ^ (2 * (C * Q + K + 1))) fun i _ => ?_).trans ?_
    · have hN := ((hτ i).1.mono (hk i).1).le_pow Nat.one_le_two_pow
        (h.mono (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hC1)))
      have h2 := zpow_le_zpow_right₀ (one_le_two (α := ℝ)) (hk i).2.2
      rw [zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast, pow_mul] at h2
      calc _ = (2 : ℝ) ^ (τ i).ν * (2 ^ (B * n)) ^ (τ i).error.toNat * (τ i).N ys := by simp [Term.value]; ring
        _ ≤ _ := mul_le_mul h2 (by exact_mod_cast hN) (by positivity) (by positivity)
    · rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
      grw [hs]; exact le_of_eq (by push_cast; ring)

lemma card_expand (S : Box ℕ) {m Q : ℕ} (hm : 1 ≤ m) (h : ∀ s, (S.ports s).length ≤ Q) :
    Fintype.card (S.expand m).Tile ≤ Fintype.card S.Tile * m ^ Q := by
  refine (Fintype.card_sigma (α := fun s => List.Vector (Fin m) (S.ports s).length)).trans_le
    (sum_le_card_nsmul _ _ _ fun s _ => ?_)
  simpa using Nat.pow_le_pow_right hm (h s)

lemma sum_map_apply (R : Multiset T) (c : T → Counter) (j : ℕ) : (R.map c).sum j = (R.map fun t => c t j).sum := by
  induction R using Multiset.induction <;> simp [*]

lemma core (hT : TreesClaim) (hCut : CutClaim) (hDraw : DrawClaim) (hX : CrossingBuilt) :
    ∃ C : ℕ, ∀ g : ℕ, ∃ K : ℕ, ∀ (h w r n V : ℕ) (P : CountedTileSet), 1 ≤ h → 1 ≤ r → K * r ^ 2 ≤ n → n ≤ 2 ^ r →
    C * numLegs h w ≤ V → K ≤ V → V ≤ 2 ^ r → P.Fits (numLegs h w) r n → 3 * Fintype.card P.Tile + 2 ≤ 2 ^ n →
    (∀ t, P.count t 2 = -1) → P.start 2 = (g * V : ℕ) →
    ∃ P' : CountedTileSet, P'.Fits (numLegs h w) (r + K) (C * n) ∧ P'.Size h w V ∧
      ∀ x, Agree (2⁻¹ ^ n) (P'.value h w x) (P.value h w x) := by
  obtain ⟨C, hC, H⟩ := exists_digits hT hX
  refine ⟨4 * C + 2, fun g => ?_⟩
  obtain ⟨Q, hQ⟩ := hCut (3 * C * (g + 1))
  obtain ⟨K, hK, D, H⟩ := H Q
  obtain ⟨B, hB⟩ : ∃ B, B = 6 * K * ((D + Q + 2) * g + 2) := ⟨_, rfl⟩
  obtain ⟨K', H⟩ := H B
  obtain ⟨G, hG⟩ : ∃ G, G = K' + K' + 5 * Q + 3 * K + K * Q + 4 := ⟨_, rfl⟩
  refine ⟨G, fun h w r n V P hh hr hrn hnr hbV hKV hVr hP hcard h2 hstart => ?_⟩
  have hGn : G ≤ n := (Nat.le_mul_of_pos_right _ (by positivity)).trans hrn
  have hwb : w * h + 1 ≤ numLegs h w := by unfold numLegs; nlinarith only [Nat.one_le_pow 3 h hh, Nat.zero_le (h * w)]
  have hb : 1 ≤ numLegs h w := by omega
  have hbV' : numLegs h w ≤ V := (Nat.le_mul_of_pos_left _ (by omega)).trans hbV
  obtain ⟨S, parts, F, good, tight, cardS, hs, hcut, hval⟩ := hQ P _ _ _ (univ.image P.count) hb hP.good hP.deg
    (fun t => mem_image_of_mem _ (mem_univ t)) hcard
  replace cardS : Fintype.card S.Tile ≤ 2 ^ n := by
    have a1 := card_counts hP
    have a2 : 2 ^ r ≤ 2 ^ ((r + 2) * r) := Nat.pow_le_pow_right two_pos (by nlinarith only)
    calc _ ≤ (2 ^ ((r + 2) * r + 2)) ^ Q := cardS.trans (Nat.pow_le_pow_left (by rw [pow_add]; omega) _)
      _ ≤ _ := by
        rw [← pow_mul]; refine Nat.pow_le_pow_right two_pos (le_trans ?_ hrn)
        grw [show (r + 2) * r + 2 ≤ 5 * r ^ 2 by nlinarith only [hr], ← show 5 * Q ≤ G by omega]; exact le_of_eq (by ring)
  choose s τ hns hτ hdig using fun a => H n (by omega) _ (F a) (hs a).2.2.2.1 (hs a).2.2.2.2
  choose N hN eN using fun a i => (hτ a i).1
  obtain ⟨P', c, good', tight', card', hc, hdec, hval'⟩ := hDraw S _ _ (2 ^ n) (2 ^ (C * n)) K (Σ a, Fin (s a)) Sigma.fst
    (fun t => tagCount (τ t.1 t.2) (parts t.1).sum) (fun t => (τ t.1 t.2).k) (fun t => N t.1 t.2) hb (by omega)
    (Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_left _ hC)) good tight fun t => ⟨(hτ _ _).2.1, hN _ _⟩
  clear hQ H hDraw hCut
  have hparts (a) : (parts a).sum 2 = -(parts a).card ∧ (∀ j, |(parts a).sum j| ≤ (parts a).card * 2 ^ r) ∧
      ∀ j, r ≤ j → (parts a).sum j = 0 := by
    have := (hs a).2.2.1
    generalize parts a = R at this
    induction R using Multiset.induction with
    | empty => simp
    | cons d R ih =>
      rw [Multiset.forall_mem_cons] at this
      obtain ⟨t, -, rfl⟩ := mem_image.1 this.1
      obtain ⟨i1, i2, i3⟩ := ih this.2
      refine ⟨by simp [i1, h2], fun j => ?_, fun j hj => by simp [i3 j hj, hP.count_zero t j hj]⟩
      rw [Multiset.sum_cons, Multiset.card_cons]; push_cast
      exact (abs_add_le _ _).trans (by linarith only [i2 j, hP.count_le t j])
  obtain ⟨E, hE1, hE2⟩ : ∃ E, 3 * K * E ≤ V ∧ V ≤ 6 * K * E := by
    refine ⟨V / (3 * K), Nat.mul_div_le _ _, ?_⟩
    have : 0 < V / (3 * K) := Nat.div_pos (by omega) (by omega)
    nlinarith only [this, Nat.lt_mul_div_succ V (show 0 < 3 * K by omega), Nat.zero_le K]
  have hpow : G * 2 ^ r ≤ 2 ^ (r + G) := by rw [pow_add, mul_comm]; gcongr; exact Nat.lt_two_pow_self.le
  have hpow' : (Q * 2 ^ r + K' * n + K' * n + 2 ^ r : ℤ) ≤ 2 ^ (r + G) := by
    norm_cast; grw [← hpow, hnr, ← show Q + K' + K' + 1 ≤ G by omega]; exact le_of_eq (by ring)
  have p1 : (1 : ℤ) ≤ 2 ^ r := one_le_pow₀ one_le_two
  have p2 : (0 : ℤ) ≤ Q * 2 ^ r := by positivity
  have p3 : (0 : ℤ) ≤ K' * n := by positivity
  refine ⟨⟨P', c, push 0 0 (P.start 0) E P.start⟩, ⟨fun x R hR => ⟨(good' x R hR).1.trans (le_trans ?_ hpow),
    (good' x R hR).2⟩, tight', fun t => (hc t).1, card'.trans ?_, fun t => ?_, ?_, fun t j hj => ?_,
    fun j hj => push_eq_zero hP.start_zero j (by omega)⟩, fun x p hp h0 => ?_, fun x => ?_⟩
  · rw [← mul_assoc]; gcongr; omega
  · have : Fintype.card (Σ a, Fin (s a)) ≤ Fintype.card S.Tile * 2 ^ (C * n) :=
      Fintype.card_sigma.trans_le (sum_le_card_nsmul _ _ _ fun a _ => by simpa using hns a)
    grw [this, cardS, show K ≤ 2 ^ n from le_trans (by omega) Nat.lt_two_pow_self.le]; exact le_of_eq (by ring)
  · obtain e | ⟨⟨a, i⟩, e⟩ := (hc t).2 <;> simp only [e]
    · simp
    have b1 (j) : |(parts a).sum j| ≤ Q * 2 ^ r := ((hparts a).2.1 j).trans (by gcongr; exact (hs a).2.1)
    obtain ⟨-, -, -, b2, b3⟩ := hτ a i
    have b4 := b1 0
    have b5 := (τ a i).neg.toNat_le
    have b6 := (τ a i).error.toNat_le
    zify at b2
    apply push_le b1 <;> (clear * - b2 b3 b4 b5 b6 p1 p2 p3 hpow'; simp only [Int.abs_eq_natAbs] at *; omega)
  · have b4 := hP.start_le 0
    have b5 : E ≤ 2 ^ r := (Nat.le_mul_of_pos_left _ (by omega)).trans (hE1.trans hVr)
    zify at b5
    apply push_le hP.start_le <;> (clear * - b4 b5 p1 p2 p3 hpow'; simp only [Int.abs_eq_natAbs] at *; omega)
  · obtain e | ⟨⟨a, i⟩, e⟩ := (hc t).2 <;> simp only [e]
    exacts [rfl, push_eq_zero (hparts a).2.2 j (by omega)]
  ·
    have key (i) : (3 * (g + 1) * (p.2 i).card + 3 * (g + 1) * K * CountedTileSet.diagramCounter _ (p.2 i) 3 + CountedTileSet.diagramCounter _ (p.2 i) 6 : ℤ) ≤
        3 * (g + 1) * V := by
      obtain ⟨R, hR, e, hk⟩ := hdec _ _ (hp i)
      have c1 := hcut _ hR
      have c2 : ((R.map fun t => (τ t.1 t.2).k).sum : ℕ) + K * (R.map fun t => tagCount (τ t.1 t.2) (parts t.1).sum).sum 3 ≤
          C * (((R.map Sigma.fst).map fun s => (S.ports s).length).sum : ℕ) ∧
          (R.map fun t => tagCount (τ t.1 t.2) (parts t.1).sum).sum 6 =
            -(((R.map Sigma.fst).map fun s => (parts s).card).sum : ℕ) := by
        clear hR e hk c1
        induction R using Multiset.induction with
        | empty => simp
        | cons t R ih =>
          have a1 := (hτ t.1 t.2).2.2.1
          have a2 : tagCount (τ t.1 t.2) (parts t.1).sum 3 = -(τ t.1 t.2).error.toNat := rfl
          have a3 : tagCount (τ t.1 t.2) (parts t.1).sum 6 = _ := (hparts t.1).1
          zify at a1
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, a2, a3, Nat.cast_add]
          constructor <;> linarith only [a1, ih.1, ih.2]
      change _ + _ * (E + ((p.2 i).map c).sum 3) + (P.start 2 + ((p.2 i).map c).sum 6) ≤ (_ : ℤ)
      rw [e, c2.2, hstart]
      replace c2 := c2.1
      generalize ((R.map Sigma.fst).map fun s => (S.ports s).length).sum = X at c1 c2
      generalize ((R.map Sigma.fst).map fun s => (parts s).card).sum = Y at c1
      generalize (R.map fun t => (τ t.1 t.2).k).sum = Z at hk c2
      have c3 : 3 * C * numLegs h w ≤ V := le_trans (by gcongr; omega) hbV
      zify at c1 c3 hk hE1
      push_cast
      linear_combination c1 + (g + 1 : ℤ) * (3 * hk + 3 * c2 + c3 + hE1) + Int.natCast_nonneg V
    have k1 := sum_le_sum fun i (_ : i ∈ univ) => key i
    have k2 := h0 3
    have k3 := h0 6
    simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_apply,
      Pi.zero_apply] at k1 k2 k3
    zify
    refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < 3 * (g + 1) by positivity)
    push_cast at k1
    linear_combination k1 + (3 * (g + 1) * K : ℤ) * k2 + k3
  · have fin (y) : ((S.expand (2 ^ n)).diagrams (legWords (numLegs h w) y)).Finite :=
      (finite_card_le (Q * 2 ^ r)).subset fun R hR => (Multiset.card_map ..).symm.trans_le (good _ (expand_diagram hR)).1
    have below (t : (S.expand (2 ^ n)).Tile) : Below (2 ^ n) (S.ports t.1).length (t.2.1.map Fin.val) := by simp [Below]
    have := agree_frame fin (fun t => τ t.1) (fun t => t.2.1.map Fin.val) _ (fun t => (parts t.1).sum)
      (A := n + n * Q) (U := 2 ^ h * (g * V)) (fun t => hdig _ _ (below t)) ?_ (2 ^ h • P.start) ?_ (2 ^ h * E) n ?_ x
    · rw [value_eq hP.good, value_eq (P := ⟨P', c, _⟩) good']
      convert this using 2
      · rw [smul_push]; simp
      · refine sum_congr rfl fun y _ => prod_congr rfl fun i _ => (hval' _).trans
          (congrArg ((S.expand (2 ^ n)).total _) (funext fun t => ?_))
        dsimp only
        rw [Fintype.sum_sigma, sum_eq_single_of_mem t.1 (mem_univ _) fun a _ ha => by simp [ha]]
        simp only [↓reduceIte, eN _ _ _ (below t)]
      · exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => hval _
    · grw [card_expand S (Q := Q) Nat.one_le_two_pow fun a => by obtain ⟨q, _, _, h, -⟩ := (hs a).2.2.2.2; omega, cardS]
      exact le_of_eq (by ring)
    · intro R hR
      have a1 : (R.map fun t => (parts t.1).sum).sum 2 ≤ -R.card := by
        clear hR
        induction R using Multiset.induction with
        | empty => simp
        | cons t R ih =>
          have := Multiset.card_pos.2 (hs t.1).1
          simp only [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, (hparts _).1, Multiset.card_cons]; omega
      have a2 : 0 ≤ 2 ^ h • P.start 2 + (R.map fun t => (parts t.1).sum).sum 2 := hR 2
      rw [hstart, nsmul_eq_mul, ← Nat.cast_mul] at a2
      omega
    · have n1 : 1 ≤ n := by omega
      calc _ ≤ (D * n + (n + n * Q) + n) * (2 ^ h * (g * V)) + n * V * 2 ^ h + n * (2 ^ h * V) := by
            gcongr (_ + ?_) * _ + ?_ * _ + ?_
            · exact (hwb.trans hbV').trans (Nat.le_mul_of_pos_left _ n1)
            · exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (by omega))
        _ = ((D + Q + 2) * g + 2) * n * 2 ^ h * V := by ring
        _ ≤ _ := by grw [hE2, hB]; exact le_of_eq (by ring)

theorem roundClaim (hT : TreesClaim) (hCut : CutClaim) (hDraw : DrawClaim) (hX : CrossingBuilt) : RoundClaim := by
  obtain ⟨C, H⟩ := core hT hCut hDraw hX
  refine ⟨C * 2, fun g => ?_⟩
  obtain ⟨K, H⟩ := H g
  refine ⟨2 * K + g + 4, fun h w r n V P hh hr hrn hnr hb hKV hV hP hs => ?_⟩
  have hn : r ≤ n := (Nat.le_self_pow three_ne_zero r).trans hrn
  obtain ⟨P₁, h1, h2, h3, h4⟩ := exists_sized (fits_mono hP (Nat.le_add_left r g) le_rfl) hs
    (by rw [pow_add]; gcongr; exact Nat.lt_two_pow_self.le)
  have a1 : 2 ^ (r + 1) ≤ 2 ^ (g + r + 4) := Nat.pow_le_pow_right two_pos (by omega)
  have a2 : 2 ^ (n + 3) ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at a2
  have a3 := h1.card
  have a4 := n.one_le_two_pow
  obtain ⟨P', hP', hs', hv⟩ := H h w (g + r + 4) (2 * n) V P₁ hh (by omega)
    (by grw [show g + r + 4 ≤ 2 * r by omega, ← hrn]
        nlinarith only [Nat.mul_le_mul_right (r ^ 2) (show 2 * K ≤ r by omega)])
    (by omega) (le_trans (by gcongr; omega) hb) (by omega) (by omega) (fits_mono h1 le_rfl (by omega)) (by omega) h2 h3
  exact ⟨P', fits_mono hP' (by omega) (mul_assoc ..).ge, hs', fun x =>
    (h4 x ▸ hv x).mono (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))⟩

end GaussianFoundations.Seed.Round

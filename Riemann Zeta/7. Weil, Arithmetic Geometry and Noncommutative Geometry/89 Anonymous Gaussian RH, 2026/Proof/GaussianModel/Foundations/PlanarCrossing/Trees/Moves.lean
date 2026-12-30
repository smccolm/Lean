-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Trees.CrossingHypothesis

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {X : Type} {p b k : ℕ} {W : Multiset (Sym2 (Fin p))} {T : (Fin p → X) → ℤ}

lemma sum_crossing {N : ℕ} (f : (Fin 4 → Fin N) → ℤ) : ∑ ξ, crossing N ξ * f ξ = ∑ u, ∑ v, f ![u, v, u, v] := by
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_of_injective (fun w : Fin N × Fin N => ![w.1, w.2, w.1, w.2])
    (fun _ _ h => Prod.ext (congrFun h 0) (congrFun h 1)) _ _ (fun ξ h => ?_) (by simp [crossing])).symm
  rw [crossing, ite_eq_right fun e => h ⟨(ξ 0, ξ 1), by ext i; fin_cases i <;> simp [e]⟩, zero_mul]

lemma IsNetworkOnWiring.substitute (e : Fin 4 ↪ Fin p) (h : IsNetworkOnWiring b (W + (.replicate k s(e 0, e 2) + .replicate k s(e 1, e 3))) T) :
    ∃ Λ : ((Fin 4 → Fin (2 ^ k)) → ℤ) →+ (Fin p → X) → ℤ, Λ (crossing _) = T ∧
      ∀ W' F, IsNetworkOnWiring 0 W' F → IsNetworkOnWiring (b + k) (W + W'.map (Sym2.map e)) (Λ F) := by
  classical
  obtain ⟨I, _, ends, rfl⟩ := exists_wiringEdgeMultiset_eq W
  obtain ⟨t, hb, hd, hT⟩ := h.tabled
    (Sum.elim ends (Sum.elim (fun _ : Fin k => s(e 0, e 2)) fun _ : Fin k => s(e 1, e 3))) (by simp)
  have g : Fin (2 ^ k) ≃ (Fin k → Bool) := Fintype.equivOfCardEq (by simp)
  let τ (a x) (z : I → Bool) (c) := t a x (Sum.elim z (Sum.elim (g c) (g c)))
  have split (f : Fin p → ℤ) : ∏ a, f a = (∏ i, f (e i)) * ∏ a ∈ (univ.map e)ᶜ, f a := by
    rw [← prod_mul_prod_compl (univ.map e), prod_map]
  let rest (x : Fin p → X) (z) : ℤ := ∏ a ∈ (univ.map e)ᶜ, (τ a (x a) z 0 : ℤ)
  refine ⟨.mk' (fun F x => ∑ z, ∑ ξ, F ξ * ((∏ i, (τ (e i) (x (e i)) z (ξ i) : ℤ)) * rest x z))
    fun F G => by ext; simp [add_mul, sum_add_distrib], ?_, ?_⟩
  · ext x
    rw [hT, ← (Equiv.sumArrowEquivProdArrow I _ Bool).symm.sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun z _ => ?_
    rw [sum_crossing, ← ((g.prodCongr g).trans (Equiv.sumArrowEquivProdArrow _ _ Bool).symm).sum_comp,
      Fintype.sum_prod_type]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    change _ = ∏ a, (t a (x a) (Sum.elim z (Sum.elim (g u) (g v))) : ℤ)
    rw [split]
    congr 1
    · refine prod_congr rfl fun i _ => congrArg _ (hd _ _ _ _ ?_)
      fin_cases i <;> simp
    · refine prod_congr rfl fun a ha => congrArg _ (hd _ _ _ _ ?_)
      have ne (i) : a ≠ e i := by rintro rfl; simp at ha
      simp [ne]
  · rintro _ F ⟨J, _, _, ends', rfl, A, hA, hAd, hF⟩
    let t' : Fin p → X → (I ⊕ J → Bool) → ℕ := Function.extend e
      (fun i x z => ∑ c, A i c (z ∘ .inr) * τ (e i) x (z ∘ .inl) c) fun a x z => τ a x (z ∘ .inl) 0
    have t1 (i x z) : t' (e i) x z = ∑ c, A i c (z ∘ .inr) * τ (e i) x (z ∘ .inl) c := by
      simp only [t', e.injective.extend_apply]
    have t2 {a} (h : ¬∃ i, e i = a) (x z) : t' a x z = τ a x (z ∘ .inl) 0 := by
      simp only [t', Function.extend_apply' _ _ _ h]
    refine Tabled.wired (ends := Sum.elim ends fun j => (ends' j).map e) (by rw [wires_sumElim]; simp [wiringEdgeMultiset])
      ⟨t', fun a x z => ?_, fun a x z z' hz => ?_, fun x => ?_⟩
    · by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        rw [t1]
        exact (sum_le_card_nsmul _ _ _ fun c _ => Nat.mul_le_mul (hA ..) (hb ..)).trans (by simp [pow_add, mul_comm])
      · rw [t2 ha]; exact (hb ..).trans (Nat.pow_le_pow_right two_pos (by omega))
    · have hτ (c) : τ a x (z ∘ .inl) c = τ a x (z' ∘ .inl) c :=
        hd _ _ _ _ (Sum.forall.2 ⟨fun i => hz (.inl i), fun _ _ => rfl⟩)
      by_cases ha : ∃ i, e i = a
      · obtain ⟨i, rfl⟩ := ha
        simp only [t1, hτ, fun c => hAd i c (z ∘ .inr) (z' ∘ .inr) fun j hj => hz (.inr j) (Sym2.mem_map.2 ⟨i, hj, rfl⟩)]
      · simp only [t2 ha, hτ]
    · rw [← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp, Fintype.sum_prod_type]
      refine sum_congr rfl fun z _ => ?_
      simp only [hF, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun y _ => ?_
      simp only [← mul_assoc, ← sum_mul, ← prod_mul_distrib]
      rw [split]
      congr 1
      · simp only [t1]; push_cast; rw [Fintype.prod_sum]; rfl
      · exact prod_congr rfl fun a ha => by rw [t2 (by simpa using ha)]; rfl

lemma isNetworkOnWiring_single {N : ℕ} (ξ : Fin 4 → Fin N) : IsNetworkOnWiring 0 0 fun ξ' => if ξ = ξ' then 1 else 0 := by
  refine Tabled.wired (ends := fun _ : Fin 0 => s(0, 0)) (by simp)
    ⟨fun i x _ => if ξ i = x then 1 else 0, fun _ _ _ => by dsimp; split <;> simp, fun _ _ _ _ _ => rfl, fun x => ?_⟩
  simp [Fintype.prod_boole, funext_iff]

/-- Predicate for moves used in `Seed.Trees.all_moves`, `Seed.Trees.Deg.card_le`. -/
def Deg (W : Multiset (Sym2 (Fin p))) (d : ℕ) : Prop := ∀ a, (W.map fun e => if a ∈ e then 1 else 0).sum ≤ d

/-- `∀ a b c d, a < b → b < c → c < d → s(a, c) ∈ W → s(b, d) ∉ W`, as used in `Seed.Trees.Flat.apex`, `Seed.Trees.Flat.bough`. -/
def Flat (W : Multiset (Sym2 (Fin p))) : Prop := ∀ a b c d, a < b → b < c → c < d → s(a, c) ∈ W → s(b, d) ∉ W

/-- Construction for moves used in `Seed.Trees.len_le`, `Seed.Trees.len_lt`. -/
def len : Sym2 (Fin p) → ℕ := Sym2.lift ⟨fun a b => a * b + p * Nat.dist a b, fun a b => by
  simp only [Nat.dist_comm a, Nat.mul_comm a]⟩

lemma len_le (e : Sym2 (Fin p)) : len e ≤ 2 * p ^ 2 := by
  induction e with | h a b =>
  have : Nat.dist a b ≤ p := by unfold Nat.dist; omega
  simp only [len, Sym2.lift_mk]
  nlinarith [Nat.mul_le_mul a.2.le b.2.le]

lemma len_lt {a b c d : Fin p} (h1 : a < b) (h2 : b < c) (h3 : c < d) :
    len s(a, b) + len s(c, d) < len s(a, c) + len s(b, d) ∧ len s(b, c) + len s(a, d) < len s(a, c) + len s(b, d) := by
  have key {a b : Fin p} (h : a < b) : (len s(a, b) : ℤ) = a.1 * b.1 + p * (b.1 - a.1) := by
    simp [len, Nat.dist_eq_sub_of_le h.le, h.le]
  have := d.2
  rw [← Nat.cast_lt (α := ℤ), ← Nat.cast_lt (α := ℤ)]
  push_cast
  rw [key h1, key h2, key h3, key (h1.trans h2), key (h2.trans h3), key (h1.trans (h2.trans h3))]
  constructor
  · linarith [mul_pos (show (0 : ℤ) < c.1 - b.1 by omega) (show (0 : ℤ) < 2 * p + a.1 - d.1 by omega)]
  · linarith [mul_pos (show (0 : ℤ) < b.1 - a.1 by omega) (show (0 : ℤ) < d.1 - c.1 by omega)]

/-- Construction for moves used in `Seed.Trees.all_moves`, `Seed.Trees.few_terms_onLegs`. -/
def pieces (p : ℕ) (X : Type) (b d q E : ℕ) : Set ((Fin p → X) → ℤ) :=
  {T | ∃ (c : ℤ) (W : _) (N : _), IsNetworkOnWiring b W N ∧ Deg W d ∧ T = c • N ∧ (Flat W ∧ |c| ≤ q ∨ |c| ≤ E)}

theorem all_moves {q s d B : ℕ} (H : CrossingIsThinCycleCombination k q s) (hq : 0 < q) (t : ℕ) (hT : IsNetworkOnWiring b W T) (hW : Deg W d)
    (ht : (W.map len).sum < t * k) (hb : b + t * k ≤ B) (μ : ℤ) :
    IsSumOfAtMost (pieces p X B d q (2 ^ (3 * k)) ∪ AddMonoidHom.mrange (nsmulAddMonoidHom (α := (Fin p → X) → ℤ) q))
      ((s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k)) (μ • T) := by
  induction t generalizing b W T μ with
  | zero => simp at ht
  | succ t ih =>
  have hY : 2 ^ ((p ^ 2 + 4) * k) ≤ (s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k) := Nat.le_mul_of_pos_left _ (by positivity)
  have hY1 := Nat.one_le_two_pow.trans hY
  rw [pow_succ' (s + 2), mul_assoc]
  generalize (s + 2) ^ t * 2 ^ ((p ^ 2 + 4) * k) = Y at *
  by_cases hflat : Flat (W.filter fun e => k ≤ W.count e)
  · have hc : (W.filter fun e => ¬k ≤ W.count e).card ≤ (p ^ 2 + 4) * k := by
      rw [← Multiset.sum_count_eq_card (s := univ) (by simp)]
      refine (sum_le_card_nsmul _ _ k fun e _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
      · rw [Multiset.count_filter]; split <;> omega
      · exact (Fintype.card_le_of_surjective _ Sym2.mk_surjective).trans (by simp [sq])
    rw [← Multiset.filter_add_not (fun e => k ≤ W.count e) W] at hT hW
    rw [show μ • T = (μ % q) • T + q • (μ / q) • T by
      rw [← natCast_zsmul, smul_smul, ← add_smul, Int.emod_add_mul_ediv]]
    refine (IsSumOfAtMost.add (hT.remove.map (zsmulAddGroupHom _) fun N hN => .inl ⟨_, _, N, IsNetworkOnWiring.le hN (by omega),
      fun a => le_trans ?_ (hW a), rfl, .inl ⟨hflat, ?_⟩⟩) (.of_mem (.inr ⟨_, rfl⟩))).le ?_
    · nlinarith [Nat.pow_le_pow_right two_pos hc]
    · rw [Multiset.map_add, Multiset.sum_add]; omega
    · rw [abs_of_nonneg (Int.emod_nonneg _ (by omega))]; exact (Int.emod_lt_of_pos _ (by omega)).le
  obtain ⟨e, he, h1, h2⟩ : ∃ e : Fin 4 ↪ Fin p, StrictMono e ∧ k ≤ W.count s(e 0, e 2) ∧ k ≤ W.count s(e 1, e 3) := by
    simp only [Flat, not_forall, not_not, Multiset.mem_filter] at hflat
    obtain ⟨a, b, c, d, h1, h2, h3, h4, h5⟩ := hflat
    have : StrictMono ![a, b, c, d] := by simp [h1, h2, h3]
    exact ⟨⟨_, this.injective⟩, this, h4.2, h5.2⟩
  obtain ⟨W, rfl⟩ : ∃ W', W = W' + (.replicate k s(e 0, e 2) + .replicate k s(e 1, e 3)) := by
    refine le_iff_exists_add'.1 (Multiset.le_iff_count.2 fun c => ?_)
    simp only [Multiset.count_add, Multiset.count_replicate]
    split_ifs with h h' h'
    · simp [← h] at h'
    · exact h ▸ h1
    · simpa [← h']
    · simp
  obtain ⟨Λ, rfl, hΛ⟩ := hT.substitute e
  obtain ⟨R, Δ, Z, hR, hΔ, eq⟩ := H μ
  rw [← map_zsmul, eq, map_add, map_add, map_nsmul, show (s + 2) * Y = s * Y + Y + Y by ring]
  refine .add (.add (hR.bind Λ ?_) ?_) ((IsSumOfAtMost.of_mem (.inr ⟨_, rfl⟩)).le hY1)
  · rintro _ ⟨c, F, ⟨u, v, huv, hF⟩, rfl⟩
    rw [map_zsmul]
    refine ih (hΛ _ F hF) (fun a => le_trans ?_ (hW a)) ?_ (by linarith) c
    · by_cases ha : ∃ i, a = e i
      · obtain ⟨i, rfl⟩ := ha
        fin_cases i <;> simp [cycle, huv]
      · simp [cycle, not_exists.1 ha]
    · obtain ⟨l1, l2⟩ := len_lt (@he 0 1 (by decide)) (@he 1 2 (by decide)) (@he 2 3 (by decide))
      simp only [cycle, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate,
        Sym2.map_mk, smul_eq_mul, ← huv] at ht ⊢
      linarith [Nat.mul_le_mul_left u (Nat.add_one_le_iff.2 l1), Nat.mul_le_mul_left v (Nat.add_one_le_iff.2 l2)]
  · refine .of_sum (f := fun ξ => Δ ξ • Λ fun ξ' => if ξ = ξ' then 1 else 0) (fun ξ => .inl ⟨_, _, _,
      (hΛ _ _ (isNetworkOnWiring_single ξ)).le (by nlinarith), fun a => le_trans (by simp) (hW a), rfl, .inr (by simpa using hΔ ξ)⟩)
      (le_trans ?_ hY) ?_
    · simp [← pow_mul]; exact Nat.pow_le_pow_right two_pos (by nlinarith)
    · simp only [← map_zsmul, ← map_sum]
      exact congrArg Λ (pi_eq_sum_univ Δ)

end GaussianFoundations.Seed.Trees

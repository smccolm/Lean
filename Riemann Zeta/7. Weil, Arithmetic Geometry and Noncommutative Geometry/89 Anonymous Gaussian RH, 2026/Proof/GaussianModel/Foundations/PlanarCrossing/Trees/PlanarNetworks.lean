-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Trees.PatchesWiringsGrids

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {p m : ℕ}

/-- `∑ y' with ∀ a ∉ s, y' a = y a, Φ y'`, as used in `Seed.Trees.marginal_eq_mul`, `Seed.Trees.marginal_union₂`. -/
def marg (s : Finset (Fin p)) (Φ : (Fin p → Fin m) → ℕ) (y : Fin p → Fin m) : ℕ :=
  ∑ y' with ∀ a ∉ s, y' a = y a, Φ y'

lemma marginal_eq_mul {s : Finset (Fin p)} {Φ Ψ : (Fin p → Fin m) → ℕ} {y : Fin p → Fin m} {c : ℕ}
    (h : ∀ y', (∀ a ∉ s, y' a = y a) → Φ y' = c * Ψ y') : marg s Φ y = c * marg s Ψ y := by
  rw [marg, marg, mul_sum]; exact sum_congr rfl fun y' hy => h y' (mem_filter.1 hy).2

lemma marginal_union₂ {s t : Finset (Fin p)} (h : Disjoint s t) (Φ : (Fin p → Fin m) → ℕ) (y) :
    marg (s ∪ t) Φ y = marg s (marg t Φ) y := by
  rw [disjoint_left] at h
  unfold marg
  rw [← sum_fiberwise_of_maps_to (g := fun y' a => if a ∈ s then y' a else y a) (t := {y' | ∀ a ∉ s, y' a = y a})
    (by simp +contextual)]
  refine sum_congr rfl fun u hu => sum_congr (ext fun v => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and, mem_union, funext_iff, ← forall_and] at hu ⊢
  exact forall_congr' fun a => by have := hu a; have := @h a; grind

lemma marginal_insert {s : Finset (Fin p)} {a : Fin p} (h : a ∉ s) (Φ : (Fin p → Fin m) → ℕ) (y) :
    marg (insert a s) Φ y = ∑ c, marg s Φ (Function.update y a c) := by
  rw [insert_eq, marginal_union₂ (by simpa), marg, ← sum_image (Function.update_injective y a).injOn]
  exact sum_congr (ext fun v => by simp [Function.update_eq_iff, eq_comm (a := y _)]) fun _ _ => rfl

variable {β : Type} [Fintype β] {B b : ℕ}

lemma Bough.leaf (enc : β → ℕ) (ℓ a : ℕ) (g : ℕ → β → ℕ) (hg : ∀ x s, g x s ≤ 2 ^ b) :
    Bough B b ([a].filter (· < ℓ)) fun x => g (if a < ℓ then enc (x a) else 0) := by
  classical
  by_cases h : a < ℓ
  · rw [List.filter_cons_of_pos (by simpa)]
    exact .inr ⟨fun s c => g (enc c) s, _, fun _ _ => hg .., .leaf, by simp [h]⟩
  · exact .inl ⟨by simp [h], g 0, hg 0, by simp [h]⟩

lemma Bough.cap {b' : ℕ} {vs : List ℕ} {G : (ℕ → β) → β → ℕ} (h : Bough B b vs G) (hv : vs ≠ []) (g : β → ℕ)
    (hg : ∀ s, g s ≤ 2 ^ b') (hB : Fintype.card β * (2 ^ b' * 2 ^ b) ≤ 2 ^ B) :
    ∃ F, Tree B vs.length F ∧ ∀ x, F (vs.map x) = ∑ s, g s * G x s := by
  obtain ⟨M, G₀, hM, h, e⟩ := h.resolve_left fun h => hv h.1
  obtain ⟨F, hF, eF⟩ := h 0 0 (fun ys => ys.head?.elim 0 fun c => ∑ s, g s * M s c)
    (.cap fun c => (sum_le_card_nsmul _ _ _ fun s _ => Nat.mul_le_mul (hg s) (hM s c)).trans hB)
  refine ⟨F, by simpa using hF, fun x => ?_⟩
  have := eF [] (vs.map x) [] rfl (by simp) rfl
  simp only [List.nil_append, List.append_nil, List.head?_cons, Option.elim_some] at this
  simp only [this, e, mul_sum]
  exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

lemma Flat.apex {W : Multiset (Sym2 (Fin p))} (h : Flat W) {i j : Fin p} (hij : i.1 + 1 < j) :
    ∃ k, i < k ∧ k < j ∧ ∀ a c, i ≤ a → a < k → k < c → c ≤ j → s(a, c) ∈ W → a = i ∧ c = j := by
  obtain ⟨k, hk, hmax⟩ := exists_max_image {k | i < k ∧ k < j ∧ (k.1 = i + 1 ∨ s(i, k) ∈ W)} id
    ⟨⟨i + 1, by omega⟩, mem_filter.2 ⟨mem_univ _, Nat.lt_succ_self _, hij, .inl rfl⟩⟩
  simp only [mem_filter, mem_univ, true_and, id] at hk hmax
  refine ⟨k, hk.1, hk.2.1, fun a c h1 h2 h3 h4 hW => ?_⟩
  obtain rfl | h1 := h1.eq_or_lt
  · exact ⟨rfl, by_contra fun h => (hmax c ⟨by omega, by omega, .inr hW⟩).not_gt h3⟩
  · exact (h i a k c h1 h2 h3 (hk.2.2.resolve_left (by omega)) hW).elim

open Classical in
/-- Construction for planar networks used in `Seed.Trees.arc_congr`, `Seed.Trees.Flat.bough`. -/
def arc (f : Fin p → Fin m → ℕ) (rel : Fin p → Fin p → Fin m → Fin m → Prop) (i j : Fin p) (y : Fin p → Fin m) : ℕ :=
  if ∀ a c, i ≤ a → a < c → c ≤ j → rel a c (y a) (y c) then ∏ a ∈ Ico i j, f a (y a) else 0

lemma arc_congr (f : Fin p → Fin m → ℕ) (rel) {i j : Fin p} {y y' : Fin p → Fin m} (h : ∀ a, i ≤ a → a ≤ j → y a = y' a) :
    arc f rel i j y = arc f rel i j y' := by
  classical
  refine if_congr (forall₅_congr fun a c _ _ _ => ?_) (prod_congr rfl fun a ha => ?_) rfl
  · rw [h a, h c] <;> omega
  · rw [mem_Ico] at ha; rw [h a] <;> omega

lemma Flat.bough {W : Multiset (Sym2 (Fin p))} (hW : Flat W) {f : Fin p → ℕ → Fin m → ℕ} {rel} {n : ℕ} (ℓ : ℕ)
    (enc : Fin m × Fin m → ℕ) (hb : ∀ a x y, f a x y ≤ 2 ^ b) (hrel : ∀ a c, s(a, c) ∉ W → ∀ y y' : Fin m, rel a c y y')
    (hn : m ^ 4 ≤ 2 ^ n) (d : ℕ) (i j : Fin p) (hd : 0 < d) (hij : j.1 = i + d) :
    ∃ b' G, b' + n = d * (b + n) ∧ Bough (p * (b + n)) b' ((List.range' i d).filter (· < ℓ)) G ∧ ∀ x y,
      marg (Ioo i j) (arc (fun a => f a (if a.1 < ℓ then enc (x a) else 0)) rel i j) y = G x (y i, y j) := by
  classical
  induction d using Nat.strong_induction_on generalizing i j with | _ d ih =>
  obtain rfl | hd := (Nat.succ_le_of_lt hd).eq_or_lt
  · refine ⟨b, _, by simp, .leaf enc ℓ i (fun x s => if rel i j s.1 s.2 then f i x s.1 else 0)
      fun x s => by split <;> simp [hb], fun x y => ?_⟩
    have e1 : Ioo i j = ∅ := by ext; simp; omega
    have e2 : Ico i j = {i} := by ext; simp; omega
    simp only [e1, marg, notMem_empty, not_false_eq_true, forall_const, ← funext_iff, filter_eq', mem_univ, ite_true,
      sum_singleton, arc, e2, prod_singleton]
    refine if_congr ⟨fun h => h i j le_rfl (by omega) le_rfl, fun h a c _ _ _ => ?_⟩ rfl rfl
    rwa [show a = i by omega, show c = j by omega]
  obtain ⟨k, hik, hkj, hk⟩ := hW.apex (i := i) (j := j) (by omega)
  obtain ⟨d₁, d₂, rfl, hd₁⟩ : ∃ d₁ d₂, d = d₁ + d₂ ∧ k.1 = i + d₁ := ⟨k.1 - i, j.1 - k, by omega, by omega⟩
  obtain ⟨b₁, G₁, hb₁, h₁, e₁⟩ := ih d₁ (by omega) i k (by omega) hd₁
  obtain ⟨b₂, G₂, hb₂, h₂, e₂⟩ := ih d₂ (by omega) k j (by omega) (by omega)
  have := h₁.node (n := n) h₂ (fun a a' s => if a' = (a.2, s.2) ∧ a.1 = s.1 ∧ rel i j s.1 s.2 then 1 else 0)
    (fun _ _ _ => by split <;> simp) (by simp; linarith)
    (by linarith [Nat.mul_le_mul_right (b + n) (show d₁ + d₂ ≤ p by omega), n.zero_le])
  rw [← List.filter_append, hd₁, List.range'_append_1] at this
  refine ⟨_, _, by linarith, this, fun x y => ?_⟩
  specialize e₁ x; specialize e₂ x
  generalize (fun a : Fin p => f a (if a.1 < ℓ then enc (x a) else 0)) = g at e₁ e₂ ⊢
  have factor (y) : arc g rel i j y = (if rel i j (y i) (y j) then 1 else 0) * arc g rel i k y * arc g rel k j y := by
    simp only [arc, ite_zero_mul_ite_zero, one_mul]
    refine if_congr ⟨fun h => ⟨⟨?_, fun a c _ _ _ => ?_⟩, fun a c _ _ _ => ?_⟩, fun h a c h1 h2 h3 => ?_⟩ ?_ rfl
    iterate 3 apply h <;> omega
    · obtain h4 | h4 := le_or_gt c k; exact h.1.2 a c h1 h2 h4
      obtain h5 | h5 := le_or_gt k a; exact h.2 a c h5 h2 h3
      by_cases h6 : s(a, c) ∈ W
      · obtain ⟨rfl, rfl⟩ := hk a c h1 h5 h4 h3 h6; exact h.1.1
      · exact hrel a c h6 _ _
    · rw [← prod_union (Ico_disjoint_Ico_consecutive ..), Ico_union_Ico_eq_Ico hik.le hkj.le]
  have inner (y) : marg (Ioo i k) (marg (Ioo k j) (arc g rel i j)) y =
      (if rel i j (y i) (y j) then 1 else 0) * G₂ x (y k, y j) * G₁ x (y i, y k) := by
    rw [← e₁]
    refine marginal_eq_mul fun u hu => ?_
    rw [← hu i (by simp), ← hu k (by simp), ← hu j (by simp; omega), mul_right_comm, ← e₂]
    refine marginal_eq_mul fun v hv => ?_
    rw [factor, hv i (by simp; omega), hv j (by simp), arc_congr g rel fun a _ _ => hv a (by simp; omega)]
  rw [show Ioo i j = insert k (Ioo i k ∪ Ioo k j) by ext; simp only [mem_insert, mem_union, mem_Ioo]; omega,
    marginal_insert (by simp)]
  simp only [marginal_union₂ (show Disjoint (Ioo i k) (Ioo k j) by simp [disjoint_left]; omega), inner, Function.update_self,
    Function.update_of_ne hik.ne, Function.update_of_ne hkj.ne']
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp [ite_and, mul_comm]

theorem IsConstraintNetwork.tree {W : Multiset (Sym2 (Fin (p + 2)))} {T : (Fin (p + 2) → ℕ) → ℤ} {ℓ n : ℕ} (h : IsConstraintNetwork m b W T)
    (hW : Flat W) (hm : 1 ≤ m) (hn : m ^ 4 ≤ 2 ^ n) (hℓ : 1 ≤ ℓ) (hp : ℓ ≤ p) :
    Expanded m (m * m) ℓ ℓ (((p + 2) * (b + n) + 1) ^ ℓ) ((p + 2) * (b + n) * ℓ) T := by
  classical
  obtain ⟨f, rel, hb, hrel, hT⟩ := h
  have : NeZero m := ⟨by omega⟩
  obtain ⟨b', G, hb', hG, eG⟩ := hW.bough ℓ (fun s => (finProdFinEquiv s).1) hb hrel hn (p + 1) 0 (.last _) (by omega) (by simp)
  have legs : (List.range' (0 : Fin (p + 2)).1 (p + 1)).filter (· < ℓ) = List.range ℓ := by
    have := List.Ico.filter_lt 0 (p + 1) ℓ
    rwa [min_eq_right (by omega), List.Ico.zero_bot ℓ] at this
  rw [legs] at hG
  obtain ⟨F, hF, eF⟩ := hG.cap (by simp; omega) (fun s => f (.last _) 0 s.2) (fun _ => hb ..) <| by
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]
    grw [Nat.pow_le_pow_right hm (show 2 ≤ 4 by omega), hn]
    rw [← pow_add, ← pow_add]
    exact Nat.pow_le_pow_right two_pos (by linarith [n.zero_le])
  rw [List.length_range] at hF
  let dec (c : ℕ) : Fin m × Fin m := finProdFinEquiv.symm (Fin.ofNat _ c)
  obtain ⟨ι, _, ν, N, hc, hN, eN⟩ := hF.digits (m := m * m) dec fun g => by
    rw [sum_range, ← finProdFinEquiv.symm.sum_comp]; simp only [dec, Fin.ofNat_val_eq_self]
  refine ⟨ι, _, ν, N, hc, hN, fun ys hy => ?_⟩
  specialize eG fun a => dec (ys.getD a 0)
  have leg (a : ℕ) : (if a < ℓ then (finProdFinEquiv (dec (ys.getD a 0))).1 else 0) = ys.getD a 0 := by
    split_ifs with h
    · simp only [dec, Equiv.apply_symm_apply, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt ((hy.2 _ (by simp [hy.1, h])).trans_le (Nat.le_mul_self m))
    · rw [List.getD_eq_default]; rw [hy.1]; omega
  simp only [leg] at eG
  rw [hT, ← eN ys hy.1, show ys.map dec = (List.range ℓ).map fun a => dec (ys.getD a 0) from
    List.ext_getElem (by simp [hy.1]) (by simp +contextual), eF, Fintype.sum_prod_type]
  refine congrArg _ ?_
  have all (Φ : (Fin (p + 2) → Fin m) → ℕ) : ∑ y, Φ y = marg (insert 0 (insert (.last _) (Ioo 0 (.last _)))) Φ 0 := by
    rw [eq_univ_of_forall (s := insert _ _) fun a => by simp only [mem_insert, mem_Ioo]; grind]; simp [marg]
  rw [all, marginal_insert (by simp)]
  refine sum_congr rfl fun u _ => ?_
  rw [marginal_insert (by simp)]
  refine sum_congr rfl fun v _ => ?_
  have := eG (Function.update (Function.update 0 0 u) (.last _) v)
  rw [Function.update_of_ne Fin.last_pos.ne, Function.update_self, Function.update_self] at this
  rw [← this]
  refine marginal_eq_mul fun y hy' => ?_
  rw [arc, mul_ite, mul_zero]
  refine if_congr (by simp [Fin.le_last]) ?_ rfl
  rw [show (univ : Finset (Fin (p + 2))) = insert (.last _) (Ico 0 (.last _)) by ext; simp [Fin.le_last],
    prod_insert (by simp), hy' _ (by simp), Function.update_self, List.getD_eq_default _ _ (by simp [hy.1]; omega)]

end GaussianFoundations.Seed.Trees

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Trees.Moves
import GaussianModel.Foundations.PlanarCrossing.Trees.PlaneTreesDigits

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {X : Type} {p b d m : ℕ} {W : Multiset (Sym2 (Fin p))}

lemma deg_wires_iff_card_le {I : Type} [Fintype I] (ends : I → Sym2 (Fin p)) : Deg (wiringEdgeMultiset ends) d ↔ ∀ a, #{i | a ∈ ends i} ≤ d := by
  simp only [Deg, wiringEdgeMultiset, Multiset.map_map, card_filter]; rfl

lemma Deg.card_le (h : Deg W d) : W.card ≤ p * d := by
  classical
  obtain ⟨I, _, ends, rfl⟩ := exists_wiringEdgeMultiset_eq W
  rw [card_wires_eq_card]
  refine le_trans (card_le_card fun i _ => ?_) ((card_biUnion_le_card_mul univ _ d fun a _ => (deg_wires_iff_card_le _).1 h a).trans
    (by simp))
  simpa using ⟨_, Sym2.out_fst_mem (ends i)⟩

lemma isNetworkOnWiring_of_isPatch {n Q ℓ : ℕ} {F : List ℕ → ℕ} (h : IsPatch (2 ^ n) Q ℓ F) (hp : Q ≤ p) :
    ∃ (W : _) (T : (Fin p → ℕ) → ℤ), IsNetworkOnWiring 0 W T ∧ Deg W (10 * n) ∧
      ∀ ys, Below (2 ^ n) ℓ ys → T (fun a => ys.getD a 0) = F ys := by
  classical
  obtain ⟨q, nb, ok, hQ, hc, hs, hF⟩ := h
  let e : Fin ℓ ⊕ Fin q ↪ Fin p := finSumFinEquiv.toEmbedding.trans (Fin.castLEEmb (hQ.trans hp))
  have he (i) : (e (.inl i)).1 = i := rfl
  clear_value e
  have g : (Fin n → Bool) ≃ Fin (2 ^ n) := Fintype.equivOfCardEq (by simp)
  let J := {w : (Fin ℓ ⊕ Fin q) × (Fin ℓ ⊕ Fin q) // w.2 ∈ insert w.1 (nb w.1)}
  let val (z : J × Fin n → Bool) (w : J) := g fun i => z (w, i)
  let own (z a) := val z ⟨(a, a), mem_insert_self ..⟩
  refine ⟨_, _, Tabled.wired (ends := fun i : J × Fin n => s(e i.1.1.1, e i.1.1.2)) rfl (tabled_card e
    (fun a x z => (∀ c h, val z ⟨(a, c), h⟩ = own z a) ∧ (a.isLeft → (own z a).1 = x) ∧
      ∀ c h, c ∈ nb a → ok a c (own z a) (val z ⟨(c, a), h⟩)) fun a x z z' hz => ?_), (deg_wires_iff_card_le _).2 fun a => ?_,
    fun ys hy => ?_⟩
  · have h1 (c h) : val z ⟨(a, c), h⟩ = val z' ⟨(a, c), h⟩ := congrArg g (funext fun i => hz _ (by simp))
    have h2 (c h) : val z ⟨(c, a), h⟩ = val z' ⟨(c, a), h⟩ := congrArg g (funext fun i => hz _ (by simp))
    simp only [own, h1, h2]; exact id
  · by_cases ha : ∃ c, a = e c
    · obtain ⟨a, rfl⟩ := ha
      refine (card_le_card_of_injOn (t := ({a} ×ˢ insert a (nb a) ∪ insert a (nb a) ×ˢ {a}) ×ˢ (univ : Finset (Fin n)))
        (Prod.map Subtype.val id) ?_ (Subtype.val_injective.prodMap Function.injective_id).injOn).trans ?_
      · rintro ⟨⟨⟨u, v⟩, h⟩, i⟩ h'
        have := hs u v
        simp only [mem_coe, mem_filter, mem_product, mem_union, mem_insert, mem_singleton, mem_univ, Prod.map_apply,
          Sym2.mem_iff, e.apply_eq_iff_eq] at h h' ⊢
        grind
      · rw [card_product, card_fin]
        refine Nat.mul_le_mul_right _ ((card_union_le _ _).trans ?_)
        simp only [card_product, card_singleton]
        linarith [card_insert_le a (nb a), hc a]
    · simp [not_exists.1 ha]
  · rw [hF ys hy]
    refine congrArg Nat.cast (Eq.symm ?_)
    have lt (ζ : Fin q → Fin (2 ^ n)) (a : Fin ℓ ⊕ Fin q) : assign ys ζ a < 2 ^ n := by
      rcases a with a | a
      · exact hy.2 _ (by simp [assign, hy.1])
      · exact (ζ a).2
    choose A hA using fun ζ a => (⟨⟨_, lt ζ a⟩, rfl⟩ : ∃ y : Fin (2 ^ n), y.1 = assign ys ζ a)
    refine Nat.card_eq_of_bijective (fun ζ => ⟨fun i => g.symm (A ζ.1 i.1.1.1) i.2, fun a => ⟨fun _ _ => rfl, ?_,
      fun c _ h => by simpa [own, val, hA] using ζ.2 a c h⟩⟩) ⟨fun ζ ζ' h => ?_, ?_⟩
    · rcases a with a | a <;> simp [own, val, assign, he, hA]
    · ext a
      simpa [own, val, assign, hA] using congrArg (fun z => (own z.1 (.inr a)).1) h
    · rintro ⟨z, hz⟩
      have key (a) : assign ys (fun a => own z (.inr a)) a = own z a := by
        rcases a with a | a
        · simp only [(hz (.inl a)).2.1 rfl, he]; rfl
        · rfl
      refine ⟨⟨fun a => own z (.inr a), fun a c h => ?_⟩, Subtype.ext (funext fun ⟨⟨⟨a, c⟩, h⟩, i⟩ => ?_)⟩
      · have h' := mem_insert_of_mem (b := c) (hs a c h)
        rw [key, key, ← (hz c).1 a h']; exact (hz a).2.2 c h' h
      · simp only [Fin.ext ((hA _ a).trans (key a)), ← (hz a).1 c h]; simp [val]

open Classical in
/-- Predicate for patches wirings grids used in `Seed.Trees.IsConstraintNetwork.grid`, `Seed.Trees.IsNetworkOnWiring.isConstraintNetwork_of_network`. -/
def IsConstraintNetwork (m b : ℕ) (W : Multiset (Sym2 (Fin p))) (T : (Fin p → X) → ℤ) : Prop :=
  ∃ (f : Fin p → X → Fin m → ℕ) (rel : Fin p → Fin p → Fin m → Fin m → Prop), (∀ a x y, f a x y ≤ 2 ^ b) ∧
    (∀ a c, s(a, c) ∉ W → ∀ y y', rel a c y y') ∧
    ∀ x, T x = (∑ y : Fin p → Fin m, if ∀ a c, a < c → rel a c (y a) (y c) then ∏ a, f a (x a) (y a) else 0 : ℕ)

lemma IsNetworkOnWiring.isConstraintNetwork_of_network {T : (Fin p → X) → ℤ} (h : IsNetworkOnWiring b W T) (hW : Deg W d) : IsConstraintNetwork (2 ^ d) b W T := by
  obtain ⟨I, _, _, ends, rfl, t, hb, hd, hT⟩ := h
  have emb (a) : ({i // a ∈ ends i} → Bool) ↪ Fin (2 ^ d) := (Function.Embedding.nonempty_of_card_le (by
    simpa [Fintype.card_subtype] using Nat.pow_le_pow_right two_pos ((deg_wires_iff_card_le _).1 hW a))).some
  let enc (a) (z : I → Bool) := emb a fun i => z i
  have henc (a z z') : enc a z = enc a z' ↔ ∀ i, a ∈ ends i → z i = z' i := by simp [enc, funext_iff]
  have hf (a x z) : Function.extend (enc a) (t a x) 0 (enc a z) = t a x z :=
    Function.FactorsThrough.extend_apply (fun z z' h => hd _ _ _ _ ((henc ..).1 h)) _ _
  refine ⟨fun a x => Function.extend (enc a) (t a x) 0,
    fun a c y y' => ∀ z z', enc a z = y → enc c z' = y' → ∀ i, ends i = s(a, c) → z i = z' i, fun a x y => ?_,
    fun a c h _ _ _ _ _ _ i hi => (h (by simpa [wiringEdgeMultiset] using ⟨i, hi⟩)).elim, fun x => ?_⟩
  · by_cases h : ∃ z, enc a z = y
    · obtain ⟨z, rfl⟩ := h; exact (hf ..).trans_le (hb ..)
    · exact (Function.extend_apply' _ _ _ h).trans_le (Nat.zero_le _)
  rw [hT]
  simp only [← Nat.cast_prod, ← Nat.cast_sum]
  refine congrArg _ (Fintype.sum_of_injective (fun z a => enc a z)
    (fun z z' h => funext fun i => (henc ..).1 (congrFun h _) i (Sym2.out_fst_mem _)) _ _ (fun y hy => ?_) fun z => ?_)
  · refine ite_eq_right_iff.2 fun hrel => by_contra fun h0 => hy ?_
    have ex (a) : ∃ z, enc a z = y a := by_contra fun h => h0 (prod_eq_zero (mem_univ a) (Function.extend_apply' _ _ _ h))
    choose z hz using ex
    refine ⟨fun i => z (ends i).out.1 i, funext fun a => ((henc a (fun i => z (ends i).out.1 i) _).2 fun i hi => ?_).trans (hz a)⟩
    rcases lt_trichotomy (ends i).out.1 a with h | h | h
    · exact hrel _ _ h _ _ (hz _) (hz _) i ((Sym2.mem_and_mem_iff h.ne).1 ⟨Sym2.out_fst_mem _, hi⟩)
    · rw [h]
    · exact (hrel _ _ h _ _ (hz _) (hz _) i ((Sym2.mem_and_mem_iff h.ne).1 ⟨hi, Sym2.out_fst_mem _⟩)).symm
  · simp only [hf]
    refine (ite_eq_left fun a c _ u v hu hv i hi => ?_).symm
    rw [(henc ..).1 hu i (by simp [hi]), (henc ..).1 hv i (by simp [hi])]

/-- Predicate for patches wirings grids used in `Seed.Trees.IsConstraintNetwork.grid`, `Seed.Trees.IsConstraintNetwork.tree`. -/
def Expanded (m₀ m ℓ k s b : ℕ) (T : (Fin p → ℕ) → ℤ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (ν : ι → ℕ) (N : ι → List ℕ → ℕ), Fintype.card ι = s ∧
    (∀ i, ν i ≤ b ∧ Plane m k ℓ (N i)) ∧ ∀ ys, Below m₀ ℓ ys → T (fun a => ys.getD a 0) = (∑ i, 2 ^ ν i * N i ys : ℕ)

lemma IsConstraintNetwork.grid (grid : GridClaim) {ℓ : ℕ} {T : (Fin p → ℕ) → ℤ} (h : IsConstraintNetwork m b W T) (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ) :
    Expanded m (m ^ 4) ℓ (4 * (ℓ + p + 1) * (p * p + 1)) ((b + 1) ^ p) (b * p) T := by
  classical
  obtain ⟨f, rel, hb, -, hT⟩ := h
  have : NeZero ℓ := ⟨by omega⟩
  let test (δ : Fin p → Fin (b + 1)) (c : Fin p × Fin p) (v : Fin ℓ ⊕ Fin p → ℕ) : Prop :=
    ∀ y y' : Fin m, v (.inr c.1) = y → v (.inr c.2) = y' → (c.1 < c.2 → rel c.1 c.2 y y') ∧
      (f c.1 (if c.1.1 < ℓ then v (.inl (Fin.ofNat ℓ c.1)) else 0) y).testBit (δ c.1)
  choose N hN eN using fun δ => grid m ℓ p (p * p) 3 (fun c => test δ (finProdFinEquiv.symm c)) hm hℓ fun c => by
    generalize finProdFinEquiv.symm c = c
    exact ⟨{.inr c.1, .inr c.2, .inl (Fin.ofNat ℓ c.1)}, card_le_three, fun v v' h => by
      simp only [test, h (.inr c.1) (by simp), h (.inr c.2) (by simp), h (.inl (Fin.ofNat ℓ c.1)) (by simp)]⟩
  refine ⟨Fin p → Fin (b + 1), inferInstance, fun δ => ∑ a, (δ a).1, N, by simp, fun δ =>
    ⟨(sum_le_card_nsmul _ _ b fun a _ => Fin.is_le _).trans (by simp [mul_comm]), hN δ⟩, fun ys hy => ?_⟩
  have leg (y : Fin p → Fin m) (a : Fin p) : (if a.1 < ℓ then assign ys y (.inl (Fin.ofNat ℓ a)) else 0) = ys.getD a 0 := by
    split_ifs with h
    · simp only [assign, Sum.elim_inl, Fin.val_ofNat, Nat.mod_eq_of_lt h]
    · rw [List.getD_eq_default]; rw [hy.1]; omega
  have key (δ) (y : Fin p → Fin m) : (∀ c, test δ (finProdFinEquiv.symm c) (assign ys y)) ↔
      (∀ a c, a < c → rel a c (y a) (y c)) ∧ ∀ a : Fin p, (f a (ys.getD a 0) (y a)).testBit (δ a) := by
    rw [finProdFinEquiv.symm.forall_congr_right (q := fun c => test δ c (assign ys y))]
    simp only [test, leg]
    simp only [assign, Sum.elim_inr, Fin.val_inj, Prod.forall]
    exact ⟨fun h => ⟨fun a c => (h a c _ _ rfl rfl).1, fun a => (h a a _ _ rfl rfl).2⟩,
      by rintro h a c _ _ rfl rfl; exact ⟨h.1 a c, h.2 a⟩⟩
  rw [hT]
  refine congrArg _ ?_
  simp only [eN _ ys hy, key, Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs with h
  · rw [← prod_congr rfl fun a _ => sum_digits (hb ..), Fintype.prod_sum]
    refine sum_congr rfl fun δ _ => ?_
    simp only [prod_mul_distrib, prod_pow_eq_pow_sum, and_iff_right h, Bool.toNat, Bool.cond_eq_ite, Fintype.prod_boole]
    congr
  · simp only [h]; simp

end GaussianFoundations.Seed.Trees

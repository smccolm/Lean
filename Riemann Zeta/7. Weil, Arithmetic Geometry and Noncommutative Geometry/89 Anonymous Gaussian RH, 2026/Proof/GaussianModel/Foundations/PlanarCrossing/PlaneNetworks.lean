-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical Finset

namespace GaussianFoundations.Seed

variable {m m' k k' ℓ i j : ℕ} {F G : List ℕ → ℕ} {u v : List ℕ}

lemma Below.mono (h : Below m ℓ u) (hm : m ≤ m') : Below m' ℓ u := ⟨h.1, fun y hy => (h.2 y hy).trans_le hm⟩

lemma Below.one (hu : Below m i u) (hv : Below m j v) {a : ℕ} (ha : a < m) : Below m (i + j + 1) (u ++ a :: v) := by
  unfold Below at *; grind

lemma Below.two (hu : Below m i u) (hv : Below m j v) {a b : ℕ} (ha : a < m) (hb : b < m) :
    Below m (i + j + 2) (u ++ a :: b :: v) := by
  unfold Below at *; grind

lemma Plane.congr (h : Plane m k ℓ F) (e : ∀ ys, Below m ℓ ys → G ys = F ys) : Plane m k ℓ G := by
  cases h with
  | cap h => exact .cap fun a ha => by rw [e _ (by simpa [Below])]; exact h a ha
  | merge t hG h => exact .merge t hG fun u v hu hv a ha b hb => by rw [e _ (hu.two hv ha hb), h u v hu hv a ha b hb]
  | split t hG h => exact .split t hG fun u v hu hv a ha => by rw [e _ (hu.one hv ha), h u v hu hv a ha]

lemma Plane.mono (h : Plane m k ℓ F) (hk : k ≤ k') : Plane m k' ℓ F := by
  induction h generalizing k' with
  | cap h => obtain _ | k' := k'; omega; exact .cap h
  | merge t hG h ih => obtain _ | k' := k'; omega; exact .merge t (ih (by omega)) h
  | split t hG h ih => obtain _ | k' := k'; omega; exact .split t (ih (by omega)) h

lemma Plane.le_pow (h : Plane m k ℓ F) (hm : 1 ≤ m) {ys : List ℕ} (hy : Below m ℓ ys) : F ys ≤ m ^ (2 * k) := by
  have cut {i j : ℕ} {ys : List ℕ} (h : Below m (i + j + 1) ys) :
      ∃ u a v, ys = u ++ a :: v ∧ Below m i u ∧ a < m ∧ Below m j v := by
    have hi : i < ys.length := by rw [h.1]; omega
    exact ⟨ys.take i, ys[i], ys.drop (i + 1), by simp, ⟨by simp; omega, fun y hy => h.2 y (List.mem_of_mem_take hy)⟩,
      h.2 _ (by simp), by simp [h.1], fun y hy => h.2 y (List.mem_of_mem_drop hy)⟩
  have bd {f : ℕ → ℕ} {B : ℕ} (h : ∀ c < m, f c ≤ B) : ∑ c ∈ range m, f c ≤ m * B := by
    simpa using sum_le_card_nsmul (range m) f B fun c hc => h c (mem_range.1 hc)
  induction h generalizing ys with
  | cap h =>
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hy.1
    exact (h a (hy.2 a (by simp))).trans (Nat.one_le_pow _ _ hm)
  | @merge k i j F G t hG h ih =>
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := cut (j := j + 1) hy
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
    have hb := hv.2 b (by simp)
    have hv : Below m j v := by unfold Below at hv ⊢; grind
    rw [h u v hu hv a ha b hb]
    refine (bd (B := m ^ (2 * k)) fun c hc => ?_).trans ?_
    · split; exact ih (hu.one hv hc); simp
    · rw [← pow_succ']; exact Nat.pow_le_pow_right hm (by omega)
  | @split k i j F G t hG h ih =>
    obtain ⟨u, a, v, rfl, hu, ha, hv⟩ := cut hy
    rw [h u v hu hv a ha]
    refine (bd fun b hb => bd (B := m ^ (2 * k)) fun c hc => ?_).trans (by ring_nf; rfl)
    split; exact ih (hu.two hv hb hc); simp

lemma Plane.widen (h : Plane m k ℓ F) (hm : m ≤ m') :
    Plane m' k ℓ fun ys => if ∀ y ∈ ys, y < m then F ys else 0 := by
  have ext (f : ℕ → ℕ) : ∑ c ∈ range m, f c = ∑ c ∈ range m', if c < m then f c else 0 := by
    rw [← sum_filter]; congr 1; ext; simp; omega
  induction h with
  | cap h => exact .cap fun a _ => by simp; split; exact h a ‹_›; simp
  | merge t hG h ih =>
    refine .merge (fun a b c => a < m ∧ b < m ∧ t a b c) ih fun u v hu hv a _ b _ => ?_
    simp only [List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq]
    split_ifs with H
    · rw [h u v ⟨hu.1, H.1⟩ ⟨hv.1, H.2.2.2⟩ a H.2.1 b H.2.2.1, ext]
      exact sum_congr rfl fun c _ => by split_ifs <;> tauto
    · exact (sum_eq_zero fun c _ => by split_ifs <;> tauto).symm
  | split t hG h ih =>
    refine .split (fun a b c => a < m ∧ t a b c) ih fun u v hu hv a _ => ?_
    simp only [List.forall_mem_append, List.forall_mem_cons, decide_eq_true_eq]
    split_ifs with H
    · rw [h u v ⟨hu.1, H.1⟩ ⟨hv.1, H.2.2⟩ a H.2.1, ext]
      refine sum_congr rfl fun b _ => ?_
      split_ifs
      · rw [ext]; exact sum_congr rfl fun c _ => by split_ifs <;> tauto
      · exact (sum_eq_zero fun c _ => by split_ifs <;> tauto).symm
    · exact (sum_eq_zero fun b _ => sum_eq_zero fun c _ => by split_ifs <;> tauto).symm

lemma Plane.exists_widen (h : Plane m k ℓ F) (hm : m ≤ m') :
    ∃ G, Plane m' k ℓ G ∧ ∀ ys, Below m ℓ ys → G ys = F ys :=
  ⟨_, h.widen hm, fun _ hy => ite_eq_left hy.2⟩

lemma Plane.exists_merge (h : Plane m k (i + j + 1) G) (t : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ) :
    ∃ F, Plane m (k + 1) (i + j + 2) F ∧ ∀ u v a b, u.length = i → f a b < m →
      F (u ++ a :: b :: v) = if t a b then G (u ++ f a b :: v) else 0 := by
  let T : ℕ → ℕ → ℕ → Bool := fun a b c => c = f a b ∧ t a b
  obtain ⟨F, hF⟩ : ∃ F : List ℕ → ℕ, ∀ u v a b, u.length = i →
      F (u ++ a :: b :: v) = ∑ c ∈ range m, if T a b c then G (u ++ c :: v) else 0 :=
    ⟨fun l => ∑ c ∈ range m, if T (l.drop i).headI (l.drop i).tail.headI c then
      G (l.take i ++ c :: (l.drop i).tail.tail) else 0, fun u v a b hu => by
        simp only [List.drop_left' hu, List.take_left' hu]; rfl⟩
  refine ⟨F, .merge T h fun u v hu _ a _ b _ => hF u v a b hu.1, fun u v a b hu hf => ?_⟩
  simp [hF u v a b hu, T, ite_and, hf]

lemma Plane.exists_split (h : Plane m k (i + j + 2) G) (t : ℕ → ℕ → Prop) (f : ℕ → ℕ) :
    ∃ F, Plane m (k + 1) (i + j + 1) F ∧ ∀ u v a, u.length = i → f a < m →
      F (u ++ a :: v) = ∑ c ∈ range m, if t a c then G (u ++ f a :: c :: v) else 0 := by
  let T : ℕ → ℕ → ℕ → Bool := fun a b c => b = f a ∧ t a c
  obtain ⟨F, hF⟩ : ∃ F : List ℕ → ℕ, ∀ u v a, u.length = i →
      F (u ++ a :: v) = ∑ b ∈ range m, ∑ c ∈ range m, if T a b c then G (u ++ b :: c :: v) else 0 :=
    ⟨fun l => ∑ b ∈ range m, ∑ c ∈ range m, if T (l.drop i).headI b c then
      G (l.take i ++ b :: c :: (l.drop i).tail) else 0, fun u v a hu => by
        simp only [List.drop_left' hu, List.take_left' hu]; rfl⟩
  refine ⟨F, .split T h fun u v hu _ a _ => hF u v a hu.1, fun u v a hu hf => ?_⟩
  simp [hF u v a hu, T, ite_and, hf]

/-- `∃ G, Plane m' k ℓ G ∧ ∀ ys, Below m ℓ ys → G ys = F ys`, as used in `Seed.Drawn.imp`, `Seed.Drawn.row`. -/
def Drawn (m m' k ℓ : ℕ) (F : List ℕ → ℕ) : Prop := ∃ G, Plane m' k ℓ G ∧ ∀ ys, Below m ℓ ys → G ys = F ys

lemma Drawn.imp (h : Drawn m m' k ℓ F) (hk : k ≤ k') (e : ∀ ys, Below m ℓ ys → F ys = G ys) : Drawn m m' k' ℓ G := by
  obtain ⟨H, h, e'⟩ := h
  exact ⟨H, h.mono hk, fun ys hy => (e' ys hy).trans (e ys hy)⟩

lemma plane_one (hm : 1 ≤ m) (ℓ : ℕ) : Plane m (ℓ + 1) (ℓ + 1) fun _ => 1 := by
  induction ℓ with
  | zero => exact .cap fun _ _ => le_rfl
  | succ ℓ ih =>
    exact Plane.merge (i := ℓ) (j := 0) (fun _ _ c => c = 0) ih fun _ _ _ _ _ _ _ _ => by simp [show 0 < m from hm]

lemma Below.exists_concat (h : Below m (ℓ + 1) u) : ∃ v a, u = v ++ [a] ∧ Below m ℓ v ∧ a < m := by
  obtain rfl | ⟨v, a, rfl⟩ := u.eq_nil_or_concat'
  · simp [Below] at h
  · exact ⟨v, a, rfl, by unfold Below at *; grind, h.2 a (by simp)⟩

lemma Drawn.sum_last (h : Drawn m m' k (ℓ + 2) F) (hm : m ≤ m') :
    Drawn m m' (k + 1) (ℓ + 1) fun ys => ∑ z : Fin m, F (ys ++ [z.1]) := by
  obtain ⟨G, hG, e⟩ := h
  obtain ⟨H, hH, e'⟩ := Plane.exists_split (i := ℓ) (j := 0) hG (fun _ c => c < m) id
  refine ⟨H, hH, fun ys hy => ?_⟩
  obtain ⟨u, a, rfl, hu, ha⟩ := hy.exists_concat
  dsimp only
  rw [e' u [] a hu.1 (ha.trans_le hm), Fin.sum_univ_eq_sum_range (fun z => F (u ++ [a] ++ [z]))]
  refine (sum_subset_zero_on_sdiff (range_mono hm) (by simp; omega) fun c hc => ?_).symm
  rw [mem_range] at hc
  simpa [hc] using (e _ (hu.two (v := []) (j := 0) (by simp [Below]) ha hc)).symm

lemma Drawn.sum_lasts {q : ℕ} (h : Drawn m m' k (ℓ + q + 1) F) (hm : m ≤ m') :
    Drawn m m' (k + q) (ℓ + 1) fun ys => ∑ z : Fin q → Fin m, F (ys ++ List.ofFn fun i => (z i).1) := by
  induction q generalizing ℓ with
  | zero => simpa using h
  | succ q ih =>
    rw [show ℓ + (q + 1) = ℓ + 1 + q by omega] at h
    refine ((ih h).sum_last hm).imp le_rfl fun ys _ => ?_
    rw [← (Fin.consEquiv fun _ : Fin (q + 1) => Fin m).sum_comp, Fintype.sum_prod_type]
    simp

lemma Drawn.row (h : Drawn m m' k (ℓ + 1) F) {D : ℕ} (hm : 1 ≤ m) (hD : 1 ≤ D) (hm' : m * D ≤ m')
    (ok : ℕ → ℕ → ℕ → Prop) : Drawn m m' (k + 2 * (ℓ + 1)) (ℓ + 1)
      fun ys => ∑ σ ∈ range D, if ∀ p ≤ ℓ, ok σ p (ys.getD p 0) then F ys else 0 := by
  obtain ⟨G, hG, e⟩ := h
  have h1 : m ≤ m' := by nlinarith
  have h2 : D ≤ m' := by nlinarith
  have key (j : ℕ) : ∀ i, i + j = ℓ → ∃ H, Plane m' (k + 2 * j + 1) (ℓ + 2) H ∧ ∀ u v, Below m (i + 1) u →
      Below m j v → ∀ σ < D, H (u ++ σ :: v) =
        if ∀ p ≤ ℓ, i < p → ok σ p ((u ++ v).getD p 0) then F (u ++ v) else 0 := by
    induction j with
    | zero =>
      rintro i (rfl : i = ℓ)
      obtain ⟨H, hH, e'⟩ := Plane.exists_merge (i := i) (j := 0) hG (fun _ _ => True) fun a _ => a
      refine ⟨H, hH, fun u v hu hv σ _ => ?_⟩
      obtain rfl := List.length_eq_zero_iff.1 hv.1
      rw [ite_eq_left (by omega), List.append_nil, ← e u hu]
      obtain ⟨u, a, rfl, hu, ha⟩ := hu.exists_concat
      simpa using e' u [] a σ hu.1 (by omega)
    | succ j ih =>
      intro i hi
      obtain ⟨H, hH, eH⟩ := ih (i + 1) (by omega)
      obtain rfl : ℓ = i + 1 + j := by omega
      obtain ⟨H₁, hH₁, e₁⟩ := hH.exists_split (fun a c => c = a / m) (· % m)
      obtain ⟨H₂, hH₂, e₂⟩ := hH₁.exists_merge (fun σ y => ok σ (i + 1) y) fun σ y => y + m * σ
      refine ⟨H₂, hH₂, fun u v hu hv σ hσ => ?_⟩
      obtain ⟨y, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
      have hy := hv.2 y (by simp)
      have a1 : (y + m * σ) % m = y := by simp [Nat.mod_eq_of_lt hy]
      have a2 : (y + m * σ) / m = σ := by rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hy, zero_add]
      have a3 := eH (u ++ [y]) v (hu.one (j := 0) (by simp [Below]) hy)
        ⟨by simpa using hv.1, fun z hz => hv.2 z (by simp [hz])⟩ σ hσ
      have a4 : (u ++ y :: v).getD (i + 1) 0 = y := by simp [← hu.1]
      simp only [List.append_assoc, List.singleton_append] at a3
      rw [e₂ u v σ y hu.1 (by nlinarith), e₁ u v _ hu.1 (by rw [a1]; omega), a1, a2,
        sum_eq_single_of_mem σ (mem_range.2 (by omega)) (by simp +contextual)]
      simp only [↓reduceIte, a3, ← ite_and]
      refine if_congr ⟨fun ⟨a, b⟩ p hp hip => ?_, fun h => ⟨a4 ▸ h (i + 1) (by omega) (by omega),
        fun p hp hip => h p hp (by omega)⟩⟩ rfl rfl
      obtain rfl | hlt : p = i + 1 ∨ i + 1 < p := by omega
      · rwa [a4]
      · exact b p hp hlt
  obtain ⟨H, hH, eH⟩ := key ℓ 0 (zero_add _)
  obtain ⟨H₁, hH₁, e₁⟩ := Plane.exists_split (i := 0) (j := ℓ) (by rw [zero_add]; exact hH)
    (fun y σ => σ < D ∧ ok σ 0 y) id
  refine ⟨H₁, by rwa [zero_add] at hH₁, fun ys hv => ?_⟩
  obtain ⟨y, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv.1
  have hy := hv.2 y (by simp)
  refine (e₁ [] v y rfl (hy.trans_le h1)).trans
    (sum_subset_zero_on_sdiff (range_mono h2) (by simp; omega) fun σ hσ => ?_).symm
  rw [mem_range] at hσ
  have := eH [y] v (by simpa [Below]) ⟨by simpa using hv.1, fun z hz => hv.2 z (by simp [hz])⟩ σ hσ
  simp only [List.singleton_append] at this
  simp only [List.nil_append, id, this]
  have : (∀ p ≤ ℓ, ok σ p ((y :: v).getD p 0)) ↔ ok σ 0 y ∧ ∀ p ≤ ℓ, 0 < p → ok σ p ((y :: v).getD p 0) :=
    ⟨fun h => ⟨h 0 (by omega), fun p hp _ => h p hp⟩, fun h p hp => by cases p; exact h.1; exact h.2 _ hp (by omega)⟩
  split_ifs <;> first | rfl | tauto

theorem gridClaim : GridClaim := by
  intro m ℓ q s a test hm hℓ hS
  obtain ⟨ℓ, rfl⟩ : ∃ l, ℓ = l + 1 := ⟨ℓ - 1, by omega⟩
  let pos : Fin (ℓ + 1) ⊕ Fin q → ℕ := fun p => finSumFinEquiv p
  have hpos (p) : pos p ≤ ℓ + q := by have := (finSumFinEquiv p).2; simp only [pos]; omega
  have key (T : Finset (Fin s)) : Drawn m (m ^ (a + 1)) ((2 * T.card + 1) * (ℓ + q + 1)) (ℓ + q + 1)
      fun ys => if ∀ c ∈ T, test c fun p => ys.getD (pos p) 0 then 1 else 0 := by
    induction T using Finset.induction with
    | empty => exact ⟨_, (plane_one (Nat.one_le_pow _ _ hm) _).mono (by simp), by simp⟩
    | insert c T hc ih =>
      obtain ⟨S, hSa, hdep⟩ := hS c
      have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
      let code := Fintype.equivFin (S → Fin m)
      let full (z : S → Fin m) (p) : ℕ := if h : p ∈ S then z ⟨p, h⟩ else 0
      obtain ⟨ok, hok⟩ : ∃ ok : ℕ → ℕ → ℕ → Prop, ∀ z i y,
          ok (code z) i y ↔ test c (full z) ∧ ∀ p : S, pos p = i → (z p).1 = y :=
        ⟨fun σ i y => ∃ z, (code z).1 = σ ∧ test c (full z) ∧ ∀ p : S, pos p = i → (z p).1 = y, fun z i y => by
          simp only [Fin.val_inj, code.apply_eq_iff_eq, exists_eq_left]⟩
      refine (ih.row (D := Fintype.card (S → Fin m)) hm Fintype.card_pos ?_ ok).imp ?_ fun ys hy => ?_
      · rw [pow_succ']; gcongr; simpa using Nat.pow_le_pow_right hm hSa
      · rw [card_insert_of_notMem hc]; ring_nf; rfl
      · let z : S → Fin m := fun p => ⟨ys.getD (pos p) 0, by
          rw [List.getD_eq_getElem _ _ (by rw [hy.1]; exact Nat.lt_succ_of_le (hpos _))]; exact hy.2 _ (by simp)⟩
        have hz : test c (full z) = test c fun p => ys.getD (pos p) 0 := hdep fun p hp => dite_eq_left hp
        have e (z') : (∀ p ≤ ℓ + q, ok (code z') p (ys.getD p 0)) ↔ z' = z ∧ test c (full z') := by
          simp only [hok]
          exact ⟨fun h => ⟨funext fun p => Fin.ext ((h _ (hpos p)).2 p rfl), (h 0 (Nat.zero_le _)).1⟩,
            fun h i _ => ⟨h.2, fun p e => by rw [h.1, ← e]⟩⟩
        rw [sum_range, ← code.sum_comp]
        simp only [e, ite_and, sum_ite_eq', mem_univ, ↓reduceIte, hz, forall_mem_insert]
  refine ((key univ).sum_lasts (Nat.le_self_pow (by omega) m)).imp ?_ fun ys hy => ?_
  · simp only [card_univ, Fintype.card_fin]; nlinarith [Nat.zero_le (s * ℓ), Nat.zero_le (s * q)]
  · have (z : Fin q → Fin m) : (fun p => (ys ++ List.ofFn fun i => (z i).1).getD (pos p) 0) = assign ys z := by
      ext (p | p)
      · exact List.getD_append _ _ _ _ (by rw [hy.1]; exact p.2)
      · rw [List.getD_append_right _ _ _ _ (by simp [pos, hy.1])]; simp [pos, hy.1, assign]
    simp only [this]
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype]

end GaussianFoundations.Seed

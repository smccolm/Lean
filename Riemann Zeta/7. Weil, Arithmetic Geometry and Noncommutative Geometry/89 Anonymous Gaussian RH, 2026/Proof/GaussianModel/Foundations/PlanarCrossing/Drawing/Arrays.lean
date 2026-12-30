-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Drawing.Sums

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E A : Type} {bd : ℕ ⊕ E → ℕ} {l u v B : List (Port (ℕ ⊕ E))} {ys zs : List ℕ} {X : Set (ℕ ⊕ E)} {m : ℕ}

/-- Construction for arrays used in `Seed.Draw.mem_words`, `Seed.Draw.card_words_le`. -/
def words (bd : ℕ ⊕ E → ℕ) : List (Port (ℕ ⊕ E)) → Finset (List ℕ)
  | [] => {[]}
  | d :: l => (range (bd d.1) ×ˢ words bd l).image fun p => p.1 :: p.2

lemma mem_words : ys ∈ words bd l ↔ List.Forall₂ (fun d y => y < bd d.1) l ys := by
  induction l generalizing ys with
  | nil => simp [words]
  | cons d l ih => cases ys <;> simp [words, ih]

lemma length_of_mem (h : ys ∈ words bd l) : l.length = ys.length := (mem_words.1 h).length_eq

lemma below_of_mem (hb : ∀ e, bd e ≤ m) (h : ys ∈ words bd l) : Below m l.length ys := by
  refine ⟨(length_of_mem h).symm, ?_⟩
  rw [mem_words] at h
  induction h with
  | nil => simp
  | cons h _ ih => exact List.forall_mem_cons.2 ⟨h.trans_le (hb _), ih⟩

lemma mem_words_const (hb : ∀ d ∈ l, bd d.1 = m) : ys ∈ words bd l ↔ Below m l.length ys := by
  rw [mem_words]
  induction l generalizing ys with
  | nil => cases ys <;> simp [Below]
  | cons d l ih =>
    rw [List.forall_mem_cons] at hb
    cases ys <;> simp [Below, ih hb.2, hb.1, and_left_comm]

lemma card_words_le (hb : ∀ e, bd e ≤ m) : (words bd l).card ≤ m ^ l.length := by
  induction l with
  | nil => simp [words]
  | cons d l ih =>
    refine card_image_le.trans ?_
    rw [card_product, card_range, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hb _) ih

section
variable [AddCommMonoid A] (f : List ℕ → A)

lemma sum_words_nil : ∑ ys ∈ words bd [], f ys = f [] := by simp [words]

lemma sum_words_cons (d) : ∑ ys ∈ words bd (d :: l), f ys = ∑ y ∈ range (bd d.1), ∑ ys ∈ words bd l, f (y :: ys) := by
  rw [words, sum_image (fun p _ q _ e => by simpa [Prod.ext_iff] using e), sum_product]

lemma sum_words_append : ∑ ys ∈ words bd (u ++ v), f ys = ∑ ys ∈ words bd u, ∑ zs ∈ words bd v, f (ys ++ zs) := by
  induction u generalizing f <;> simp [sum_words_nil, sum_words_cons, *]

lemma sum_words_reverse : ∑ ys ∈ words bd (B.map mate).reverse, f ys = ∑ ys ∈ words bd B, f ys.reverse := by
  refine (sum_bijective _ List.reverse_bijective (fun ys => ?_) fun _ _ => rfl).symm
  simp [mem_words, List.forall₂_reverse_iff]

end

/-- `List.zipWith addIndex l ys`, as used in `Seed.Draw.lab_notMem_up`, `Seed.Draw.lab_append_eq_add`. -/
def lab (l : List (Port (ℕ ⊕ E))) (ys : List ℕ) : Multiset (Port ((ℕ × ℕ) ⊕ (E × ℕ))) := List.zipWith addIndex l ys

/-- `Sum.map Prod.fst Prod.fst ⁻¹' X`, as used in `Seed.Draw.lab_notMem_up`, `Seed.Draw.arr_mem_off_up`. -/
def up (X : Set (ℕ ⊕ E)) : Set ((ℕ × ℕ) ⊕ (E × ℕ)) := Sum.map Prod.fst Prod.fst ⁻¹' X

lemma labelMultiset_cons (d y) : lab (d :: l) (y :: ys) = addIndex d y ::ₘ lab l ys := rfl

lemma lab_append_eq_add (h : ys ∈ words bd u) : lab (u ++ v) (ys ++ zs) = lab u ys + lab v zs := by
  simp [lab, List.zipWith_append (length_of_mem h)]

@[simp] lemma rename_addIndex (d : Port (ℕ ⊕ E)) (y) : ren (Sum.map Prod.fst Prod.fst) (addIndex d y) = d := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

lemma addIndex_mem_up (d : Port (ℕ ⊕ E)) (y) : (addIndex d y).1 ∈ up X ↔ d.1 ∈ X := by
  obtain ⟨_ | _, _⟩ := d <;> rfl

lemma map_zip (h : l.length = ys.length) : (List.zipWith addIndex l ys).map (ren (Sum.map Prod.fst Prod.fst)) = l := by
  apply List.ext_getElem <;> simp [h]

lemma mem_up_of_mem_labelMultiset (h : ∀ d ∈ l, d.1 ∈ X) : ∀ d ∈ lab l ys, d.1 ∈ up X := by
  intro d hd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hd
  rw [List.getElem_zipWith, addIndex_mem_up]
  exact h _ (List.getElem_mem _)

lemma lab_notMem_up (h : ∀ d ∈ l, d.1 ∉ X) : ∀ d ∈ lab l ys, d.1 ∉ up X := mem_up_of_mem_labelMultiset (X := Xᶜ) h

lemma lab_reverse_eq_map_mate (h : ys ∈ words bd B) : lab (B.map mate).reverse ys.reverse = (lab B ys).map mate := by
  rw [lab, ← List.reverse_zipWith (by simpa using length_of_mem h), Multiset.coe_reverse, lab, Multiset.map_coe,
    List.map_zipWith, List.zipWith_map_left]
  rfl

lemma bal_lab_add_iff_eq (nd : (B.map Prod.fst).Nodup) (hy : B.length = ys.length) (hz : B.length = zs.length) :
    Bal (lab B ys + (lab B zs).map mate) ↔ ys = zs := by
  refine ⟨fun h => ?_, fun h => h ▸ balanced_both _⟩
  induction B generalizing ys zs with
  | nil => rw [List.length_eq_zero_iff.1 hy.symm, List.length_eq_zero_iff.1 hz.symm]
  | cons d B ih =>
    obtain ⟨y, ys, rfl⟩ := List.exists_of_length_succ _ hy.symm
    obtain ⟨z, zs, rfl⟩ := List.exists_of_length_succ _ hz.symm
    rw [List.map_cons, List.nodup_cons] at nd
    have off : ∀ d' ∈ B, d'.1 ∉ ({d.1} : Set _) := fun d' h e => nd.1 (List.mem_map.2 ⟨d', h, e⟩)
    have e : lab (d :: B) (y :: ys) + (lab (d :: B) (z :: zs)).map mate =
        lab B ys + (lab B zs).map mate + ({addIndex d y} + {mate (addIndex d z)}) := by
      simp only [labelMultiset_cons, Multiset.map_cons]; simp only [← Multiset.singleton_add]; abel
    rw [e, balanced_add_iff (· ∈ up {d.1})] at h
    · rw [ih nd.2 (by simpa using hy) (by simpa using hz) h.1]
      have := h.2.mem (d := addIndex d y) (d' := mate (addIndex d y)) (by simp) rfl
      obtain ⟨_ | _, _ | _⟩ := d <;> simpa [addIndex] using this
    · intro d' hd'
      obtain hd' | hd' := Multiset.mem_add.1 hd'
      · exact lab_notMem_up off _ hd'
      · obtain ⟨d', h', rfl⟩ := Multiset.mem_map.1 hd'; exact lab_notMem_up off d' h'
    · intro d' hd'
      simp only [Multiset.mem_add, Multiset.mem_singleton] at hd'
      obtain rfl | rfl := hd' <;> exact (addIndex_mem_up _ _).2 rfl

/-- `∑ ys ∈ words bd l, F ys • mon (lab l ys)`, as used in `Seed.Draw.arr_mem_off_up`, `Seed.Draw.eqv_peel`. -/
def arr (bd : ℕ ⊕ E → ℕ) (l : List (Port (ℕ ⊕ E))) (F : List ℕ → ℕ) : Arr ((ℕ × ℕ) ⊕ (E × ℕ)) :=
  ∑ ys ∈ words bd l, F ys • mon (lab l ys)

lemma arr_mem_off_up (h : ∀ d ∈ l, d.1 ∉ X) (F) : arr bd l F ∈ Off (up X) :=
  sum_mem fun _ _ => nsmul_mem (mon_mem (lab_notMem_up h)) _

lemma eqv_peel {A : List (Port (ℕ ⊕ E))} (nd : (B.map Prod.fst).Nodup) (hB : ∀ d ∈ B, d.1 ∈ X)
    (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ X) {T G F : List ℕ → ℕ}
    (h : ∀ us ∈ words bd u, ∀ as ∈ words bd A, ∀ vs ∈ words bd v,
      F (us ++ (as ++ vs)) = ∑ zs ∈ words bd B, T (as ++ zs.reverse) * G (us ++ (zs ++ vs))) :
    Eqv (up X) (arr bd (A ++ (B.map mate).reverse) T * arr bd (u ++ (B ++ v)) G) (arr bd (u ++ (A ++ v)) F) := by
  refine eqv_of_mon fun D hD => ?_
  simp only [arr]
  rw [sum_mul_sum, sum_comm]
  simp only [sum_mul, smul_mul_smul_comm]
  simp only [smul_mul_assoc, map_sum, map_nsmul, ← mon_add, close_mon, sum_words_append, sum_words_reverse]
  refine sum_congr rfl fun us hu => ?_
  rw [sum_comm, sum_comm (s := words bd A)]
  refine sum_congr rfl fun vs hv => ?_
  rw [sum_comm]
  refine sum_congr rfl fun as ha => ?_
  rw [h us hu as ha vs hv, sum_smul]
  refine sum_congr rfl fun zs hz => ?_
  have key (zs') (hz' : zs' ∈ words bd B) :
      Bal (lab (A ++ (B.map mate).reverse) (as ++ zs'.reverse) + lab (u ++ (B ++ v)) (us ++ (zs ++ vs)) + D) ↔
        Bal (lab (u ++ (A ++ v)) (us ++ (as ++ vs)) + D) ∧ zs = zs' := by
    rw [← bal_lab_add_iff_eq nd (length_of_mem hz) (length_of_mem hz'), ← balanced_add_iff (· ∈ up X)]
    · simp only [lab_append_eq_add hu, lab_append_eq_add ha, lab_append_eq_add hz, lab_reverse_eq_map_mate hz']
      exact iff_of_eq (congrArg Bal (by abel))
    · exact fun d hd => (Multiset.mem_add.1 hd).elim (lab_notMem_up hl d) (hD d)
    · intro d hd
      obtain hd | hd := Multiset.mem_add.1 hd
      · exact mem_up_of_mem_labelMultiset hB _ hd
      · obtain ⟨d, h', rfl⟩ := Multiset.mem_map.1 hd; exact mem_up_of_mem_labelMultiset hB d h'
  rw [sum_eq_single_of_mem zs hz fun zs' hz' ne => by simp [key zs' hz', ne.symm]]
  simp only [key zs hz, and_true]

end GaussianFoundations.Seed.Draw

import GaussianModel.Foundations.Places.Defs
import GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf Finset
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {I I' : ℕ → L.Sheaf Unit} {m n k : ℕ} {S : Set Site} {F : L.Sheaf ι}

@[simp] theorem words_zero (I : ℕ → L.Sheaf Unit) (m) : words I m 0 = ⊤ := by cases m <;> rfl
@[simp] theorem words_nil (I : ℕ → L.Sheaf Unit) (k) : words I 0 (k + 1) = ⊥ := rfl
theorem words_succ (I : ℕ → L.Sheaf Unit) (m k) : words I (m + 1) (k + 1) = words I m (k + 1) ⊔ words I m k * I m := rfl

theorem words_rel (R : L.Sheaf Unit → L.Sheaf Unit → Prop) (top : R ⊤ ⊤) (bot : R ⊥ ⊥) (sup : ∀ {a b c d}, R a c → R b d → R (a ⊔ b) (c ⊔ d))
    (mul : ∀ {a b c d}, R a c → R b d → R (a * b) (c * d)) (h : ∀ i < m, R (I i) (I' i)) (k) : R (words I m k) (words I' m k) := by
  induction m generalizing k with
  | zero => cases k <;> simpa
  | succ m ih =>
    have ih := ih fun i l => h i (by omega)
    cases k
    exacts [top, sup (ih _) (mul (ih _) (h m (by omega)))]

theorem words_congr (h : ∀ i < m, I i = I' i) (k) : words I m k = words I' m k := words_rel Eq rfl rfl (congrArg₂ _) (congrArg₂ _) h k

@[simp] theorem move_words (g) (I : ℕ → L.Sheaf Unit) (m k) : move g (words I m k) = words (fun i => move g (I i)) m k :=
  words_rel (move g · = ·) (by simp) (by simp) (by simp +contextual) (by simp +contextual) (fun _ _ => rfl) k

theorem lies_words (h : ∀ i < m, Lies S (I i)) (k) : Lies S (words I m k) :=
  words_rel (I' := I) (fun a _ => Lies S a) (by simp) (by simp) (Lies S).sup Lies.mul h k

theorem apart_words (h : ∀ i < m, Sheaf.Apart (I i) F) (k) : Sheaf.Apart (words I m k) F :=
  words_rel (I' := I) (fun a _ => Sheaf.Apart a F) (by simp) (by simp) .sup_left .mul_left h k

theorem apart_sorted (h : ∀ i < m, Sheaf.Apart (I i) F) (k) : Sheaf.Apart (sorted I m k) F :=
  sorted_induction (Sheaf.Apart · F) (by simp) (by simp) .sup_left .inf_left h k

theorem words_eq_bot (I : ℕ → L.Sheaf Unit) (h : m < k) : words I m k = ⊥ := by
  induction m generalizing k with
  | zero => cases k <;> simp_all
  | succ m ih => obtain _ | k := k; omega; rw [words_succ, ih (by omega), ih (by omega)]; simp

theorem words_le_sorted (I : ℕ → L.Sheaf Unit) (m k) : words I m k ≤ sorted I m k := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k; simp; exact sup_le_sup (ih _) ((mul_le_inf ..).trans (inf_le_inf_right _ (ih _)))

theorem Separate.mono (h : Separate I m) (l : n ≤ m) : Separate I n :=
  h.imp fun _ h => ⟨fun i hi => h.1 i (by omega), fun j hj => h.2 j (by omega)⟩

theorem Separate.init (h : Separate I (m + 1)) : Separate I m := h.mono m.le_succ

theorem separate_iff : Separate I m ↔ ∀ j < m, ∀ i < j, Sheaf.Apart (I i) (I j) := by
  refine ⟨fun ⟨S, h, d⟩ j hj i hi => Lies.apart (h i (by omega)) (h j hj) (d j hj i hi), fun h => ?_⟩
  induction m with
  | zero => exact ⟨fun _ => ∅, by simp⟩
  | succ m ih =>
    obtain ⟨S, l, d⟩ := ih fun j hj => h j (by omega)
    choose! T hT hT' using h m (by omega)
    have k (n) (hn : n ≤ m) : Lies (⋂ i < n, (T i)ᶜ) (I m) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Set.biInter_lt_succ]; exact Lies.inter (ih (by omega)) (hT' n hn)
    refine ⟨fun i => if i < m then S i ∩ T i else ⋂ i < m, (T i)ᶜ, fun i hi => ?_, fun j hj i hi => ?_⟩ <;> dsimp only
    · split_ifs with c
      · exact Lies.inter (l i c) (hT i c)
      · obtain rfl : i = m := by omega
        exact k i le_rfl
    · rw [ite_eq_left (show i < m by omega)]
      split_ifs with c
      · exact (d j c i hi).mono Set.inter_subset_left Set.inter_subset_left
      · exact disjoint_compl_right.mono Set.inter_subset_right (Set.iInter₂_subset i (by omega))

theorem Separate.last (h : Separate I (m + 1)) : ∀ i < m, Sheaf.Apart (I i) (I m) := separate_iff.1 h m m.lt_succ_self

theorem exists_separate (I : L.Sheaf Unit) (F : L.Sheaf ι) (m) :
    ∃ g : ℕ → Equiv.Perm Site, Separate (fun i => move (g i) I) m ∧ ∀ i < m, Sheaf.Apart (move (g i) I) F := by
  induction m with
  | zero => exact ⟨1, by simp [separate_iff]⟩
  | succ m ih =>
    obtain ⟨g, s, a⟩ := ih
    obtain ⟨S, c, l⟩ := exists_lies_family fun i => move (g i) I
    obtain ⟨S', c', l'⟩ := exists_lies F
    obtain ⟨T, d, k⟩ := exists_lies I
    obtain ⟨h, -, e⟩ := Lies.exists_move (F := (⊤ : L.Sheaf Unit)) (S := ∅) (by simp) (c.union c') (by simp) d
    refine ⟨fun i => if i < m then g i else h, separate_iff.2 fun j hj i hi => ?_, fun i _ => ?_⟩ <;> dsimp only
    · rw [ite_eq_left (show i < m by omega)]
      split_ifs with c
      exacts [separate_iff.1 s j c i hi, Lies.apart (Lies.inl (l i)) (Lies.image k h) e]
    · split_ifs with c
      exacts [a i c, (Lies.apart (Lies.inr l') (Lies.image k h) e).symm]

theorem sat_sorted (I : ℕ → L.Sheaf ι) (m k) : sat (sorted I m k) = sorted (fun i => sat (I i)) m k :=
  map_sorted (fun F : L.Sheaf ι => sat F) (by simp) (by simp) (by simp) (by simp) I m k

theorem sat_words (h : Separate I m) (k) : sat (words I m k) = sat (sorted I m k) := by
  induction m generalizing k with
  | zero => cases k <;> simp
  | succ m ih => cases k <;> simp [words_succ, sorted_succ, sat_mul (apart_words h.last _), ih h.init]

theorem words_eq_sup (h : Separate I m) (k) : words I m k = ((range m).powersetCard k).sup fun t => ∏ i ∈ t, I i := by
  induction m generalizing k with
  | zero => cases k; simp [one_def]; rfl
  | succ m ih =>
    obtain _ | k := k
    · simp [one_def]
    rw [words_succ, ih h.init, ih h.init, range_add_one, powersetCard_succ_insert (by simp), sup_union, sup_image, Sheaf.mul_def, finsetSup_smul]
    · congr 1; refine sup_congr rfl fun t ht => ?_
      rw [Function.comp_apply, prod_insert fun h => by simpa using (mem_powersetCard.1 ht).1 h, mul_comm, Sheaf.mul_def]
    · exact fun t ht => .prod_left fun i hi => h.last i (mem_range.1 ((mem_powersetCard.1 ht).1 hi))

theorem prod_le_words (h : Separate I m) {t : Finset ℕ} (ht : t ⊆ range m) (hk : k ≤ #t) : ∏ i ∈ t, I i ≤ words I m k := by
  obtain ⟨s, l, e⟩ := exists_subset_card_eq hk
  rw [words_eq_sup h]
  exact le_sup_of_le (mem_powersetCard.2 ⟨l.trans ht, e⟩) (prod_anti l)

theorem words_antitone (h : Separate I m) : Antitone (words I m) := fun j k l => by
  rw [words_eq_sup h]
  exact Finset.sup_le fun t ht => prod_le_words h (mem_powersetCard.1 ht).1 (l.trans (mem_powersetCard.1 ht).2.ge)

variable {e : Fin m → ℝ≥0∞} {a : ℝ≥0∞}

theorem le_wordOrder_iff : a ≤ wordOrder k e ↔ ∀ t : Finset (Fin m), #t = k → a ≤ ∑ i ∈ t, e i := by simp [wordOrder]

theorem wordOrder_le {t : Finset (Fin m)} (h : k ≤ #t) : wordOrder k e ≤ ∑ i ∈ t, e i := by
  obtain ⟨s, l, c⟩ := exists_subset_card_eq h
  exact (le_wordOrder_iff.1 le_rfl s c).trans (sum_le_sum_of_subset l)

@[simp] theorem wordOrder_zero (e : Fin m → ℝ≥0∞) : wordOrder 0 e = 0 := by simp [wordOrder]
theorem wordOrder_eq_top (h : m < k) : wordOrder k e = ∞ := by rw [wordOrder, powersetCard_eq_empty.2 (by simpa), inf_empty]

theorem wordOrder_succ (k) (e : Fin (m + 1) → ℝ≥0∞) :
    wordOrder (k + 1) e = min (wordOrder (k + 1) (Fin.init e)) (wordOrder k (Fin.init e) + e (.last m)) := by
  rw [wordOrder, Fin.univ_castSuccEmb, cons_eq_insert, powersetCard_succ_insert (by simp), inf_union, inf_image, powersetCard_map,
    powersetCard_map, inf_map, inf_map, wordOrder, wordOrder,
    apply_inf_eq_inf_comp_of_linearOrder (· + e (.last m)) (fun _ _ h => add_le_add_left h _) (by simp)]
  congr 1 <;> refine inf_congr rfl fun t _ => ?_
  · exact sum_map ..
  · show ∑ i ∈ insert _ (t.map _), e i = _
    rw [sum_insert (by simp), sum_map, add_comm]; rfl

@[fun_prop] theorem continuous_wordOrder (k) : Continuous (wordOrder (m := m) k) := Continuous.finset_inf_apply fun _ _ => by fun_prop
@[fun_prop] theorem measurable_wordOrder (k) : Measurable (wordOrder (m := m) k) := (continuous_wordOrder k).measurable

end GaussianFoundations.Places

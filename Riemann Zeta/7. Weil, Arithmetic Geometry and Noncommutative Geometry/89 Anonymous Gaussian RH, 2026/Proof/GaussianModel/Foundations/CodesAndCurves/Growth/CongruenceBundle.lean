-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.Growth.Count
import GaussianModel.Foundations.Sheaves.MonoidAction
import GaussianModel.Foundations.Sheaves.Slopes.Steps
import GaussianModel.Foundations.Sheaves.Reduction.Length

noncomputable section
namespace GaussianFoundations.Probe.Growth
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {α κ : Type*} {V V' : L.Div} {A X : L.Sub Unit} {F P : L.Sheaf Unit}

theorem height_sheaf_inf (p : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊓ ideal V) = ht X + rk X * ddeg V := by
  simpa using height_inf_ideal p h

theorem le_height (p : 0 ≤ V) (h : F ≤ ideal V) : rk (sat F) * ddeg V ≤ height F := by
  linarith [height_anti (le_inf (le_sheaf_sat F) h) (by simp), height_sheaf_inf p (isBundle_sat F), ht_nonneg (isBundle_sat F)]

theorem above_ideal_mul (p : 0 ≤ V) (h : Neutral X) : Above ⊥ (ideal V * sheaf X) (-ddeg V) := fun G _ l => by
  rw [Sheaf.mul_def, sat_ideal_smul, height_ideal_smul p, height_neutral h]
  linarith [le_height p (l.trans ((mul_le_inf ..).trans inf_le_left))]

theorem height_sup_ideal (p : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊔ ideal V) = (1 - rk X) * ddeg V := by
  linarith [height_sup_add_inf (sheaf X) (ideal V), height_sheaf_inf p h, height_sheaf h, height_ideal p]

theorem height_map_sup_ideal {ι : Type} [Finite ι] {X : L.Sub ι} (f : Mat ι Unit) (p : 0 ≤ V) (h : Bdl X) :
    height ((sheaf X).map f ⊔ ideal V) = ddeg V - lenAt V f X := by
  have g : sheaf (X.map (.pair (1 : Mat ι ι) f)) = (sheaf X).map (.pair (1 : Mat ι ι) f) := by
    simpa [h] using sheaf_sat_eq_iff (F := (sheaf X).map (.pair (1 : Mat ι ι) f)).2
      ((height_map_le ..).trans (by simp [h, ht_map_eq (f := .pair (1 : Mat ι ι) f) .fst h]))
  have a := height_inf_ideals (V := Sum.elim (fun _ : ι => 0) fun _ : Unit => V) (by simp [p]) (Bdl.map (f := .pair 1 f) h)
  rw [g, ← map_inf_comap, height_map_eq fun x _ e => funext fun i => by simpa using congrFun e (.inl i), deg,
    ht_map_eq .fst h (by simp), show comap _ (ideals _) = (ideal V).comap f by ext; simp [Unique.forall_iff]] at a
  have e : (fun i => -Sum.elim (fun _ : ι => 0) (fun _ : Unit => V) i) = Sum.elim (fun _ => 0) fun _ => -V := by funext i; cases i <;> simp
  rw [lenAt, ← e]; linarith [height_fibre f (sheaf X) (ideal V), height_sheaf h, height_ideal p]

theorem len_le_distAt (p : 0 ≤ V) (hA : Bdl A) (hX : Bdl X) : len (sheaf X) (sheaf A ⊔ ideal V) ≤ ddeg V * distAt V A X := by
  have a := height_map_sup_ideal (.fst + .snd) p (Bdl.prod hA hX)
  have b := len_nonneg (F := sheaf A) (G := sheaf X ⊔ ideal V) (by simp)
  rw [sheaf_prod hA hX, ← Lin.Sub.sup_eq_map, sup_assoc] at a
  rw [len] at b ⊢
  rw [sup_left_comm, mul_distAt _ _ p]; linarith [height_sup_ideal p hA, height_sup_ideal p hX]

theorem mul_excess_saturation_le {a : ℝ} (p : 0 ≤ V) (hA : Bdl A) (h : Above ⊥ P a) :
    (a + ddeg V) * exc (sat P) A ≤ ht A + len P (sheaf A ⊔ ideal V) := by
  have h1 := h (P ⊓ sheaf A) bot_le inf_le_left
  have h2 := le_height (F := (P ⊔ sheaf A) ⊓ ideal V) p inf_le_right
  simp only [Hom.map_inf, Hom.map_sup, sat_sheaf hA, sat_ideal, inf_top_eq, ← excess_eq_rank_sub_rank_inf₂] at h1 h2
  rw [show rk (sat P ⊔ A) = exc (sat P) A + rk A by simp [exc]] at h2
  rw [len, ← sup_assoc]
  linarith [height_sup_add_inf P (sheaf A), height_sup_add_inf (P ⊔ sheaf A) (ideal V), height_sheaf hA, height_ideal p, height_sup_ideal p hA]

variable [Fintype α] {J : α → L.Div}

/-- Construction for congruence bundle used in `Probe.Growth.lies_record`, `Probe.Growth.len_record_le`. -/
def record (J : α → L.Div) (Y : α → L.Sub Unit) : L.Sheaf Unit :=
  (univ.sup fun i => ideal (∑ i, J i - J i) * sheaf (Y i)) ⊔ ideal (∑ i, J i)

theorem lies_record {S : Set Site} {Y : α → L.Sub Unit} (h : ∀ i, On S (Y i)) : Lies S (record J Y) :=
  Class.sup _ (Class.finsetSup _ fun i _ => Lies.mul (lies_ideal _) (lies_sheaf (h i))) (lies_ideal _)

omit [Sheaves L] in
theorem others_nonneg (p : ∀ i, 0 ≤ J i) (i) : 0 ≤ ∑ i, J i - J i := sub_nonneg.2 (single_le_sum (fun i _ => p i) (mem_univ i))

theorem len_record_le {Y : α → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (hA : Bdl A) (hY : ∀ i, Bdl (Y i)) :
    len (record J Y) (sheaf A ⊔ ideal (∑ i, J i)) ≤ ∑ i, ddeg (J i) * distAt (J i) A (Y i) := by
  refine (len_sup_le (by simp) (by simp)).trans ?_
  rw [len_of_le (le_sup_right (a := sheaf A) (b := ideal (∑ i, J i))), add_zero]
  refine (apply_sup_le_sum (f := (len · (sheaf A ⊔ ideal (∑ i, J i)))) (by simp) (len_sup_le (by simp) (by simp)) _).trans
    (sum_le_sum fun i _ => le_trans ?_ (len_le_distAt (p i) hA (hY i)))
  have e := len_mul_right (I := ideal (∑ i, J i - J i)) (J := sheaf (Y i)) (J' := sheaf A ⊔ ideal (J i)) (by simp) (by simp) (by simp)
  rw [Apart.mul_sup (by simp) (by simp), ← ideal_add (others_nonneg p i) (p i), sub_add_cancel] at e
  refine le_trans (len_anti_right ?_ (by simp)) (e.trans (by simp)).le
  exact sup_le_sup_right ((mul_le_inf ..).trans inf_le_right) _

theorem mul_exc_sat_step_record_le {Y : α → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (hA : Bdl A) (hY : ∀ i, Bdl (Y i)) (a : ℝ) :
    (a + ddeg (∑ i, J i)) * exc (sat (Step ⊥ (record J Y) a)) A ≤ ht A + ∑ i, ddeg (J i) * distAt (J i) A (Y i) := by
  grw [mul_excess_saturation_le (sum_nonneg fun i _ => p i) hA (above_Step bot_le a), len_mono_left (Step_le bot_le a) (by simp), len_record_le p hA hY]

variable {S : κ → Set Site} (hS : Pairwise fun k l => Disjoint (S k) (S l))
include hS

theorem lies_others {F : κ → L.Sheaf Unit} {s : Finset κ} {k} (h : ∀ k, Lies (S k) (F k)) (n : k ∉ s) : Lies (S k)ᶜ (∏ l ∈ s, F l) :=
  Lies.prod fun l m => Lies.compl (h l) (hS (ne_of_mem_of_not_mem m n).symm)

theorem ideal_mul_le_prod {F : κ → L.Sheaf Unit} {V : κ → L.Div} {Y : κ → L.Sub Unit} (hF : ∀ k, Lies (S k) (F k)) (p : ∀ k, 0 ≤ V k)
    (o : ∀ k, On (S k) (Y k)) (b : ∀ k, Bdl (Y k)) (h : ∀ k, ideal (V k) * sheaf (Y k) ≤ F k) (s : Finset κ) :
    ideal (∑ k ∈ s, V k) * sheaf (s.inf Y) ≤ ∏ k ∈ s, F k := by
  induction s using Finset.cons_induction with
  | empty => exact le_top
  | cons k s n ih =>
    have l := lies_sheaf (Class.finsetInf _ (on_others hS o n))
    rw [sum_cons, inf_cons, prod_cons, ideal_add (p k) (sum_nonneg fun k _ => p k), sheaf_inf (b k) (Bdl.finsetInf fun k _ => b k),
      ← sheaf_mul (Lies.apart_compl (lies_sheaf (o k)) l), mul_mul_mul_comm]
    exact ((Lies.apart_compl (hF k) (Lies.mul (lies_ideal _) l)).mul_le_mul_left (h k)).trans
      ((Lies.apart_compl (hF k) (lies_others hS hF n)).mul_le_mul_right ih)

variable {Y : α → κ → L.Sub Unit} (p : ∀ i, 0 ≤ J i) (o : ∀ i k, On (S k) (Y i k)) (hY : ∀ i k, Neutral (Y i k))
include p o hY

theorem word_le_prod {s t : Finset κ} (l : t ⊆ s) (i) :
    ideal (#s • ∑ i, J i - #t • J i) * sheaf (t.inf (Y i)) ≤ ∏ k ∈ s, record J (Y · k) := by
  classical
  convert ideal_mul_le_prod hS (V := fun k => ∑ i, J i - if k ∈ t then J i else 0) (Y := fun k => if k ∈ t then Y i k else ⊤)
    (fun k => lies_record (J := J) (o · k)) (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun k => ?_) s using 3
  · simp [inter_eq_right.2 l]
  · simp [inf_ite, filter_mem_eq_inter, inter_eq_right.2 l]
  all_goals split
  exacts [others_nonneg p i, by simpa using sum_nonneg fun i _ => p i, o i k, by simp, (hY i k).1, by simp,
    le_sup_of_le_left (le_sup_of_le (mem_univ i) le_rfl), by simp [record]]

theorem atLeast_le_prod (s : Finset κ) (j : ℕ) (i) :
    ideal (#s • ∑ i, J i - j • J i) * sheaf (atLeast s (Y i) j) ≤ ∏ k ∈ s, record J (Y · k) := by
  refine (sup_induction (p := fun X => Neutral X ∧ ideal (#s • ∑ i, J i - j • J i) * sheaf X ≤ ∏ k ∈ s, record J (Y · k)) (by simp)
    (fun X h X' h' => ⟨Neutral.sup h.1 h'.1, ?_⟩) fun t m => ⟨Neutral.finsetInf fun k _ => hY i k, ?_⟩).2
  · rw [sheaf_sup h.1 h'.1, Apart.mul_sup (by simp) (by simp)]; exact sup_le h.2 h'.2
  · obtain ⟨l, rfl⟩ := mem_powersetCard.1 m; exact word_le_prod hS p o hY l i

theorem tensors_le_prod [Nonempty α] (d : Pairwise fun i i' => J i ⊓ J i' = 0) (s : Finset κ) {j : ℕ} (hj : j ≤ #s) :
    ideal ((#s - j) • ∑ i, J i) * sheaf (univ.inf fun i => atLeast s (Y i) j) ≤ ∏ k ∈ s, record J (Y · k) := by
  have pos (u : Finset α) : 0 ≤ #s • ∑ i, J i - j • ∑ i ∈ u, J i := sub_nonneg.2 <|
    nsmul_le_nsmul (sum_le_univ_sum_of_nonneg p) (sum_nonneg fun i _ => p i) hj
  have one i := (Apart.ideal_left.mul_le_mul_right (sheaf_mono (Bdl.atLeast fun k _ => (hY i k).1)
    (inf_le (f := fun i => atLeast s (Y i) j) (mem_univ i)))).trans (atLeast_le_prod hS p o hY s j i)
  suffices h : ∀ u : Finset α, u.Nonempty → ideal (#s • ∑ i, J i - j • ∑ i ∈ u, J i) * sheaf (univ.inf fun i => atLeast s (Y i) j) ≤
      ∏ k ∈ s, record J (Y · k) by rw [sub_nsmul _ hj, ← sub_eq_add_neg]; exact h _ univ_nonempty
  intro u h
  induction h using Finset.Nonempty.cons_induction with
  | singleton i => simpa using one i
  | cons i u n _ ih =>
    have z := Reduction.inf_sum_eq_zero (p i) fun i' m => d (ne_of_mem_of_not_mem m n).symm
    convert sup_le (one i) ih using 1
    rw [← Apart.sup_mul (by simp) (by simp), ← ideal_inf (by simpa using pos {i}) (pos u), ← sub_sup, sum_cons,
      ← inf_add_sup, z, zero_add]
    congr 3; ext x; simp [mul_max_of_nonneg]

end GaussianFoundations.Probe.Growth

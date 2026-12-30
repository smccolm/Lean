-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.MonoidAction

noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] [Sheaves L] {ι : Type} [Finite ι] {p : Bool} {F F' G G' N H Y : L.Sheaf ι} {I I' : L.Sheaf Unit}

/-- `bif p then len F G else exc (sat F) (sat G)`, as used in `Heights.gap_sup`, `Heights.gap_inf`. -/
def gap (p : Bool) (F G : L.Sheaf ι) : ℝ := bif p then len F G else exc (sat F) (sat G)

theorem gap_of_le (h : F ≤ G) : gap p F G = 0 := by
  cases p; exacts [excess_eq_zero₂.2 (sat.mono h), len_of_le h]

theorem gap_mono (h : F ≤ F') (h' : G' ≤ G) (s : p → sat F' ≤ sat G') : gap p F G ≤ gap p F' G' := by
  cases p; exacts [excess_mono₃ (sat.mono h) (sat.mono h'), len_mono h h' (s rfl)]

theorem gap_sup (p) (F F' G : L.Sheaf ι) : gap p (F ⊔ F') G = gap p F (F' ⊔ G) + gap p F' G := by
  cases p; exacts [by simp [gap, exc, sup_assoc], len_sup_eq ..]

theorem gap_inf (p) (F G : L.Sheaf ι) : gap p F (F ⊓ G) = gap p F G := by
  cases p; exacts [by simp [gap, excess_eq_rank_sub_rank_inf₂], len_self_inf ..]

theorem gap_smul (h : Sheaf.Apart I F) (h' : Sheaf.Apart I G) (s : p → sat F ≤ sat G) : gap p (I • F) (I • G) = rk (sat I) * gap p F G := by
  cases p
  · simp only [gap, Bool.cond_false, sat_smul h, sat_smul h', excess_inf_pow₃ h.indep.symm h'.indep.symm, mul_comm]
  · exact len_smul_right h h' (s rfl)

theorem gap_layer {S} {B₀ B : L.Sub Unit} (o₀ : On S B₀) (o : On S B) (h₀ : Bdl B₀) (h : Bdl B) (l : B₀ ≤ B) (hF : Lies Sᶜ F) (hG : Lies Sᶜ G)
    (s : p → sat F ≤ sat G) : gap p (sheaf B • F) (sheaf B₀ • F ⊔ sheaf B • G) = (rk B - rk B₀) * gap p F G := by
  have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On S B) (h : Lies Sᶜ F) := Lies.apart_compl (lies_sheaf o) h
  have e := gap_sup p (sheaf B • F) (sheaf B₀ • F) (sheaf B • G)
  have m : (sheaf B₀).pow ι ≤ (sheaf B).pow ι := by simpa using smul_le_smul_left (F := (⊤ : L.Sheaf ι)) (by simp) (sheaf_mono h l)
  have : gap p (sheaf B₀ • F) (sheaf B • G) = gap p (sheaf B₀ • F) (sheaf B₀ • G) := by
    rw [← gap_inf, ← gap_inf p _ (sheaf B₀ • G), sheaf_smul (A o₀ hF), sheaf_smul (A o₀ hG), sheaf_smul (A o hG)]; congr 1; order
  rw [sup_eq_left.2 (smul_le_smul_left (A o hF) (sheaf_mono h l)), this, gap_smul (A o hF) (A o hG) s, gap_smul (A o₀ hF) (A o₀ hG) s,
    sat_sheaf h, sat_sheaf h₀] at e
  linarith

/-- Construction for pruning induction used in `Heights.letters_eq`, `Heights.lies_letters`. -/
def letters (ι : Type) [Finite ι] (B : ℕ → L.Sub Unit) (S : Finset ℕ) : L.Sheaf ι := S.inf fun i => (sheaf (B i)).pow ι

variable {U : ℕ → Set Site} {B₀ B : ℕ → L.Sub Unit} (hU : Pairwise fun i j => Disjoint (U i) (U j))

theorem letters_eq (h : ∀ i, Bdl (B i)) (S) : letters ι B S = sheaf ((S.inf B).pow ι) := by
  rw [sheaf_pow (by in_class), sheaf_finsetInf fun i _ => h i]; ext; simp only [letters, mem_finsetInf, Lin.Sub.mem_pow]; tauto

include hU

theorem lies_letters (o : ∀ i, On (U i) (B i)) {S i} (h : i ∉ S) : Lies (U i)ᶜ (letters ι B S) :=
  (Lies _).finsetInf fun j hj => (Lies _).pow (lies_sheaf (On.compl (o j) (hU fun e => h (e ▸ hj))))

theorem gap_flagCountCondition (o₀ : ∀ i, On (U i) (B₀ i)) (o : ∀ i, On (U i) (B i)) (h₀ : ∀ i, Bdl (B₀ i)) (h : ∀ i, Bdl (B i)) (l : ∀ i, B₀ i ≤ B i)
    (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) {β : Type} (s : Finset ℕ) (n : ℝ) (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι)
    (hG : ∀ j ∈ J, S j ⊆ s ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j)) (lY : H ≤ Y)
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #T ≤ n → letters ι B T ⊓ (letters ι B₀ (S j \ T) ⊓ G j) ≤ Y) :
    gap p (J.sup fun j => letters ι B (S j) ⊓ G j) Y ≤ Real.exp (3 * ∑ i ∈ s, (rk (B i) - rk (B₀ i)) - n) * gap p N H := by
  have ok {F G} (a : F ≤ N) (b : H ≤ G) (t : p) : sat F ≤ sat G := (sat.mono a).trans ((hp t).trans (sat.mono b))
  have z : 0 ≤ gap p N H := (gap_of_le bot_le).ge.trans (gap_mono bot_le le_rfl hp)
  have le {J : Finset β} {X G : β → L.Sheaf ι} (h : ∀ j ∈ J, G j ≤ N) : (J.sup fun j => X j ⊓ G j) ≤ N :=
    Finset.sup_le fun j hj => inf_le_of_right_le (h j hj)
  induction s using Finset.induction generalizing n J S G Y with
  | empty =>
    obtain c | c := le_total 0 n
    · rw [gap_of_le (Finset.sup_le fun j hj => by simpa [subset_empty.1 (hG j hj).1, letters, c] using hY j hj ∅)]; positivity
    · exact (gap_mono (le fun j hj => (hG j hj).2.1) lY hp).trans (le_mul_of_one_le_left z (by simpa))
  | insert i s hi ih =>
    let J₁ := {j ∈ J | i ∈ S j}
    let X₁ := J₁.sup fun j => letters ι B ((S j).erase i) ⊓ G j
    let Y₁ := H ⊔ (J₁.sigma fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}).sup fun x =>
      letters ι B x.2 ⊓ (letters ι B₀ ((S x.1).erase i \ x.2) ⊓ G x.1)
    let G₂ j := letters ι B₀ (S j ∩ {i}) ⊓ G j
    let X₂ := J.sup fun j => letters ι B ((S j).erase i) ⊓ G₂ j
    have sub j (hj : j ∈ J) : (S j).erase i ⊆ s := subset_insert_iff.1 (hG j hj).1
    have m₁ {j} (hj : j ∈ J₁) : j ∈ J ∧ i ∈ S j := mem_filter.1 hj
    have a₁ : gap p X₁ Y₁ ≤ _ := ih (n - 1) J₁ _ G
      (fun j hj => ⟨sub j (m₁ hj).1, (hG j (m₁ hj).1).2.1, fun a ha => (hG j (m₁ hj).1).2.2 a (mem_of_mem_erase ha)⟩) le_sup_left
      fun j hj T hT c => le_sup_of_le_right (le_sup_of_le (b := ⟨j, T⟩) (by simp [hj, hT, c]) le_rfl)
    have N₂ j (hj : j ∈ J) : G₂ j ≤ N := inf_le_of_right_le (hG j hj).2.1
    have a₂ : gap p X₂ Y ≤ _ := ih n J _ G₂
      (fun j hj => ⟨sub j hj, N₂ j hj, fun a ha => (Lies _).inf (lies_letters hU o₀ (by simp [ne_of_mem_erase ha]))
        ((hG j hj).2.2 a (mem_of_mem_erase ha))⟩) lY
      fun j hj T hT c => (hY j hj T (hT.trans (erase_subset ..)) c).trans' (by
        simp only [G₂, letters, ← inf_assoc _ _ (G j), ← inf_union]
        exact inf_le_inf_right _ (inf_le_inf_left _ (inf_mono (by clear * - hT; grind))))
    have oX j (hj : j ∈ J₁) : Lies (U i)ᶜ (letters ι B ((S j).erase i) ⊓ G j) :=
      (Lies _).inf (lies_letters hU o (by simp)) ((hG j (m₁ hj).1).2.2 i (m₁ hj).2)
    have oY x (hx : x ∈ J₁.sigma fun j => {T ∈ ((S j).erase i).powerset | #T ≤ n - 1}) :
        Lies (U i)ᶜ (letters ι B x.2 ⊓ (letters ι B₀ ((S x.1).erase i \ x.2) ⊓ G x.1)) := by
      simp only [Finset.mem_sigma, mem_filter, mem_powerset, subset_erase] at hx
      exact (Lies _).inf (lies_letters hU o hx.2.1.2) ((Lies _).inf (lies_letters hU o₀ (by simp)) ((hG _ (m₁ hx.1).1).2.2 i (m₁ hx.1).2))
    have A {B : L.Sub Unit} {F : L.Sheaf ι} (o : On (U i) B) (h : Lies (U i)ᶜ F) := Lies.apart_compl (lies_sheaf o) h
    have oX₁ : Lies (U i)ᶜ X₁ := (Lies _).finsetSup oX
    have oY₁ : Lies (U i)ᶜ Y₁ := (Lies _).sup (hH i) ((Lies _).finsetSup oY)
    have N₁ : X₁ ≤ N := le fun j hj => (hG j (m₁ hj).1).2.1
    have l₁ : (J.sup fun j => letters ι B (S j) ⊓ G j) ≤ sheaf (B i) • X₁ ⊔ X₂ := Finset.sup_le fun j hj => by
      have e : letters ι B (S j) ⊓ G j ≤ letters ι B ((S j).erase i) ⊓ G j := inf_le_inf_right _ (inf_mono (erase_subset ..))
      by_cases c : i ∈ S j
      · rw [sheaf_smul (A (o i) oX₁)]
        exact le_sup_of_le_left (_root_.le_inf (le_sup_of_le (mem_filter.2 ⟨hj, c⟩) e) (inf_le_of_left_le (inf_le c)))
      · exact le_sup_of_le_right (le_sup_of_le hj (e.trans_eq (by simp [G₂, letters, c])))
    have l₂ : sheaf (B₀ i) • X₁ ≤ X₂ := (smul_finsetSup fun j hj => A (o₀ i) (oX j hj)).trans_le <| Finset.sup_le fun j hj =>
      le_sup_of_le (m₁ hj).1 (by
        rw [sheaf_smul (A (o₀ i) (oX j hj)), inf_assoc, inf_comm (G j)]
        simp only [G₂, letters, inter_singleton_of_mem (m₁ hj).2, inf_singleton, le_rfl])
    have l₃ : sheaf (B i) • Y₁ ≤ Y := by
      rw [(A (o i) (hH i)).smul_sup (A (o i) ((Lies _).finsetSup oY)), smul_finsetSup fun x hx => A (o i) (oY x hx)]
      refine _root_.sup_le ((smul_le_self ..).trans lY) (Finset.sup_le fun x hx => ?_)
      rw [sheaf_smul (A (o i) (oY x hx))]
      simp only [Finset.mem_sigma, mem_filter, mem_powerset, subset_erase] at hx
      refine le_trans (le_of_eq ?_) (hY _ (m₁ hx.1).1 (insert i x.2) (insert_subset (m₁ hx.1).2 hx.2.1.1)
        (by rw [card_insert_of_notMem hx.2.1.2]; push_cast; linarith [hx.2.2]))
      rw [inf_comm, ← inf_assoc, sdiff_insert, erase_sdiff_comm]; simp only [letters, inf_insert]
    have s₁ := ok N₁ (le_sup_left : H ≤ Y₁)
    have b₁ := gap_mono l₁ (le_refl Y) (ok (_root_.sup_le ((smul_le_self ..).trans N₁) (le N₂)) lY)
    have b₂ := gap_mono (p := p) (le_refl (sheaf (B i) • X₁)) (sup_le_sup l₂ l₃) fun t => by
      rw [Hom.map_sup, sat_smul (A (o i) oX₁), sat_smul (A (o i) oY₁)]; exact le_sup_of_le_right (inf_le_inf_right _ (s₁ t))
    rw [gap_sup] at b₁
    rw [gap_layer (o₀ i) (o i) (h₀ i) (h i) (l i) oX₁ oY₁ s₁] at b₂
    have r := sub_nonneg.2 (rk_mono (l i))
    rw [← sub_add, Real.exp_add] at a₁
    rw [sum_insert hi, mul_add, add_sub_assoc, Real.exp_add]
    grw [b₁, b₂, a₁, a₂, Real.exp_one_lt_three.le, ← Real.add_one_le_exp (3 * (rk (B i) - rk (B₀ i)))]
    exact le_of_eq (by ring)

end GaussianFoundations.Heights

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.PruningInduction
import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf
variable {L : Lin} [World L] {ι : Type} [Finite ι] {U : ℕ → Set Site} {B : ℕ → L.Sub Unit} {S : Finset ℕ} {w : ℝ}

/-- Conditions for pruning with fields `disjoint`, `on`, `bdl`. See `Heights.Letters.step`. -/
structure Letters (U : ℕ → Set Site) (B : ℕ → L.Sub Unit) : Prop where
  disjoint : Pairwise fun i j => Disjoint (U i) (U j)
  on (i) : On (U i) (B i)
  bdl (i) : Bdl (B i)

/-- `step ⊥ (S.inf B) (-w)`, as used in `Heights.Letters.pruned_le`, `Heights.Letters.on_pruned`. -/
def pruned (B : ℕ → L.Sub Unit) (w : ℝ) (S : Finset ℕ) : L.Sub Unit := step ⊥ (S.inf B) (-w)

namespace Letters
variable (h : Letters U B)
include h

theorem isBundle_finset_inf (S : Finset ℕ) : Bdl (S.inf B) := Bdl.finsetInf fun i _ => h.bdl i
theorem finiteHeight_pruned : Bdl (pruned B w S) := bundle_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem pruned_le : pruned B w S ≤ S.inf B := step_le (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem slopes_pruned : SlopesGe 0 ⊥ (pruned B w S) (-w) := slopesGe_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) _
theorem on_inf {T} (l : ∀ i ∈ S, U i ⊆ T) : On T (S.inf B) := (On T).finsetInf fun i hi => On.mono (h.on i) (l i hi)
theorem on_pruned {T} (l : ∀ i ∈ S, U i ⊆ T) : On T (pruned B w S) := on_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) (by simp) (h.on_inf l) _

theorem slopes_inf {c : ℝ} (H : ∀ i, SlopesGe 0 ⊥ (B i) c) (S : Finset ℕ) : SlopesGe 0 ⊥ (S.inf B) (#S * c) := by
  induction S using Finset.induction with
  | empty => simpa using slopesGe_top ⊥
  | insert i S n ih =>
    rw [inf_insert, card_insert_of_notMem n]
    exact ((adds_sub_sub (h.bdl i) (h.isBundle_finset_inf S) (On.indep_compl (h.on i)
      (h.on_inf fun j hj => (h.disjoint (ne_of_mem_of_not_mem hj n)).subset_compl_right))).ge (H i) ih).mono (by push_cast; linarith)

protected theorem step (c : ℝ) : Letters U fun i => step ⊥ (B i) c :=
  ⟨h.disjoint, fun i => on_step (isSubbundlePair_bot (h.bdl i)) (by simp) (h.on i) _, fun i => bundle_step (isSubbundlePair_bot (h.bdl i)) _⟩

variable [Sheaves L] {p : Bool} {N H Y : L.Sheaf ι}

theorem gap_quotas (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) (lY : H ≤ Y) {s : Finset ℕ} {a q d : ℝ} (ha : ∑ i ∈ s, ht (B i) ≤ a)
    (hq : 0 ≤ q) (l : ℕ) {c n w : ℝ} (hc : 0 < c) (n0 : 0 ≤ n) (hn : (n - q) * c ≤ 3 * a) (hd : 3 * a ≤ (d - q) * (2 ^ l * c))
    (hw : 2 * c * n + 12 * ∑ i ∈ s, h1 ⊥ (B i) c + 4 * c * q * (2 ^ l - 1) ≤ w) {β : Type} (J : Finset β) (S : β → Finset ℕ) (G : β → L.Sheaf ι)
    (hS : ∀ j ∈ J, #(S j) ≤ n) (hG : ∀ j ∈ J, S j ⊆ s ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #(S j \ T) ≤ d → sheaf ((pruned B w T).pow ι) ⊓ G j ≤ Y) :
    gap p (J.sup fun j => letters ι B (S j) ⊓ G j) Y ≤ l * Real.exp (-q) * gap p N H := by
  have sq i := isSubbundlePair_bot (h.bdl i)
  induction l generalizing c n w β with
  | zero =>
    have w0 : 0 ≤ w := by nlinarith [sum_nonneg (s := s) fun i _ => h1_nonneg (sq i) c]
    have e : pruned B w ∅ = ⊤ := (step_eq_right (isSubbundlePair_bot Bdl.top)).2 ((slopesGe_top ⊥).mono (by linarith))
    rw [gap_of_le (Finset.sup_le fun j hj => inf_le_of_right_le (by
      simpa [e, show (⊤ : L.Sub Unit).pow ι = ⊤ by ext; simp] using hY j hj ∅ (by simp) (by rw [sdiff_empty]; nlinarith [hS j hj])))]
    simp
  | succ l ih =>
    have h₀ := h.step (-(2 * c))
    set B₀ := fun i => step ⊥ (B i) (-(2 * c))
    obtain ⟨r, hr⟩ : ∃ r, ∑ i ∈ s, (rk (B i) - rk (B₀ i)) = r := ⟨_, rfl⟩
    have r0 : 0 ≤ r := hr ▸ sum_nonneg fun i _ => sub_nonneg.2 (rk_mono (step_le (sq i) _))
    have r1 : 2 * c * r ≤ a := by rw [← hr, mul_sum]; exact (sum_le_sum fun i _ => mul_quot_step_le_ht (sq i) _).trans ha
    have r2 : c * r + ∑ i ∈ s, h1 ⊥ (B i) (2 * c) ≤ ∑ i ∈ s, h1 ⊥ (B i) c := by
      rw [← hr, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := h1_step (sq i) (-(2 * c))
      rw [neg_neg] at this
      linarith [le_h1 (sq i) (h₀.bdl i) bot_le (step_le (sq i) _) c]
    let J' := J.sigma fun j => {T ∈ (S j).powerset | #T ≤ 3 * r + q}
    have M {x} (hx : x ∈ J') : x.1 ∈ J ∧ x.2 ⊆ S x.1 ∧ #x.2 ≤ 3 * r + q := by simpa [J'] using hx
    let X := J'.sup fun x => letters ι B x.2 ⊓ (letters ι B₀ (S x.1 \ x.2) ⊓ G x.1)
    have a₁ := gap_flagCountCondition (Y := X ⊔ Y) h.disjoint h₀.on h.on h₀.bdl h.bdl (fun i => step_le (sq i) _) hH hp s (3 * r + q) J S G hG
      (le_sup_of_le_right lY) fun j hj T hT c => le_sup_of_le_left (le_sup_of_le (b := ⟨j, T⟩) (by simp [J', hj, hT, c]) le_rfl)
    have a₂ : gap p X Y ≤ _ := ih (c := 2 * c) (n := 3 * r + q) (w := w - 2 * c * n) (by positivity) (by positivity) (by linarith)
      (by rwa [pow_succ, mul_assoc] at hd) (by rw [pow_succ] at hw; linarith) J' _ _ (fun x hx => (M hx).2.2)
      (fun x hx => have g := hG _ (M hx).1; ⟨(M hx).2.1.trans g.1, inf_le_of_right_le g.2.1, fun i hi =>
        (Lies _).inf (lies_letters h.disjoint h₀.on (by simp [hi])) (g.2.2 i ((M hx).2.1 hi))⟩) fun ⟨j, R⟩ hx T hT e => by
        obtain ⟨hj, hR, -⟩ := M hx
        dsimp only at hj hR hT e ⊢
        refine le_trans ?_ (hY j hj (T ∪ S j \ R) (union_subset (hT.trans hR) sdiff_subset)
          (by rwa [show S j \ (T ∪ S j \ R) = R \ T by clear * - hR; grind]))
        have A := adds_sub_sub (h.finiteHeight_pruned (w := w - 2 * c * n) (S := T)) (h₀.isBundle_finset_inf (S j \ R))
          (Indep.finsetInf fun i hi => On.indep_compl (h₀.on i) (h.on_pruned fun k hk =>
            (h.disjoint (ne_of_mem_of_not_mem (hT hk) (mem_sdiff.1 hi).2)).subset_compl_right)).symm
        have k : (#(S j \ R) : ℝ) ≤ n := (Nat.cast_le.2 (card_le_card sdiff_subset)).trans (hS j hj)
        have : pruned B (w - 2 * c * n) T ⊓ (S j \ R).inf B₀ ≤ pruned B w (T ∪ S j \ R) :=
          SlopesGe.le_step (isSubbundlePair_bot (h.isBundle_finset_inf _)) ((A.ge h.slopes_pruned (h₀.slopes_inf (fun i => slopesGe_step (sq i) _) _)).mono
            (by nlinarith)) A.isSubbundlePair_tensor bot_le (by rw [inf_union]; exact inf_le_inf h.pruned_le (inf_mono_fun fun i _ => step_le (sq i) _))
        rw [← inf_assoc, letters_eq h₀.bdl, ← sheaf_inf (Bdl.pow h.finiteHeight_pruned) (Bdl.pow (h₀.isBundle_finset_inf _))]
        exact inf_le_inf_right _ (sheaf_mono (Bdl.pow h.finiteHeight_pruned) fun x hx => Lin.Sub.mem_pow.2 fun i =>
          this ⟨Lin.Sub.mem_pow.1 hx.1 i, Lin.Sub.mem_pow.1 hx.2 i⟩)
    rw [hr, sub_add_cancel_left] at a₁
    refine (gap_mono (le_sup_left (b := X)) le_rfl fun t => le_trans (sat.mono (_root_.sup_le ?_ ?_)) ((hp t).trans (sat.mono lY))).trans ?_
    · exact Finset.sup_le fun j hj => inf_le_of_right_le (hG j hj).2.1
    · exact Finset.sup_le fun x hx => inf_le_of_right_le (inf_le_of_right_le (hG _ (M hx).1).2.1)
    · rw [gap_sup]; push_cast; linarith

end Letters

/-- Predicate for pruning used in `Heights.Prunes.pos`, `Heights.exists_prunes`. -/
def Prunes (m d : ℕ) (r : ℝ) : Prop := ∃ l q : ℕ, 0 < m ∧ 4 * q * 2 ^ l ≤ m ∧ 4 * m ≤ d * 2 ^ l ∧ l * Real.exp (-q) ≤ r

open Filter Topology in
theorem exists_prunes : ∃ (m d : ℕ → ℕ) (r : ℕ → ℝ), Tendsto m atTop atTop ∧ Tendsto (fun n => (d n : ℝ) / m n) atTop (𝓝 0) ∧
    Tendsto r atTop (𝓝 0) ∧ ∀ n, Prunes (m n) (d n) (r n) := by
  refine ⟨fun n => 4 * (n + 1) * 2 ^ n, fun n => 16 * (n + 1), fun n => n * Real.exp (-n),
    tendsto_atTop_mono (fun n => show n ≤ _ by nlinarith [n.one_le_two_pow]) tendsto_id, ?_, ?_,
    fun n => ⟨n, n, by positivity, by dsimp only; gcongr; omega, by linarith, le_rfl⟩⟩
  · refine ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_div_atTop 4).congr fun n => ?_
    push_cast; field_simp; norm_num
  · simpa [Function.comp_def] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop

theorem Prunes.pos {m d r} : Prunes m d r → 0 < m := fun ⟨_, _, h, _⟩ => h
theorem Prunes.nonneg {m d r} : Prunes m d r → 0 ≤ r := fun ⟨_, _, _, _, _, h⟩ => le_trans (by positivity) h

theorem Letters.prune [Sheaves L] (h : Letters U B) {p : Bool} {N H Y : L.Sheaf ι} {m d : ℕ} {a r : ℝ} (P : Prunes m d r) (a0 : 0 < a)
    (ha : ∀ i, ht (B i) ≤ a / m) (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat N ≤ sat H) (lY : H ≤ Y) {β : Type} (J : Finset β) (S : β → Finset ℕ)
    (G : β → L.Sheaf ι) (hG : ∀ j ∈ J, S j ⊆ range m ∧ G j ≤ N ∧ ∀ i ∈ S j, Lies (U i)ᶜ (G j))
    (hY : ∀ j ∈ J, ∀ T ⊆ S j, #(S j \ T) ≤ d → sheaf ((pruned B (15 * a) T).pow ι) ⊓ G j ≤ Y) :
    gap p (J.sup fun j => sheaf (((S j).inf B).pow ι) ⊓ G j) Y ≤ r * gap p N H := by
  obtain ⟨l, q, m0, hq, hd, hr⟩ := P
  have z : 0 ≤ gap p N H := (gap_of_le bot_le).ge.trans (gap_mono bot_le le_rfl hp)
  have c0 : 0 < a / m := by positivity
  have e : m * (a / m) = a := by field_simp
  generalize a / m = c at ha c0 e
  have s : ∑ i ∈ range m, ht (B i) ≤ a := by simpa [e] using sum_le_sum (s := range m) fun i _ => ha i
  have := sum_le_sum (s := range m) fun i _ => h1_le_ht (isSubbundlePair_bot (h.bdl i)) c0.le
  have hq : (4 * q * 2 ^ l : ℝ) * c ≤ m * c := by gcongr ?_ * _; exact_mod_cast hq
  have hd : (4 * m : ℝ) * c ≤ (d * 2 ^ l) * c := by gcongr ?_ * _; exact_mod_cast hd
  have q0 : 0 ≤ q * c := by positivity
  simp only [← letters_eq h.bdl]
  exact (h.gap_quotas (d := d) (n := m) hH hp lY s q.cast_nonneg l c0 m.cast_nonneg (by linarith) (by linarith) (w := 15 * a) (by linarith) J S G
    (fun j hj => by simpa using card_le_card (hG j hj).1) hG fun j hj T hT c => hY j hj T hT (mod_cast c)).trans (by gcongr)

end GaussianFoundations.Heights

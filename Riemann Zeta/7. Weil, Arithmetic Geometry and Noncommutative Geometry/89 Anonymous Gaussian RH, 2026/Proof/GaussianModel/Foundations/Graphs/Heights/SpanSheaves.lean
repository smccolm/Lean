-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.Sections
import GaussianModel.Foundations.Graphs.Heights.Pruning
import GaussianModel.Foundations.Graphs.Heights.Words
import GaussianModel.Foundations.Places.Tail

noncomputable section
namespace GaussianFoundations.Heights
open Finset Lin.Sub Sheaf Places
variable {L : Lin} [World L] [Sheaves L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} (σ : Sections C A) {U : ℕ → Set Site}
  {B B' Y : ℕ → L.Sub Unit} {k m d j : ℕ} {a r w₀ w : ℝ} {S : Finset ℕ}

/-- Structure for span sheaves with fields `off`, `regular`. See `Heights.Alphabet.half`. -/
structure Alphabet (U : ℕ → Set Site) (B : ℕ → L.Sub Unit) : Prop extends Letters U B where
  off (i) : U i ⊆ σ.sitesᶜ
  regular (i) : C.regular A (B i)

/-- Construction for span sheaves used in `Heights.Alphabet.ht_span`, `Heights.Alphabet.le_rk_span`. -/
def span (k : ℕ) (w : ℝ) (P P' : Finset ℕ → L.Sub Unit) (m j : ℕ) : L.Sub (Fin k) :=
  (pairs m j).sup fun p => sec σ k w (sheaf (P p.1)) ⊓ (P' p.2).pow _

/-- `f (Nat.bit b i)`, as used in `Heights.Alphabet.half`, `Heights.Alphabet.ht_span`. -/
def half {γ : Type} (b : Bool) (f : ℕ → γ) (i : ℕ) : γ := f (Nat.bit b i)

/-- Construction for span sheaves used in `Heights.Letters.gap_mixed`, `Heights.Alphabet.dom_mixed`. -/
abbrev mixed (B Y : ℕ → L.Sub Unit) : ℕ → ℕ → L.Sheaf Unit := words fun i => sheaf (B i) ⊔ sheaf (Y i)

variable {σ}

omit [Sheaves L] in
theorem Letters.subset_compl (h : Letters U B) {i} (n : i ∉ S) : ∀ j ∈ S, U j ⊆ (U i)ᶜ :=
  fun _ hj => (h.disjoint (ne_of_mem_of_not_mem hj n)).subset_compl_right

theorem Letters.gap_mixed (h : Letters U B) (h' : Letters U Y) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m) {p : Bool}
    {M : L.Sub Unit} {H : L.Sheaf Unit} (hM : ∀ i, On (U i)ᶜ M) (hH : ∀ i, Lies (U i)ᶜ H) (hp : p → sat (sheaf M) ≤ sat H) (j) :
    gap p (mixed B Y m (j + d) ⊓ sheaf M) (((pairs m j).sup fun q => sheaf (pruned B (15 * a) q.1 ⊓ q.2.inf Y)) ⊔ H) ≤ r * gap p (sheaf M) H := by
  have A (q : Finset ℕ × Finset ℕ) : Sheaf.Apart (sheaf (q.1.inf B ⊓ q.2.inf Y)) (sheaf M) := apart_sheaf <|
    (Indep.finsetInf fun i _ => On.indep_compl (h.on i) (hM i)).inf_left (Indep.finsetInf fun i _ => On.indep_compl (h'.on i) (hM i))
  refine le_of_eq_of_le (congrArg (gap p · _) ?_) (h.prune P a0 ha hH hp le_sup_right (pairs m (j + d)) (·.1)
    (fun q => sheaf (q.2.inf Y) ⊓ sheaf M) (fun q hq => ⟨(mem_pairs.1 hq).1, inf_le_right, fun i hi => (Lies _).inf
      (lies_sheaf (h'.on_inf (h'.subset_compl (disjoint_left.1 (mem_pairs.1 hq).2.2.1 hi)))) (lies_sheaf (hM i))⟩) fun q hq T hT c => ?_)
  · rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl, ← mul_sheaf (Apart.of_mem (Class.finsetSup _ fun q _ => (A q).mem)), Sheaf.mul_def,
      finsetSup_smul fun q _ => A q]
    exact sup_congr rfl fun q _ => by rw [← Sheaf.mul_def, mul_sheaf (A q), pow_unit, sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _), inf_assoc]
  · refine le_sup_of_le_left (le_sup_of_le (subset_mem_pairs hq hT c) ?_)
    rw [pow_unit, sheaf_inf h.finiteHeight_pruned (h'.isBundle_finset_inf _)]; exact inf_le_inf_left _ inf_le_left

namespace Alphabet
variable (h : Alphabet σ U B)
include h

protected theorem half (b : Bool) : Alphabet σ (half b U) (half b B) :=
  ⟨⟨fun i j n => h.disjoint (by simp only [Nat.bit_val]; omega), fun _ => h.on _, fun _ => h.bdl _⟩, fun _ => h.off _, fun _ => h.regular _⟩

theorem regular_inf (S : Finset ℕ) : C.regular A (S.inf B) := Class.finsetInf _ fun i _ => h.regular i
theorem off_inf (S : Finset ℕ) : On σ.sitesᶜ (S.inf B) := h.on_inf fun i _ => h.off i

theorem generator (w₀ S) : Generator σ w₀ (pruned B w₀ S) :=
  ⟨C.regular_step (isSubbundlePair_bot (h.isBundle_finset_inf S)) (by simp) (h.regular_inf S) _, h.on_pruned fun i _ => h.off i, h.finiteHeight_pruned, h.slopes_pruned⟩

theorem dom_mixed (h' : Alphabet σ U Y) : σ.Dom (mixed B Y m j) := by
  rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact Class.finsetSup _ fun p _ => σ.dom_sheaf (Class.inf _ (h.regular_inf _) (h'.regular_inf _)) (Class.inf _ (h.off_inf _) (h'.off_inf _))

theorem span_pruned_le (P) : span σ k w P (pruned B w₀) m j ≤ span σ k w P (·.inf B) m j :=
  sup_mono_fun fun _ _ => inf_le_inf_left _ fun _ hx => Lin.Sub.mem_pow.2 fun i => h.pruned_le (Lin.Sub.mem_pow.1 hx i)

theorem exc_span_pruned_le (h' : Alphabet σ U B') (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B' i) ≤ a / m) :
    exc (span σ k w (pruned B w₀) (·.inf B') m (j + d)) (span σ k w (pruned B w₀) (pruned B' (15 * a)) m j) ≤ r * k := by
  have b S := C.bundle_of_constant (const_sec σ k w (sheaf (pruned B w₀ S)))
  have := h'.prune (p := false) (N := ⊤) (H := ⊥)
    (Y := (pairs m j).sup fun p => sheaf ((pruned B' (15 * a) p.2).pow _) ⊓ sheaf (sec σ k w (sheaf (pruned B w₀ p.1))))
    P a0 ha (by simp) (by simp) bot_le (pairs m (j + d)) (·.2) (fun p => sheaf (sec σ k w (sheaf (pruned B w₀ p.1))))
    (fun p hp => ⟨(mem_pairs.1 hp).2.1, le_top, fun i hi => lies_sheaf (On.mono (on_sec σ (lies_sheaf (h.on_pruned
      (h.subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi))))) (Set.union_subset (Set.subset_compl_comm.1 (h.off i)) le_rfl))⟩)
    fun p hp T hT c => le_sup_of_le (swap_mem_pairs (subset_mem_pairs (swap_mem_pairs hp) hT c)) le_rfl
  simpa [gap, span, sat_sheaf (b _), sat_sheaf (Bdl.pow h'.finiteHeight_pruned), sat_sheaf (Bdl.pow (h'.isBundle_finset_inf _)), inf_comm] using this

theorem span_le_sec (h' : Alphabet σ U Y) (c : ∀ i, C (Y i)) : span σ k w (pruned B w₀) (·.inf Y) m j ≤ sec σ k w (mixed B Y m j) := by
  refine Finset.sup_le fun p hp => ?_
  have c : C (p.2.inf Y) := C.finsetInf fun i _ => c i
  rw [← sec_inf_const (h.generator ..).dom c (h'.off_inf _)]
  refine sec_mono (Class.inf _ (h.generator ..).dom (σ.dom_const c (h'.off_inf _))) (h.dom_mixed h') ?_
  rw [mixed, words_eq_sup h.disjoint h.on h'.on h.bdl h'.bdl]
  exact le_sup_of_le hp (by rw [sheaf_inf (h.isBundle_finset_inf _) (h'.isBundle_finset_inf _)]; exact inf_le_inf_right _ (sheaf_mono (h.isBundle_finset_inf _) h.pruned_le))

theorem le_rk_span (h' : Alphabet σ U Y) (c : ∀ i, C (Y i)) (P : Prunes m d r) (a0 : 0 < a) (ha : ∀ i, ht (B i) ≤ a / m) {ε : ℝ}
    (hε : ∀ b, sheafCorank (mixed (half b B) (half b Y) m (j + d)) ≤ ε) (l : 30 * a ≤ w) (hk : w ≤ k) :
    w - height (mixed (half true B) (half true Y) m (j + d)) - 3 * (ε + r) * w ≤
      rk (univ.sup fun b => span σ k w (pruned (half b B) (15 * a)) (·.inf (half b Y)) m j) := by
  let X b (p : Finset ℕ × Finset ℕ) := pruned (half b B) (15 * a) p.1 ⊓ p.2.inf (half b Y)
  let F b := (pairs m j).sup fun p => sheaf (X b p)
  have c b (S : Finset ℕ) : C (S.inf (half b Y)) := C.finsetInf fun i _ => c _
  have o b {T} (l : ∀ i, half b U i ⊆ T) p : On T (X b p) := (On T).inf ((h.half b).on_pruned fun i _ => l i) ((h'.half b).on_inf fun i _ => l i)
  have g b p (hp : p ∈ pairs m j) : Generator σ (15 * a) (X b p) := by
    have G := (h.half b).generator (15 * a) p.1
    refine ⟨Class.inf _ G.regular (C.regular_const (c ..)), o b (h.half b).off p, Bdl.inf G.bdl (C.bundle_of_constant (c ..)), ?_⟩
    simpa using (adds_sub_sub G.bdl (C.bundle_of_constant (c b p.2)) (Indep.finsetInf fun i hi => On.indep_compl ((h'.half b).on i) ((h.half b).on_pruned
      ((h.half b).subset_compl (disjoint_right.1 (mem_pairs.1 hp).2.2.1 hi)))).symm).ge G.slopes (slopesGe_neutral (C.neutral (c ..)) _)
  have D i i' : half false U i ⊆ (half true U i')ᶜ := (h.disjoint (by simp [Nat.bit_val]; omega)).subset_compl_right
  have oF i : Lies (half true U i)ᶜ (F false) := (Lies _).finsetSup fun p _ => lies_sheaf (o false (D · i) p)
  have co b : 1 - rk (sat (F b)) ≤ ε + r := by
    have : gap false _ (F b ⊔ ⊥) ≤ _ := (h.half b).gap_mixed (h'.half b).1 P a0 (fun _ => ha _) (M := ⊤) (by simp) (by simp) (by simp) j
    simp [gap] at this
    linarith [hε b, sheafCorank_unit (mixed (half b B) (half b Y) m (j + d)), rk_le_rk_add_excess (sat (mixed (half b B) (half b Y) m (j + d))) (sat (F b))]
  have s := (h.half true).gap_mixed (h'.half true).1 P a0 (fun _ => ha _) (p := true) (fun i => Lies.on_sat (oF i)) oF (fun _ => sat_sheaf_le _) j
  refine (two_copies (S := ⋃ i, half true U i) (I := mixed (half true B) (half true Y) m (j + d)) (g true) (g false)
    (fun p _ => o true (Set.subset_iUnion _) p) (fun p _ => o false (by simpa using D) p)
    (lies_words (fun i _ => Lies.mono ((Lies _).sup (lies_sheaf ((h.half true).on i)) (lies_sheaf ((h'.half true).on i))) (Set.subset_iUnion _ i)) _)
    rfl rfl (co true) (co false) (by rw [← sheafCorank_unit]; linarith [hε true, P.nonneg])
    (s.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ((sheafCorank_nonneg _).trans (hε true))) (len_nonneg (sat_sheaf_le _))))
    (by positivity) (by linarith) hk).trans_eq ?_
  simp only [Fintype.univ_bool, sup_insert, sup_singleton, span, X, sheaf_inf (h.half _).finiteHeight_pruned (C.bundle_of_constant (c ..)),
    sec_inf_const ((h.half _).generator ..).dom (c ..) ((h'.half _).off_inf _)]

theorem ht_span {k' : ℕ} {w₀' w' : ℝ} (h' : Alphabet σ U B') (w0 : 0 ≤ w₀) (l : w₀ ≤ w) (hk : w ≤ k) (w0' : 0 ≤ w₀') (l' : w₀' ≤ w') (hk' : w' ≤ k')
    (m j) :
    let K := univ.sup fun b => span σ k w (pruned (half b B) w₀) (pruned (half b B') w₀') m j
    Bdl K ∧ ht K ≤ w' * rk K - (w - w₀) * rk (univ.sup fun b => span σ k' w' (pruned (half b B') w₀') (pruned (half b B) w₀) m j) := by
  refine ⟨Bdl.finsetSup fun b _ => Bdl.finsetSup fun p _ => Bdl.inf (C.bundle_of_constant (const_sec ..)) (Bdl.pow (h'.half b).finiteHeight_pruned), ?_⟩
  have := count (J := univ ×ˢ pairs m j) (fun x _ => (h.half x.1).generator w₀ x.2.1) (fun x _ => (h'.half x.1).generator w₀' x.2.2)
    (fun x hx => Indep.step (by simp) (Indep.finsetInf fun i hi => On.indep_compl ((h'.half _).on i) ((h.half _).on_pruned
      ((h.half _).subset_compl (disjoint_right.1 (mem_pairs.1 (mem_product.1 hx).2).2.2.1 hi)))) (isSubbundlePair_bot ((h'.half _).isBundle_finset_inf _)) _)
    w0 l hk w0' l' hk'
  simp only [sup_product_left, fun b => sup_pairs_swap (m := m) (k := j) fun S S' =>
    sec σ k' w' (sheaf (pruned (half b B') w₀' S')) ⊓ (pruned (half b B) w₀ S).pow _] at this
  exact this

end Alphabet
end GaussianFoundations.Heights

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Sites.SortedChain
import GaussianModel.Foundations.Sites.Binomial

namespace GaussianFoundations
open Finset Lin.Sub
variable {L L' : Lin} {ι κ : Type} {σ : Type*} [Finite ι] [Finite κ] {s t : Finset σ} {j k : ℕ}

protected theorem Class.sorted (P : Class L) {X : ℕ → L.Sub ι} (h : ∀ i < j, P (X i)) : P (sorted X j k) :=
  sorted_induction (P ·) P.top P.bot P.sup P.inf h k

protected theorem Class.atLeast (P : Class L) {X : σ → L.Sub ι} (h : ∀ i ∈ s, P (X i)) : P (atLeast s X k) :=
  P.finsetSup fun _ m => P.finsetInf fun i l => h i ((mem_powersetCard.1 m).1 l)

@[simp] protected theorem Hom.map_sorted (φ : Hom L L') (X : ℕ → L.Sub ι) : φ (sorted X j k) = sorted (fun i => φ (X i)) j k :=
  map_sorted (φ ·) φ.map_top φ.map_bot φ.map_sup φ.map_inf ..

@[simp] theorem Hom.map_atLeast (φ : Hom L L') (X : σ → L.Sub ι) : φ (atLeast s X k) = atLeast s (fun i => φ (X i)) k := by simp [atLeast]

theorem pow_sorted (B : ℕ → L.Sub Unit) : (sorted B j k).pow ι = sorted (fun i => (B i).pow ι) j k :=
  map_sorted _ pow_top pow_bot Lin.Sub.pow_sup Lin.Sub.pow_inf ..

theorem pow_atLeast (B : σ → L.Sub Unit) : (atLeast s B k).pow ι = atLeast s (fun i => (B i).pow ι) k := by
  simp [atLeast, pow_finsetSup, pow_finsetInf]

section
variable [Sited L] {S T : Set Site} {g : σ → Equiv.Perm Site} {X : L.Sub ι} {Y : L.Sub κ}

theorem Copies.indep (c : Copies S T g) (hX : On T X) (hY : On T Y) : Pairwise fun a b => Indep (perm (g a) X) (perm (g b) Y) :=
  fun _ _ n => On.indep (On.image hX _) (On.image hY _) (c.pairwise n)

theorem Copies.indep_shared (c : Copies S T g) (hX : On S X) (hY : On T Y) (a) : Indep X (perm (g a) Y) :=
  On.indep hX (On.image hY _) (c.shared a)

theorem Indep.finsetInf {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (s.inf X) Y := (Apart Y).finsetInf h
theorem Indep.finsetSup {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (s.sup X) Y := (Apart Y).finsetSup h
protected theorem Indep.atLeast {X : σ → L.Sub ι} (h : ∀ i ∈ s, Indep (X i) Y) : Indep (atLeast s X k) Y := (Apart Y).atLeast h
protected theorem Indep.sorted {X : ℕ → L.Sub ι} (h : ∀ i < j, Indep (X i) Y) : Indep (sorted X j k) Y := (Apart Y).sorted h

end

variable [Tensor L] {B : σ → L.Sub Unit} {p : ℝ}

private theorem split [DecidableEq σ] {i} {R : σ → σ → Prop} (n : i ∉ s) (h : Set.Pairwise ↑(insert i s) R) :
    Set.Pairwise s R ∧ ∀ a ∈ s, R a i := ⟨h.mono (by simp), fun a m => h (by simp [m]) (by simp) (ne_of_mem_of_not_mem m n)⟩

theorem atLeast_insert_indep [DecidableEq σ] {i} (n : i ∉ s) (h : ∀ a ∈ s, Indep (B a) (B i)) :
    atLeast (insert i s) B (k + 1) = atLeast s B (k + 1) ⊔ atLeast s B k ⊓ B i := by
  rw [atLeast_insert n]; congr 1
  exact (isProduct_inf.finsetSup fun t m => Indep.finsetInf fun a l => h a ((mem_powersetCard.1 m).1 l)).symm

theorem rk_atLeast_insert [DecidableEq σ] {i} (n : i ∉ s) (h : ∀ a ∈ s, Indep (B a) (B i)) :
    rk (atLeast (insert i s) B (k + 1)) = (1 - rk (B i)) * rk (atLeast s B (k + 1)) + rk (B i) * rk (atLeast s B k) := by
  have := rk_sup_inf_pow (.atLeast h) (.atLeast h) (atLeast_antitone s B k.le_succ)
  rw [pow_unit] at this; rw [atLeast_insert_indep n h, this]; ring

section
variable (h : Set.Pairwise s fun a b => Indep (B a) (B b))
include h

theorem rk_finsetInf_indep : rk (s.inf B) = ∏ a ∈ s, rk (B a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih => rw [inf_insert, prod_insert n, (Indep.finsetInf (split n h).2).symm.rk_inf, ih (split n h).1]

theorem rk_finsetSup_indep : rk (s.sup B) = 1 - ∏ a ∈ s, (1 - rk (B a)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s n ih => rw [sup_insert, prod_insert n, (Indep.finsetSup (split n h).2).symm.rk_sup, ih (split n h).1, sub_sub_cancel]

theorem rk_atLeast_le (h1 : p ≤ 1) (hp : ∀ a ∈ s, rk (B a) ≤ p) (k) : rk (atLeast s B k) ≤ binTail p #s k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp
  | insert i s n ih =>
    obtain _ | k := k
    · simp
    rw [forall_mem_insert] at hp
    replace ih k := sub_nonneg.2 (ih (split n h).1 hp.2 k)
    rw [rk_atLeast_insert n (split n h).2, card_insert_of_notMem n, binTail_succ]
    linarith [mul_nonneg (sub_nonneg.2 h1) (ih (k + 1)), mul_nonneg ((rk_nonneg _).trans hp.1) (ih k),
      mul_nonneg (sub_nonneg.2 hp.1) (sub_nonneg.2 (rk_mono (atLeast_antitone s B (k.le_add_right 1))))]

theorem le_rk_atLeast (h0 : 0 ≤ p) (hp : ∀ a ∈ s, p ≤ rk (B a)) (k) : binTail p #s k ≤ rk (atLeast s B k) := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => cases k <;> simp
  | insert i s n ih =>
    obtain _ | k := k
    · simp
    rw [forall_mem_insert] at hp
    replace ih k := sub_nonneg.2 (ih (split n h).1 hp.2 k)
    rw [rk_atLeast_insert n (split n h).2, card_insert_of_notMem n, binTail_succ]
    linarith [mul_nonneg (sub_nonneg.2 (hp.1.trans (rk_le_one _))) (ih (k + 1)), mul_nonneg h0 (ih k),
      mul_nonneg (sub_nonneg.2 hp.1) (sub_nonneg.2 (rk_mono (atLeast_antitone s B (k.le_add_right 1))))]

theorem rk_atLeast (hp : ∀ a ∈ s, rk (B a) = p) (k) : rk (atLeast s B k) = binTail p #s k := by
  obtain rfl | ⟨a, m⟩ := s.eq_empty_or_nonempty
  · cases k <;> simp
  exact (rk_atLeast_le h (hp a m ▸ rk_le_one _) (fun a m => (hp a m).le) k).antisymm
    (le_rk_atLeast h (hp a m ▸ rk_nonneg _) (fun a m => (hp a m).ge) k)

variable [DecidableEq σ] (l : t ⊆ s)
include l

theorem indep_word : ∀ a ∈ s \ t, Indep (t.inf B) (B a) := fun _ m =>
  .finsetInf fun _ k => h (l k) (mem_sdiff.1 m).1 (ne_of_mem_of_not_mem k (mem_sdiff.1 m).2)

omit h l in
omit [Tensor L] in
theorem word_le_sup {u : Finset σ} (l : u ⊆ s) (n : ¬u ⊆ t) : u.inf B ≤ (s \ t).sup B :=
  let ⟨_, m, n⟩ := not_subset.1 n; (inf_le m).trans (le_sup (mem_sdiff.2 ⟨l m, n⟩))

theorem word_inf_atLeast : t.inf B ⊓ atLeast s B (#t + 1) = t.inf B ⊓ (s \ t).sup B := by
  refine le_antisymm (inf_le_inf_left _ (atLeast_le_iff.2 fun u l e => word_le_sup l fun m => by have := card_le_card m; omega))
    (le_inf inf_le_left ((isProduct_inf.flip.finsetSup (indep_word h l)).trans_le (Finset.sup_le fun a m => ?_)))
  rw [mem_sdiff] at m
  rw [inf_comm, ← inf_insert]; exact inf_le_atLeast (insert_subset m.1 l) (by simp [m.2])

theorem exc_inf_atLeast_eq_prod_mul_prod : exc (t.inf B) (atLeast s B (#t + 1)) = (∏ a ∈ t, rk (B a)) * ∏ a ∈ s \ t, (1 - rk (B a)) := by
  rw [excess_eq_rank_sub_rank_inf₂, word_inf_atLeast h l, (Indep.finsetSup fun a m => (indep_word h l a m).symm).symm.rk_inf,
    rk_finsetInf_indep (h.mono l), rk_finsetSup_indep (h.mono (coe_subset.2 sdiff_subset))]; ring

end

variable {B : ℕ → L.Sub Unit} {N N' : L.Sub ι}

theorem sorted_eq_atLeast (h : Set.Pairwise (range j) fun a b => Indep (B a) (B b)) (k) : sorted B j k = atLeast (range j) B k := by
  fun_induction sorted B j k with
  | case1 | case2 => simp
  | case3 j k e e' =>
    rw [range_add_one] at h ⊢
    have := split (by simp) h
    rw [atLeast_insert_indep (by simp) this.2, e this.1, e' this.1]

theorem rk_sorted (h : Pairwise fun a b => Indep (B a) (B b)) (hp : ∀ a, rk (B a) = p) (j k) : rk (sorted B j k) = binTail p j k := by
  rw [sorted_eq_atLeast (h.set_pairwise _), rk_atLeast (h.set_pairwise _) fun a _ => hp a, card_range]

protected theorem Copies.rk_sorted {S T : Set Site} {g : ℕ → Equiv.Perm Site} (c : Copies S T g) {B : L.Sub Unit} (h : On T B) (j k) :
    rk (sorted (fun i => perm (g i) B) j k) = binTail (rk B) j k := rk_sorted (c.indep h h) (by simp) j k

theorem sorted_layer (h : ∀ i < j, Indep N (B i)) (h' : ∀ i < j, Indep N' (B i)) (l : N' ≤ N) (h0 : 0 < k) (hk : k ≤ j) :
    sorted (fun i => N' ⊔ N ⊓ (B i).pow ι) j k = N' ⊔ N ⊓ (sorted B j k).pow ι := by
  refine (sorted_rel' (fun X (Q : L.Sub Unit) => X = N' ⊔ N ⊓ Q.pow ι ∧ Indep N Q ∧ Indep N' Q) ?_ ?_ (fun i m => ⟨rfl, h i m, h' i m⟩) h0 hk).1
  all_goals rintro _ _ Q R ⟨rfl, q, q'⟩ ⟨rfl, r, r'⟩
  · exact ⟨by rw [inf_pow_sup q r, ← sup_sup_distrib_left], q.sup_right r, q'.sup_right r'⟩
  · exact ⟨by simpa using (isProduct_inf_pow.flip.layer_inf q q' r r' l).symm, q.inf_right r, q'.inf_right r'⟩

theorem sorted_inf_pow (h : ∀ i < j, Indep N (B i)) (h0 : 0 < k) : sorted (fun i => N ⊓ (B i).pow ι) j k = N ⊓ (sorted B j k).pow ι := by
  obtain l | l := lt_or_ge j k
  · simp [sorted_eq_bot, l]
  · simpa using sorted_layer h (by simp) bot_le h0 l

theorem sorted_sup_pow (h : ∀ i < j, Indep N (B i)) (hk : k ≤ j) : sorted (fun i => N ⊔ (B i).pow ι) j k = N ⊔ (sorted B j k).pow ι := by
  obtain rfl | l := k.eq_zero_or_pos
  · simp
  · simpa using sorted_layer (by simp) h le_top l hk

end GaussianFoundations

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Fibres.FlatFamilies
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations.Fibres
open Lin.Sub Finset
variable {P β : Type} [Fintype P] [DecidableEq P] {α : Type*} [Lattice α] [BoundedOrder α] {B : β → Finset P} {k j : ℕ}

/-- Construction for words used in `Fibres.mem_level`, `Fibres.wordSpan`. -/
def level (B : β → Finset P) (k : ℕ) : Finset (Finset P × Finset P) :=
  open Classical in {a | Disjoint a.1 a.2 ∧ ∀ i, k ≤ #((a.1 ∪ a.2) ∩ B i)}

theorem mem_level {a} : a ∈ level B k ↔ Disjoint a.1 a.2 ∧ ∀ i, k ≤ #((a.1 ∪ a.2) ∩ B i) := by simp [level]

/-- Construction for words used in `Fibres.corank_wordSpan_le`, `Fibres.excess_wordSpan_le`. -/
def wordSpan (B : β → Finset P) (k : ℕ) (Y X : Finset P → α) : α := (level B k).sup fun a => Y a.1 ⊓ X a.2

variable {L : Lin} [Tensor L] {κ : Type} [Finite κ]

theorem inf_sup_le_of_indep {σ τ : Type} [Nonempty τ] {E : σ → τ → L.Sub Unit} {t : σ → Finset τ} {V : L.Sub Unit} (s : Finset σ)
    (h : Pairwise fun i i' => ∀ a ∈ t i, ∀ a' ∈ t i', Indep (E i a) (E i' a'))
    (H : ∀ f : σ → τ, (∀ i ∈ s, f i ∈ t i) → s.inf (fun i => E i (f i)) ≤ V) : s.inf (fun i => (t i).sup (E i)) ≤ V := by
  classical
  suffices ∀ R : L.Sub Unit, (∀ i ∈ s, ∀ a ∈ t i, Indep (E i a) R) →
      (∀ f : σ → τ, (∀ i ∈ s, f i ∈ t i) → s.inf (fun i => E i (f i)) ⊓ R ≤ V) → s.inf (fun i => (t i).sup (E i)) ⊓ R ≤ V by
    simpa using this ⊤ (by simp) (by simpa using H)
  clear H
  induction s using Finset.induction with
  | empty => exact fun R _ H => H (fun _ => Classical.arbitrary τ) (by simp)
  | insert i s n ih =>
    intro R hR H
    have ne {i'} (m : i' ∈ s) : i' ≠ i := ne_of_mem_of_not_mem m n
    rw [inf_insert, inf_assoc, isProduct_inf.finsetSup fun a ha => Indep.inf_right
      (Indep.finsetInf fun i' m => Indep.finsetSup fun a' ha' => h (ne m) a' ha' a ha).symm (hR i (by simp) a ha)]
    refine Finset.sup_le fun a ha => ?_
    rw [inf_left_comm]
    refine ih _ (fun i' m a' ha' => (h (ne m) a' ha' a ha).inf_right (hR i' (by simp [m]) a' ha')) fun f hf => ?_
    have := H (Function.update f i a) (by simp +contextual [ha, ne, hf])
    rwa [inf_insert, Function.update_self, inf_assoc, inf_left_comm,
      inf_congr rfl fun i' m => by rw [Function.update_of_ne (ne m)]] at this

theorem corank_wordSpan_le [Fintype β] {A X : P → L.Sub Unit} {S : P → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (hA : ∀ p, On (S p) (A p)) (hX : ∀ p, On (S p) (X p)) (hB : Pairwise fun i i' => Disjoint (B i) (B i')) (hj : ∀ i, #(B i) = j)
    {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ p, r ≤ rk (A p ⊔ X p)) :
    corank (wordSpan B k (·.inf A) (·.inf X)) ≤ Fintype.card β * (1 - binTail r j k) := by
  have I : Pairwise fun p q => Indep (A p ⊔ X p) (A q ⊔ X q) := fun p q n => On.indep (by in_class) (by in_class) (hS n)
  have l : univ.inf (fun i => atLeast (B i) (fun p => A p ⊔ X p) k) ≤ wordSpan B k (·.inf A) (·.inf X) := by
    refine inf_sup_le_of_indep _ (fun i i' n s hs t ht => ?_) fun f hf => ?_
    · exact .finsetInf fun p hp => .symm <| .finsetInf fun q hq => I
        ((hB n).symm.forall_ne_finset ((mem_powersetCard.1 ht).1 hq) ((mem_powersetCard.1 hs).1 hp))
    have e p : A p ⊔ X p = univ.sup fun b : Bool => if b then A p else X p := by simp
    have o p (b : Bool) : On (S p) (if b then A p else X p) := by split <;> in_class
    simp only [← inf_biUnion, e]
    refine inf_sup_le_of_indep _ (fun p q n _ _ _ _ => On.indep (o ..) (o ..) (hS n)) fun b _ => ?_
    rw [inf_ite]
    refine le_sup (f := fun a : Finset P × Finset P => a.1.inf A ⊓ a.2.inf X) (b := (filter _ _, filter _ _))
      (mem_level.2 ⟨disjoint_filter_filter_not .., fun i => ?_⟩)
    obtain ⟨h, rfl⟩ := mem_powersetCard.1 (hf i (mem_univ i))
    rw [filter_union_filter_not_eq]
    exact card_le_card (subset_inter (subset_biUnion_of_mem f (mem_univ i)) h)
  grw [← l, corank_finsetInf_le, ← nsmul_eq_mul]
  refine sum_le_card_nsmul _ _ _ fun i _ => ?_
  grw [corank, ← le_rk_atLeast (I.set_pairwise _) r0 fun p _ => hr p]
  simp [hj]

theorem exc_inf_sup_eq_prod₂ {σ : Type} {A A' : σ → L.Sub Unit} {S : σ → Set Site} (hS : Pairwise fun p q => Disjoint (S p) (S q))
    (hA : ∀ p, On (S p) (A p)) (hA' : ∀ p, On (S p) (A' p)) (l : ∀ p, A' p ≤ A p) (s : Finset σ) :
    exc (s.inf A) (s.sup fun p => A' p ⊓ s.inf A) = ∏ p ∈ s, (rk (A p) - rk (A' p)) := by
  have le (s : Finset σ) : (s.sup fun p => A' p ⊓ s.inf A) ≤ s.inf A := Finset.sup_le fun _ _ => inf_le_right
  rw [excess_of_ge₂ (le s)]
  induction s using Finset.cons_induction with
  | empty => simp
  | cons q s n ih =>
    have d {p} (m : p ∈ s) := (hS (ne_of_mem_of_not_mem m n)).symm
    have o : On (S q)ᶜ (s.inf A) := Class.finsetInf _ fun p m => On.compl (hA p) (d m)
    have o' p (m : p ∈ s) : On (S q)ᶜ (A' p ⊓ s.inf A) := Class.inf _ (On.compl (hA' p) (d m)) o
    have o'' := Class.finsetSup _ o'
    simp only [inf_cons, sup_cons, prod_cons, inf_left_comm _ (A q)]
    rw [← isProduct_inf.flip.finsetSup fun p m => On.indep_compl (hA q) (o' p m), ← inf_assoc, inf_eq_right.2 (l q), sup_comm,
      isProduct_inf.rk_sup (On.indep_compl (hA' q) o) (On.indep_compl (hA' q) o'') (On.indep_compl (hA q) o'') (l q) (le s),
      (On.indep_compl (hA q) o).rk_inf, ← ih]
    ring

theorem excess_wordSpan_le {A A' : P → L.Sub Unit} {X : Finset P → L.Sub κ} {S : P → Set Site}
    (hS : Pairwise fun p q => Disjoint (S p) (S q)) (hA : ∀ p, On (S p) (A p)) (hA' : ∀ p, On (S p) (A' p)) (l : ∀ p, A' p ≤ A p)
    (hX : ∀ t, ∀ p ∉ t, On (S p)ᶜ (X t)) {r : ℝ} (r0 : 0 ≤ r) (hr : ∀ p, rk (A p) - rk (A' p) ≤ r) (n : ℕ)
    {N : L.Sub κ} (hN : ∀ p, On (S p)ᶜ N) :
    exc (wordSpan B (k + n) (fun s => (s.inf A).pow κ) X) (wordSpan B k (fun s => (s.inf A').pow κ) X ⊔ N) ≤
      corank N * ((1 + 2 * r) ^ Fintype.card P / 2 ^ n) := by
  set V := wordSpan B k (fun s => (s.inf A').pow κ) X ⊔ N
  have := corank_nonneg N
  let R (s : Finset P) := {a ∈ level B (k + n) | s ⊆ a.1}.sup fun a => ((a.1 \ s).inf A').pow κ ⊓ X a.2
  let U (s : Finset P) := R s ⊓ (s.inf A).pow κ
  have term {s p} (m : p ∈ s) {Q : L.Sub Unit} (o : On (S p) Q) :
      ∀ a ∈ {a ∈ level B (k + n) | s ⊆ a.1}, Indep (((a.1 \ s).inf A').pow κ ⊓ X a.2) Q := fun a ha => by
    rw [mem_filter, mem_level] at ha
    refine (On.indep_compl o (Class.inf _ (Class.pow _ (Class.finsetInf _ fun q h => ?_)) ?_)).symm
    exacts [On.compl (hA' q) (hS (by grind)), hX _ _ (disjoint_left.1 ha.1.1 (ha.2 m))]
  have I {s p} (m : p ∈ s) {Q : L.Sub Unit} (o : On (S p) Q) : Indep Q (R s) := (Indep.finsetSup (term m o)).symm
  have IA s : Indep (s.inf A) (R s) := .finsetInf fun p m => I m (hA p)
  have small s (h : #s ≤ n) : U s ≤ V := inf_le_left.trans <| Finset.sup_le fun a ha => by
    rw [mem_filter, mem_level] at ha
    refine le_sup_of_le_left <| le_sup (f := fun a : Finset P × Finset P => (a.1.inf A').pow κ ⊓ X a.2) (b := (a.1 \ s, a.2))
      (mem_level.2 ⟨ha.1.1.mono_left sdiff_subset, fun i => ?_⟩)
    have := ((ha.1.2 i).trans (card_le_card (t := (a.1 \ s ∪ a.2) ∩ B i ∪ s) (by grind))).trans (card_union_le ..)
    dsimp only; omega
  have step s (V : L.Sub κ) (lN : N ≤ V) (h : ∀ p ∈ s, U (s.erase p) ≤ V) : exc (U s) V ≤ corank N * r ^ #s := by
    have I' p (m : p ∈ s) := (I m (hA' p)).inf_left (IA s)
    have : R s ⊓ (s.sup fun p => A' p ⊓ s.inf A).pow κ ≤ V := by
      rw [inf_pow_finsetSup fun p m => (I' p m).symm]
      refine Finset.sup_le fun p m => le_trans ?_ (h p m)
      rw [pow_inf, ← inf_assoc, finsetSup_inf_pow (term m (hA' p))]
      refine inf_le_inf (Finset.sup_le fun a ha => le_sup_of_le (b := a) (by grind) ?_) (pow_mono (inf_mono (erase_subset ..)))
      rw [sdiff_erase ((mem_filter.1 ha).2 m), inf_insert, pow_inf]; order
    have i : Indep (s.inf A) N := .finsetInf fun p _ => On.indep_compl (hA p) (hN p)
    have i' := Indep.finsetSup (s := s) fun p _ => (On.indep_compl (hA' p) (hN p)).inf_left i
    have e := isProduct_inf_pow.flip.excess_layer₂ ((IA s).sup_right i).symm i.symm ((Indep.finsetSup I').sup_right i').symm i'.symm le_sup_right
    rw [sup_inf_pow (Indep.finsetSup I').symm i'.symm, exc_inf_sup_eq_prod₂ hS hA hA' l, mul_comm] at e
    refine ((excess_mono₃ (by simp only [U]; order) (by order)).trans e.le).trans ?_
    have pos p (_ : p ∈ s) := sub_nonneg.2 (rk_mono (l p))
    rw [← prod_const]
    exact mul_le_mul (sub_le_sub_right (rk_le_card _) _) (by gcongr; exacts [pos, hr _]) (prod_nonneg pos) (corank_nonneg N)
  have main (F : Finset (Finset P)) (h : ∀ s ∈ F, ∀ p ∈ s, s.erase p ∈ F) :
      exc (F.sup U) V ≤ ∑ s ∈ F, corank N * ((2 * r) ^ #s / 2 ^ n) := by
    induction F using Finset.induction_on_max_value (card (α := P)) with
    | empty => simp [exc]
    | insert s F nm max ih =>
      have h' t (ht : t ∈ insert s F) p (m : p ∈ t) : t.erase p ∈ F :=
        mem_of_mem_insert_of_ne (h t ht p m) fun e => by have := card_erase_lt_of_mem m; grind
      have e : exc (U s ⊔ F.sup U) V = exc (U s) (F.sup U ⊔ V) + exc (F.sup U) V := by simp [exc, sup_assoc]
      rw [sup_insert, sum_insert nm, e]
      refine add_le_add ?_ (ih fun t ht => h' t (mem_insert_of_mem ht))
      obtain c | c := le_total #s n
      · rw [excess_eq_zero₂.2 (le_sup_of_le_right (small s c))]; positivity
      grw [step s _ (le_sup_of_le_right le_sup_right) fun p m => le_sup_of_le_left (le_sup (h' s (by simp) p m))]
      gcongr
      rw [le_div_iff₀' (by positivity), mul_pow]; gcongr; norm_num
  have : wordSpan B (k + n) (fun s => (s.inf A).pow κ) X ≤ univ.sup U := Finset.sup_le fun a ha =>
    le_sup_of_le (mem_univ a.1) (le_inf (le_sup_of_le (b := a) (by simpa) (by simp)) inf_le_left)
  grw [this, main univ (by simp), ← mul_sum, ← sum_div, add_comm, ← Fintype.sum_pow_mul_eq_add_pow]
  simp

end GaussianFoundations.Fibres

import GaussianModel.Foundations.Slopes.TensorSlopes02
import GaussianModel.Foundations.Sites.Words

noncomputable section
namespace GaussianFoundations
open Lin.Sub MeasureTheory Finset
variable {L : Lin} [World L] {σ : Type*} {s : Finset σ} {Y Y' B : σ → L.Sub Unit} {a : σ → ℝ} {t : ℝ}

theorem pairwise_induction {r : σ → σ → Prop} {p : Finset σ → Prop} (i : Set.Pairwise s r) (empty : p ∅)
    (cons : ∀ k u (n : k ∉ u), k ∈ s → (∀ j ∈ u, j ∈ s) → (∀ j ∈ u, r j k) → p u → p (cons k u n)) : p s := by
  classical
  exact Finset.induction_on' s empty fun k u m l n h => by simpa using cons k u n m l (fun j hj => i (l hj) m (by grind)) h

theorem Indep.of_prod {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X : L.Sub ι} {Y : L.Sub κ} {Z : L.Sub μ} (i : Indep (X.prod Y) Z) :
    Indep X Z ∧ Indep Y Z :=
  ⟨.of_apart (by simpa using (Apart Z).map (f := .fst) i), .of_apart (by simpa using (Apart Z).map (f := .snd) i)⟩

theorem adds_cons {k : σ} (n : k ∉ s) (hk : IsSubbundlePair (Y' k) (Y k)) (h : ∀ j ∈ s, IsSubbundlePair (Y' j) (Y j))
    (i : ∀ j ∈ s, Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    Adds (Y' k) (Y k) (s.inf Y ⊓ s.sup Y') (s.inf Y) ((cons k s n).inf Y ⊓ (cons k s n).sup Y') ((cons k s n).inf Y) := by
  obtain ⟨i1, i2⟩ := (Indep.finsetInf fun j m => (i j m).of_prod.2).symm.of_prod
  obtain ⟨i3, i4⟩ := (Indep.finsetSup fun j m => (i j m).of_prod.1).symm.of_prod
  have b := (HarderNarasimhanLattice.Pair.finsetInf h).2
  have p := adds_inf hk ⟨Bdl.inf b (HarderNarasimhanLattice.Pair.finsetSup h).1, b, inf_le_left⟩ <| by
    generalize s.inf Y = A, s.sup Y' = A' at i1 i2 i3 i4 ⊢; indep
  have e := layer_pow_inf i2.symm i1.symm i4.symm i3.symm hk.3
  simp only [pow_unit] at e
  rw [inf_cons, sup_cons]
  convert p using 1
  have l := hk.3
  have m1 := sup_inf_assoc_of_le (s.sup Y') l
  have m2 := sup_inf_assoc_of_le (Y' k) (show s.inf Y ⊓ s.sup Y' ⊓ Y k ≤ s.inf Y by order)
  order

section
variable (h : ∀ k ∈ s, IsSubbundlePair (Y' k) (Y k)) (i : Set.Pairwise s fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k)))
include h i

theorem charFun_slopes_product (x : ℝ) : charFun (slopes (s.inf Y ⊓ s.sup Y') (s.inf Y)) x = ∏ k ∈ s, charFun (slopes (Y' k) (Y k)) x := by
  refine pairwise_induction (p := fun s => charFun (slopes (s.inf Y ⊓ s.sup Y') (s.inf Y)) x = ∏ k ∈ s, charFun (slopes (Y' k) (Y k)) x) i ?_
    fun k u n m l i ih => by rw [(adds_cons n (h k m) (fun j m => h j (l j m)) i).slopes_eq, charFun_conv, ih, prod_cons]
  have q := isSubbundlePair_bot (Bdl.top (L := L) (ι := Unit))
  rw [inf_empty, sup_empty, top_inf_eq, charFun_apply, integral_congr_ae (g := fun _ => 1)]
  · simp [slopes_univ q]
  filter_upwards [(slopesLe_iff_ae q).1 (slopesLe_bot _), (slopesGe_iff_ae q).1 (slopesGe_top _)] with y l l'
  simp [l.antisymm l']

theorem SlopesLe.product (H : ∀ k ∈ s, SlopesLe 0 (Y' k) (Y k) (a k)) : SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesLe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (by simpa using slopesLe_bot _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).le (H k m) ih

theorem SlopesGe.product (H : ∀ k ∈ s, SlopesGe 0 (Y' k) (Y k) (a k)) : SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k) :=
  pairwise_induction (p := fun s => SlopesGe 0 (s.inf Y ⊓ s.sup Y') (s.inf Y) (∑ k ∈ s, a k)) i (slopesGe_top _)
    fun k u n m l i ih => by rw [sum_cons]; exact (adds_cons n (h k m) (fun j m => h j (l j m)) i).ge (H k m) ih

end

theorem slopes_product [Fintype σ] (h : ∀ k, IsSubbundlePair (Y' k) (Y k)) (i : Pairwise fun j k => Indep ((Y' j).prod (Y j)) ((Y' k).prod (Y k))) :
    slopes (univ.inf Y ⊓ univ.sup Y') (univ.inf Y) = (Measure.pi fun k => slopes (Y' k) (Y k)).map fun x => ∑ k, x k := by
  refine Measure.ext_of_charFun (funext fun x => ?_)
  rw [charFun_slopes_product (fun k _ => h k) (i.set_pairwise _)]
  simp only [charFun_apply_real]
  rw [integral_map (by fun_prop) (by fun_prop), ← integral_fintype_prod_eq_prod]
  simp [mul_sum, sum_mul, Complex.exp_sum]

theorem Indep.prod_bot {R Q : L.Sub Unit} (i : Indep R Q) : Indep ((⊥ : L.Sub Unit).prod R) ((⊥ : L.Sub Unit).prod Q) := by indep
theorem Indep.prod_top {R Q : L.Sub Unit} (i : Indep R Q) : Indep (R.prod (⊤ : L.Sub Unit)) (Q.prod (⊤ : L.Sub Unit)) := by indep

theorem slopes_finsetInf [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes ⊥ (univ.inf B) = (Measure.pi fun k => slopes ⊥ (B k)).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_bot (h k)) fun _ _ n => (i n).prod_bot

theorem slopes_finsetSup [Fintype σ] (h : ∀ k, Bdl (B k)) (i : Pairwise fun j k => Indep (B j) (B k)) :
    slopes (univ.sup B) ⊤ = (Measure.pi fun k => slopes (B k) ⊤).map fun x => ∑ k, x k := by
  simpa using slopes_product (fun k => isSubbundlePair_top (h k)) fun _ _ n => (i n).prod_top

variable (h : ∀ k ∈ s, Bdl (B k)) (i : Set.Pairwise s fun j k => Indep (B j) (B k))
include h i

theorem SlopesLe.product_quot (H : ∀ k ∈ s, SlopesLe 0 (B k) ⊤ (a k)) : SlopesLe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesGe.product_quot (H : ∀ k ∈ s, SlopesGe 0 (B k) ⊤ (a k)) : SlopesGe 0 (s.sup B) ⊤ (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_top (h k m)) (i.imp fun _ _ => .prod_top) H
theorem SlopesLe.product_sub (H : ∀ k ∈ s, SlopesLe 0 ⊥ (B k) (a k)) : SlopesLe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesLe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H
theorem SlopesGe.product_sub (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) (a k)) : SlopesGe 0 ⊥ (s.inf B) (∑ k ∈ s, a k) := by
  simpa using SlopesGe.product (fun k m => isSubbundlePair_bot (h k m)) (i.imp fun _ _ => .prod_bot) H

omit h i in
private theorem leibniz [DecidableEq σ] {k} (n : k ∉ s) (r e : σ → ℝ) : ∑ j ∈ cons k s n, (∏ l ∈ (cons k s n).erase j, r l) * e j =
    (∏ l ∈ s, r l) * e k + r k * ∑ j ∈ s, (∏ l ∈ s.erase j, r l) * e j := by
  rw [sum_cons, erase_cons, mul_sum]; congr! 2 with j m
  rw [erase_cons_of_ne n (by grind), prod_cons, mul_assoc]

theorem ht_finsetInf_indep [DecidableEq σ] : ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.inf B) = ∑ k ∈ s, (∏ j ∈ s.erase k, rk (B j)) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, inf_cons, (Indep.finsetInf j).symm.ht_inf (h k m) (Bdl.finsetInf fun j m => h j (l j m)), ih, rk_finsetInf_indep (i.mono l)]

theorem ht_finsetSup_indep [DecidableEq σ] : ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k) :=
  pairwise_induction (p := fun s => ht (s.sup B) = ∑ k ∈ s, (∏ j ∈ s.erase k, (1 - rk (B j))) * ht (B k)) i (by simp) fun k u n m l j ih => by
    rw [leibniz, sup_cons, (Indep.finsetSup j).symm.ht_sup (h k m) (Bdl.finsetSup fun j m => h j (l j m)), ih, rk_finsetSup_indep (i.mono l),
      sub_sub_cancel]

theorem ht_finsetSup_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.sup B) = #s * (1 - r) ^ (#s - 1) * e := by
  classical
  rw [ht_finsetSup_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => by rw [hr j (mem_of_mem_erase m)], card_erase_of_mem m]

theorem ht_finsetInf_copies {r e : ℝ} (hr : ∀ k ∈ s, rk (B k) = r) (he : ∀ k ∈ s, ht (B k) = e) : ht (s.inf B) = #s * r ^ (#s - 1) * e := by
  classical
  rw [ht_finsetInf_indep h i, mul_assoc, ← nsmul_eq_mul]
  exact sum_eq_card_nsmul fun k m => by rw [he k m, prod_eq_pow_card fun j m => hr j (mem_of_mem_erase m), card_erase_of_mem m]

omit i in
theorem ht_atLeast_insert [DecidableEq σ] {k} (n : k ∉ s) (hk : Bdl (B k)) (i : ∀ j ∈ s, Indep (B j) (B k)) (r : ℕ) :
    ht (atLeast (insert k s) B (r + 1)) = (1 - rk (B k)) * ht (atLeast s B (r + 1)) + rk (B k) * ht (atLeast s B r) +
      (rk (atLeast s B r) - rk (atLeast s B (r + 1))) * ht (B k) := by
  have := (adds_pow_quot ⟨Bdl.atLeast h, Bdl.atLeast h, atLeast_antitone s B (r.le_add_right 1)⟩ hk
    ((Apart _).prod (Indep.atLeast i) (Indep.atLeast i))).ht_eq
  rw [atLeast_insert_indep n i]
  simp at this; linarith

theorem ht_atLeast_le : ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k) := by
  classical
  refine pairwise_induction (p := fun s => ∀ r, ht (atLeast s B r) ≤ ∑ k ∈ s, ht (B k)) i (by rintro (_ | r) <;> simp) fun k u n m l i ih r => ?_
  have := ht_nonneg (h k m)
  rw [sum_cons, cons_eq_insert]
  obtain _ | r := r
  · simpa using add_le_add this (ih 0)
  rw [ht_atLeast_insert (fun j m => h j (l j m)) n (h k m) i]
  nlinarith [ih r, ih (r + 1), rk_nonneg (B k), rk_le_one (B k), rk_le_one (atLeast u B r), rk_nonneg (atLeast u B (r + 1))]

theorem SlopesGe.atLeast (H : ∀ k ∈ s, SlopesGe 0 ⊥ (B k) t) (r : ℕ) : SlopesGe 0 ⊥ (atLeast s B r) (r * t) := by
  rw [← Finset.sup_bot (s.powersetCard r)]
  refine .finsetSup (fun u m => ?_) fun u m => isSubbundlePair_bot (Bdl.finsetInf fun k l => h k ((mem_powersetCard.1 m).1 l))
  obtain ⟨l, rfl⟩ := mem_powersetCard.1 m
  simpa using SlopesGe.product_sub (fun k m => h k (l m)) (i.mono l) fun k m => H k (l m)

end GaussianFoundations

import GaussianModel.Foundations.Sheaves.ExactTensor

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {β : Type*} {S : Set Site} {s : Finset β}
  {I I' J J' : L.Sheaf Unit} {F F' : L.Sheaf ι} {G : L.Sheaf κ} {X : L.Sub ι} {Q : L.Sub Unit} {V V' : L.Div}

theorem smul_def (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F = (I ⊠ F).reindex (.punitProd ι) := rfl
theorem mul_def (I J : L.Sheaf Unit) : I * J = I • J := rfl
theorem one_def : (1 : L.Sheaf Unit) = ⊤ := rfl

theorem smul_eq_reindex (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F = (F ⊠ I).reindex (.prodPUnit ι) := by
  rw [smul_def, product_comm, reindex_reindex]; rfl

@[simp] theorem apart_reindex (e : ι ≃ α) : Apart (F.reindex e) G ↔ Apart F G :=
  ⟨fun h => by simpa using Apart.of_mem ((ApartFrom G).reindex (e := e.symm) h), (ApartFrom G).reindex⟩

theorem reindex_product_left (e : ι ≃ α) (F : L.Sheaf ι) (G : L.Sheaf κ) : F.reindex e ⊠ G = (F ⊠ G).reindex (e.prodCongr (.refl κ)) := by
  by_cases h : Apart F G
  · rw [reindex_eq_map, reindex_eq_map, map_product _ h]; congr 1; ext _ ⟨_, _⟩; simp
  · simp [product_of_not_apart, h]

theorem reindex_product_right (e : κ ≃ α) (F : L.Sheaf ι) (G : L.Sheaf κ) : F ⊠ G.reindex e = (F ⊠ G).reindex ((Equiv.refl ι).prodCongr e) := by
  rw [product_comm, reindex_product_left, product_comm F G, reindex_reindex, reindex_reindex]; rfl

theorem smul_product (I : L.Sheaf Unit) (F : L.Sheaf ι) (G : L.Sheaf κ) : I • F ⊠ G = I • (F ⊠ G) := by
  rw [smul_def, smul_def, reindex_product_left, product_assoc, reindex_reindex]; rfl

theorem smul_reindex (I : L.Sheaf Unit) (F : L.Sheaf ι) (e : ι ≃ κ) : I • F.reindex e = (I • F).reindex e := by
  rw [smul_def, smul_def, reindex_product_right, reindex_reindex, reindex_reindex]; rfl

theorem product_smul (I : L.Sheaf Unit) (F : L.Sheaf ι) (G : L.Sheaf κ) : F ⊠ I • G = I • (F ⊠ G) := by
  rw [product_comm, smul_product, ← smul_reindex, reindex_product]

@[simp] theorem top_smul (F : L.Sheaf ι) : (⊤ : L.Sheaf Unit) • F = F := by ext; simp [smul_def]
@[simp] theorem smul_top (I : L.Sheaf Unit) : I • (⊤ : L.Sheaf ι) = I.pow ι := by ext; simp [smul_def]
@[simp] theorem bot_smul (F : L.Sheaf ι) : (⊥ : L.Sheaf Unit) • F = ⊥ := by simp [smul_def]
@[simp] theorem smul_bot (I : L.Sheaf Unit) : I • (⊥ : L.Sheaf ι) = ⊥ := by simp [smul_def]

private theorem assoc (I J : L.Sheaf Unit) (F : L.Sheaf ι) : (I * J) • F = I • J • F := by
  rw [smul_def, mul_def, smul_product, ← smul_reindex, ← smul_def]

instance : CommMonoid (L.Sheaf Unit) where
  mul_assoc := assoc
  one_mul := top_smul
  mul_one I := (smul_top I).trans (pow_unit I)
  mul_comm := smul_eq_reindex

instance : MulAction (L.Sheaf Unit) (L.Sheaf ι) where
  one_smul := top_smul
  mul_smul := assoc

@[simp] theorem move_smul (g) (I : L.Sheaf Unit) (F : L.Sheaf ι) : move g (I • F) = move g I • move g F := by simp [smul_def]
theorem Lies.smul (h : Lies S I) (h' : Lies S F) : Lies S (I • F) := (Lies S).reindex (Lies.product h h')
theorem Apart.smul_left (h : Apart I G) (h' : Apart F G) : Apart (I • F) G := (ApartFrom G).reindex (h.product_left h')
theorem Apart.smul_right (h : Apart G I) (h' : Apart G F) : Apart G (I • F) := (h.symm.smul_left h'.symm).symm

theorem images_smul {P : Class L} (hP : ∀ {ι : Type} [Finite ι] g (X : L.Sub ι), P X → P (perm g X)) (hI : images P I) (hF : images P F) :
    images P (I • F) := (images P).reindex (images_product hP hI hF)

theorem smul_of_not_apart (h : ¬Apart I F) : I • F = ⊥ := by simp [smul_def, product_of_not_apart h]
theorem sat_smul (h : Apart I F) : sat (I • F) = sat F ⊓ (sat I).pow ι := by simp [smul_eq_reindex, sat_product h.symm, tens_unit]
theorem rk_smul (h : Apart I F) : rk (sat (I • F)) = rk (sat I) * rk (sat F) := by simp [smul_def, rk_product h]
theorem height_smul (h : Apart I F) : height (I • F) = rk (sat F) * height I + rk (sat I) * height F := by simp [smul_def, height_product h]

theorem smul_le_smul_left (h : Apart I' F) (l : I ≤ I') : I • F ≤ I' • F := reindex_mono (product_mono_left h l)
theorem smul_le_smul_right (h : Apart I F') (l : F ≤ F') : I • F ≤ I • F' := reindex_mono (product_mono_right h l)
theorem smul_le_self (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F ≤ F := (smul_le_smul_left .top_left le_top).trans_eq (by simp)
theorem smul_le_pow (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F ≤ I.pow ι := (smul_le_smul_right .top_right le_top).trans_eq (by simp)

theorem sheaf_smul (h : Apart (sheaf Q) F) : sheaf Q • F = F ⊓ (sheaf Q).pow ι := by rw [smul_eq_reindex, product_sheaf h.symm, tens_unit]
theorem smul_sheaf (h : Apart I (sheaf X)) : I • sheaf X = sheaf X ⊓ I.pow ι := by rw [smul_eq_reindex, sheaf_product h.symm, tens_unit]

theorem Apart.inf_smul (h : Apart I F) (h' : Apart I' F) : (I ⊓ I') • F = I • F ⊓ I' • F := by simp only [smul_def, inf_product h h', reindex_inf]
theorem Apart.sup_smul (h : Apart I F) (h' : Apart I' F) : (I ⊔ I') • F = I • F ⊔ I' • F := by simp only [smul_def, sup_product h h', reindex_sup]
theorem Apart.smul_inf (h : Apart I F) (h' : Apart I F') : I • (F ⊓ F') = I • F ⊓ I • F' := by simp only [smul_def, product_inf h h', reindex_inf]
theorem Apart.smul_sup (h : Apart I F) (h' : Apart I F') : I • (F ⊔ F') = I • F ⊔ I • F' := by simp only [smul_def, product_sup h h', reindex_sup]

theorem finsetSup_smul {I : β → L.Sheaf Unit} (h : ∀ a ∈ s, Apart (I a) F) : s.sup I • F = s.sup fun a => I a • F := by
  simp only [smul_def, finsetSup_product h, reindex_eq_map, map_finsetSup]
theorem smul_finsetSup {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart I (F a)) : I • s.sup F = s.sup fun a => I • F a := by
  simp only [smul_def, product_finsetSup h, reindex_eq_map, map_finsetSup]

theorem smul_map (f : Mat ι κ) (h : Apart I F) : I • F.map f = (I • F).map f := by
  simp only [smul_def, product_map f h, reindex_eq_map, Lin.Sub.map_map]; congr 1; ext; simp

theorem smul_comap (f : Mat κ ι) (h : Apart I F) : I • F.comap f = (I • F).comap f ⊓ I.pow κ := by ext; simp [smul_def, product_comap f h]

theorem smul_inf_sheaf (h : Apart I F) (h' : Apart I (sheaf X)) : I • (F ⊓ sheaf X) = I • F ⊓ sheaf X := by
  have := smul_le_pow I F
  rw [h.smul_inf h', smul_sheaf h']; order

theorem smul_prod (h : Apart I F) (h' : Apart I G) : I • F.prod G = (I • F).prod (I • G) := by
  rw [prod_eq_sup, Apart.smul_sup (by apart) (by apart), smul_map _ h, smul_map _ h', prod_eq_sup]

theorem smul_finsetInf {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart I (F a)) : I • s.inf F = (s.inf fun a => I • F a) ⊓ I.pow ι := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf_cons, h.1.smul_inf (Apart.symm ((ApartFrom I).finsetInf fun a m => (h.2 a m).symm)), ih h.2, inf_assoc]

theorem smul_pi {F : α → L.Sheaf ι} (h : ∀ a, Apart I (F a)) : I • pi F = pi fun a => I • F a := by
  rw [pi, inter, smul_finsetInf fun a _ => by apart]
  ext x; simp only [smul_comap _ (h _), mem_inf, mem_finsetInf, Finset.mem_univ, true_implies, mem_comap, Mat.pull_app, mem_pow, mem_pi]
  exact ⟨fun m a => (m.1 a).1, fun m => ⟨fun a => ⟨m a, fun p => mem_pow.1 (smul_le_pow _ _ (m p.1)) p.2⟩, fun p => mem_pow.1 (smul_le_pow _ _ (m p.1)) p.2⟩⟩

theorem smul_box {J : ι → L.Sheaf Unit} (h : ∀ i, Apart I (J i)) : I • box J = box fun i => I * J i := by
  rw [box_eq_pi, box_eq_pi, smul_reindex, smul_pi h]; rfl

theorem smul_left (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F.left κ = (I • F).left κ := by rw [← product_top, ← smul_product, product_top]
theorem smul_right (I : L.Sheaf Unit) (F : L.Sheaf ι) : I • F.right κ = (I • F).right κ := by rw [← top_product, ← product_smul, top_product]
theorem smul_pow_eq (I J : L.Sheaf Unit) : I • J.pow ι = (I * J).pow ι := by rw [← smul_top, ← mul_smul, smul_top]

theorem len_smul_left (h : Apart I F) (h' : Apart I' F) (s : sat I ≤ sat I') : len (I • F) (I' • F) = rk (sat F) * len I I' :=
  (len_reindex ..).trans (len_product_left h h' s)
theorem len_smul_right (h : Apart I F) (h' : Apart I F') (s : sat F ≤ sat F') : len (I • F) (I • F') = rk (sat I) * len F F' :=
  (len_reindex ..).trans (len_product_right h h' s)
theorem smul_le_iff_left (h : Apart I F) (h' : Apart I' F) (n : F ≠ ⊥) : I • F ≤ I' • F ↔ I ≤ I' :=
  reindex_le_reindex.trans (product_le_iff_left h h' n)
theorem smul_le_iff_right (h : Apart I F) (h' : Apart I F') (n : I ≠ ⊥) : I • F ≤ I • F' ↔ F ≤ F' :=
  reindex_le_reindex.trans (product_le_iff_right h h' n)

@[simp] theorem top_mul (I : L.Sheaf Unit) : ⊤ * I = I := one_mul I
@[simp] theorem mul_top (I : L.Sheaf Unit) : I * ⊤ = I := mul_one I
@[simp] theorem bot_mul (I : L.Sheaf Unit) : ⊥ * I = ⊥ := bot_smul I
@[simp] theorem mul_bot (I : L.Sheaf Unit) : I * ⊥ = ⊥ := smul_bot I
@[simp] theorem move_mul_eq (g) (I J : L.Sheaf Unit) : move g (I * J) = move g I * move g J := move_smul ..
theorem Lies.mul (h : Lies S I) (h' : Lies S J) : Lies S (I * J) := Lies.smul h h'
theorem Apart.mul_left (h : Apart I G) (h' : Apart J G) : Apart (I * J) G := h.smul_left h'
theorem Apart.mul_right (h : Apart G I) (h' : Apart G J) : Apart G (I * J) := h.smul_right h'
theorem sat_mul (h : Apart I J) : sat (I * J) = sat I ⊓ sat J := by rw [mul_def, sat_smul h, pow_unit, inf_comm]
theorem rk_mul (h : Apart I J) : rk (sat (I * J)) = rk (sat I) * rk (sat J) := rk_smul h
theorem height_mul (h : Apart I J) : height (I * J) = rk (sat J) * height I + rk (sat I) * height J := height_smul h
theorem mul_le_inf (I J : L.Sheaf Unit) : I * J ≤ I ⊓ J := le_inf ((smul_le_pow I J).trans_eq (pow_unit I)) (smul_le_self I J)
theorem mul_sheaf (h : Apart I (sheaf Q)) : I * sheaf Q = I ⊓ sheaf Q := by rw [mul_def, smul_sheaf h, pow_unit, inf_comm]
theorem sheaf_mul (h : Apart (sheaf Q) I) : sheaf Q * I = sheaf Q ⊓ I := by rw [mul_comm, mul_sheaf h.symm, inf_comm]
theorem Apart.mul_le_mul_left (h : Apart I' J) (l : I ≤ I') : I * J ≤ I' * J := smul_le_smul_left h l
theorem Apart.mul_le_mul_right (h : Apart I J') (l : J ≤ J') : I * J ≤ I * J' := smul_le_smul_right h l
theorem Apart.inf_mul (h : Apart I J) (h' : Apart I' J) : (I ⊓ I') * J = I * J ⊓ I' * J := h.inf_smul h'
theorem Apart.sup_mul (h : Apart I J) (h' : Apart I' J) : (I ⊔ I') * J = I * J ⊔ I' * J := h.sup_smul h'
theorem Apart.mul_inf (h : Apart I J) (h' : Apart I J') : I * (J ⊓ J') = I * J ⊓ I * J' := h.smul_inf h'
theorem Apart.mul_sup (h : Apart I J) (h' : Apart I J') : I * (J ⊔ J') = I * J ⊔ I * J' := h.smul_sup h'
theorem len_mul_left (h : Apart I J) (h' : Apart I' J) (s : sat I ≤ sat I') : len (I * J) (I' * J) = rk (sat J) * len I I' := len_smul_left h h' s
theorem len_mul_right (h : Apart I J) (h' : Apart I J') (s : sat J ≤ sat J') : len (I * J) (I * J') = rk (sat I) * len J J' := len_smul_right h h' s

section
variable {I : β → L.Sheaf Unit}

@[simp] theorem move_prod (g) (s : Finset β) (I : β → L.Sheaf Unit) : move g (∏ a ∈ s, I a) = ∏ a ∈ s, move g (I a) := by
  induction s using Finset.cons_induction <;> simp [one_def, *]

theorem Lies.prod (h : ∀ a ∈ s, Lies S (I a)) : Lies S (∏ a ∈ s, I a) := Finset.prod_induction I (Lies S ·) (fun _ _ => Lies.mul) (Lies S).top h
theorem Apart.prod_left (h : ∀ a ∈ s, Apart (I a) G) : Apart (∏ a ∈ s, I a) G :=
  Finset.prod_induction I (Apart · G) (fun _ _ => .mul_left) .top_left h
theorem Apart.prod_right (h : ∀ a ∈ s, Apart G (I a)) : Apart G (∏ a ∈ s, I a) := (prod_left fun a m => (h a m).symm).symm

theorem prod_le_inf (s : Finset β) (I : β → L.Sheaf Unit) : ∏ a ∈ s, I a ≤ s.inf I := by
  classical
  exact Finset.le_inf fun a m => Finset.mul_prod_erase s I m ▸ (mul_le_inf ..).trans inf_le_left

theorem prod_anti {t : Finset β} (h : s ⊆ t) : ∏ a ∈ t, I a ≤ ∏ a ∈ s, I a := by
  classical
  exact Finset.prod_sdiff (f := I) h ▸ (mul_le_inf ..).trans inf_le_right

private theorem many [DecidableEq β] (h : (s : Set β).Pairwise fun a b => Apart (I a) (I b)) :
    sat (∏ a ∈ s, I a) = s.inf (fun a => sat (I a)) ∧ rk (sat (∏ a ∈ s, I a)) = ∏ a ∈ s, rk (sat (I a)) ∧
      height (∏ a ∈ s, I a) = ∑ a ∈ s, (∏ b ∈ s.erase a, rk (sat (I b))) * height (I a) := by
  induction s using Finset.induction with
  | empty => simp [one_def]
  | insert a s n ih =>
    obtain ⟨e, r, d⟩ := ih (h.mono (by simp))
    have k : Apart (I a) (∏ a ∈ s, I a) := .prod_right fun b m => h (by simp) (by simp [m]) (by grind)
    rw [Finset.prod_insert n, rk_mul k, sat_mul k, height_mul k, r, e, d, Finset.sum_insert n, Finset.erase_insert n, Finset.mul_sum]
    refine ⟨by simp, by simp [n], congrArg _ (Finset.sum_congr rfl fun b m => ?_)⟩
    rw [Finset.erase_insert_of_ne (by grind), Finset.prod_insert (by simp [n]), mul_assoc]

variable (h : (s : Set β).Pairwise fun a b => Apart (I a) (I b))
include h

theorem sat_finsetProd : sat (∏ a ∈ s, I a) = s.inf fun a => sat (I a) := by classical exact (many h).1
theorem rk_finsetProd : rk (sat (∏ a ∈ s, I a)) = ∏ a ∈ s, rk (sat (I a)) := by classical exact (many h).2.1
theorem height_finsetProd [DecidableEq β] : height (∏ a ∈ s, I a) = ∑ a ∈ s, (∏ b ∈ s.erase a, rk (sat (I b))) * height (I a) := (many h).2.2

end

theorem ideal_add (h : 0 ≤ V) (h' : 0 ≤ V') : ideal (V + V') = ideal V * ideal V' := by
  rw [mul_def, smul_def, ideal_product h h', pow_reindex, pow_unit]

theorem ideal_smul_ideals {U : ι → L.Div} (h : 0 ≤ V) (h' : ∀ i, 0 ≤ U i) : ideal V • ideals U = ideals fun i => V + U i := by
  simp [ideals, smul_box, ideal_add h (h' _)]

@[simp] theorem sat_ideal_smul (V : L.Div) (F : L.Sheaf ι) : sat (ideal V • F) = sat F := by simp [sat_smul]
theorem height_ideal_smul (h : 0 ≤ V) (F : L.Sheaf ι) : height (ideal V • F) = rk (sat F) * ddeg V + height F := by
  simp [height_smul, height_ideal h]

end GaussianFoundations.Sheaf

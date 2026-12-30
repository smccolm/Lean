import GaussianModel.Foundations.Sheaves.Supports

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L : Lin} [World L] [Sheaves L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {β : Type*} {S : Set Site}
  {F F' H : L.Sheaf ι} {G G' K : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

theorem reindex_product (F : L.Sheaf ι) (G : L.Sheaf κ) : (F ⊠ G).reindex (.prodComm ι κ) = G ⊠ F := (product_comm G F).symm

protected theorem Lies.product : Lies S F → Lies S G → Lies S (F ⊠ G) := fun ⟨T, h, c, e⟩ ⟨T', h', c', e'⟩ =>
  ⟨T ∪ T', Set.union_subset h h', c.union c', fun g hg => by rw [move_product, e g fun s h => hg s (.inl h), e' g fun s h => hg s (.inr h)]⟩

theorem Apart.product_left {H : L.Sheaf μ} : Apart F H → Apart G H → Apart (F ⊠ G) H := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ =>
  ⟨S ∪ T, Lies.product (Lies.inl h) (Lies.inr h'), Set.compl_union .. ▸ Lies.inter k k'⟩
theorem Apart.product_right {H : L.Sheaf μ} (h : Apart H F) (h' : Apart H G) : Apart H (F ⊠ G) := (h.symm.product_left h'.symm).symm

theorem rk_product (h : Apart F G) : rk (sat (F ⊠ G)) = rk (sat F) * rk (sat G) := by rw [sat_product h, rk_tens h.indep]

theorem product_eq_bot (h : Apart F G) : F ⊠ G = ⊥ ↔ F = ⊥ ∨ G = ⊥ := by
  rw [← sat_eq_bot, ← rk_eq_zero, rk_product h]; simp

theorem product_sheaf (h : Apart F (sheaf Y)) : F ⊠ sheaf Y = F.tens (sheaf Y) := by rw [product_comm, sheaf_product h.symm, tens_comm]

theorem sheaf_product_sheaf (h : Indep X Y) (hX : Bdl X) (hY : Bdl Y) : sheaf X ⊠ sheaf Y = sheaf (X.tens Y) := by
  rw [sheaf_product (apart_sheaf h), sheaf_tens hX hY]

@[simp] theorem top_product (G : L.Sheaf κ) : (⊤ : L.Sheaf ι) ⊠ G = G.right ι := by simpa using sheaf_product (X := (⊤ : L.Sub ι)) (G := G)
@[simp] theorem product_top (F : L.Sheaf ι) : F ⊠ (⊤ : L.Sheaf κ) = F.left κ := by simpa using product_sheaf (Y := (⊤ : L.Sub κ)) (F := F)
@[simp] theorem bot_product (G : L.Sheaf κ) : (⊥ : L.Sheaf ι) ⊠ G = ⊥ := by simp [product_eq_bot]
@[simp] theorem product_bot (F : L.Sheaf ι) : F ⊠ (⊥ : L.Sheaf κ) = ⊥ := by simp [product_eq_bot]

theorem product_mono_right (h : Apart F G') (l : G ≤ G') : F ⊠ G ≤ F ⊠ G' := by
  rw [product_comm, product_comm F]; exact reindex_mono (product_mono_left h.symm l)

theorem product_mono (h : Apart F' G) (h' : Apart F' G') (l : F ≤ F') (l' : G ≤ G') : F ⊠ G ≤ F' ⊠ G' :=
  (product_mono_left h l).trans (product_mono_right h' l')

theorem product_le_left (F : L.Sheaf ι) (G : L.Sheaf κ) : F ⊠ G ≤ F.left κ := (product_mono_right .top_right le_top).trans_eq (by simp)
theorem product_le_right (F : L.Sheaf ι) (G : L.Sheaf κ) : F ⊠ G ≤ G.right ι := (product_mono_left .top_left le_top).trans_eq (by simp)
theorem product_le_tens (F : L.Sheaf ι) (G : L.Sheaf κ) : F ⊠ G ≤ F.tens G := le_inf (product_le_left ..) (product_le_right ..)

theorem product_map (f : Mat κ μ) (h : Apart F G) : F ⊠ G.map f = (F ⊠ G).map (f.right ι) := by
  rw [product_comm, map_product f h.symm, product_comm F G, reindex_eq_map, reindex_eq_map, Lin.Sub.map_map, Lin.Sub.map_map]
  congr 1; ext; simp

theorem map_product_map (f : Mat ι μ) (g : Mat κ ν) (h : Apart F G) : F.map f ⊠ G.map g = (F ⊠ G).map (f.tens g) := by
  rw [map_product f (by apart), product_map g h, Lin.Sub.map_map, Mat.tens]

private theorem exact (h : Apart F G) (h' : Apart F' G) : (F ⊓ F') ⊠ G = F ⊠ G ⊓ F' ⊠ G ∧ (F ⊔ F') ⊠ G = F ⊠ G ⊔ F' ⊠ G := by
  have s : (F ⊔ F') ⊠ G = F ⊠ G ⊔ F' ⊠ G := by
    refine le_antisymm ?_ (sup_le (product_mono_left (by apart) le_sup_left) (product_mono_left (by apart) le_sup_right))
    have a : Apart (F.prod F') G := by apart
    have e := map_product .fst a
    have e' := map_product .snd a
    rw [map_fst_prod] at e; rw [map_snd_prod] at e'
    rw [Lin.Sub.sup_eq_map F, map_product _ a, e, e']
    rintro _ ⟨x, m, rfl⟩
    exact mem_sup.2 ⟨_, ⟨x, m, rfl⟩, _, ⟨x, m, rfl⟩, by ext; simp⟩
  refine ⟨eq_of_le (le_inf (product_mono_left h inf_le_left) (product_mono_left h' inf_le_right)) ?_ ?_, s⟩
  · simp [sat_product, h, h', h.inf_left h', ← tens_inf]
  have := height_sup_add_inf (F ⊠ G) (F' ⊠ G)
  rw [← s, height_product h, height_product h', height_product (h.sup_left h'), Hom.map_sup] at this
  rw [height_product (h.inf_left h'), Hom.map_inf]
  linear_combination rk (sat G) * height_sup_add_inf F F' + height G * rk_sup_add_inf (sat F) (sat F') - this

theorem inf_product (h : Apart F G) (h' : Apart F' G) : (F ⊓ F') ⊠ G = F ⊠ G ⊓ F' ⊠ G := (exact h h').1
theorem sup_product (h : Apart F G) (h' : Apart F' G) : (F ⊔ F') ⊠ G = F ⊠ G ⊔ F' ⊠ G := (exact h h').2
theorem product_inf (h : Apart F G) (h' : Apart F G') : F ⊠ (G ⊓ G') = F ⊠ G ⊓ F ⊠ G' := by
  rw [product_comm, inf_product h.symm h'.symm, reindex_inf, reindex_product, reindex_product]
theorem product_sup (h : Apart F G) (h' : Apart F G') : F ⊠ (G ⊔ G') = F ⊠ G ⊔ F ⊠ G' := by
  rw [product_comm, sup_product h.symm h'.symm, reindex_sup, reindex_product, reindex_product]

theorem finsetSup_product {s : Finset β} {F : β → L.Sheaf ι} (h : ∀ a ∈ s, Apart (F a) G) : s.sup F ⊠ G = s.sup fun a => F a ⊠ G := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.sup_cons, Finset.sup_cons, sup_product h.1 ((ApartFrom G).finsetSup h.2), ih h.2]

theorem product_finsetSup {s : Finset β} {G : β → L.Sheaf κ} (h : ∀ a ∈ s, Apart F (G a)) : F ⊠ s.sup G = s.sup fun a => F ⊠ G a := by
  rw [product_comm, finsetSup_product fun a m => (h a m).symm, reindex_eq_map, map_finsetSup]
  simp only [← reindex_eq_map, reindex_product]

theorem inf_sheaf_product (h : Apart F G) (h' : Apart (sheaf X) G) : (F ⊓ sheaf X) ⊠ G = F ⊠ G ⊓ (sheaf X).left κ := by
  have := product_le_right F G
  rw [inf_product h h', sheaf_product h', tens]; order

theorem product_inf_sheaf (h : Apart F G) (h' : Apart F (sheaf Y)) : F ⊠ (G ⊓ sheaf Y) = F ⊠ G ⊓ (sheaf Y).right ι := by
  have := product_le_left F G
  rw [product_inf h h', product_sheaf h', tens]; order

theorem comap_product (f : Mat μ ι) (h : Apart F G) : F.comap f ⊠ G = (F ⊠ G).comap (f.left κ) ⊓ G.right μ := by
  have k : ker f ⊠ G = G.right μ ⊓ ker (f.left κ) := by
    simpa [left_comap] using inf_sheaf_product (F := ⊤) (G := G) (X := ker f) .top_left (by rw [sheaf_ker]; apart)
  have m := map_product f (F := F.comap f) (G := G) (by apart)
  rw [map_comap_eq, inf_product (by apart) h, map_product f .top_left, top_product] at m
  refine le_antisymm (le_inf (map_le_iff.1 (m ▸ inf_le_right)) (product_le_right ..)) fun x hx => ?_
  obtain ⟨y, hy, e⟩ := m.le ⟨⟨x, hx.2, rfl⟩, hx.1⟩
  have : x - y ∈ ker f ⊠ G := k.ge (mem_inf.2 ⟨sub_mem hx.2 (product_le_right _ _ hy), by rw [mem_comap, map_sub, e, sub_self]; rfl⟩)
  simpa using add_mem (product_mono_left (F' := F.comap f) (by apart) (comap_mono f bot_le) this) hy

theorem product_comap (f : Mat μ κ) (h : Apart F G) : F ⊠ G.comap f = (F ⊠ G).comap (f.right ι) ⊓ F.left μ := by
  rw [product_comm, comap_product f h.symm, product_comm F G]; ext; simp

theorem len_product_left (h : Apart F G) (h' : Apart F' G) (s : sat F ≤ sat F') : len (F ⊠ G) (F' ⊠ G) = rk (sat G) * len F F' := by
  rw [len, len, ← sup_product h h', height_product h', height_product (h.sup_left h'), Hom.map_sup, sup_eq_right.2 s]; ring

theorem len_product_right (h : Apart F G) (h' : Apart F G') (s : sat G ≤ sat G') : len (F ⊠ G) (F ⊠ G') = rk (sat F) * len G G' := by
  rw [product_comm, product_comm F, len_reindex, len_product_left h.symm h'.symm s]

theorem product_le_iff_left (h : Apart F G) (h' : Apart F' G) (n : G ≠ ⊥) : F ⊠ G ≤ F' ⊠ G ↔ F ≤ F' := by
  rw [le_iff_len, le_iff_len (F := F), sat_product h, sat_product h', tens_le_iff_left h.indep h'.indep (by simpa)]
  exact and_congr_right fun s => by simp [len_product_left h h' s, n]

theorem product_le_iff_right (h : Apart F G) (h' : Apart F G') (n : F ≠ ⊥) : F ⊠ G ≤ F ⊠ G' ↔ G ≤ G' := by
  rw [product_comm, product_comm F, reindex_le_reindex, product_le_iff_left h.symm h'.symm n]

theorem product_inf_product (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) (l : F' ≤ F) :
    F' ⊠ G ⊓ F ⊠ (G ⊓ sheaf Y) = F' ⊠ (G ⊓ sheaf Y) := by
  rw [product_inf_sheaf h k, product_inf_sheaf h' k', ← inf_assoc, inf_eq_left.2 (product_mono_left h l)]

theorem height_product_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) (l : F' ≤ F) :
    height (F' ⊠ G ⊔ F ⊠ (G ⊓ sheaf Y)) = height (F' ⊠ G) + height (F ⊠ (G ⊓ sheaf Y)) - height (F' ⊠ (G ⊓ sheaf Y)) := by
  rw [← height_sup_add_inf, product_inf_product h h' k k' l, add_sub_cancel_right]

theorem inf_product_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) :
    (F ⊓ F') ⊠ G ⊔ (G ⊓ sheaf Y).right ι = (F ⊠ G ⊔ (G ⊓ sheaf Y).right ι) ⊓ (F' ⊠ G ⊔ (G ⊓ sheaf Y).right ι) := by
  have e {F : L.Sheaf ι} (h : Apart F G) (k : Apart F (sheaf Y)) := by
    simpa only [top_product, height_product h, height_product (h.inf_right k)] using height_product_sup .top_left h .top_left k le_top
  refine eq_of_le (by rw [inf_product h h']; order) ?_ ?_
  · simpa [sat_product, h, h', h.inf_left h', sup_comm] using
      (layer_tens_inf h.indep (h.inf_right k).indep h'.indep (h'.inf_right k').indep (sat.mono inf_le_left)).ge
  have := height_sup_add_inf (F ⊠ G ⊔ (G ⊓ sheaf Y).right ι) (F' ⊠ G ⊔ (G ⊓ sheaf Y).right ι)
  rw [← sup_sup_distrib_right, ← sup_product h h', e h k, e h' k', e (h.sup_left h') (k.sup_left k'), Hom.map_sup] at this
  rw [e (h.inf_left h') (k.inf_left k'), Hom.map_inf sat F]
  linear_combination (rk (sat G) - rk (sat (G ⊓ sheaf Y))) * height_sup_add_inf F F' +
    (height G - height (G ⊓ sheaf Y)) * rk_sup_add_inf (sat F) (sat F') - this

theorem product_inf_sup (h : Apart F G) (h' : Apart F' G) (k : Apart F (sheaf Y)) (k' : Apart F' (sheaf Y)) :
    F ⊠ G ⊓ (F' ⊠ G ⊔ (G ⊓ sheaf Y).right ι) = (F ⊓ F') ⊠ G ⊔ F ⊠ (G ⊓ sheaf Y) := by
  rw [← product_inf_product .top_left h .top_left k le_top, top_product, inf_comm _ (right ..),
    ← sup_inf_assoc_of_le _ (product_mono_left h inf_le_left), inf_product_sup h h' k k']; order

theorem sheaf_left_sup_right (h : Indep X Y) (hX : Bdl X) (hY : Bdl Y) :
    sheaf (X.left κ ⊔ Y.right ι) = (sheaf X).left κ ⊔ (sheaf Y).right ι := by
  obtain ⟨S, oX, oY⟩ := h
  have := (World.slopes_tens (fun _ => 0) (fun _ => 0) oX (On S).top oY (On Sᶜ).top hX Bdl.top hY Bdl.top le_top le_top).1
  simp only [add_zero, deg, Degrees.vol_zero, tens_top, top_tens] at this
  have l := Bdl.left (κ := κ) hX
  have r := Bdl.right (κ := ι) hY
  rw [← sheaf_left hX, ← sheaf_right hY, ← (sheaf_sat_eq_iff (F := sheaf (X.left κ) ⊔ sheaf (Y.right ι))).2]
  · simp [l, r]
  · rw [height_sheaf_sup l r, Hom.map_sup, sat_sheaf l, sat_sheaf r, ← tens]; linarith

theorem product_inf_sheaf_sup (h : Apart F G) (hF : Apart F (sheaf Y)) (hG : Apart (sheaf X) G) (i : Indep X Y) (hX : Bdl X) (hY : Bdl Y) :
    F ⊠ G ⊓ sheaf (X.left κ ⊔ Y.right ι) = (F ⊓ sheaf X) ⊠ G ⊔ F ⊠ (G ⊓ sheaf Y) := by
  have := congrArg (reindex (.prodComm κ ι)) (product_inf_sup (F := G) (F' := sheaf Y) (G := ⊤) (Y := X) .top_right .top_right hG.symm
    (apart_sheaf i.symm))
  simp only [← top_product, reindex_inf, reindex_sup, reindex_product, top_inf_eq] at this
  simp only [top_product, product_top] at this
  rw [← product_inf_sup h hG hF (apart_sheaf i), sup_comm (_ ⊠ _), ← this, ← inf_assoc, inf_eq_left.2 (product_le_right F G),
    sheaf_left_sup_right i hX hY, sup_comm]

theorem images_product {P : Class L} (hP : ∀ {ι : Type} [Finite ι] g (X : L.Sub ι), P X → P (perm g X)) (hF : images P F) (hG : images P G) :
    images P (F ⊠ G) := by
  by_cases a : Apart F G
  swap; simp [product_of_not_apart a]
  obtain ⟨_, _, X, f, h, b, rfl⟩ := hF
  obtain ⟨_, _, Y, f', h', b', rfl⟩ := hG
  obtain ⟨g, g', e, e', i⟩ := a.exists_indep X Y
  rw [← e, ← e', Hom.map_map, Hom.map_map, move_sheaf, move_sheaf, map_product_map _ _ (apart_sheaf i), sheaf_product (apart_sheaf i)]
  exact (images P).map ((images P).tens (images_sheaf (hP g X h)) (images_sheaf (hP g' Y h')))

end GaussianFoundations.Sheaf

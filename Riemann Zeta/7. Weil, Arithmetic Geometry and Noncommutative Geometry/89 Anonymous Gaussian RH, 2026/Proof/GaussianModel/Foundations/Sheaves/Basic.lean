import GaussianModel.Foundations.Sheaves.Defs
import GaussianModel.Foundations.Classes.DirectSums
import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations.Sheaf
open Lin.Sub
variable {L L' : Lin} {ι κ α : Type} {β : Type*} [Finite ι] [Finite κ]

@[simp] theorem box_const (Q : L.Sub Unit) : (box fun _ : ι => Q) = Q.pow ι := rfl
@[simp] theorem _root_.GaussianFoundations.Hom.map_box (φ : Hom L L') (Q : ι → L.Sub Unit) : φ (box Q) = box fun i => φ (Q i) := by simp [box]
@[gcongr] theorem box_mono {Q Q' : ι → L.Sub Unit} (h : ∀ i, Q i ≤ Q' i) : box Q ≤ box Q' := inter_mono fun i => comap_mono _ (h i)
theorem box_eq_pi (Q : ι → L.Sub Unit) : box Q = (pi Q).reindex (.prodPUnit ι) := by ext; simp

variable [World L] [Core L] {F F' G G' H : L.Sheaf ι} {X Y : L.Sub ι} {V V' : L.Div}

theorem le_sheaf_iff (h : Bdl X) : F ≤ sheaf X ↔ sat F ≤ X := ⟨fun l => sat_sheaf h ▸ sat.mono l, le_sheaf h⟩
theorem le_sheaf_sat (F : L.Sheaf ι) : F ≤ sheaf (sat F) := le_sheaf (isBundle_sat F) le_rfl
theorem sheaf_le_sheaf (h : Bdl X) (h' : Bdl Y) : sheaf X ≤ sheaf Y ↔ X ≤ Y := by rw [le_sheaf_iff h', sat_sheaf h]
theorem sheaf_inj (h : Bdl X) (h' : Bdl Y) : sheaf X = sheaf Y ↔ X = Y := by simp only [le_antisymm_iff, sheaf_le_sheaf, h, h']
theorem sat_sheaf_le (X : L.Sub ι) : sat (sheaf X) ≤ X := by by_cases h : Bdl X <;> simp [h, sheaf_of_not_isBundle]
theorem sheaf_mono (h : Bdl Y) (l : X ≤ Y) : sheaf X ≤ sheaf Y := le_sheaf h ((sat_sheaf_le X).trans l)

@[simp] theorem sheaf_top : sheaf (⊤ : L.Sub ι) = ⊤ := top_le_iff.1 (le_sheaf Bdl.top le_top)
theorem sheaf_inf (h : Bdl X) (h' : Bdl Y) : sheaf (X ⊓ Y) = sheaf X ⊓ sheaf Y :=
  eq_of_forall_le_iff fun F => by simp only [le_inf_iff, le_sheaf_iff, h, h', Bdl.inf h h']
theorem sheaf_comap (f : Mat κ ι) (h : Bdl X) : sheaf (X.comap f) = (sheaf X).comap f :=
  eq_of_forall_le_iff fun F => by simp only [← map_le_iff, le_sheaf_iff, h, Bdl.comap h, Hom.map_map]

theorem sheaf_finsetInf {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, Bdl (X a)) : sheaf (s.inf X) = s.inf fun a => sheaf (X a) :=
  eq_of_forall_le_iff fun F => by simp +contextual only [Finset.le_inf_iff, le_sheaf_iff, h, Bdl.finsetInf h]
theorem sheaf_inter [Finite α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : sheaf (inter X) = inter fun a => sheaf (X a) :=
  sheaf_finsetInf fun a _ => h a

private theorem sheaf_sum [Finite α] {κ : α → Type} [∀ a, Finite (κ a)] {X : ∀ a, L.Sub (κ a)} {f : ∀ a, Mat ι (κ a)} (h : ∀ a, Bdl (X a)) :
    sheaf (inter fun a => (X a).comap (f a)) = inter fun a => (sheaf (X a)).comap (f a) := by
  rw [sheaf_inter fun a => Bdl.comap (h a)]; simp only [sheaf_comap, h]

theorem sheaf_reindex (e : ι ≃ κ) (h : Bdl X) : sheaf (X.reindex e) = (sheaf X).reindex e := sheaf_comap _ h
theorem sheaf_prod {Y : L.Sub κ} (h : Bdl X) (h' : Bdl Y) : sheaf (X.prod Y) = (sheaf X).prod (sheaf Y) := by
  rw [prod, sheaf_inf (Bdl.comap h) (Bdl.comap h'), sheaf_comap _ h, sheaf_comap _ h', prod]
theorem sheaf_sigma [Finite α] {κ : α → Type} [∀ a, Finite (κ a)] {X : ∀ a, L.Sub (κ a)} (h : ∀ a, Bdl (X a)) :
    sheaf (sigma X) = sigma fun a => sheaf (X a) := sheaf_sum h
theorem sheaf_pi [Finite α] {X : α → L.Sub ι} (h : ∀ a, Bdl (X a)) : sheaf (pi X) = pi fun a => sheaf (X a) := sheaf_sum h
theorem sheaf_left (h : Bdl X) : sheaf (X.left κ) = (sheaf X).left κ := sheaf_sum fun _ => h
theorem sheaf_right (h : Bdl X) : sheaf (X.right κ) = (sheaf X).right κ := sheaf_sum fun _ => h
theorem sheaf_pow {Q : L.Sub Unit} (h : Bdl Q) : sheaf (Q.pow κ) = (sheaf Q).pow κ := sheaf_sum fun _ => h
theorem sheaf_tens {Y : L.Sub κ} (h : Bdl X) (h' : Bdl Y) : sheaf (X.tens Y) = (sheaf X).tens (sheaf Y) := by
  rw [tens, sheaf_inf (Bdl.left h) (Bdl.right h'), sheaf_left h, sheaf_right h', tens]

@[simp] theorem height_bot : height (⊥ : L.Sheaf ι) = 0 := by simpa using height_exact (1 : Mat ι ι) (⊥ : L.Sheaf ι)

@[simp] theorem height_sheaf (h : Bdl X) : height (sheaf X) = ht X := by
  simpa [deg, Degrees.vol_zero] using Core.height_sheaf_inf_box (V := fun _ => 0) (fun _ => le_rfl) h

@[simp] theorem height_top : height (⊤ : L.Sheaf ι) = 0 := by rw [← sheaf_top, height_sheaf Bdl.top, Degrees.ht_top]

theorem height_anti (h : F ≤ G) (s : sat G ≤ sat F) : height G ≤ height F := h.eq_or_lt.elim (· ▸ le_rfl) fun l => (height_lt l s).le

theorem eq_of_le (h : F ≤ G) (s : sat G ≤ sat F) (e : height F ≤ height G) : F = G := h.eq_of_not_lt fun l => (height_lt l s).not_ge e
theorem sat_eq_of_rk_le (h : F ≤ G) (r : rk (sat G) ≤ rk (sat F)) : sat F = sat G := eq_of_le_of_rk_le (sat.mono h) r

theorem ht_sat_le (F : L.Sheaf ι) : ht (sat F) ≤ height F := by simpa using height_anti (le_sheaf_sat F)
@[simp] theorem height_nonneg (F : L.Sheaf ι) : 0 ≤ height F := (Degrees.ht_nonneg (isBundle_sat F)).trans (ht_sat_le F)

theorem sheaf_sat_eq_iff : sheaf (sat F) = F ↔ height F ≤ ht (sat F) :=
  ⟨fun h => by simpa using (congrArg height h).ge, fun h => (eq_of_le (le_sheaf_sat F) (by simp) (by simpa)).symm⟩

@[simp] theorem sheaf_bot : sheaf (⊥ : L.Sub ι) = ⊥ := by simpa using sheaf_sat_eq_iff (F := (⊥ : L.Sheaf ι))
@[simp] theorem sheaf_ker (f : Mat ι κ) : sheaf (ker f : L.Sub ι) = ker f := by rw [sheaf_comap _ Bdl.bot, sheaf_bot]
@[simp] theorem sat_eq_bot : sat F = ⊥ ↔ F = ⊥ := by simpa using (le_sheaf_iff (F := F) Bdl.bot).symm

theorem height_map_eq {f : Mat ι κ} (h : ∀ x ∈ F, f.app x = 0 → x = 0) : height (F.map f) = height F := by
  have : F ⊓ ker f = ⊥ := le_bot_iff.1 fun x hx => h x hx.1 hx.2
  simpa [this] using height_exact f F

@[simp] theorem height_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : height (F.reindex e) = height F := by
  rw [reindex_eq_map]; exact height_map_eq fun x _ h => funext fun i => by simpa using congrFun h (e i)

@[simp] theorem height_prod (F : L.Sheaf ι) (G : L.Sheaf κ) : height (F.prod G) = height F + height G := by
  rw [← height_exact .fst, map_fst_prod, ker, comap_fst, ← prod_inf, inf_bot_eq, inf_top_eq, ← map_inr, add_comm,
    height_map_eq fun x _ h => by simpa [funext_iff] using h]

theorem height_fibre (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) : height (F ⊓ G.comap f) + height (F.map f ⊔ G) = height F + height G := by
  rw [← height_prod F G, ← height_exact (f.copair 1) (F.prod G), map_copair_prod, Lin.Sub.map_one,
    ← height_map_eq (f := .pair (1 : Mat ι ι) (-f)) (F := F ⊓ _) fun x _ h => by simp_all [funext_iff]]
  congr 2
  refine le_antisymm (map_le_iff.2 fun x h => by simp_all [funext_iff]) fun x h => ?_
  have e : f.app (fun i => x (.inl i)) = -fun k => x (.inr k) := by simp_all [eq_neg_iff_add_eq_zero]
  exact ⟨fun i => x (.inl i), by simpa [e] using mem_prod.1 h.1, by simp [e, funext_iff]⟩

theorem height_sup_add_inf (F G : L.Sheaf ι) : height (F ⊔ G) + height (F ⊓ G) = height F + height G := by
  simpa [add_comm] using height_fibre 1 F G

theorem height_comap (f : Mat κ ι) (F : L.Sheaf ι) : height (F.comap f) = height F - height (map f ⊤ ⊔ F) :=
  eq_sub_of_add_eq (by simpa using height_fibre f ⊤ F)

theorem height_map_le (f : Mat ι κ) (F : L.Sheaf ι) : height (F.map f) ≤ height F := by simp [← height_exact f F]
theorem height_comap_le (f : Mat κ ι) (F : L.Sheaf ι) : height (F.comap f) ≤ height F := by simp [height_comap]
theorem height_sup_le (F G : L.Sheaf ι) : height (F ⊔ G) ≤ height F + height G := by simp [← height_sup_add_inf F G]
theorem height_inf_le (F G : L.Sheaf ι) : height (F ⊓ G) ≤ height F + height G := by simp [← height_sup_add_inf F G]

theorem height_finsetSup_le (s : Finset β) (F : β → L.Sheaf ι) : height (s.sup F) ≤ ∑ a ∈ s, height (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [Finset.sup_cons, Finset.sum_cons]; linarith [height_sup_le (F a) (s.sup F)]

theorem height_finsetInf_le (s : Finset β) (F : β → L.Sheaf ι) : height (s.inf F) ≤ ∑ a ∈ s, height (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ h => rw [Finset.inf_cons, Finset.sum_cons]; linarith [height_inf_le (F a) (s.inf F)]

@[simp] theorem height_sigma [Fintype α] {ι : α → Type} [∀ a, Finite (ι a)] (F : ∀ a, L.Sheaf (ι a)) :
    height (sigma F) = ∑ a, height (F a) :=
  sigma_sum (T := Unit) ⟨fun _ => True, trivial, fun _ => id, id, id⟩ (fun _ F => height (L := L) F) (by simp) (by simp) (by simp)
    (fun _ => ()) F fun _ => trivial

@[simp] theorem height_pi [Fintype α] (F : α → L.Sheaf ι) : height (pi F) = ∑ a, height (F a) := by simp [pi_eq_sigma]
@[simp] theorem height_box [Fintype α] (I : α → L.Sheaf Unit) : height (box I) = ∑ a, height (I a) := by simp [box_eq_pi]
@[simp] theorem height_right (F : L.Sheaf ι) : height (F.right κ) = Nat.card κ * height F := by have := Fintype.ofFinite κ; simp [right]
@[simp] theorem height_left (F : L.Sheaf ι) : height (F.left κ) = Nat.card κ * height F := by simp [left_eq_right]
@[simp] theorem height_pow (I : L.Sheaf Unit) : height (I.pow κ) = Nat.card κ * height I := by simp [pow_eq_right]

theorem height_eq_zero : height F = 0 ↔ ∃ X, Neutral X ∧ sheaf X = F :=
  ⟨fun h => ⟨_, neutral_iff_le.2 ⟨isBundle_sat F, h ▸ ht_sat_le F⟩, sheaf_sat_eq_iff.2 (h ▸ Degrees.ht_nonneg (isBundle_sat F))⟩,
    by rintro ⟨X, h, rfl⟩; rw [height_sheaf h.1, h.2]⟩

theorem height_neutral (h : Neutral X) : height (sheaf X) = 0 := height_eq_zero.2 ⟨X, h, rfl⟩
theorem sheaf_sat_of_height (h : height F ≤ 0) : sheaf (sat F) = F := sheaf_sat_eq_iff.2 (h.trans (Degrees.ht_nonneg (isBundle_sat F)))

theorem sheaf_map (f : Mat ι κ) (h : Neutral X) : sheaf (X.map f) = (sheaf X).map f := by
  simpa [h.1] using sheaf_sat_of_height ((height_map_le f _).trans (height_neutral h).le)

theorem sheaf_sup (h : Neutral X) (h' : Neutral Y) : sheaf (X ⊔ Y) = sheaf X ⊔ sheaf Y := by
  rw [Lin.Sub.sup_eq_map, sheaf_map _ (Neutral.prod h h'), sheaf_prod h.1 h'.1, ← Lin.Sub.sup_eq_map]

theorem height_map_sheaf (f : Mat ι κ) (h : Bdl X) : height ((sheaf X).map f) = ht X - ht (X ⊓ ker f) := by
  rw [← height_sheaf h, ← height_exact f (sheaf X), ← sheaf_ker, ← sheaf_inf h (by in_class), height_sheaf (by in_class)]; ring

theorem height_sheaf_sup (h : Bdl X) (h' : Bdl Y) : height (sheaf X ⊔ sheaf Y) = ht X + ht Y - ht (X ⊓ Y) :=
  eq_sub_of_add_eq (by simpa [← sheaf_inf, h, h', Bdl.inf h h'] using height_sup_add_inf (sheaf X) (sheaf Y))

theorem len_eq (F G : L.Sheaf ι) : len F G = height (F ⊓ G) - height F := by unfold len; linarith [height_sup_add_inf F G]
theorem len_of_ge (h : G ≤ F) : len F G = height G - height F := by simp [len, h]
theorem len_of_le (h : F ≤ G) : len F G = 0 := by simp [len, h]
@[simp] theorem len_self (F : L.Sheaf ι) : len F F = 0 := len_of_le le_rfl
@[simp] theorem len_top (F : L.Sheaf ι) : len F ⊤ = 0 := len_of_le le_top
@[simp] theorem bot_len (F : L.Sheaf ι) : len ⊥ F = 0 := len_of_le bot_le
@[simp] theorem top_len (F : L.Sheaf ι) : len ⊤ F = height F := by simp [len]
theorem len_swap (F G : L.Sheaf ι) : len G F = len F G + height F - height G := by simp only [len, sup_comm]; ring
theorem len_sup_self (F G : L.Sheaf ι) : len (F ⊔ G) G = len F G := by simp [len]
theorem len_self_inf (F G : L.Sheaf ι) : len F (F ⊓ G) = len F G := by simp [len_eq]
theorem len_le_height (F G : L.Sheaf ι) : len F G ≤ height G := by simp [len]

theorem len_sup_eq (F F' G : L.Sheaf ι) : len (F ⊔ F') G = len F (F' ⊔ G) + len F' G := by simp [len, sup_assoc]
theorem len_inf_eq (F G G' : L.Sheaf ι) : len F (G ⊓ G') = len F G + len (F ⊓ G) G' := by simp [len_eq, inf_assoc]
theorem len_add_len (h : G ≤ F) (h' : H ≤ G) : len F G + len G H = len F H := by simp [len_of_ge, h, h', h'.trans h]

theorem len_map (f : Mat ι κ) (F : L.Sheaf ι) (G : L.Sheaf κ) : len (F.map f) G = len F (G.comap f) := by
  rw [len, len_eq]; linarith [height_fibre f F G]

theorem len_nonneg (s : sat F ≤ sat G) : 0 ≤ len F G := sub_nonneg.2 (height_anti le_sup_right (by simpa))
theorem le_of_len_le (s : sat F ≤ sat G) (h : len F G ≤ 0) : F ≤ G := sup_eq_right.1 (eq_of_le le_sup_right (by simpa) (sub_nonpos.1 h)).symm
theorem le_iff_len : F ≤ G ↔ sat F ≤ sat G ∧ len F G = 0 := ⟨fun h => ⟨sat.mono h, len_of_le h⟩, fun h => le_of_len_le h.1 h.2.le⟩

theorem len_le_torsion (s : sat F ≤ sat G) : len F G ≤ height G - ht (sat G) := sub_le_sub_left (by simpa [s] using ht_sat_le (F ⊔ G)) _

theorem len_mono_left (h : F ≤ F') (s : sat F' ≤ sat F ⊔ sat G) : len F G ≤ len F' G :=
  sub_le_sub_left (height_anti (sup_le_sup_right h G) (by simpa)) _

theorem len_anti_right (h : G' ≤ G) (s : sat F ⊓ sat G ≤ sat G') : len F G ≤ len F G' := by
  rw [len_eq, len_eq]; exact sub_le_sub_right (height_anti (inf_le_inf_left F h) (by simpa)) _

theorem len_mono (h : F ≤ F') (h' : G' ≤ G) (s : sat F' ≤ sat G') : len F G ≤ len F' G' :=
  (len_anti_right h' (inf_le_left.trans ((sat.mono h).trans s))).trans (len_mono_left h (s.trans le_sup_right))

theorem len_triangle (s : sat F ≤ sat G) (s' : sat G ≤ sat H) : len F H ≤ len F G + len G H := by
  linarith [len_sup_eq F G H, len_mono (le_refl F) (le_sup_left : G ≤ G ⊔ H) s,
    len_mono (le_sup_left : F ≤ F ⊔ G) (le_refl H) (by simp [s', s.trans s'])]

theorem len_sup_right (s : sat F ≤ sat G) (H : L.Sheaf ι) : len (F ⊔ H) (G ⊔ H) ≤ len F G := by
  refine le_trans (le_of_eq ?_) (len_mono (le_refl F) (le_sup_left : G ≤ G ⊔ H) s)
  unfold len; congr 2; order

theorem len_inf_right (s : sat F ≤ sat G) (H : L.Sheaf ι) : len (F ⊓ H) (G ⊓ H) ≤ len F G := by
  refine le_trans (le_of_eq ?_) (len_mono (inf_le_left : F ⊓ H ≤ F) (le_refl G) s)
  rw [len_eq, len_eq]; congr 2; order

theorem len_sup_sup (s : sat F ≤ sat G) (s' : sat F' ≤ sat G') : len (F ⊔ F') (G ⊔ G') ≤ len F G + len F' G' :=
  (len_triangle (G := G ⊔ F') (by simp only [Hom.map_sup]; gcongr) (by simp only [Hom.map_sup]; gcongr)).trans
    (add_le_add (len_sup_right s _) (by simpa only [sup_comm G] using len_sup_right s' G))

theorem len_inf_inf (s : sat F ≤ sat G) (s' : sat F' ≤ sat G') : len (F ⊓ F') (G ⊓ G') ≤ len F G + len F' G' :=
  (len_triangle (G := G ⊓ F') (by simp only [Hom.map_inf]; gcongr) (by simp only [Hom.map_inf]; gcongr)).trans
    (add_le_add (len_inf_right s _) (by simpa only [inf_comm G] using len_inf_right s' G))

theorem len_sup_le (s : sat F ≤ sat G) (s' : sat F' ≤ sat G) : len (F ⊔ F') G ≤ len F G + len F' G := by simpa using len_sup_sup s s'
theorem len_inf_le (s : sat F ≤ sat G) (s' : sat F ≤ sat G') : len F (G ⊓ G') ≤ len F G + len F G' := by simpa using len_inf_inf s s'

theorem len_finsetSup_le {s : Finset β} {F G : β → L.Sheaf ι} (h : ∀ a ∈ s, sat (F a) ≤ sat (G a)) :
    len (s.sup F) (s.sup G) ≤ ∑ a ∈ s, len (F a) (G a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.sup_cons, Finset.sup_cons, Finset.sum_cons]
    exact (len_sup_sup h.1 (by simpa only [Hom.map_finsetSup] using Finset.sup_mono_fun h.2)).trans (add_le_add le_rfl (ih h.2))

theorem len_finsetInf_le {s : Finset β} {F G : β → L.Sheaf ι} (h : ∀ a ∈ s, sat (F a) ≤ sat (G a)) :
    len (s.inf F) (s.inf G) ≤ ∑ a ∈ s, len (F a) (G a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h; rw [Finset.inf_cons, Finset.inf_cons, Finset.sum_cons]
    exact (len_inf_inf h.1 (by simpa only [Hom.map_finsetInf] using Finset.inf_mono_fun h.2)).trans (add_le_add le_rfl (ih h.2))

theorem len_map_le (f : Mat ι κ) (s : sat F ≤ sat G) : len (F.map f) (G.map f) ≤ len F G :=
  (len_map ..).trans_le (len_mono le_rfl ((gc f).le_u_l G) s)
theorem len_comap_le (f : Mat κ ι) (s : sat F ≤ sat G) : len (F.comap f) (G.comap f) ≤ len F G :=
  (len_map ..).symm.trans_le (len_mono ((gc f).l_u_le F) le_rfl s)

@[simp] theorem len_reindex (e : ι ≃ κ) (F G : L.Sheaf ι) : len (F.reindex e) (G.reindex e) = len F G := by simp [len, ← reindex_sup]
@[simp] theorem len_prod (F G : L.Sheaf ι) (F' G' : L.Sheaf κ) : len (F.prod F') (G.prod G') = len F G + len F' G' := by
  simp only [len, ← prod_sup, height_prod]; ring
@[simp] theorem len_pi [Fintype α] (F G : α → L.Sheaf ι) : len (pi F) (pi G) = ∑ a, len (F a) (G a) := by simp [len, ← pi_sup]
@[simp] theorem len_left (F G : L.Sheaf ι) : len (F.left κ) (G.left κ) = Nat.card κ * len F G := by simp [len, ← left_sup, mul_sub]
@[simp] theorem len_right (F G : L.Sheaf ι) : len (F.right κ) (G.right κ) = Nat.card κ * len F G := by simp [len, ← right_sup, mul_sub]
@[simp] theorem len_pow (I J : L.Sheaf Unit) : len (I.pow κ) (J.pow κ) = Nat.card κ * len I J := by simp [len, ← Lin.Sub.pow_sup, mul_sub]

@[gcongr] theorem ideal_anti (h : V ≤ V') : ideal V' ≤ ideal (L := L) V := by rw [← inf_eq_right, ← ideal_sup, sup_eq_right.2 h]

@[simp] theorem mem_ideals {V : ι → L.Div} {x} : x ∈ ideals V ↔ ∀ i, (fun _ => x i) ∈ ideal (V i) := mem_box
@[simp] theorem ideals_const (V : L.Div) : (ideals fun _ : ι => V) = (ideal V).pow ι := rfl
@[simp] theorem sat_ideals (V : ι → L.Div) : sat (ideals V) = ⊤ := by simp [ideals]
@[gcongr] theorem ideals_anti {V V' : ι → L.Div} (h : ∀ i, V i ≤ V' i) : ideals V' ≤ ideals V := box_mono fun i => ideal_anti (h i)
theorem ideals_elim (V : ι → L.Div) (V' : κ → L.Div) : ideals (Sum.elim V V') = (ideals V).prod (ideals V') := by ext; simp

theorem height_inf_ideals {V : ι → L.Div} (hV : ∀ i, 0 ≤ V i) (h : Bdl X) : height (sheaf X ⊓ ideals V) = -deg (fun i => -V i) X :=
  Core.height_sheaf_inf_box hV h

theorem height_inf_ideal (hV : 0 ≤ V) (h : Bdl X) : height (sheaf X ⊓ (ideal V).pow ι) = ht X + rk X * ddeg V := by
  have : vol (fun _ => -V) X = rk X * ddeg (-V) := by simpa [Degrees.vol_zero, ddeg] using Degrees.vol_add (fun _ => 0) (-V) X
  rw [← ideals_const, height_inf_ideals (fun _ => hV) h, deg, this]; simp

theorem height_ideal (hV : 0 ≤ V) : height (ideal V) = ddeg V := by
  simpa [Degrees.ht_top] using height_inf_ideal (ι := Unit) hV Bdl.top

theorem ideal_inf (hV : 0 ≤ V) (hV' : 0 ≤ V') : ideal (V ⊓ V') = ideal V ⊔ ideal V' := by
  refine (eq_of_le (sup_le (ideal_anti inf_le_left) (ideal_anti inf_le_right)) (by simp) ?_).symm
  have := height_sup_add_inf (ideal V) (ideal V')
  rw [← ideal_sup, height_ideal hV, height_ideal hV', height_ideal (hV.trans le_sup_left), ← map_add, ← inf_add_sup V V', map_add] at this
  rw [height_ideal (le_inf hV hV')]; linarith

theorem ideals_le_comap {V : ι → L.Div} {V' : κ → L.Div} {f : Mat ι κ} (h : f.Integral (fun i => -V i) fun k => -V' k) :
    ideals V ≤ (ideals V').comap f := by
  classical
  have := Fintype.ofFinite ι
  intro x hx
  simp only [mem_comap, mem_ideals, Mat.app_eq_sum] at hx ⊢
  refine fun k => fun_sum_mem (x := fun i _ => f.row k i • x i) fun i _ => ?_
  by_cases l : V' k ≤ V i
  · exact zsmul_mem (ideal_anti l (hx i)) (f.row k i)
  · have := h k (Pi.single i 1) fun j hj => Pi.single_eq_of_ne (by rintro rfl; exact l (neg_le_neg_iff.1 hj)) _
    simp_all [Mat.app_single]

end GaussianFoundations.Sheaf

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.IntegerMatrices

noncomputable section
namespace GaussianFoundations.Lin.Sub
variable {L : Lin} {ι ι' κ κ' μ α : Type} [Finite ι] [Finite ι'] [Finite κ] [Finite κ'] [Finite μ] [Finite α]

section basic
variable {X Y : L.Sub ι} {x y : ι → L.M} {β : Type*}

omit [Finite ι] in
theorem fun_add_mem (h : x ∈ X) (h' : y ∈ X) : (fun i => x i + y i) ∈ X := add_mem h h'
omit [Finite ι] in
theorem fun_sub_mem (h : x ∈ X) (h' : y ∈ X) : (fun i => x i - y i) ∈ X := sub_mem h h'
omit [Finite ι] in
@[simp] theorem fun_neg_mem_iff : (fun i => -x i) ∈ X ↔ x ∈ X := neg_mem_iff (x := x)
omit [Finite ι] in
theorem fun_sum_mem {s : Finset β} {x : β → ι → L.M} (h : ∀ a ∈ s, x a ∈ X) : (fun i => ∑ a ∈ s, x a i) ∈ X := by
  simpa [Finset.sum_fn] using sum_mem h

omit [Finite ι] [Finite κ] [Finite μ] in
theorem fun_app_mem (f : Mat κ μ) {x : κ → ι → L.M} (h : ∀ k, x k ∈ X) (m : μ) : (fun i => f.app (fun k => x k i) m) ∈ X :=
  f.app_pi x m ▸ f.app_mem h m

theorem mem_map_of_mem (f : Mat ι κ) (h : x ∈ X) : f.app x ∈ X.map f := ⟨x, h, rfl⟩
theorem mem_sup_iff_sub : x ∈ X ⊔ Y ↔ ∃ a ∈ X, (fun i => x i - a i) ∈ Y := by
  simp only [mem_sup, ← eq_sub_iff_add_eq', exists_eq_right]; rfl

theorem mem_finsetSup {s : Finset β} {X : β → L.Sub ι} : x ∈ s.sup X ↔ ∃ y : β → ι → L.M, (∀ a, y a ∈ X a) ∧ ∑ a ∈ s, y a = x := by
  classical
  refine ⟨fun h => ?_, fun ⟨y, h, e⟩ => e ▸ sum_mem fun a ha => Finset.le_sup (f := X) ha (h a)⟩
  induction s using Finset.cons_induction generalizing x with
  | empty => exact ⟨0, by simp, by simpa [eq_comm] using h⟩
  | cons a s ha ih =>
    rw [Finset.sup_cons, mem_sup] at h
    obtain ⟨u, hu, v, hv, rfl⟩ := h
    obtain ⟨y, hy, rfl⟩ := ih hv
    refine ⟨Function.update y a u, fun b => ?_, by rw [Finset.sum_cons, Finset.sum_update_of_notMem ha]; simp⟩
    obtain rfl | e := eq_or_ne b a <;> simp [*]

theorem inter_le (X : α → L.Sub ι) (a : α) : inter X ≤ X a := fun _ h => mem_inter.1 h a
@[simp] theorem le_inter_iff {X : α → L.Sub ι} : Y ≤ inter X ↔ ∀ a, Y ≤ X a := by simp [inter]
theorem inter_eq_inf [Fintype α] (X : α → L.Sub ι) : inter X = Finset.univ.inf X := by ext; simp
@[gcongr] theorem inter_mono {X Y : α → L.Sub ι} (h : ∀ a, X a ≤ Y a) : inter X ≤ inter Y :=
  le_inter_iff.2 fun a => (inter_le X a).trans (h a)
theorem comap_inter (f : Mat κ ι) (X : α → L.Sub ι) : (inter X).comap f = inter fun a => (X a).comap f := by ext; simp
theorem comap_finsetInf (f : Mat κ ι) (s : Finset β) (X : β → L.Sub ι) : (s.inf X).comap f = s.inf fun a => (X a).comap f := by ext; simp
theorem map_finsetSup (f : Mat ι κ) (s : Finset β) (X : β → L.Sub ι) : (s.sup X).map f = s.sup fun a => (X a).map f := by
  induction s using Finset.cons_induction <;> simp [*, map_sup]
@[simp] theorem map_zero_mat (X : L.Sub ι) : X.map (0 : Mat ι κ) = ⊥ := le_bot_iff.1 (map_le_iff.2 fun x _ => by simp)
@[simp] theorem comap_zero_mat (X : L.Sub ι) : X.comap (0 : Mat κ ι) = ⊤ := by ext; simp
theorem map_comap_eq (f : Mat κ ι) (X : L.Sub ι) : (X.comap f).map f = map f ⊤ ⊓ X := by simp [← map_inf_comap]

end basic

section reindex
variable (e : ι ≃ κ) (X Y : L.Sub ι)

@[simp] theorem reindex_refl : X.reindex (.refl ι) = X := by ext; simp
@[simp] theorem reindex_reindex (e' : κ ≃ μ) : (X.reindex e).reindex e' = X.reindex (e.trans e') := by ext; simp

/-- Construction for direct sums used in `Lin.Sub.reindexIso_apply`. -/
def reindexIso : L.Sub ι ≃o L.Sub κ :=
  Equiv.toOrderIso ⟨reindex e, reindex e.symm, fun _ => by simp, fun _ => by simp⟩ (fun _ _ => comap_mono _) fun _ _ => comap_mono _

@[simp] theorem reindexIso_apply : reindexIso e X = X.reindex e := rfl
theorem reindex_inf : (X ⊓ Y).reindex e = X.reindex e ⊓ Y.reindex e := rfl
theorem reindex_sup : (X ⊔ Y).reindex e = X.reindex e ⊔ Y.reindex e := (reindexIso e).map_sup X Y
@[simp] theorem reindex_top : (⊤ : L.Sub ι).reindex e = ⊤ := rfl
@[simp] theorem reindex_bot : (⊥ : L.Sub ι).reindex e = ⊥ := (reindexIso e).map_bot
theorem map_reindex_eq (f : Mat κ μ) : (X.reindex e).map f = X.map (f.comp (.pull e.symm)) := by
  rw [← map_map]; congr 1; ext x; exact ⟨fun h => ⟨_, mem_reindex.1 h, by simp⟩, by rintro ⟨x, h, rfl⟩; simpa using h⟩
variable {e X Y}
@[simp] theorem reindex_le_reindex : X.reindex e ≤ Y.reindex e ↔ X ≤ Y := (reindexIso e).le_iff_le
@[simp] theorem reindex_inj : X.reindex e = Y.reindex e ↔ X = Y := (reindexIso e).injective.eq_iff
@[gcongr] theorem reindex_mono (h : X ≤ Y) : X.reindex e ≤ Y.reindex e := by simpa

end reindex

section prod
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ)

@[simp] theorem map_fst_prod : (X.prod Y).map .fst = X :=
  le_antisymm (map_le_iff.2 inf_le_left) fun x h => ⟨Sum.elim x 0, by simpa using h, by simp⟩
@[simp] theorem map_snd_prod : (X.prod Y).map .snd = Y :=
  le_antisymm (map_le_iff.2 inf_le_right) fun x h => ⟨Sum.elim 0 x, by simpa using h, by simp⟩
theorem comap_pair_prod (f : Mat μ ι) (g : Mat μ κ) : (X.prod Y).comap (f.pair g) = X.comap f ⊓ Y.comap g := by ext; simp
@[simp] theorem comap_inl_prod : (X.prod Y).comap .inl = X := by ext; simp
@[simp] theorem comap_inr_prod : (X.prod Y).comap .inr = Y := by ext; simp
theorem comap_fst : X.comap .fst = X.prod (⊤ : L.Sub κ) := by ext; simp
theorem comap_snd : Y.comap .snd = (⊤ : L.Sub ι).prod Y := by ext; simp
theorem map_inl : X.map .inl = X.prod (⊥ : L.Sub κ) :=
  le_antisymm (map_le_iff.2 (by simp)) fun x h => ⟨_, (mem_prod.1 h).1, by simp_all [funext_iff]⟩
theorem map_inr : Y.map .inr = (⊥ : L.Sub ι).prod Y :=
  le_antisymm (map_le_iff.2 (by simp)) fun x h => ⟨_, (mem_prod.1 h).2, by simp_all [funext_iff]⟩
@[simp] theorem prod_top : (⊤ : L.Sub ι).prod (⊤ : L.Sub κ) = ⊤ := by ext; simp
@[simp] theorem prod_bot : (⊥ : L.Sub ι).prod (⊥ : L.Sub κ) = ⊥ := by ext; simp [funext_iff]
theorem prod_inf : (X ⊓ X').prod (Y ⊓ Y') = X.prod Y ⊓ X'.prod Y' := by ext; simp; tauto
theorem prod_sup : (X ⊔ X').prod (Y ⊔ Y') = X.prod Y ⊔ X'.prod Y' := by
  ext x; simp only [mem_prod, mem_sup_iff_sub]
  exact ⟨fun ⟨⟨a, h, h'⟩, b, k, k'⟩ => ⟨Sum.elim a b, ⟨h, k⟩, h', k'⟩, fun ⟨a, h, h'⟩ => ⟨⟨_, h.1, h'.1⟩, _, h.2, h'.2⟩⟩
theorem prod_eq_sup : X.prod Y = X.map .inl ⊔ Y.map .inr := by simp [map_inl, map_inr, ← prod_sup]
theorem map_copair_prod (f : Mat ι μ) (g : Mat κ μ) : (X.prod Y).map (f.copair g) = X.map f ⊔ Y.map g := by
  simp only [prod_eq_sup, map_sup, map_map]; congr 2 <;> ext <;> simp
theorem prod_map (f : Mat ι ι') (g : Mat κ κ') : (X.map f).prod (Y.map g) = (X.prod Y).map (f.prod g) := by
  simp only [prod_eq_sup, map_sup, map_map]; congr 2 <;> ext <;> simp
theorem prod_comap (f : Mat ι' ι) (g : Mat κ' κ) : (X.comap f).prod (Y.comap g) = (X.prod Y).comap (f.prod g) := by ext; simp
theorem prod_comm : (X.prod Y).reindex (.sumComm ι κ) = Y.prod X := by ext; simp [and_comm]
theorem inf_eq_comap : X ⊓ X' = (X.prod X').comap (.pair 1 1) := by ext; simp
variable {X X' Y Y'}
@[gcongr] theorem prod_mono (h : X ≤ X') (h' : Y ≤ Y') : X.prod Y ≤ X'.prod Y' := by unfold prod; gcongr
@[simp] theorem prod_le_prod : X.prod Y ≤ X'.prod Y' ↔ X ≤ X' ∧ Y ≤ Y' :=
  ⟨fun h => ⟨by simpa using map_mono .fst h, by simpa using map_mono .snd h⟩, fun h => prod_mono h.1 h.2⟩
@[simp] theorem prod_inj : X.prod Y = X'.prod Y' ↔ X = X' ∧ Y = Y' := by simp only [le_antisymm_iff, prod_le_prod]; tauto

end prod

section sigma
variable {ι κ : α → Type} [∀ a, Finite (ι a)] [∀ a, Finite (κ a)] (X Y : ∀ a, L.Sub (ι a))

@[simp] theorem sigma_top : (sigma fun a => (⊤ : L.Sub (ι a))) = ⊤ := by ext; simp
@[simp] theorem sigma_bot : (sigma fun a => (⊥ : L.Sub (ι a))) = ⊥ := by ext; simp [funext_iff, Sigma.forall]
theorem sigma_inf : (sigma fun a => X a ⊓ Y a) = sigma X ⊓ sigma Y := by ext; simp [forall_and]
theorem sigma_sup : (sigma fun a => X a ⊔ Y a) = sigma X ⊔ sigma Y := by
  ext x; simp only [mem_sigma, mem_sup_iff_sub]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, h'⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, h' a⟩⟩
theorem sigma_comap (f : ∀ a, Mat (κ a) (ι a)) : (sigma fun a => (X a).comap (f a)) = (sigma X).comap (.sigma f) := by ext; simp
theorem sigma_map (f : ∀ a, Mat (ι a) (κ a)) : (sigma fun a => (X a).map (f a)) = (sigma X).map (.sigma f) := by
  ext x; simp only [mem_sigma, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩
@[simp] theorem map_pull_sigma (a : α) : (sigma X).map (.pull (⟨a, ·⟩)) = X a := by
  classical
  refine le_antisymm (map_le_iff.2 (inter_le _ a)) fun x h =>
    ⟨fun p => Pi.single (M := fun a => ι a → L.M) a x p.1 p.2, mem_sigma.2 fun b => ?_, by simp⟩
  obtain rfl | e := eq_or_ne b a <;> simp [*]
variable {X Y}
@[gcongr] theorem sigma_mono (h : ∀ a, X a ≤ Y a) : sigma X ≤ sigma Y := inter_mono fun a => comap_mono _ (h a)
@[simp] theorem sigma_le_sigma : sigma X ≤ sigma Y ↔ ∀ a, X a ≤ Y a :=
  ⟨fun h a => by simpa using map_mono (.pull (⟨a, ·⟩)) h, sigma_mono⟩

end sigma

section pi
variable (X Y : α → L.Sub ι)

theorem pi_eq_sigma : pi X = (sigma X).reindex (.sigmaEquivProd α ι) := by ext; simp
@[simp] theorem pi_top : (pi fun _ : α => (⊤ : L.Sub ι)) = ⊤ := by simp [pi_eq_sigma]
@[simp] theorem pi_bot : (pi fun _ : α => (⊥ : L.Sub ι)) = ⊥ := by simp [pi_eq_sigma]
theorem pi_inf : (pi fun a => X a ⊓ Y a) = pi X ⊓ pi Y := by ext; simp [forall_and]
theorem pi_sup : (pi fun a => X a ⊔ Y a) = pi X ⊔ pi Y := by simp only [pi_eq_sigma, sigma_sup, reindex_sup]
theorem pi_comap (f : α → Mat κ ι) : (pi fun a => (X a).comap (f a)) = (pi X).comap (.pi f) := by ext; simp
theorem pi_map (f : α → Mat ι κ) : (pi fun a => (X a).map (f a)) = (pi X).map (.pi f) := by
  ext x; simp only [mem_pi, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.1 p.2, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩
@[simp] theorem map_pull_pi (a : α) : (pi X).map (.pull (a, ·)) = X a := by
  rw [pi_eq_sigma, map_reindex_eq, ← map_pull_sigma X a]; congr 1; ext; simp
theorem comap_tuple_pi (f : α → Mat κ ι) : (pi X).comap (.tuple f) = inter fun a => (X a).comap (f a) := by ext; simp
theorem inter_eq_comap : inter X = (pi X).comap (.pull Prod.snd) := by ext; simp
theorem map_sumFst_pi [Fintype α] : (pi X).map (.sumFst α) = Finset.univ.sup X := by
  ext x; simp only [mem_pi, mem_map, mem_finsetSup, Mat.sumFst_app, Finset.sum_fn]
  exact ⟨fun ⟨y, h⟩ => ⟨fun a i => y (a, i), h⟩, fun ⟨y, h⟩ => ⟨fun p => y p.1 p.2, h⟩⟩
variable {X Y}
@[simp] theorem pi_le_pi : pi X ≤ pi Y ↔ ∀ a, X a ≤ Y a := by simp [pi_eq_sigma]
@[simp] theorem pi_inj : pi X = pi Y ↔ ∀ a, X a = Y a := by simp [le_antisymm_iff, forall_and]
@[gcongr] theorem pi_mono (h : ∀ a, X a ≤ Y a) : pi X ≤ pi Y := by simpa

end pi

section copies
variable (X X' : L.Sub ι) (Y Y' : L.Sub κ) (Q Q' : L.Sub Unit) {β : Type*} (s : Finset β)

theorem left_eq_right : X.left κ = (X.right κ).reindex (.prodComm κ ι) := by ext; simp
theorem pow_eq_right : Q.pow κ = (Q.right κ).reindex (.prodPUnit κ) := by ext; simp
@[simp] theorem pow_unit : Q.pow Unit = Q := by ext; simp [Unique.forall_iff]
@[simp] theorem pow_left : (Q.pow ι).left κ = Q.pow (ι × κ) := by ext; simpa using forall_comm
@[simp] theorem pow_right : (Q.pow κ).right ι = Q.pow (ι × κ) := by ext; simp
theorem pow_sum : Q.pow (ι ⊕ κ) = (Q.pow ι).prod (Q.pow κ) := by ext; simp
@[simp] theorem pow_reindex (e : ι ≃ κ) : (Q.pow ι).reindex e = Q.pow κ := by ext; simp [e.surjective.forall]

@[simp] theorem right_top : (⊤ : L.Sub ι).right κ = ⊤ := pi_top
@[simp] theorem right_bot : (⊥ : L.Sub ι).right κ = ⊥ := pi_bot
@[simp] theorem left_top : (⊤ : L.Sub ι).left κ = ⊤ := by simp [left_eq_right]
@[simp] theorem left_bot : (⊥ : L.Sub ι).left κ = ⊥ := by simp [left_eq_right]
@[simp] theorem pow_top : (⊤ : L.Sub Unit).pow κ = ⊤ := by simp [pow_eq_right]
@[simp] theorem pow_bot : (⊥ : L.Sub Unit).pow κ = ⊥ := by simp [pow_eq_right]
theorem right_inf : (X ⊓ X').right κ = X.right κ ⊓ X'.right κ := pi_inf ..
theorem right_sup : (X ⊔ X').right κ = X.right κ ⊔ X'.right κ := pi_sup ..
theorem left_inf : (X ⊓ X').left κ = X.left κ ⊓ X'.left κ := by simp only [left_eq_right, right_inf, reindex_inf]
theorem left_sup : (X ⊔ X').left κ = X.left κ ⊔ X'.left κ := by simp only [left_eq_right, right_sup, reindex_sup]
theorem pow_inf : (Q ⊓ Q').pow κ = Q.pow κ ⊓ Q'.pow κ := by simp only [pow_eq_right, right_inf, reindex_inf]
theorem pow_sup : (Q ⊔ Q').pow κ = Q.pow κ ⊔ Q'.pow κ := by simp only [pow_eq_right, right_sup, reindex_sup]
theorem right_finsetInf (X : β → L.Sub ι) : (s.inf X).right κ = s.inf fun a => (X a).right κ := by
  induction s using Finset.cons_induction <;> simp [*, right_inf]
theorem right_finsetSup (X : β → L.Sub ι) : (s.sup X).right κ = s.sup fun a => (X a).right κ := by
  induction s using Finset.cons_induction <;> simp [*, right_sup]
theorem left_finsetInf (X : β → L.Sub ι) : (s.inf X).left κ = s.inf fun a => (X a).left κ := by
  induction s using Finset.cons_induction <;> simp [*, left_inf]
theorem left_finsetSup (X : β → L.Sub ι) : (s.sup X).left κ = s.sup fun a => (X a).left κ := by
  induction s using Finset.cons_induction <;> simp [*, left_sup]
theorem pow_finsetInf (Q : β → L.Sub Unit) : (s.inf Q).pow κ = s.inf fun a => (Q a).pow κ := by
  induction s using Finset.cons_induction <;> simp [*, pow_inf]
theorem pow_finsetSup (Q : β → L.Sub Unit) : (s.sup Q).pow κ = s.sup fun a => (Q a).pow κ := by
  induction s using Finset.cons_induction <;> simp [*, pow_sup]

theorem right_map (f : Mat ι ι') : (X.map f).right κ = (X.right κ).map (f.right κ) := pi_map ..
theorem right_comap (f : Mat ι' ι) : (X.comap f).right κ = (X.right κ).comap (f.right κ) := pi_comap ..
theorem left_comap (f : Mat ι' ι) : (X.comap f).left κ = (X.left κ).comap (f.left κ) := by ext; simp
theorem left_map (f : Mat ι ι') : (X.map f).left κ = (X.left κ).map (f.left κ) := by
  ext x; simp only [mem_left, mem_map]
  exact ⟨fun h => by choose y h h' using h; exact ⟨fun p => y p.2 p.1, h, by simp [h']⟩, fun ⟨y, h, h'⟩ a => ⟨_, h a, by simp [← h']⟩⟩

theorem left_le_comap (g : Mat κ κ') : X.left κ ≤ (X.left κ').comap (g.right ι) := fun x h => by
  simpa using fun_app_mem g (mem_left.1 h)
theorem right_le_comap (g : Mat κ κ') : X.right κ ≤ (X.right κ').comap (g.left ι) := fun x h => by
  simpa using fun_app_mem g (mem_right.1 h)
theorem pow_le_comap (g : Mat κ κ') : Q.pow κ ≤ (Q.pow κ').comap g := fun x h => by
  simpa using fun_app_mem g (mem_pow.1 h)

@[simp] theorem tens_top : X.tens (⊤ : L.Sub κ) = X.left κ := by simp [tens]
@[simp] theorem top_tens : (⊤ : L.Sub ι).tens Y = Y.right ι := by simp [tens]
@[simp] theorem tens_bot : X.tens (⊥ : L.Sub κ) = ⊥ := by simp [tens]
@[simp] theorem bot_tens : (⊥ : L.Sub ι).tens Y = ⊥ := by simp [tens]
theorem tens_inf : (X ⊓ X').tens (Y ⊓ Y') = X.tens Y ⊓ X'.tens Y' := by simp only [tens, left_inf, right_inf, inf_inf_inf_comm]
theorem tens_comm : (X.tens Y).reindex (.prodComm ι κ) = Y.tens X := by ext; simp [and_comm]
theorem tens_assoc (Z : L.Sub μ) : ((X.tens Y).tens Z).reindex (.prodAssoc ι κ μ) = X.tens (Y.tens Z) := by ext; simp; aesop
theorem tens_unit : (X.tens Q).reindex (.prodPUnit ι) = X ⊓ Q.pow ι := by ext; simp

variable {X X' Y Y' Q Q'}
@[gcongr] theorem right_mono (h : X ≤ X') : X.right κ ≤ X'.right κ := pi_mono fun _ => h
@[gcongr] theorem left_mono (h : X ≤ X') : X.left κ ≤ X'.left κ := inter_mono fun _ => comap_mono _ h
@[gcongr] theorem pow_mono (h : Q ≤ Q') : Q.pow κ ≤ Q'.pow κ := inter_mono fun _ => comap_mono _ h
@[gcongr] theorem tens_mono (h : X ≤ X') (h' : Y ≤ Y') : X.tens Y ≤ X'.tens Y' := inf_le_inf (left_mono h) (right_mono h')
variable [Nonempty κ]
@[simp] theorem right_le_right : X.right κ ≤ X'.right κ ↔ X ≤ X' := by simp [right]
@[simp] theorem left_le_left : X.left κ ≤ X'.left κ ↔ X ≤ X' := by simp [left_eq_right]
@[simp] theorem pow_le_pow_iff : Q.pow κ ≤ Q'.pow κ ↔ Q ≤ Q' := by simp [pow_eq_right]
@[simp] theorem right_inj : X.right κ = X'.right κ ↔ X = X' := by simp [le_antisymm_iff]
@[simp] theorem left_inj : X.left κ = X'.left κ ↔ X = X' := by simp [le_antisymm_iff]
@[simp] theorem pow_inj : Q.pow κ = Q'.pow κ ↔ Q = Q' := by simp [le_antisymm_iff]

end copies
end GaussianFoundations.Lin.Sub

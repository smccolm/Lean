-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.RiemannRoch.Regular

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Equiv Filter Topology
variable {L : Lin} {I J β : Type*} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {i j k : ℕ} {v w w' : ℝ}

namespace Mat
variable {M : Type} [AddCommGroup M]

@[simp] theorem widen_app (h : j ≤ k) (x : Fin j → M) : (widen h).app x = fun a : Fin k => if l : a.1 < j then x ⟨a, l⟩ else 0 := by
  ext a; rw [widen, extend_app]; split
  · exact (Fin.castLE_injective h).extend_apply x 0 ⟨a, ‹_›⟩
  · exact Function.extend_apply' _ _ _ (by rintro ⟨b, rfl⟩; simp at *)

@[simp] theorem widen_self : widen (le_refl k) = 1 := by ext; simp
theorem widen_comp (h : i ≤ j) (h' : j ≤ k) : (widen h').comp (widen h) = widen (h.trans h') := by
  ext; simp only [comp_app, widen_app]; grind

omit [Finite ι] in
theorem widen_left_injective (h : j ≤ k) : Function.Injective (((widen h).left ι).app (M := M)) := fun x y e =>
  funext fun p => by simpa using congrFun e (p.1.castLE h, p.2)

end Mat

theorem Lin.Sub.comap_map_widen (h : j ≤ k) (X : L.Sub (Fin j × ι)) : (X.map ((Mat.widen h).left ι)).comap ((Mat.widen h).left ι) = X := by
  ext; simp only [mem_comap, mem_map, (Mat.widen_left_injective h).eq_iff, exists_eq_right]

@[simp] theorem rk_map_widen [Ranked L] (h : j ≤ k) (X : L.Sub (Fin j × ι)) : rk (X.map ((Mat.widen h).left ι)) = rk X :=
  rk_map_eq fun _ _ e => Mat.widen_left_injective h (e.trans (map_zero _).symm)

namespace Sections
variable [World L] [Sheaves L] {C : Constants L} {A : I → L.Sub Unit} (σ : Sections C A) {F G : L.Sheaf ι} {X : L.Sub ι} {S : Set Site}
  {g : Perm Site}
attribute [simp] const_T const_Γ on_T

theorem dom_sheaf (h : C.regular A X) (o : On σ.sitesᶜ X) : σ.Dom (sheaf X) := C.sheavesOff_sheaf h o
theorem dom_const (h : C X) (o : On σ.sitesᶜ X) : σ.Dom (sheaf X) := σ.dom_sheaf (C.regular_const h) o
theorem dom_of_lies (h : C.sheaves A F) (l : Lies S F) (d : Disjoint σ.sites S) : σ.Dom F := ⟨h, Lies.compl l d⟩
theorem dom_move (h : σ.Dom F) (e : ∀ s ∈ σ.sites, g s = s) : σ.Dom (move g F) := by
  simpa only [Site.image_of_fix e] using C.sheavesOff_move g h

theorem T_eq_top (h : k ≤ w) : σ.T k w = ⊤ :=
  top_unique ((rk_eq_card.1 (by simp [σ.rk_T])).ge.trans (σ.T_mono k h))
theorem T_eq_bot (h : w ≤ 0) : σ.T k w = ⊥ := bot_unique ((σ.T_mono k h).trans (rk_eq_zero.1 (σ.rk_T le_rfl (by simp))).le)
@[simp] theorem T_self : σ.T k k = ⊤ := σ.T_eq_top le_rfl
@[simp] theorem T_zero : σ.T k 0 = ⊥ := σ.T_eq_bot le_rfl
theorem T_nat (h : j ≤ k) : σ.T k j = Lin.Sub.map (.widen h) ⊤ := by rw [← σ.map_T h le_rfl, T_self]

@[simp] theorem Γ_top : σ.Γ k (⊤ : L.Sheaf ι) = ⊤ := by simpa using σ.Γ_const k (X := (⊤ : L.Sub ι)) C.top (by simp)
@[simp] theorem Γ_bot : σ.Γ k (⊥ : L.Sheaf ι) = ⊥ := by simpa using σ.Γ_const k (X := (⊥ : L.Sub ι)) C.bot (by simp)
theorem Γ_mono (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) : σ.Γ k F ≤ σ.Γ k G := by rw [← inf_eq_left, ← σ.Γ_inf k hF hG, inf_eq_left.2 l]
@[simp] theorem Γ_ker (f : Mat ι κ) : σ.Γ k (ker f) = ker (f.right (Fin k)) := by rw [σ.Γ_comap k f (Class.bot _), Γ_bot]

theorem Γ_inf_const (hF : σ.Dom F) (h : C X) (o : On σ.sitesᶜ X) : σ.Γ k (F ⊓ sheaf X) = σ.Γ k F ⊓ X.right (Fin k) := by
  rw [σ.Γ_inf k hF (σ.dom_const h o), σ.Γ_const k h o]

theorem Γ_inf_ker (f : Mat ι κ) (hF : σ.Dom F) : σ.Γ k (F ⊓ ker f) = σ.Γ k F ⊓ ker (f.right (Fin k)) := by
  rw [σ.Γ_inf k hF (by in_class), Γ_ker]

theorem map_Γ_le (f : Mat ι κ) (hF : σ.Dom F) : (σ.Γ k F).map (f.right (Fin k)) ≤ σ.Γ k (F.map f) := by
  rw [map_le_iff, ← σ.Γ_comap k f (Class.map _ hF)]; exact σ.Γ_mono hF (by in_class) (map_le_iff.1 le_rfl)

theorem sup_Γ_le (hF : σ.Dom F) (hG : σ.Dom G) : σ.Γ k F ⊔ σ.Γ k G ≤ σ.Γ k (F ⊔ G) :=
  sup_le (σ.Γ_mono hF (by in_class) le_sup_left) (σ.Γ_mono hG (by in_class) le_sup_right)

theorem Γ_finsetInf {s : Finset β} {F : β → L.Sheaf ι} (h : ∀ a ∈ s, σ.Dom (F a)) : σ.Γ k (s.inf F) = s.inf fun a => σ.Γ k (F a) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.inf_cons, Finset.inf_cons, σ.Γ_inf k h.1 (Class.finsetInf _ h.2), ih h.2]

theorem Γ_inter_comap {κ : α → Type} [∀ a, Finite (κ a)] (f : ∀ a, Mat ι (κ a)) {F : ∀ a, L.Sheaf (κ a)} (h : ∀ a, σ.Dom (F a)) :
    σ.Γ k (inter fun a => (F a).comap (f a)) = inter fun a => (σ.Γ k (F a)).comap ((f a).right (Fin k)) :=
  (σ.Γ_finsetInf fun a _ => Class.comap _ (h a)).trans (by simp only [σ.Γ_comap k _ (h _)]; rfl)

theorem Γ_inter {F : α → L.Sheaf ι} (h : ∀ a, σ.Dom (F a)) : σ.Γ k (inter F) = inter fun a => σ.Γ k (F a) := σ.Γ_finsetInf fun a _ => h a

theorem Γ_reindex (e : ι ≃ κ) (hF : σ.Dom F) : σ.Γ k (F.reindex e) = (σ.Γ k F).reindex (.prodCongr (.refl _) e) := by
  rw [reindex, σ.Γ_comap k _ hF]; ext; simp [Prod.map]

theorem Γ_prod {G : L.Sheaf κ} (hF : σ.Dom F) (hG : σ.Dom G) :
    σ.Γ k (F.prod G) = ((σ.Γ k F).prod (σ.Γ k G)).reindex (prodSumDistrib ..).symm := by
  rw [Lin.Sub.prod, σ.Γ_inf k (Class.comap _ hF) (Class.comap _ hG), σ.Γ_comap k _ hF, σ.Γ_comap k _ hG]; ext; simp

theorem Γ_left (hF : σ.Dom F) : σ.Γ k (F.left κ) = ((σ.Γ k F).left κ).reindex (prodAssoc ..) := by
  rw [Lin.Sub.left, σ.Γ_inter_comap _ fun _ => hF]; ext; simp

theorem mem_Γ_pi {F : α → L.Sheaf ι} (h : ∀ a, σ.Dom (F a)) {x} : x ∈ σ.Γ k (pi F) ↔ ∀ a, (fun p => x (p.1, a, p.2)) ∈ σ.Γ k (F a) := by
  rw [Lin.Sub.pi, σ.Γ_inter_comap _ h]; simp

theorem mem_Γ_right (hF : σ.Dom F) {x} : x ∈ σ.Γ k (F.right κ) ↔ ∀ a, (fun p => x (p.1, a, p.2)) ∈ σ.Γ k F := σ.mem_Γ_pi fun _ => hF

theorem mem_Γ_pow {F : L.Sheaf Unit} (hF : σ.Dom F) {x} : x ∈ σ.Γ k (F.pow κ) ↔ ∀ a, (fun p => x (p.1, a)) ∈ σ.Γ k F := by
  rw [Lin.Sub.pow, σ.Γ_inter_comap _ fun _ => hF]; simp

theorem Γ_tens {X : L.Sub κ} (hF : σ.Dom F) (h : C X) (o : On σ.sitesᶜ X) :
    σ.Γ k (F.tens (sheaf X)) = ((σ.Γ k F).tens X).reindex (prodAssoc ..) := by
  rw [tens, ← sheaf_right (C.bundle_of_constant h), σ.Γ_inf_const (Class.left _ hF) (C.right h) (Class.right _ o), σ.Γ_left hF]; ext; simp

theorem on_Γ (h : Lies S F) : On (σ.sites ∪ S) (σ.Γ k F) := by
  obtain ⟨T, l, c, e⟩ := h
  refine ⟨σ.sites ∪ T, by gcongr, σ.countable.union c, fun g h => ?_⟩
  rw [← σ.Γ_move k F fun s m => h s (.inl m), e g fun s m => h s (.inr m)]

/-- `σ.Γ k F ⊓ (σ.T k w).left ι`, as used in `Sections.on_Γw`, `Sections.Γw_le`. -/
def Γw (k : ℕ) (w : ℝ) (F : L.Sheaf ι) : L.Sub (Fin k × ι) := σ.Γ k F ⊓ (σ.T k w).left ι

@[simp] theorem Γw_self : σ.Γw k k F = σ.Γ k F := by simp [Γw]
@[simp] theorem const_Γw : C (σ.Γw k w F) := C.inf (σ.const_Γ ..) (C.left (σ.const_T ..))
theorem on_Γw (h : Lies S F) : On (σ.sites ∪ S) (σ.Γw k w F) := Class.inf _ (σ.on_Γ h) (Class.left _ (On.inl (σ.on_T k w)))
theorem Γw_le : σ.Γw k w F ≤ σ.Γ k F := inf_le_left
theorem Γw_mono (hF : σ.Dom F) (hG : σ.Dom G) (l : F ≤ G) (h : w ≤ w') : σ.Γw k w F ≤ σ.Γw k w' G :=
  inf_le_inf (σ.Γ_mono hF hG l) (left_mono (σ.T_mono k h))
theorem Γw_inf_T (h : w ≤ w') : σ.Γw k w' F ⊓ (σ.T k w).left ι = σ.Γw k w F := by
  rw [Γw, inf_assoc, inf_of_le_right (left_mono (κ := ι) (σ.T_mono k h)), Γw]
theorem Γw_inf (hF : σ.Dom F) (hG : σ.Dom G) : σ.Γw k w (F ⊓ G) = σ.Γw k w F ⊓ σ.Γw k w G := by
  simp only [Γw, σ.Γ_inf k hF hG]; order
theorem Γw_const (h : C X) (o : On σ.sitesᶜ X) : σ.Γw k w (sheaf X) = (σ.T k w).tens X := by rw [Γw, σ.Γ_const k h o, inf_comm, tens]

theorem map_Γw_le (f : Mat ι κ) (hF : σ.Dom F) : (σ.Γw k w F).map (f.right (Fin k)) ≤ σ.Γw k w (F.map f) :=
  le_inf ((Lin.Sub.map_mono _ inf_le_left).trans (σ.map_Γ_le f hF)) (map_le_iff.2 (inf_le_right.trans (left_le_comap _ f)))

theorem map_widen_Γw (h : j ≤ k) (l : w ≤ j) : (σ.Γw j w F).map ((Mat.widen h).left ι) = σ.Γw k w F := by
  rw [Γw, ← σ.comap_widen h, inf_comm, map_inf_comap, ← left_map, σ.map_T h l, inf_comm, Γw]

theorem map_widen (h : j ≤ k) : (σ.Γ j F).map ((Mat.widen h).left ι) = σ.Γw k j F := by simpa using σ.map_widen_Γw (F := F) h le_rfl

theorem rk_Γw (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) = H0 ⊥ F w := σ.rk_inf_T hF p l
theorem rk_Γ (hF : σ.Dom F) : rk (σ.Γ k F) = H0 ⊥ F k := by simpa using σ.rk_Γw hF k.cast_nonneg le_rfl
theorem rk_Γw_eq (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) = w * rk (sat F) - height F + H1 ⊥ F w := by
  simp [σ.rk_Γw hF p l, H1]; ring
theorem rk_Γ_eq (hF : σ.Dom F) : rk (σ.Γ k F) = k * rk (sat F) - height F + H1 ⊥ F k := by simpa using σ.rk_Γw_eq hF k.cast_nonneg le_rfl

theorem exc_sections_T_eq_H0_sub (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) : exc (σ.Γw k w' F) ((σ.T k w).left ι) = H0 ⊥ F w' - H0 ⊥ F w := by
  rw [excess_eq_rank_sub_rank_inf₂, σ.Γw_inf_T l, σ.rk_Γw hF (p.trans l) l', σ.rk_Γw hF p (l.trans l')]

theorem rk_map_Γw (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    rk ((σ.Γw k w F).map (f.right (Fin k))) = H0 ⊥ F w - H0 ⊥ (F ⊓ ker f) w := by
  rw [← σ.rk_Γw hF p l, ← σ.rk_Γw (by in_class) p l, ← rk_exact (f.right (Fin k)) (σ.Γw k w F), Γw, Γw, σ.Γ_inf_ker f hF, inf_right_comm]
  ring

theorem rk_map_Γ (f : Mat ι κ) (hF : σ.Dom F) : rk ((σ.Γ k F).map (f.right (Fin k))) = H0 ⊥ F k - H0 ⊥ (F ⊓ ker f) k := by
  simpa using σ.rk_map_Γw f hF k.cast_nonneg le_rfl

theorem generation_mod (f : Mat ι κ) {X : L.Sub κ} (h : C X) (o : On σ.sitesᶜ X) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) :
    (w' - w) * exc ((sat F).map f) X - H1 ⊥ F w ≤ exc ((σ.Γw k w' F).map (f.right (Fin k))) ((σ.T k w).left κ ⊔ X.right (Fin k)) := by
  have d := σ.dom_const h o
  have b := C.bundle_of_constant h
  have rX (v : ℝ) (p : 0 ≤ v) (l : v ≤ k) : rk ((σ.T k v).tens X) = v * rk X := by rw [Tensor.rk_tens (σ.on_T k v) o, σ.rk_T p l]
  have eP v : σ.Γw k v (F.prod (sheaf X)) = ((σ.Γw k v F).prod (σ.Γw k v (sheaf X))).reindex (prodSumDistrib ..).symm := by
    rw [Γw, σ.Γ_prod hF d]; ext; simp [Γw]; tauto
  have e1 : H1 ⊥ (F.prod (sheaf X)) w = H1 ⊥ F w := by
    have := σ.rk_Γw_eq (Class.prod _ hF d) p (l.trans l')
    rw [eP, rk_reindex, rk_prod, σ.rk_Γw_eq hF p (l.trans l'), σ.Γw_const h o, rX w p (l.trans l')] at this
    simp [b, C.ht_eq h] at this; linarith
  have g := σ.generation (f.copair 1) (Class.prod _ hF d) p l l'
  rw [e1, Lax.map_prod, map_copair_prod, sat_sheaf b, Lin.Sub.map_one, ← Γw, eP, map_reindex_eq,
    show Mat.comp _ _ = (f.right (Fin k)).copair 1 by ext; simp, map_copair_prod, Lin.Sub.map_one, σ.Γw_const h o] at g
  have lU : (σ.Γw k w' F).map (f.right (Fin k)) ≤ (σ.T k w').left κ := (σ.map_Γw_le f hF).trans inf_le_right
  have lT : (σ.T k w).left κ ≤ (σ.T k w').left κ := left_mono (σ.T_mono k l)
  have r := rX w p (l.trans l')
  have r' := rX w' (p.trans l) l'
  unfold tens at g r r'
  generalize (σ.Γw k w' F).map (f.right (Fin k)) = U, (σ.T k w).left κ = T, (σ.T k w').left κ = T', X.right (Fin k) = R at *
  have a := rk_sup_add_inf (U ⊔ T) (T' ⊓ R)
  rw [show (U ⊔ T) ⊓ (T' ⊓ R) = (U ⊔ T) ⊓ R by rw [← inf_assoc, inf_eq_left.2 (sup_le lU lT)], sup_right_comm] at a
  have a' := rk_sup_add_inf (U ⊔ T) R
  rw [sup_assoc] at a'
  unfold exc at *; linarith [rk_sup_add_inf T R]

theorem le_rk_map_Γ (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    (k - w) * rk ((sat F).map f) - H1 ⊥ F w ≤ rk ((σ.Γ k F).map (f.right (Fin k))) := by
  simpa using (σ.generation f hF p l le_rfl).trans (excess_le_rk₂ ..)

/-- Construction for riemann roch used in `Sections.copy_T`, `Sections.copy_Γ`. -/
def copy (g : Perm Site) : Sections C A :=
  have d {ι : Type} [Finite ι] {F : L.Sheaf ι} (h : C.sheavesOff A (g '' σ.sites) F) : σ.Dom (move g⁻¹ F) := by
    simpa [Set.image_image] using C.sheavesOff_move g⁻¹ h
  have e0 {ι : Type} [Finite ι] (F : L.Sheaf ι) w : H0 ⊥ (move g⁻¹ F) w = H0 ⊥ F w := by
    unfold H0; congr 1; ext; constructor <;> rintro ⟨G, h, rfl⟩
    · exact ⟨move g G, ⟨bot_le, by simpa using (move_le_move (g := g)).2 h.2⟩, by simp⟩
    · exact ⟨move g⁻¹ G, ⟨bot_le, by simpa using h.2⟩, by simp⟩
  { sites := g '' σ.sites
    countable := σ.countable.image g
    T k w := perm g (σ.T k w)
    Γ k F := perm g (σ.Γ k (move g⁻¹ F))
    const_T := by simp
    on_T := by simp
    T_mono k _ _ h := by simpa using σ.T_mono k h
    rk_T p l := by simp [σ.rk_T p l]
    map_T h _ l := by rw [← σ.map_T h l, Hom.map_map]
    const_Γ := by simp
    Γ_move k h F e := by
      have := σ.Γ_move k (g := g⁻¹ * h * g) (move g⁻¹ F) fun s m => by simp [e _ ⟨s, m, rfl⟩]
      simpa [move_mul, perm_mul] using congrArg (perm g ·) this
    Γ_inf k _ _ h h' := by simp [σ.Γ_inf k (d h) (d h')]
    Γ_comap k f _ h := by simp [σ.Γ_comap k f (d h)]
    Γ_const k X h o := by
      rw [move_sheaf, σ.Γ_const k (C.perm _ h) ((on_image_perm (g := g)).1 (by simpa [Set.image_compl_eq g.bijective] using o))]; simp
    comap_widen h F := by rw [← Hom.map_comap, σ.comap_widen]
    rk_inf_T h p l := by rw [← Lax.map_left, ← Hom.map_inf, Emb.rk_eq, σ.rk_inf_T (d h) p l, e0]
    generation f _ _ _ F h p l l' := by
      simp only [← Lax.map_left, ← Hom.map_inf, ← Hom.map_map, Emb.excess_hom_eq]
      convert σ.generation f (d h) p l l' using 2
      · rw [← Hom.map_map, ← Hom.map_map, sat_move, Emb.rk_eq]
      · simp [H1, e0] }

@[simp] theorem copy_sites : (σ.copy g).sites = g '' σ.sites := rfl
@[simp] theorem copy_T : (σ.copy g).T k w = perm g (σ.T k w) := rfl
theorem copy_Γ : (σ.copy g).Γ k F = perm g (σ.Γ k (move g⁻¹ F)) := rfl
@[simp] theorem copy_Γ_move : (σ.copy g).Γ k (move g F) = perm g (σ.Γ k F) := by simp [copy_Γ]
theorem copy_Γ_of_fixed (h : Lies S F) (e : ∀ s ∈ S, g s = s) : (σ.copy g).Γ k F = perm g (σ.Γ k F) := by rw [← copy_Γ_move, Lies.fixed h e]
theorem copy_dom (h : σ.Dom F) : (σ.copy g).Dom (move g F) := C.sheavesOff_move g h

theorem exists_copy (c : S.Countable) : ∃ g, Disjoint (σ.copy g).sites S := (Site.exists_disjoint σ.countable c).imp fun _ h => h.symm

/-- Construction for riemann roch used in `Sections.restrict_T`, `Sections.restrict_Γ`. -/
def restrict {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : Sections C B :=
  have d {ι : Type} [Finite ι] {F : L.Sheaf ι} (m : C.sheavesOff B σ.sites F) : σ.Dom F := ⟨C.sheaves_mono h m.1, m.2⟩
  { σ with
    Γ_inf k _ _ h h' := σ.Γ_inf k (d h) (d h')
    Γ_comap k f _ h := σ.Γ_comap k f (d h)
    rk_inf_T h := σ.rk_inf_T (d h)
    generation f _ _ _ _ h := σ.generation f (d h) }

@[simp] theorem restrict_sites {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).sites = σ.sites := rfl
@[simp] theorem restrict_T {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).T = σ.T := rfl
@[simp] theorem restrict_Γ {B : J → L.Sub Unit} (h : ∀ j, C.regular A (B j)) : (σ.restrict h).Γ k F = σ.Γ k F := rfl

theorem le_rk_Γ (hF : σ.Dom F) : k * rk (sat F) - height F ≤ rk (σ.Γ k F) := by simpa [σ.rk_Γ_eq hF] using H1_nonneg (bot_le (a := F)) k

theorem exc_sections_T_le_mul_rk (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) : exc (σ.Γw k w' F) ((σ.T k w).left ι) ≤ (w' - w) * rk (sat F) := by
  have := H1_anti (bot_le (a := F)) l
  rw [σ.exc_sections_T_eq_H0_sub hF p l l']; simp [H1] at this; linarith

theorem rk_Γw_le (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) : rk (σ.Γw k w F) ≤ w * rk (sat F) := by simpa using σ.exc_sections_T_le_mul_rk hF le_rfl p l
theorem rk_Γ_le (hF : σ.Dom F) : rk (σ.Γ k F) ≤ k * rk (sat F) := by simpa using σ.rk_Γw_le hF k.cast_nonneg le_rfl

theorem generation_le (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ w') (l' : w' ≤ k) :
    exc ((σ.Γw k w' F).map (f.right (Fin k))) ((σ.T k w).left κ) ≤ (w' - w) * rk ((sat F).map f) :=
  (excess_mono₃ (σ.map_Γw_le f hF) le_rfl).trans (by simpa using σ.exc_sections_T_le_mul_rk (Class.map _ (f := f) hF) p l l')

theorem exc_weightedSections_map_le_H1 (f : Mat ι κ) (hF : σ.Dom F) (p : 0 ≤ w) (l : w ≤ k) :
    exc (σ.Γw k w (F.map f)) ((σ.Γw k w F).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) w := by
  have := H1_quot_le (bot_le (a := F ⊓ ker f)) inf_le_left w
  rw [← H1_map] at this
  rw [excess_of_ge₂ (σ.map_Γw_le f hF), σ.rk_map_Γw f hF p l, σ.rk_Γw (Class.map _ hF) p l]
  simp only [H1, ← height_exact f F, ← rk_exact f (sat F), Hom.map_map, Hom.map_inf, Hom.map_comap, Lax.map_bot, height_bot, rk_bot] at *
  linarith

theorem exc_sections_map_le_H1 (f : Mat ι κ) (hF : σ.Dom F) : exc (σ.Γ k (F.map f)) ((σ.Γ k F).map (f.right (Fin k))) ≤ H1 ⊥ (F ⊓ ker f) k := by
  simpa using σ.exc_weightedSections_map_le_H1 f hF k.cast_nonneg le_rfl

theorem tendsto_excess_sections_map (f : Mat ι κ) (hF : σ.Dom F) :
    Tendsto (fun k => exc (σ.Γ k (F.map f)) ((σ.Γ k F).map (f.right (Fin k)))) atTop (𝓝 0) :=
  squeeze_zero (by simp) (fun _ => σ.exc_sections_map_le_H1 f hF) ((tendsto_H1 bot_le).comp tendsto_natCast_atTop_atTop)

theorem Γ_map (f : Mat ι κ) (hF : σ.Dom F) (h : H1 ⊥ (F ⊓ ker f) k ≤ 0) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) :=
  (excess_eq_zero₂.1 (((σ.exc_sections_map_le_H1 f hF).trans h).antisymm (by simp))).antisymm (σ.map_Γ_le f hF)

theorem Γ_map_of_height (f : Mat ι κ) (hF : σ.Dom F) (h : height (F ⊓ ker f) = 0) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) := by
  have d : σ.Dom (F ⊓ ker f) := by in_class
  exact σ.Γ_map f hF (by linarith [σ.rk_Γ_le (k := k) d, σ.rk_Γ_eq (k := k) d])

theorem Γ_map_of_injective (f : Mat ι κ) (hF : σ.Dom F) (h : F ⊓ ker f = ⊥) : σ.Γ k (F.map f) = (σ.Γ k F).map (f.right (Fin k)) :=
  σ.Γ_map_of_height f hF (by simp [h])

theorem exc_sections_sup_le_H1 (hF : σ.Dom F) (hG : σ.Dom G) (p : 0 ≤ w) (l : w ≤ k) : exc (σ.Γw k w (F ⊔ G)) (σ.Γw k w F ⊔ σ.Γw k w G) ≤ H1 ⊥ (F ⊓ G) w := by
  have d : σ.Dom (F ⊔ G) := by in_class
  have a := H1_subadd (bot_le (a := G)) (le_sup_right (a := F)) w
  have r := rk_sup_add_inf (σ.Γw k w F) (σ.Γw k w G)
  rw [← σ.Γw_inf hF hG, σ.rk_Γw_eq hF p l, σ.rk_Γw_eq hG p l, σ.rk_Γw_eq (Class.inf _ hF hG) p l, Hom.map_inf] at r
  rw [excess_of_ge₂ (sup_le (σ.Γw_mono hF d le_sup_left le_rfl) (σ.Γw_mono hG d le_sup_right le_rfl)), σ.rk_Γw_eq d p l, Hom.map_sup]
  rw [H1_sup] at a
  linarith [H1_quot_le (bot_le (a := F ⊓ G)) inf_le_left w, height_sup_add_inf F G, congrArg (w * ·) (rk_sup_add_inf (sat F) (sat G))]

theorem excess_sections_sup_le (hF : σ.Dom F) (hG : σ.Dom G) : exc (σ.Γ k (F ⊔ G)) (σ.Γ k F ⊔ σ.Γ k G) ≤ H1 ⊥ (F ⊓ G) k := by
  simpa using σ.exc_sections_sup_le_H1 hF hG k.cast_nonneg le_rfl

end Sections
end GaussianFoundations

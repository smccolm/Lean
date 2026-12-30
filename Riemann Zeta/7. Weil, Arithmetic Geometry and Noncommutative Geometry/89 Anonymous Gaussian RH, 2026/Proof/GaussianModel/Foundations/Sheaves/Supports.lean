-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sheaves.Presentations
import GaussianModel.Foundations.Sites.Independence

noncomputable section
namespace GaussianFoundations.Sheaf
open Set Function Equiv
variable {L : Lin} [World L] [Moves L] {ι κ μ ν : Type} [Finite ι] [Finite κ] [Finite μ] [Finite ν] {α β : Type*} {S T A : Set Site}
  {g h : Perm Site} {F F' : L.Sheaf ι} {G G' : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

@[simp] theorem move_ideals (g : Perm Site) (V : ι → L.Div) : move g (ideals V) = ideals V := by simp [ideals]
@[simp] theorem move_one (F : L.Sheaf ι) : move 1 F = F := hom_ext (move 1) (.id _) (by simp) (by simp) F
theorem move_mul (g h : Perm Site) (F : L.Sheaf ι) : move (g * h) F = move g (move h F) :=
  hom_ext (move (g * h)) ((move g).comp (move h)) (by simp [perm_mul]) (by simp) F
@[simp] theorem sat_move (g : Perm Site) (F : L.Sheaf ι) : sat (move g F) = perm g (sat F) :=
  hom_ext (sat.comp (move g)) ((perm g).toHom.comp sat) (by simp +contextual) (by simp) F

@[simp] theorem move_inv_move (g : Perm Site) (F : L.Sheaf ι) : move g⁻¹ (move g F) = F := by simp [← move_mul]
@[simp] theorem move_move_inv (g : Perm Site) (F : L.Sheaf ι) : move g (move g⁻¹ F) = F := by simp [← move_mul]
@[simp] theorem move_le_move : move g F ≤ move g F' ↔ F ≤ F' := ⟨fun h => by simpa using (move g⁻¹).mono h, (move g).mono⟩
@[simp] theorem move_inj : move g F = move g F' ↔ F = F' := by simp only [le_antisymm_iff, move_le_move]

@[simp] theorem Pres.val_copy (p : Pres L ι) (g : Perm Site) : (p.copy g).val = move g p.val := by simp [Pres.val]

@[simp] theorem height_move (g : Perm Site) (F : L.Sheaf ι) : height (move g F) = height F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  have : (p.copy g).K = perm g p.K := by simp [Pres.K]
  rw [← p.val_copy, Pres.height_val, p.height_val, this]
  simp only [deg, Invariant.vol_perm, Invariant.ht_perm, p.bdl, p.bundle_presentation_subspace]

@[simp] theorem len_move (g : Perm Site) (F F' : L.Sheaf ι) : len (move g F) (move g F') = len F F' := by
  simp only [len, ← Hom.map_sup, height_move]

namespace Lies

theorem mono (hF : Lies S F) (h : S ⊆ T) : Lies T F := let ⟨A, hA, e⟩ := hF; ⟨A, hA.trans h, e⟩
theorem inl (hF : Lies S F) : Lies (S ∪ T) F := mono hF subset_union_left
theorem inr (hF : Lies T F) : Lies (S ∪ T) F := mono hF subset_union_right
theorem compl (hF : Lies T F) (h : Disjoint S T) : Lies Sᶜ F := mono hF h.subset_compl_left
theorem fixed (hF : Lies S F) (hg : ∀ s ∈ S, g s = s) : move g F = F := let ⟨_, hA, _, e⟩ := hF; e g fun s h => hg s (hA h)

theorem congr (hF : Lies S F) (e : ∀ s ∈ S, g s = h s) : move g F = move h F := by
  simpa [move_mul] using congrArg (move h ·) (fixed hF (g := h⁻¹ * g) fun s hs => by simp [e s hs])

theorem image (hF : Lies S F) (g : Perm Site) : Lies (g '' S) (move g F) := by
  obtain ⟨A, hA, c, e⟩ := hF
  refine ⟨g '' A, image_mono hA, c.image _, fun k hk => ?_⟩
  rw [← move_mul]; exact congr (S := A) ⟨A, le_rfl, c, e⟩ fun s hs => hk _ ⟨s, hs, rfl⟩

theorem copy (hF : Lies (S ∪ T) F) (hg : ∀ s ∈ S, g s = s) : Lies (S ∪ g '' T) (move g F) := by
  simpa only [image_union, Site.image_of_fix hg] using image hF g

theorem exists_countable (hF : Lies S F) : ∃ T ⊆ S, T.Countable ∧ Lies T F := let ⟨A, hA, c, e⟩ := hF; ⟨A, hA, c, A, le_rfl, c, e⟩

theorem inter (hS : Lies S F) (hT : Lies T F) : Lies (S ∩ T) F := by
  obtain ⟨A, hA, cA, oA⟩ := exists_countable hS
  obtain ⟨B, hB, cB, oB⟩ := exists_countable hT
  refine ⟨A ∩ B, inter_subset_inter hA hB, cA.mono inter_subset_left, fun g hg => ?_⟩
  have cD : (B \ A).Countable := cB.mono fun _ h => h.1
  obtain ⟨h, fix, d⟩ := exists_copy cA cD (cA.union (cA.image g)) disjoint_sdiff_right
  rw [disjoint_union_left] at d
  obtain ⟨k, k1, k2⟩ := Site.exists_glue₂ cA (cD.image h) g 1 d.1 (by simpa using d.2)
  rw [← congr oA k1]
  refine fixed (fixed oA fix ▸ image oB h) ?_
  rintro _ ⟨s, hs, rfl⟩
  by_cases m : s ∈ A
  · rw [fix s m, k1 s m, hg s ⟨m, hs⟩]
  · exact k2 _ ⟨s, ⟨hs, m⟩, rfl⟩

theorem of_copy (hF : Lies (S ∪ T) F) (hg : ∀ s ∈ S, g s = s) (hd : Disjoint T (g '' T)) (e : move g F = F) : Lies S F := by
  have := inter hF (e ▸ copy hF hg)
  rwa [← union_inter_distrib_left, hd.inter_eq, union_empty] at this

theorem exists_move (hF : Lies S F) (hA : A.Countable) (d : Disjoint S A) (hT : T.Countable) :
    ∃ g : Perm Site, move g F = F ∧ Disjoint A (g '' T) := by
  obtain ⟨B, l, c, hF⟩ := exists_countable hF
  obtain ⟨g, fix, e⟩ := exists_copy (T := T \ B) c (hT.mono fun _ h => h.1) hA disjoint_sdiff_right
  refine ⟨g, fixed hF fix, Disjoint.mono_right (image_mono (show T ⊆ B ∪ T \ B by simp)) ?_⟩
  rw [image_union, Site.image_of_fix fix]; exact (d.mono_left l).symm.union_right e

theorem on_sat : Lies S F → On S (sat F) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← sat_move, e g h]⟩

end Lies

theorem lies_sheaf : On S X → Lies S (sheaf X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [move_sheaf, e g h]⟩
@[simp] theorem lies_ideal (V : L.Div) : Lies S (ideal V) := ⟨∅, by simp⟩
@[simp] theorem lies_ideals (V : ι → L.Div) : Lies S (ideals V) := ⟨∅, by simp⟩
theorem Pres.lies {p : Pres L ι} (h : On S p.X) : Lies S p.val := (Lies S).map ((Lies S).inf (lies_sheaf h) (lies_ideals _))

theorem lies_iff (hS : S.Countable) : Lies S F ↔ ∀ g : Perm Site, (∀ s ∈ S, g s = s) → move g F = F :=
  ⟨fun h _ => Lies.fixed h, fun h => ⟨S, le_rfl, hS, h⟩⟩

theorem exists_lies (F : L.Sheaf ι) : ∃ S : Set Site, S.Countable ∧ Lies S F := by
  obtain ⟨p, rfl⟩ := exists_pres F
  exact (exists_on p.X).imp fun _ => .imp_right Pres.lies

@[simp] theorem lies_univ (F : L.Sheaf ι) : Lies univ F := let ⟨_, _, h⟩ := exists_lies F; Lies.mono h (subset_univ _)

theorem eventually_lies (F : L.Sheaf ι) : ∀ᶠ S in Site.large, Lies S F :=
  let ⟨_, c, h⟩ := exists_lies F; (Site.eventually_subset c).mono fun _ => Lies.mono h

theorem exists_lies_family [Countable α] {ι : α → Type} [∀ a, Finite (ι a)] (F : ∀ a, L.Sheaf (ι a)) :
    ∃ S : Set Site, S.Countable ∧ ∀ a, Lies S (F a) := Site.exists_large (eventually_countable_forall.2 fun _ => eventually_lies _)

theorem Lies.apart_compl (hF : Lies S F) (hG : Lies Sᶜ G) : Apart F G := ⟨S, hF, hG⟩
theorem Lies.apart (hF : Lies S F) (hG : Lies T G) (h : Disjoint S T) : Apart F G := ⟨S, hF, Lies.compl hG h⟩
@[symm] theorem Apart.symm (h : Apart F G) : Apart G F := let ⟨_, hF, hG⟩ := h; Lies.apart hG hF disjoint_compl_left
theorem apart_comm : Apart F G ↔ Apart G F := ⟨.symm, .symm⟩

protected theorem Apart.move (h : Apart F G) (g : Perm Site) : Apart (move g F) (move g G) :=
  let ⟨_, hF, hG⟩ := h; Lies.apart (Lies.image hF g) (Lies.image hG g) ((disjoint_image_iff g.injective).2 disjoint_compl_right)

@[simp] theorem apart_move : Apart (move g F) (move g G) ↔ Apart F G := ⟨fun h => by simpa using h.move g⁻¹, (·.move g)⟩

theorem Apart.exists_countable (h : Apart F G) : ∃ S T : Set Site, S.Countable ∧ T.Countable ∧ Disjoint S T ∧ Lies S F ∧ Lies T G := by
  obtain ⟨A, hF, hG⟩ := h
  obtain ⟨S, lS, cS, hF⟩ := Lies.exists_countable hF
  obtain ⟨T, lT, cT, hG⟩ := Lies.exists_countable hG
  exact ⟨S, T, cS, cT, disjoint_compl_right.mono lS lT, hF, hG⟩

/-- Construction for supports used in `Sheaf.Apart.mem`, `Sheaf.Apart.of_mem`. -/
def ApartFrom (G : L.Sheaf κ) : Class (Core.lin L) where
  Mem F := Apart F G
  top := ⟨∅, by simp, by simp⟩
  inf := fun ⟨S, h, k⟩ ⟨T, h', k'⟩ => ⟨S ∪ T, (Lies _).inf (Lies.inl h) (Lies.inr h'), compl_union .. ▸ Lies.inter k k'⟩
  map := fun ⟨S, h, k⟩ => ⟨S, (Lies _).map h, k⟩
  comap := fun ⟨S, h, k⟩ => ⟨S, (Lies _).comap h, k⟩

namespace Apart

theorem mem (h : Apart F G) : ApartFrom G F := h
theorem of_mem (h : ApartFrom G F) : Apart F G := h

@[simp] theorem top_left : Apart (⊤ : L.Sheaf ι) G := (ApartFrom G).top
@[simp] theorem bot_left : Apart (⊥ : L.Sheaf ι) G := (ApartFrom G).bot
@[simp] theorem ideal_left {V : L.Div} : Apart (ideal V) G := ⟨∅, by simp⟩
@[simp] theorem ideals_left {V : ι → L.Div} : Apart (ideals V) G := ⟨∅, by simp⟩
@[simp] theorem top_right : Apart F (⊤ : L.Sheaf κ) := top_left.symm
@[simp] theorem bot_right : Apart F (⊥ : L.Sheaf κ) := bot_left.symm
@[simp] theorem ideal_right {V : L.Div} : Apart F (ideal V) := ideal_left.symm
@[simp] theorem ideals_right {V : κ → L.Div} : Apart F (ideals V) := ideals_left.symm
theorem inf_left (h : Apart F G) (h' : Apart F' G) : Apart (F ⊓ F') G := (ApartFrom G).inf h h'
theorem sup_left (h : Apart F G) (h' : Apart F' G) : Apart (F ⊔ F') G := (ApartFrom G).sup h h'
theorem inf_right (h : Apart F G) (h' : Apart F G') : Apart F (G ⊓ G') := (h.symm.inf_left h'.symm).symm
theorem sup_right (h : Apart F G) (h' : Apart F G') : Apart F (G ⊔ G') := (h.symm.sup_left h'.symm).symm

theorem indep : Apart F G → Indep (sat F) (sat G) := .imp fun _ => .imp Lies.on_sat Lies.on_sat

theorem exists_indep (h : Apart F G) (X : L.Sub μ) (Y : L.Sub ν) :
    ∃ g g' : Perm Site, move g F = F ∧ move g' G = G ∧ Indep (perm g X) (perm g' Y) := by
  obtain ⟨S, T, -, cT, d, hF, hG⟩ := h.exists_countable
  obtain ⟨A, cA, hX⟩ := exists_on X
  obtain ⟨B, cB, hY⟩ := exists_on Y
  obtain ⟨g, e, d⟩ := Lies.exists_move hF cT d cA
  obtain ⟨g', e', d⟩ := Lies.exists_move hG (cA.image g) d cB
  exact ⟨g, g', e, e', On.indep (On.image hX g) (On.image hY g') d⟩

theorem exists_pres (h : Apart F G) : ∃ (p : Pres L ι) (q : Pres L κ), p.val = F ∧ q.val = G ∧ Indep p.X q.X := by
  obtain ⟨p, rfl⟩ := Sheaf.exists_pres F
  obtain ⟨q, rfl⟩ := Sheaf.exists_pres G
  obtain ⟨g, g', e, e', i⟩ := h.exists_indep p.X q.X
  exact ⟨p.copy g, q.copy g', (p.val_copy g).trans e, (q.val_copy g').trans e', i⟩

theorem exists_pres_left (h : Apart F G) : ∃ p : Pres L ι, p.val = F ∧ Apart (sheaf p.X) G := by
  obtain ⟨p, rfl⟩ := Sheaf.exists_pres F
  obtain ⟨S, T, -, cT, d, hF, hG⟩ := h.exists_countable
  obtain ⟨A, cA, hX⟩ := exists_on p.X
  obtain ⟨g, e, d⟩ := Lies.exists_move hF cT d cA
  exact ⟨p.copy g, (p.val_copy g).trans e, Lies.apart (lies_sheaf (On.image hX g)) hG d.symm⟩

theorem val_left {p : Pres L ι} (h : Apart (sheaf p.X) G) : Apart p.val G := (ApartFrom G).map ((ApartFrom G).inf h ideals_left)

end Apart

theorem apart_sheaf : Indep X Y → Apart (sheaf X) (sheaf Y) := .imp fun _ => .imp lies_sheaf lies_sheaf
theorem apart_sheaf_iff (h : Bdl X) (h' : Bdl Y) : Apart (sheaf X) (sheaf Y) ↔ Indep X Y := ⟨fun a => by simpa [h, h'] using a.indep, apart_sheaf⟩
theorem Pres.apart {p : Pres L ι} {q : Pres L κ} : Indep p.X q.X → Apart p.val q.val := .imp fun _ => .imp Pres.lies Pres.lies

theorem exists_apart (F : L.Sheaf ι) (G : L.Sheaf κ) : ∃ g : Perm Site, Apart F (move g G) :=
  let ⟨_, c, h⟩ := exists_lies F; let ⟨_, c', h'⟩ := exists_lies G
  (Site.exists_disjoint c' c).imp fun g => Lies.apart h (Lies.image h' g)

theorem images_move {P : Class L} (hP : ∀ {ι : Type} [Finite ι] (X : L.Sub ι), P X → P (perm g X)) : images P F → images P (move g F) := by
  rintro ⟨_, _, X, f, h, b, rfl⟩; simpa using (images P).map (images_sheaf (hP X h))

/-- Reduce separation of supports to separation of their constituents. -/
macro "apart" : tactic => `(tactic| first
  | with_reducible assumption
  | (apply Apart.of_mem <;> (focus in_class) <;> apply Apart.mem <;> first
    | (with_reducible solve_by_elim (maxDepth := 2) [Apart.ideal_left])
    | (apply Apart.symm <;> apply Apart.of_mem <;> (focus in_class) <;> apply Apart.mem <;> apply Apart.symm <;> try first
      | (with_reducible solve_by_elim (maxDepth := 2) [Apart.ideal_right])
      | (with_reducible solve_by_elim (maxDepth := 6) (exfalso := false) [Lies.apart_compl, Lies.apart, lies_sheaf, disjoint_compl_left]))))

end GaussianFoundations.Sheaf

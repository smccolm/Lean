-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.FormalCokernels
import GaussianModel.Foundations.CategoriesAndStructures.Elements

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Bridge CoverKernelCategory

theorem exists_desc {D : Type} [SmallCategory D] [Abelian D] {A B Q : D} (p : A ⟶ B) [Epi p] (f : A ⟶ Q) (h : ∀ a, el p a = 0 → el f a = 0) :
    ∃ g, p ≫ g = f := ⟨_, Abelian.comp_epiDesc p f (elementMap_ext fun a => by simpa using h _ (by simp [← elementMap_comp₂]))⟩

variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] {E F R S P : T} {r : R ⟶ E} {s s' : S ⟶ E}

namespace Within
theorem refl : Within r r := ⟨_, _, _, cover_id _, rfl⟩
theorem zero : Within (0 : S ⟶ E) r := by simp [within_iff_rep]
theorem pre {t : P ⟶ S} (h : Within s r) : Within (t ≫ s) r := by simp_all [within_iff_rep]
theorem add (h : Within s r) (k : Within s' r) : Within (s + s') r := by simp_all [within_iff_rep]
end Within

variable [HasBinaryBiproducts T] [Nonempty T] {M N Q : Formal T}
open Formal

instance : (inc T).Additive := ⟨rfl⟩

private def proj (M : Formal T) : rep.obj M.E ⟶ (inc T).obj M := cokernel.π _
private instance : Epi (proj M) := inferInstanceAs (Epi (cokernel.π _))

private def freeIso (E : T) : rep.obj E ≅ (inc T).obj ⟨(0 : E ⟶ E)⟩ := @asIso _ _ _ _ (proj ⟨(0 : E ⟶ E)⟩) (coequalizer.π_of_eq (rep.map_zero _ _))

/-- Construction for formal cokernel maps used in `Cat.Build.gen_free`, `Cat.Build.free_lift`. -/
@[implicit_reducible] def free : T ⥤ Formal T where
  obj E := ⟨(0 : E ⟶ E)⟩
  map f := (inc T).preimage ((freeIso _).inv ≫ rep.map f ≫ (freeIso _).hom)
  map_comp _ _ := (inc T).map_injective (by simp)

private def freeIso' (E : T) : rep.obj E ≅ (inc T).obj (free.obj E) := freeIso E

/-- `(inc T).preimage ((freeIso' _).inv ≫ proj M)`, as used in `Cat.Build.gen_free`, `Cat.Build.exact_gen`. -/
def Formal.gen (M : Formal T) : free.obj M.E ⟶ M := (inc T).preimage ((freeIso' _).inv ≫ proj M)

omit [HasBinaryBiproducts T] [Nonempty T] in
@[simp] private theorem inc_free (f : E ⟶ F) : (inc T).map (free.map f) = (freeIso' _).inv ≫ rep.map f ≫ (freeIso' _).hom := (inc T).map_preimage _
omit [HasBinaryBiproducts T] [Nonempty T] in
@[simp] private theorem inc_gen : (inc T).map M.gen = (freeIso' _).inv ≫ proj M := (inc T).map_preimage _

instance : (free (T := T)).Additive := ⟨(inc T).map_injective (by simp)⟩
instance : Epi M.gen := (inc T).epi_of_epi_map (by rw [inc_gen]; infer_instance)

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem gen_free : (free.obj E).gen = 𝟙 (free.obj E) := (inc T).map_injective (inc_gen.trans (freeIso E).inv_hom_id)

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem CoverKernelCategory.Cover.epi (h : Cover r) : Epi (free.map r) := (inc T).epi_of_epi_map (by have := rep_epi h; rw [inc_free]; infer_instance)

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem within_iff {s : S ⟶ M.E} : Within s M.r ↔ free.map s ≫ M.gen = 0 := by
  refine (within_iff_rep : _ ↔ _ ≫ proj M = 0).trans ?_
  rw [← (inc T).map_eq_zero_iff]; simp; rfl

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem free_lift (x : free.obj E ⟶ M) : ∃ (P : T) (c : P ⟶ E) (u : _), Cover c ∧ free.map c ≫ x = free.map u ≫ M.gen :=
  let ⟨P, c, u, h, e⟩ := rep_lift (proj M) ((freeIso' E).hom ≫ (inc T).map x); ⟨P, c, u, h, (inc T).map_injective (by simpa)⟩

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem exists_range (g : M ⟶ free.obj E) : ∃ (S : T) (s : S ⟶ E) (p : _), Epi p ∧ p ≫ g = free.map s := by
  obtain ⟨P, c, u, h, e⟩ := free_lift (M.gen ≫ g)
  exact ⟨P, u, free.map c ≫ M.gen, have := h.epi; inferInstance, by rw [Category.assoc, e, gen_free]; exact Category.comp_id _⟩

theorem exact_free {x : free.obj E ⟶ M} (z : free.map r ≫ x = 0) (h : ∀ {S} (s : S ⟶ E), free.map s ≫ x = 0 → Within s r) :
    Function.Exact (el (free.map r)) (el x) := by
  obtain ⟨K, k, -, hk⟩ := exists_ker x
  obtain ⟨S, s, p, _, e⟩ := exists_range k
  obtain ⟨P, c, u, h, l⟩ := h s (elementMap_ext fun a => by simpa [← e] using hk.apply_apply_eq_zero _)
  refine fun a => ⟨fun m => ?_, by rintro ⟨b, rfl⟩; simp [← elementMap_comp₂, z]⟩
  obtain ⟨a, rfl⟩ := (hk a).1 m
  obtain ⟨a, rfl⟩ := have := h.epi; elements_surjective_of_epi (free.map c ≫ p) a
  exact ⟨el (free.map u) a, by simp only [← elementMap_comp₂, Category.assoc, e, ← Functor.map_comp, l]⟩

theorem exact_gen (M : Formal T) : Function.Exact (el (free.map M.r)) (el M.gen) := exact_free (within_iff.1 .refl) fun _ => within_iff.2

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem Within.of_zero (h : free.map s = 0) : Within s r := (within_iff (M := ⟨r⟩)).2 (by simp [h])

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem Within.trans {t : P ⟶ E} (h : Within t s) (k : Within s r) : Within t r := by
  obtain ⟨_, d, u, h, e⟩ := h
  exact within_iff_rep.2 ((rep_epi h).1 _ _ (by rw [← Functor.map_comp_assoc, e, within_iff_rep.1 k.pre, comp_zero]))

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem Within.of_cover {c : P ⟶ S} (h : Cover c) (k : Within (c ≫ s) r) : Within s r := .trans ⟨_, c, 𝟙 _, h, by simp⟩ k

theorem exact_map_free {f : E ⟶ F} (z : r ≫ f = 0) (h : ∀ {S} (s : S ⟶ E), s ≫ f = 0 → Within s r) :
    Function.Exact (el (free.map r)) (el (free.map f)) := exact_free (by simp [← Functor.map_comp, z]) fun s e =>
  let ⟨_, c, _, k, e⟩ := Within.of_zero (s := s ≫ f) (r := (0 : F ⟶ F)) (by simpa); .of_cover k (h _ (by simpa using e))

/-- `free.map c ≫ M.gen ≫ f = free.map u ≫ N.gen`, as used in `Cat.Build.Takes.id`, `Cat.Build.Takes.pre`. -/
def Takes (f : M ⟶ N) (c : P ⟶ M.E) (u : P ⟶ N.E) : Prop := free.map c ≫ M.gen ≫ f = free.map u ≫ N.gen

/-- `M.gen ≫ f = free.map u ≫ N.gen`, as used in `Cat.Build.Lifts.id`, `Cat.Build.Lifts.map`. -/
def Lifts (f : M ⟶ N) (u : M.E ⟶ N.E) : Prop := M.gen ≫ f = free.map u ≫ N.gen

variable {f f' : M ⟶ N} {g : N ⟶ Q}

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem exists_takes (f : M ⟶ N) : ∃ (P : T) (c : P ⟶ _) (u : _), Cover c ∧ Takes f c u := free_lift _

namespace Takes
variable {c : P ⟶ M.E} {u u' : P ⟶ N.E}

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem id : Takes (𝟙 M) c c := by simp [Takes]
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem comp {v} (h : Takes f c u) (k : Takes g u v) : Takes (f ≫ g) c v := ((reassoc_of% (h : _ = _)) g).trans k
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem pre (h : Takes f c u) (t : S ⟶ P) : Takes f (t ≫ c) (t ≫ u) := by simp_all [Takes]
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem ext (e : Cover c) (h : Takes f c u) (k : Takes f' c u) : f = f' := (cancel_epi M.gen).1 (e.epi.1 _ _ (Eq.trans h (Eq.symm k)))
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem within (h : Takes f c u) (k : Within c M.r) : Within u N.r := within_iff.2 (Eq.trans (Eq.symm h) (by simp [reassoc_of% within_iff.1 k]))

end Takes

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem exists_takes₂ (f : M ⟶ N) (g : N ⟶ Q) : ∃ (P : T) (c : P ⟶ _) (u v : _), Cover c ∧ Takes f c u ∧ Takes g u v := by
  obtain ⟨_, c, u, h, k⟩ := exists_takes f
  obtain ⟨_, d, v, h', k'⟩ := free_lift (free.map u ≫ N.gen ≫ g)
  exact ⟨_, _, _, v, cover_comp h' h, k.pre d, by simpa [Takes]⟩

namespace Lifts
variable {u u' : M.E ⟶ N.E}

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem id : Lifts (𝟙 M) (𝟙 _) := by simp [Lifts]
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem comp {v} (h : Lifts f u) (k : Lifts g v) : Lifts (f ≫ g) (u ≫ v) := by unfold Lifts at *; simp [reassoc_of% h, k]
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem takes (h : Lifts f u) {c : P ⟶ M.E} {v} (e : c ≫ u = v) : Takes f c v := by subst e; simp_all [Lifts, Takes]
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem ext (h : Lifts f u) (k : Lifts f' u') (e : u = u') : f = f' := (cancel_epi M.gen).1 (Eq.trans h (e ▸ Eq.symm k))

omit [HasBinaryBiproducts T] [Nonempty T] in
theorem map (u : E ⟶ F) : Lifts (free.map u) u := by rw [Lifts, gen_free, gen_free]; exact (Category.id_comp _).trans (Category.comp_id _).symm

end Lifts

theorem exists_gen_desc (x : free.obj M.E ⟶ N) (z : free.map M.r ≫ x = 0) : ∃ f, M.gen ≫ f = x :=
  exists_desc _ _ fun a e => by obtain ⟨b, rfl⟩ := (exact_gen M a).1 e; simp [← elementMap_comp₂, z]

theorem exists_iso (e : M.E ≅ N.E) (h : Within (M.r ≫ e.hom) N.r) (k : Within (N.r ≫ e.inv) M.r) : ∃ f : M ≅ N, Lifts f.hom e.hom := by
  obtain ⟨f, (h : Lifts f e.hom)⟩ := exists_gen_desc (free.map e.hom ≫ N.gen) (by simpa using within_iff.1 h)
  obtain ⟨g, (k : Lifts g e.inv)⟩ := exists_gen_desc (free.map e.inv ≫ M.gen) (by simpa using within_iff.1 k)
  exact ⟨⟨f, g, (h.comp k).ext .id e.hom_inv_id, (k.comp h).ext .id e.inv_hom_id⟩, h⟩

theorem Takes.isCokernel {c : P ⟶ M.E} {u} {r : R ⟶ N.E} {g : N ⟶ ⟨r⟩} (e : Cover c) (h : Takes f c u) (k : Lifts g (𝟙 N.E)) (l : Within u r)
    (m : ∀ {Q} (x : _ ⟶ Q), free.map N.r ≫ x = 0 → free.map u ≫ x = 0 → free.map r ≫ x = 0) :
    ∃ z : f ≫ g = 0, Nonempty (IsColimit (CokernelCofork.ofπ g z)) := by
  have z : f ≫ g = 0 := (h.comp (k.takes (Category.comp_id _))).ext e (by simp [Takes, (within_iff (M := ⟨r⟩)).1 l])
  have k : N.gen ≫ g = gen ⟨r⟩ := by simpa [Lifts] using k
  have := epi_of_epi_fac k
  refine ⟨z, ⟨CokernelCofork.IsColimit.ofπ' _ _ fun x z => Classical.indefiniteDescription _ ?_⟩⟩
  refine (exists_gen_desc (M := ⟨r⟩) _ (m (N.gen ≫ x) ?_ ?_)).imp fun y e => (cancel_epi N.gen).1 (by rwa [reassoc_of% k])
  · simp [reassoc_of% (within_iff (M := N)).1 .refl]
  · simp [← reassoc_of% (h : _ = _), z]

end GaussianFoundations.Cat.Build

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Classes.DirectSums
import GaussianModel.Foundations.LinearAlgebra.Homomorphisms

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory Limits Function Lin.Sub
variable {C : Type} [SmallCategory C] [Abelian C] {A B E W W' : C} {ι κ : Type}

instance instHasFiniteBiproducts_gaussianModel : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts

variable (C) in
/-- `Abelian.FreydMitchell.functor C`, as used in `Bridge.el`, `Bridge.FreydMitchellElements`. -/
abbrev embedding := Abelian.FreydMitchell.functor C

instance : (embedding C).Additive := Functor.additive_of_preserves_binary_products _

/-- `(embedding C).obj A`, as used in `Bridge.im_le`, `Bridge.ev_app`. -/
def FreydMitchellElements (A : C) : Type := (embedding C).obj A

instance : AddCommGroup (FreydMitchellElements A) := inferInstanceAs (AddCommGroup ((embedding C).obj A))

/-- `((embedding C).map f).hom.toAddMonoidHom`, as used in `Bridge.elementMap_id`, `Bridge.el_injective₂`. -/
def el (f : A ⟶ B) : FreydMitchellElements A →+ FreydMitchellElements B := ((embedding C).map f).hom.toAddMonoidHom

@[simp] theorem elementMap_id (a : FreydMitchellElements A) : el (𝟙 A) a = a := by unfold el; rw [(embedding C).map_id]; rfl
@[simp] theorem elementMap_comp₂ (f : A ⟶ B) (g : B ⟶ E) (a : FreydMitchellElements A) : el (f ≫ g) a = el g (el f a) := by
  unfold el; rw [(embedding C).map_comp]; rfl
@[simp] theorem elementMap_add (f g : A ⟶ B) (a : FreydMitchellElements A) : el (f + g) a = el f a + el g a := by unfold el; rw [(embedding C).map_add]; rfl
@[simp] theorem elementMap_zero (a : FreydMitchellElements A) : el (0 : A ⟶ B) a = 0 := by unfold el; rw [(embedding C).map_zero]; rfl

theorem elementMap_ext {f g : A ⟶ B} (h : ∀ a, el f a = el g a) : f = g := (embedding C).map_injective (by ext a; exact h a)

theorem mono_iff {f : A ⟶ B} : Mono f ↔ Injective (el f) :=
  ((embedding C).mono_map_iff_mono f).symm.trans (ModuleCat.mono_iff_injective _)

theorem epi_iff {f : A ⟶ B} : Epi f ↔ Surjective (el f) :=
  ((embedding C).epi_map_iff_epi f).symm.trans (ModuleCat.epi_iff_surjective _)

theorem exact_iff (S : ShortComplex C) : S.Exact ↔ ∀ b, el S.g b = 0 → ∃ a, el S.f a = b :=
  (S.exact_map_iff_of_faithful (embedding C)).symm.trans (ShortComplex.moduleCat_exact_iff _)

attribute [irreducible] el

theorem el_injective₂ (f : A ⟶ B) [Mono f] : Injective (el f) := mono_iff.1 ‹_›
theorem elements_surjective_of_epi (f : A ⟶ B) [Epi f] : Surjective (el f) := epi_iff.1 ‹_›
@[simp] theorem el_eq_zero_iff (f : A ⟶ B) [Mono f] {a} : el f a = 0 ↔ a = 0 := map_eq_zero_iff _ (el_injective₂ f)

theorem elements_exact_of_exact {S : ShortComplex C} (h : S.Exact) : Exact (el S.f) (el S.g) := fun b =>
  ⟨(exact_iff S).1 h b, by rintro ⟨a, rfl⟩; rw [← elementMap_comp₂, S.zero, elementMap_zero]⟩

theorem shortComplex_exact_of_exact_el {f : A ⟶ B} {g : B ⟶ E} (h : Exact (el f) (el g)) : ∃ w, (ShortComplex.mk f g w).Exact :=
  ⟨elementMap_ext fun a => by simpa using h.apply_apply_eq_zero a, (exact_iff _).2 fun b => (h b).1⟩

theorem exists_ker (f : A ⟶ B) : ∃ (K : C) (k : K ⟶ A), Mono k ∧ Exact (el k) (el f) :=
  ⟨_, kernel.ι f, inferInstance, elements_exact_of_exact (ShortComplex.exact_kernel f)⟩

theorem exists_coker (f : A ⟶ B) : ∃ (Q : C) (q : B ⟶ Q), Epi q ∧ Exact (el f) (el q) :=
  ⟨_, cokernel.π f, inferInstance, elements_exact_of_exact (ShortComplex.exact_cokernel f)⟩

theorem exists_image (f : A ⟶ B) : ∃ (I : C) (e : A ⟶ I) (m : I ⟶ B), Epi e ∧ Mono m ∧ e ≫ m = f :=
  ⟨_, _, _, inferInstance, inferInstance, image.fac f⟩

/-- Construction for elements used in `Bridge.ev_app`, `Bridge.ev_mem`. -/
def ev (f : ι → (A ⟶ W)) : FreydMitchellElements A →+ (ι → FreydMitchellElements W) := .mk' (fun a i => el (f i) a) fun _ _ => by ext; simp

@[simp] theorem ev_apply (f : ι → (A ⟶ W)) (a i) : ev f a i = el (f i) a := rfl
@[simp] theorem ev_comp (u : B ⟶ A) (f : ι → (A ⟶ W)) (b) : ev (fun i => u ≫ f i) b = ev f (el u b) := by ext; simp

@[simp] theorem ev_app (m : Mat ι κ) (f : ι → (A ⟶ W)) (a) : ev (m.app f) a = m.app (ev f a) :=
  funext fun k => (m.app_natural (.mk' (fun u : A ⟶ W => el u a) (elementMap_add · · a)) f k).symm

variable [Finite ι] [Finite κ]

theorem ev_biproduct : Bijective (ev (biproduct.π fun _ : ι => W)) := by
  classical
  have := Fintype.ofFinite ι
  refine bijective_iff_has_inverse.2 ⟨fun x => ∑ i, el (biproduct.ι (fun _ => W) i) (x i), fun a => ?_, fun x => funext fun i => ?_⟩
  · have := congrArg (AddMonoidHom.mk' (fun u => el u a) (elementMap_add · · a)) (biproduct.total (f := fun _ : ι => W))
    rw [map_sum] at this; simpa using this
  · rw [ev_apply, map_sum, Finset.sum_eq_single i (fun j _ h => by rw [← elementMap_comp₂, biproduct.ι_π_ne _ h, elementMap_zero]) (by simp),
      ← elementMap_comp₂, biproduct.ι_π_self, elementMap_id]

variable (ι W) in
theorem exists_sum : ∃ (E : C) (p : ι → (E ⟶ W)), Bijective (ev p) ∧ ∀ {A : C} (f : ι → (A ⟶ W)), ∃ u, (fun i => u ≫ p i) = f :=
  ⟨_, _, ev_biproduct, fun f => ⟨biproduct.lift f, by simp⟩⟩

theorem exists_preimage (f : ι → (A ⟶ W)) (g : ι → (B ⟶ W)) :
    ∃ (K : C) (k : K ⟶ A), Mono k ∧ ∀ a, (∃ b, ev g b = ev f a) ↔ ∃ x, el k x = a := by
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (h f) (h g)
  obtain ⟨Q, q, -, hq⟩ := exists_coker g
  obtain ⟨K, k, m, hk⟩ := exists_ker (f ≫ q)
  exact ⟨K, k, m, fun a => by simpa [hp.1.eq_iff, hq _] using hk a⟩

/-- Construction for elements used in `Bridge.im_le`, `Bridge.mem_im`. -/
@[reducible] def lin (W : C) : Lin where
  M := FreydMitchellElements W
  IsSub {ι} X := ∃ (A : C) (f : ι → (A ⟶ W)), (ev f).range = X
  top := ⟨_, _, AddMonoidHom.range_eq_top.2 ev_biproduct.2⟩
  inf := by
    rintro ι _ _ _ ⟨A, f, rfl⟩ ⟨B, g, rfl⟩
    obtain ⟨K, k, -, h⟩ := exists_preimage f g
    refine ⟨K, fun i => k ≫ f i, ?_⟩
    ext x; simp only [AddMonoidHom.mem_range, ev_comp, AddSubgroup.mem_inf]
    exact ⟨by rintro ⟨y, rfl⟩; exact ⟨⟨_, rfl⟩, (h _).2 ⟨y, rfl⟩⟩, by rintro ⟨⟨a, rfl⟩, e⟩; exact ((h a).1 e).imp fun _ => congrArg _⟩
  map := by rintro ι κ _ _ m _ ⟨A, f, rfl⟩; exact ⟨A, m.app f, by ext; simp⟩
  comap := by
    rintro ι κ _ _ m _ ⟨B, g, rfl⟩
    obtain ⟨E, p, hp, -⟩ := exists_sum W ι
    obtain ⟨K, k, -, h⟩ := exists_preimage (m.app p) g
    refine ⟨K, fun i => k ≫ p i, ?_⟩
    ext x; obtain ⟨a, rfl⟩ := hp.2 x
    simpa [hp.1.eq_iff] using (h a).symm

/-- `(lin W).Sub ι`, as used in `Bridge.im_le`, `Bridge.mem_im`. -/
abbrev SumSubobject (W : C) (ι : Type) := (lin W).Sub ι

/-- `⟨(ev f).range, A, f, rfl⟩`, as used in `Bridge.im_le`, `Bridge.mem_im`. -/
def im (f : ι → (A ⟶ W)) : SumSubobject W ι := ⟨(ev f).range, A, f, rfl⟩

omit [Finite ι] in
theorem mem_im {f : ι → (A ⟶ W)} {x} : x ∈ im f ↔ ∃ a, ev f a = x := .rfl
omit [Finite ι] in
@[simp] theorem ev_mem (f : ι → (A ⟶ W)) (a) : ev f a ∈ im f := ⟨a, rfl⟩
omit [Finite ι] in
theorem im_le {f : ι → (A ⟶ W)} {X : SumSubobject W ι} : im f ≤ X ↔ ∀ a, ev f a ∈ X :=
  ⟨fun h a => h (ev_mem f a), by rintro h _ ⟨a, rfl⟩; exact h a⟩

omit [Finite ι] in
theorem im_le_im (u : B ⟶ A) {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : ∀ i, g i = u ≫ f i) : im g ≤ im f := by
  rw [funext h]; exact im_le.2 fun a => by simp

omit [Finite ι] in
theorem im_eq_im (u : B ⟶ A) [Epi u] {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (h : ∀ i, g i = u ≫ f i) : im g = im f :=
  (im_le_im u h).antisymm <| im_le.2 <| (elements_surjective_of_epi u).forall.2 fun b => ⟨b, by rw [funext h, ev_comp]⟩

theorem exists_im (X : SumSubobject W ι) : ∃ (A : C) (f : ι → (A ⟶ W)), Injective (ev f) ∧ im f = X := by
  obtain ⟨_, A, f, rfl⟩ := X
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨u, rfl⟩ := h f
  obtain ⟨I, e, m, _, _, rfl⟩ := exists_image u
  exact ⟨I, fun i => m ≫ p i, fun a b h => el_injective₂ m (hp.1 (by simpa using h)), (im_eq_im e (by simp)).symm⟩

theorem exists_lift {f : ι → (A ⟶ W)} {g : ι → (B ⟶ W)} (hf : Injective (ev f)) (l : im g ≤ im f) : ∃ u, (fun i => u ≫ f i) = g := by
  obtain ⟨E, p, hp, h⟩ := exists_sum W ι
  obtain ⟨⟨f, rfl⟩, g, rfl⟩ := And.intro (h f) (h g)
  have : Mono f := mono_iff.2 fun a b e => hf (by simp [e])
  refine ⟨Abelian.monoLift f g (elementMap_ext fun b => ?_), by simp⟩
  obtain ⟨a, e⟩ := im_le.1 l b
  rw [ev_comp, ev_comp] at e
  rw [elementMap_comp₂, ← hp.1 e, ← elementMap_comp₂, cokernel.condition, elementMap_zero, elementMap_zero]

omit [Finite ι] in
theorem mono_of_ev {u : B ⟶ A} {f : ι → (A ⟶ W)} (h : Injective (ev fun i => u ≫ f i)) : Mono u :=
  mono_iff.2 fun a b e => h (by simp [e])

omit [Finite ι] in
theorem ev_comp_inj (u : B ⟶ A) [Mono u] {f : ι → (A ⟶ W)} (h : Injective (ev f)) : Injective (ev fun i => u ≫ f i) :=
  fun a b e => el_injective₂ u (h (by simpa using e))

theorem ev_unit_inj (u : A ⟶ W) [Mono u] : Injective (ev fun _ : Unit => u) := fun _ _ e => el_injective₂ u (congrFun e ())

theorem map_im (m : Mat ι κ) (f : ι → (A ⟶ W)) : (im f).map m = im (m.app f) := by ext; simp [mem_im]
theorem reindex_im (e : ι ≃ κ) (f : ι → (A ⟶ W)) : (im f).reindex e = im fun k => f (e.symm k) := by
  rw [reindex_eq_map, map_im, Mat.pull_app]
@[simp] theorem im_zero : im (fun _ : ι => (0 : A ⟶ W)) = ⊥ := le_bot_iff.1 (im_le.2 fun a => by simp [funext_iff])
theorem im_epi (u : A ⟶ W) [Epi u] : im (fun _ : Unit => u) = ⊤ :=
  top_le_iff.1 fun x _ => (elements_surjective_of_epi u (x ())).imp fun _ h => funext fun _ => h

/-- Construction for elements used in `Bridge.push_im`, `Bridge.push_id`. -/
def push (u : W ⟶ W') (X : SumSubobject W ι) : SumSubobject W' ι := ⟨X.group.map ((el u).compLeft ι), by
  obtain ⟨_, A, f, rfl⟩ := X
  exact ⟨A, fun i => f i ≫ u, by rw [AddMonoidHom.map_range]; congr 1; ext; simp⟩⟩

omit [Finite ι] in
theorem mem_push {u : W ⟶ W'} {X : SumSubobject W ι} {y} : y ∈ push u X ↔ ∃ x ∈ X, (fun i => el u (x i)) = y := .rfl

omit [Finite ι] in
@[simp] theorem push_im (u : W ⟶ W') (f : ι → (A ⟶ W)) : push u (im f) = im fun i => f i ≫ u := by
  ext; simp only [mem_push, mem_im, exists_exists_eq_and]; simp [funext_iff]

@[simp] theorem push_id (X : SumSubobject W ι) : push (𝟙 W) X = X := by obtain ⟨A, f, -, rfl⟩ := exists_im X; simp
@[simp] theorem push_push (u : W ⟶ W') (v : W' ⟶ E) (X : SumSubobject W ι) : push v (push u X) = push (u ≫ v) X := by
  obtain ⟨A, f, -, rfl⟩ := exists_im X; simp

theorem push_sup (u : W ⟶ W') (X Y : SumSubobject W ι) : push u (X ⊔ Y) = push u X ⊔ push u Y :=
  Lin.Sub.ext fun x => SetLike.ext_iff.1 (AddSubgroup.map_sup X.group Y.group _) x

omit [Finite ι] in
theorem mem_push_iso {u : W ⟶ W'} [IsIso u] {X : SumSubobject W ι} {y} : y ∈ push u X ↔ (fun i => el (inv u) (y i)) ∈ X :=
  ⟨by rintro ⟨x, h, rfl⟩; simpa [← elementMap_comp₂] using h, fun h => ⟨_, h, by ext; simp [← elementMap_comp₂]⟩⟩

/-- Construction for elements used in `Bridge.pushHom_apply`, `Bridge.Chart.pull`. -/
def pushHom (u : W ⟶ W') [IsIso u] : Hom (lin W) (lin W') := .mk' (push u) (fun X Y => by ext; simp [mem_push_iso])
  (fun m X => by ext; simp [mem_push, funext (m.app_natural (el u) _)])
  fun m X => by ext; simp [mem_push_iso, funext (m.app_natural (el (inv u)) _)]

@[simp] theorem pushHom_apply (u : W ⟶ W') [IsIso u] (X : SumSubobject W ι) : pushHom u X = push u X := rfl

/-- Conditions for elements with fields `le`, `out`. See `Bridge.isQuot_im`. -/
structure IsQuot (X' X : SumSubobject W ι) (Q : C) : Prop where
  le : X' ≤ X
  out : ∃ (A : C) (f : ι → (A ⟶ W)) (q : A ⟶ Q), Injective (ev f) ∧ im f = X ∧ Epi q ∧ ∀ a, el q a = 0 ↔ ev f a ∈ X'

variable {X' X Z : SumSubobject W ι} {Q : C}

theorem exists_quot (l : X' ≤ X) : ∃ Q, IsQuot X' X Q := by
  obtain ⟨⟨A, f, hf, rfl⟩, B, g, -, rfl⟩ := And.intro (exists_im X) (exists_im X')
  obtain ⟨u, rfl⟩ := exists_lift hf l
  obtain ⟨Q, q, e, hq⟩ := exists_coker u
  exact ⟨Q, l, A, f, q, hf, rfl, e, fun a => by simp [hq a, mem_im, hf.eq_iff]⟩

theorem isQuot_im {f : ι → (A ⟶ W)} (hf : Injective (ev f)) : IsQuot ⊥ (im f) A :=
  ⟨bot_le, A, f, 𝟙 A, hf, rfl, inferInstance, fun a => by simp [map_eq_zero_iff _ hf]⟩

theorem isQuot_top (W : C) : IsQuot ⊥ (⊤ : SumSubobject W Unit) W := im_epi (𝟙 W) ▸ isQuot_im (ev_unit_inj _)

namespace IsQuot

theorem reindex (h : IsQuot X' X Q) (e : ι ≃ κ) : IsQuot (X'.reindex e) (X.reindex e) Q := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  refine ⟨reindex_mono l, A, _, q, fun a b h => hf ?_, (reindex_im e f).symm, s, fun a => by simp [hq]; rfl⟩
  ext i; simpa using congrFun h (e i)

theorem push (h : IsQuot X' X Q) (u : W ⟶ W') [IsIso u] : IsQuot (push u X') (push u X) Q := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  refine ⟨(pushHom u).mono l, A, _, q, fun a b h => hf ?_, (push_im u f).symm, s, fun a => by simp [hq, mem_push_iso, ← elementMap_comp₂]; rfl⟩
  ext i; exact el_injective₂ u (by simpa using congrFun h i)

theorem exists_subobject (h : IsQuot X' X Q) (l : X' ≤ Z) (l' : Z ≤ X) : ∃ Y : Subobject Q, IsQuot X' Z Y := by
  obtain ⟨-, A, f, q, hf, rfl, s, hq⟩ := h
  obtain ⟨B, g, hg, rfl⟩ := exists_im Z
  obtain ⟨u, rfl⟩ := exists_lift hf l'
  refine ⟨imageSubobject (u ≫ q), l, B, _, factorThruImageSubobject _, hg, rfl, inferInstance, fun b => ?_⟩
  rw [← el_eq_zero_iff (imageSubobject (u ≫ q)).arrow, ← elementMap_comp₂, imageSubobject_arrow_comp]; simp [hq]

omit [Finite ι] in
theorem exists_between (h : IsQuot X' X Q) (Y : Subobject Q) : ∃ Z ≤ X, IsQuot X' Z Y := by
  obtain ⟨l, A, f, q, hf, rfl, s, hq⟩ := h
  obtain ⟨K, k, _, hk⟩ := exists_preimage (fun _ : Unit => q) fun _ => Y.arrow
  obtain ⟨u, hu⟩ := exists_lift (g := fun _ => k ≫ q) (ev_unit_inj Y.arrow) (im_le.2 fun x => by rw [ev_comp]; exact (hk _).2 ⟨x, rfl⟩)
  have hu x : el Y.arrow (el u x) = el q (el k x) := by rw [← elementMap_comp₂, congrFun hu (), elementMap_comp₂]
  simp only [funext_iff, ev_apply, forall_const] at hk
  refine ⟨im fun i => k ≫ f i, im_le_im k (by simp), fun x hx => ?_, K, _, u, ev_comp_inj k hf, rfl, epi_iff.2 fun y => ?_, fun x => ?_⟩
  · obtain ⟨a, rfl⟩ := l hx
    obtain ⟨x, rfl⟩ := (hk a).1 ⟨0, by simp [(hq a).2 hx]⟩
    exact ⟨x, by simp⟩
  · obtain ⟨a, e⟩ := elements_surjective_of_epi q (el Y.arrow y)
    obtain ⟨x, rfl⟩ := (hk a).1 ⟨y, e.symm⟩
    exact ⟨x, el_injective₂ Y.arrow (by rw [hu, e])⟩
  · rw [← el_eq_zero_iff Y.arrow, hu, hq, ev_comp]

end IsQuot
end GaussianFoundations.Bridge

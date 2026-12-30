-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.FirstLimit.Distance
import GaussianModel.Foundations.Categories.Defs

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Function Statement Bridge
variable {D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  {A B E F : D} {κ ν : Type} [Finite κ] [Finite ν]

/-- `along m (auxiliaryTransform X)`, as used in `Cat.Sorts.rep_le`, `Cat.Sorts.mem_rep`. -/
def rep (m : κ → (E ⟶ F)) (X : Subobject E) : SumSubobject F κ := along m (auxiliaryTransform X)

section
variable {m : κ → (E ⟶ F)} {X Y : Subobject E}

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
@[simp] theorem mem_rep {x} : x ∈ rep m X ↔ ∃ a ∈ elems X, ev m a = x := by rw [rep, shf_eq_im_arrow, along_im]; simp [mem_im, elems]

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem rep_image (f : A ⟶ E) : rep m (imageSubobject f) = im fun i => f ≫ m i := by rw [rep, ofSubobject_imageSubobject, along_im]
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem rep_top : rep m ⊤ = im m := by ext; simp [mem_im]
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
@[simp] theorem rep_bot : rep m ⊥ = ⊥ := by ext; simp [eq_comm]
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem rep_img (f : A ⟶ E) (X) : rep m (subobjectImage f X) = rep (fun i => f ≫ m i) X := by ext; simp
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem rep_map (e : ν → κ) : (rep m X).map (.pull e) = rep (fun j => m (e j)) X := by ext; simp; rfl
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem push_rep (u : F ⟶ B) : push u (rep m X) = rep (fun i => m i ≫ u) X := by simp [rep, shf_eq_im_arrow, along_im]
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem rep_sup : rep m (X ⊔ Y) = rep m X ⊔ rep m Y := by rw [rep, ofSubobject_sup, along_sup]; rfl
omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem rep_le : rep m X ≤ im m := fun _ h => (mem_rep.1 h).elim fun a h => ⟨a, h.2⟩

variable (i : Injective (ev m))
include i

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem rep_inf : rep m (X ⊓ Y) = rep m X ⊓ rep m Y := by rw [rep, ofSubobject_inf, along_inf i]; rfl

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem rep_preimg {n : ν → (A ⟶ F)} {f : A ⟶ E} (e : κ → ν) (h : ∀ i, n (e i) = f ≫ m i) (X) :
    rep n (preimg f X) = im n ⊓ (rep m X).comap (.pull e) := by
  have key a : (Mat.pull e).app (ev n a) = ev m (el f a) := by ext; simp [h]
  ext x
  simp only [mem_rep, mem_preimg, Lin.Sub.mem_inf, Lin.Sub.mem_comap, mem_im]
  exact ⟨by rintro ⟨a, h, rfl⟩; exact ⟨⟨a, rfl⟩, _, h, (key a).symm⟩, by rintro ⟨⟨a, rfl⟩, b, h, e⟩; exact ⟨a, i (e.trans (key a)) ▸ h, rfl⟩⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
theorem isQuot_rep (X : Subobject E) : IsQuot ⊥ (rep m X) X := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform X) X := by simpa using isQuot_coe X
  exact rep_bot (m := m) ▸ h.along i

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] in
theorem inj_comp (u : F ⟶ B) [Mono u] : Injective (ev fun j => m j ≫ u) :=
  fun _ _ h => i (funext fun j => el_injective₂ u (by simpa using congrFun h j))

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [Finite κ] [Finite ν] in
theorem inj_elim (n : ν → (E ⟶ F)) : Injective (ev (Sum.elim m n)) := fun _ _ h => i (funext fun j => congrFun h (.inl j))

end

variable {S : Type} [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] (ι : S ⥤ D) [ι.Monoidal] {U U' V V' Q T : S}

theorem rank_rep_of_injective {m : κ → (E ⟶ F)} (i : Injective (ev m)) (X : Subobject E) : rnk (rep m X) = rank (X : D) := by simp [(isQuot_rep i X).size rank]

/-- Structure for realisation with fields `κ`, `m`, `spec`, `injective`. See `Cat.Sorts.exists_graph`. -/
structure Realisation (U V : S) where
  /-- Field of `Realisation` used by `Cat.Sorts.exists_graph`, `Cat.Sorts.sat_rep`. -/
  κ : Type
  [finite : Finite κ]
  /-- Field of `Realisation` used by `Cat.Sorts.Realisation.n`, `Cat.Sorts.Realisation.pull`. -/
  m : κ → (U ⟶ V)
  spec : Spectator (ι.obj V)
  injective : Injective (ev fun i => ι.map (m i))

attribute [instance] Realisation.finite

/-- Conditions for realisation with fields `const`, `pull`, `enough`. See `Cat.Sorts.bundle`. -/
class Sorted : Prop where
  const (U : S) : IsConstant (ι.obj U)
  pull {κ : Type} [Finite κ] {U V G : S} (m : κ → (U ⟶ V)) (g : κ → (G ⟶ V)) :
    ∃ X, IsStrict ι X ∧ ∀ a, a ∈ elems X ↔ ev (fun i => ι.map (m i)) a ∈ sim ι g
  enough (U : S) : ∃ Q V, Spectator (ι.obj Q) ∧ Nonempty (Realisation ι Q V) ∧ Nonempty (Realisation ι (U ⊗ Q) V)

variable {ι} [Sorted ι]

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem bundle (U) : IsBundle (ι.obj U) := (Sorted.const U).1

omit [SymmetricCategory S] in
theorem rank_tensor (U V) : rank (ι.obj (U ⊗ V)) = rank (ι.obj U) * rank (ι.obj V) := by
  rw [← adds_iso rank (μ ι U V), Rules.rank_tensor _ (bundle U)]

omit [SymmetricCategory S] in
theorem spec_tensor (h : Spectator (ι.obj U)) (k : Spectator (ι.obj V)) : Spectator (ι.obj (U ⊗ V)) :=
  ⟨Sorted.const _, by rw [rank_tensor, h.rank, k.rank, one_mul]⟩

omit [Abelian D] [SymmetricCategory D] [Numbers D] [Rules D] [SymmetricCategory S] [Sorted ι] in
theorem whisker_comp (f : ι.obj U ⟶ ι.obj V) (g : ι.obj V ⟶ ι.obj Q) : whisker ι T (f ≫ g) = whisker ι T f ≫ whisker ι T g := by simp [whisker]

omit [SymmetricCategory S] in
theorem inj_whisker {m : κ → (ι.obj U ⟶ ι.obj V)} (i : Injective (ev m)) (T) : Injective (ev fun j => whisker ι T (m j)) :=
  have := Rules.left_exact (bundle (ι := ι) T)
  ev_comp_inj _ (inj_comp (ev_map_inj (tensorLeft (ι.obj T)) i) (μ ι T V))

namespace Realisation
variable (ρ : Realisation ι U V) (ρ' : Realisation ι U' V')

/-- `ι.map (ρ.m i)`, as used in `Cat.Sorts.sat_rep`, `Cat.Sorts.Good.out`. -/
abbrev n (i : ρ.κ) := ι.map (ρ.m i)

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem inj : Injective (ev ρ.n) := ρ.injective

/-- In the treatment of realisation, `self` denotes `{ κ := Unit, m _ := 𝟙 V, spec := h, injective := ev_unit_inj _ }`. -/
abbrev self (h : Spectator (ι.obj V)) : Realisation ι V V := { κ := Unit, m _ := 𝟙 V, spec := h, injective := ev_unit_inj _ }

/-- Construction for realisation in terms of `Statement.Numbers`, `Cat.Sorts.Realisation`. -/
def pull (e : U' ≅ U) : Realisation ι U' V :=
  { ρ with m i := e.hom ≫ ρ.m i, injective := by simpa only [ι.map_comp] using ev_comp_inj (ι.map e.hom) ρ.injective }

/-- Construction for realisation in terms of `Statement.Numbers`, `Statement.Rules`. -/
abbrev prod : Realisation ι (U ⊗ U') (V ⊗ V') where
  κ := ρ.κ × ρ'.κ
  m p := ρ.m p.1 ⊗ₘ ρ'.m p.2
  spec := spec_tensor ρ.spec ρ'.spec
  injective a b h := inj_whisker ρ'.inj U <| funext fun j => el_injective₂ (ι.map (β_ U V').hom) <| inj_whisker ρ.inj V' <| funext fun i => by
    have e : U ◁ ρ'.m j ≫ (β_ U V').hom ≫ V' ◁ ρ.m i = (ρ.m i ⊗ₘ ρ'.m j) ≫ (β_ V V').hom := by simp [tensorHom_def']
    simp only [ev_apply, whisker_map, ← elementMap_comp₂, ← ι.map_comp, Category.assoc, e]
    simp only [ι.map_comp, elementMap_comp₂]; exact congrArg _ (congrFun h (i, j))

end Realisation

omit [SymmetricCategory S] [Sorted ι] in
theorem rep_tensor_cylinder (m : κ → (U ⟶ V)) (n : ν → (Q ⟶ V')) (X) :
    rep (fun p : κ × ν => ι.map (m p.1 ⊗ₘ n p.2)) (tensorSubobject ι X Q) = subobjectTensor ι (rep (fun i => ι.map (m i)) X) (sim ι n) := by
  obtain ⟨A, f, -, rfl⟩ := exists_eq_image X
  rw [cylinder_imageSubobject, rep_image, rep_image, subobjectTensor, sim, im_tensor, push_im]
  simp only [Category.assoc, ← μ_natural, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]

omit [SymmetricCategory S] in
theorem rank_cylinder (X : Subobject (ι.obj U)) (Q) : rank (tensorSubobject ι X Q : D) = rank (ι.obj Q) * rank (X : D) := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform X) X := by simpa using isQuot_coe X
  simpa [Rules.rank_tensor _ (bundle Q)] using ((isQuot_cylinder (bundle Q) (bundle U) h).size rank).symm

theorem slopes_const_tensor (h : IsConstant A) (b : IsBundle E) : Statement.slopes (A ⊗ E) = ENNReal.ofReal (rank A) • Statement.slopes E := by
  have := slopes_finite b
  have e : Statement.slopes A = ENNReal.ofReal (rank A) • .dirac 0 := by
    rw [← Rules.slopes_mass h.1, ← MeasureTheory.Measure.map_const, ← MeasureTheory.Measure.map_congr (f := id) h.2, MeasureTheory.Measure.map_id]
  rw [Rules.slopes_tensor h.1 b, e, MeasureTheory.Measure.conv_smul_left, MeasureTheory.Measure.dirac_zero_conv]

variable {f : ι.obj U ⟶ ι.obj U'}

omit [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem strictMap (f : U ⟶ V) : IsStrictMap ι (ι.map f) := ⟨U, 𝟙 U, f, inferInstance, by simp⟩

omit [SymmetricCategory S] [Sorted ι] in
theorem strict_whisker (T) : IsStrictMap ι f → IsStrictMap ι (whisker ι T f) := fun ⟨_, p, q, _, e⟩ =>
  ⟨_, T ◁ p, T ◁ q, by rw [← whisker_map, whisker]; infer_instance, by simp only [← whisker_map, ← whisker_comp, e]⟩

omit [SymmetricCategory S] [Sorted ι] in
theorem strict_beside (Q) : IsStrictMap ι f → IsStrictMap ι (beside ι f Q) := fun ⟨_, p, q, _, e⟩ =>
  ⟨_, p ▷ Q, q ▷ Q, by rw [← beside_map, beside]; infer_instance, by
    simp only [← beside_map, ← e, beside, Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight]⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem strict_img (f : U ⟶ V) {X} : IsStrict ι X → IsStrict ι (subobjectImage (ι.map f) X) := by rintro ⟨G, g, rfl⟩; exact ⟨G, g ≫ f, by simp [img_img]⟩

omit [SymmetricCategory S] [Sorted ι] in
theorem isStrict_cylinder (Q) {X : Subobject (ι.obj U)} : IsStrict ι X → IsStrict ι (tensorSubobject ι X Q) := by rintro ⟨G, g, rfl⟩; exact ⟨_, g ▷ Q, by simp [cylinder_img]⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem strict_preimg {X} : IsStrictMap ι f → IsStrict ι X → IsStrict ι (preimg f X) := by
  rintro ⟨_, p, q, _, e⟩ ⟨G, g, rfl⟩
  obtain ⟨Y, s, h⟩ := Sorted.pull (ι := ι) (fun _ : Unit => q) fun _ => g
  convert strict_img p s
  refine ext_elems ((elements_surjective_of_epi (ι.map p)).forall.2 fun a => ?_)
  simp only [sim, mem_im, funext_iff, ev_apply, forall_const, ← e, elementMap_comp₂] at h
  simp only [mem_preimg, mem_img, mem_top, true_and, h]; exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨_, h, e⟩ => e ▸ h⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [SymmetricCategory S] [ι.Monoidal] in
theorem strict_inf {X Y : Subobject (ι.obj U)} : IsStrict ι X → IsStrict ι Y → IsStrict ι (X ⊓ Y) := by
  rintro ⟨G, g, rfl⟩ h; rw [← subobjectImage_preimg]; exact strict_img g (strict_preimg (strictMap g) h)

/-- Construction for realisation used in `Cat.Sorts.exists_graph`, `Cat.Sorts.rep_graph`. -/
abbrev graph (ρ : Realisation ι U V) (f : ι.obj U ⟶ ι.obj U') (ρ' : Realisation ι U' V) := Sum.elim ρ.n fun i => f ≫ ρ'.n i

omit [SymmetricCategory S] [Sorted ι] in
theorem exists_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) : IsStrictMap ι f → ∃ (G : S) (g : _ → (G ⟶ V)),
    im (graph ρ f ρ') = sim ι g ∧ ∀ T, (im fun i => whisker ι T (graph ρ f ρ' i)) = sim ι fun i => T ◁ g i := by
  rintro ⟨G, p, q, _, e⟩
  have h i : ι.map (Sum.elim (p ≫ ρ.m ·) (q ≫ ρ'.m ·) i) = ι.map p ≫ graph ρ f ρ' i := by cases i <;> simp [← e]
  refine ⟨G, _, (im_eq_im _ h).symm, fun T => ?_⟩
  have : Epi (whisker ι T (ι.map p)) := by rw [whisker]; infer_instance
  exact (im_eq_im (whisker ι T (ι.map p)) fun i => by rw [← whisker_map, h, whisker_comp]).symm

end GaussianFoundations.Cat.Sorts

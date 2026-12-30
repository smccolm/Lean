-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.StrictConstants.SingleFactorSections

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T T' U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {f : ι.obj U ⟶ ι.obj U'} {w w' : ℝ≥0} {F G : Subobject (ι.obj U)}
  {X : Subobject (ι.obj (σ.T.obj w ⊗ U))}

omit [Abelian D] [SymmetricCategory D] [Numbers D] [Rules D] [SymmetricCategory S] [Sorted ι] in
theorem beside_whisker : beside ι (whisker ι T f) Q ≫ ι.map (α_ _ _ _).hom = ι.map (α_ _ _ _).hom ≫ whisker ι T (beside ι f Q) := by
  simp only [beside, whisker, Functor.Monoidal.map_associator, Category.assoc, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight, whiskerLeft_comp,
    Functor.Monoidal.whiskerRight_μ_δ_assoc, Functor.Monoidal.whiskerLeft_μ_δ_assoc, associator_naturality_middle_assoc]

omit [SymmetricCategory S] [Sorted ι] in
theorem sectionsTensorRight_subobjectImage (X) : sectionsTensorRight (subobjectImage (whisker ι T f) X) Q = subobjectImage (whisker ι T (beside ι f Q)) (sectionsTensorRight X Q) := by
  simp only [sectionsTensorRight, cylinder_img, img_img, beside_whisker]

omit [SymmetricCategory S] in
theorem sectionsTensorRight_preimg {g : ι.obj (T ⊗ U) ⟶ ι.obj (T' ⊗ U')} {g'} (h : beside ι g Q ≫ ι.map (α_ _ _ _).hom = ι.map (α_ _ _ _).hom ≫ g') (X) :
    sectionsTensorRight (preimg g X) Q = preimg g' (sectionsTensorRight X Q) := by
  rw [sectionsTensorRight, cylinder_preimageSubobject ι (bundle Q), ← preimg_subobjectImage (ι.map (α_ _ _ _).hom) (tensorSubobject ι X Q), preimg_preimg, h, ← preimg_preimg, subobjectImage_preimg]
  exact inf_eq_right.2 (le_iff_elems.2 fun a _ => by simpa using elements_surjective_of_epi _ a)

omit [SymmetricCategory S] in
theorem sectionsTensorRight_width (t : T ⟶ T') (X) : sectionsTensorRight (preimg (ι.map (t ▷ U)) X) Q = preimg (ι.map (t ▷ _)) (sectionsTensorRight X Q) :=
  sectionsTensorRight_preimg (by simp only [beside_map, ← ι.map_comp, associator_naturality_left]) X

omit [SymmetricCategory S] in
theorem sectionsTensorRight_inf (X Y : Subobject (ι.obj (T ⊗ U))) : sectionsTensorRight (X ⊓ Y) Q = sectionsTensorRight X Q ⊓ sectionsTensorRight Y Q := by
  simp only [sectionsTensorRight, tensorSubobject_inf (bundle Q), ← ι.mapIso_hom, img_iso]; exact ext_elems (by simp)

theorem rank_img {E E' : D} (f : E ⟶ E') [Mono f] (X) : rank (subobjectImage f X : D) = rank (X : D) := by
  rw [← size_ofSubobject rank, subobjectImage, ofSubobject_imageSubobject, size_im _ (ev_unit_inj _)]

omit [SymmetricCategory S] [Sorted ι] in
theorem sectionsTensorRight_strict (g : Q' ⟶ U) : sectionsTensorRight (subobjectImage (ι.map (T ◁ g)) ⊤) Q = subobjectImage (ι.map (T ◁ g ▷ Q)) ⊤ := by
  rw [← whisker_map, sectionsTensorRight_subobjectImage, beside_map, whisker_map, sectionsTensorRight, tensorSubobject_top]; congr 1; exact ext_elems fun a => by simpa using elements_surjective_of_epi _ a

section
variable (s : Spectator (ι.obj Q))
include s

omit [SymmetricCategory S] in
theorem rank_sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) : rank (sectionsTensorRight X Q : D) = rank (X : D) := by rw [sectionsTensorRight, rank_img, rank_cylinder, s.rank, one_mul]

omit [SymmetricCategory S] in
theorem degree_cylinder (F : Subobject (ι.obj U)) : degree (tensorSubobject ι F Q : D) = degree (F : D) := by
  have h : IsQuot (auxiliaryTransform ⊥) (auxiliaryTransform F) F := by simpa using isQuot_coe F
  simpa [Rules.degree_tensor _ s.bundle, s.rank, s.degree] using ((isQuot_cylinder s.bundle (bundle U) h).size degree).symm

omit s in
omit [SymmetricCategory S] [ι.Monoidal] in
theorem bundle_coe (F : Subobject (ι.obj U)) : IsBundle (F : D) := bundle_of_inj (bundle U) (ev_unit_inj F.arrow)

omit [SymmetricCategory S] in
theorem h0_cylinder (F : Subobject (ι.obj U)) (w) : h₀ (tensorSubobject ι F Q : D) w = h₀ (F : D) w := by
  have q := isQuot_cylinder s.bundle (bundle U) (X := ⊥) (Y := F) (E := (F : D)) (by simpa using isQuot_coe F)
  rw [tensorSubobject_bot, OrderIso.map_bot] at q
  refine .trans (b := h₀ (ι.obj Q ⊗ F) w) (eq_of_forall_ge_iff fun m => ?_) (by simp [h₀, slopes_const_tensor s.const (bundle_coe F), s.rank])
  rw [h₀_le_iff (bundle_coe _), h₀_le_iff (Rules.bundle_tensor s.bundle (bundle_coe F)), q.near_iff, (isQuot_coe _).near_iff]

omit [SymmetricCategory S] in
theorem h1_cylinder (F : Subobject (ι.obj U)) (w) : h₁ (tensorSubobject ι F Q : D) w = h₁ (F : D) w := by
  simp only [h₁_eq (bundle_coe _), h0_cylinder s, degree_cylinder s, rank_cylinder, s.rank, one_mul]

omit [SymmetricCategory S] in
theorem le_of_cylinder_le (l : tensorSubobject ι F Q ≤ tensorSubobject ι G Q) : F ≤ G := by
  rw [← inf_eq_left, ← tensorSubobject_inf s.bundle] at l
  refine inf_eq_left.1 (auxiliaryTransform.injective (eq_of_size (auxiliaryTransform.monotone inf_le_left) ?_ ?_))
  · rw [size_ofSubobject, size_ofSubobject]; simpa [rank_cylinder, s.rank] using (congrArg (fun X : Subobject _ => rank (X : D)) l).ge
  · rw [size_ofSubobject, size_ofSubobject, ← degree_cylinder s, ← l, degree_cylinder s]

end

variable (σ) in
/-- Conditions for strict constants with fields `spec`, `real`, `good`. See `Cat.Sorts.Has.common`. -/
structure At (Q V : S) (w : ℝ≥0) (F : Subobject (ι.obj U)) (X : Subobject (ι.obj (σ.T.obj w ⊗ U))) : Prop where
  spec : Spectator (ι.obj Q)
  real : Nonempty (Realisation ι Q V)
  good : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)

variable (σ) in
/-- `∃ Q V, At σ Q V w F X`, as used in `Cat.Sorts.Good.has`, `Cat.Sorts.Has.common`. -/
def Has (w) (F : Subobject (ι.obj U)) (X) := ∃ Q V, At σ Q V w F X

theorem Has.common {G : Subobject (ι.obj U')} {Y} : Has σ w F X → Has σ w' G Y → ∃ Q V, At σ Q V w F X ∧ Good σ V w' (tensorSubobject ι G Q) (sectionsTensorRight Y Q) :=
  fun ⟨_, _, s, ⟨q⟩, h⟩ ⟨_, _, s', ⟨q'⟩, k⟩ =>
    ⟨_, _, ⟨spec_tensor s s', ⟨q.prod q'⟩, Good.assoc.1 (h.good_tensorSubobject q')⟩, ((Good.assoc.1 (k.good_tensorSubobject q)).congr (β_ _ _)).frame (β_ _ _)⟩

variable (σ) in
omit [SymmetricCategory S] in
theorem has_strict (w) (g : Q ⟶ U) : Has σ w (subobjectImage (ι.map g) ⊤) (subobjectImage (ι.map (_ ◁ g)) ⊤) :=
  have ⟨_, _, s, q, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U
  ⟨_, _, s, q, ρ, by rw [sectionsTensorRight_strict, cylinder_img, tensorSubobject_top, beside_map]; exact holds_strict σ ρ _ w⟩

theorem Has.realise (h : Has σ w F X) (U') : ∃ Q V, At σ Q V w F X ∧ Nonempty (Realisation ι (U' ⊗ Q) V) :=
  have ⟨Q, V, a, ρ, _⟩ := h.common (has_strict σ 0 (𝟙 U'))
  ⟨Q, V, a, ⟨ρ⟩⟩

theorem Has.has_tensorSubobject (h : Has σ w F X) (U') : Has σ w (tensorSubobject ι F U') (sectionsTensorRight X U') :=
  have ⟨Q, _, s, ⟨q⟩, h⟩ := h
  have ⟨Q', _, s', ⟨q'⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U'
  ⟨_, _, spec_tensor s s', ⟨q.prod q'⟩, Good.assoc.2 ((Good.assoc.1 (h.good_tensorSubobject ρ)).congr ((α_ _ _ _).symm ≪≫ whiskerRightIso (β_ Q U') Q' ≪≫ α_ _ _ _))⟩

theorem Good.has (h : Good σ V w F X) : Has σ w F X :=
  have ⟨a, _⟩ := h
  have ⟨_, _, s, ⟨q⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) V
  ⟨_, _, spec_tensor a.spec s, ⟨.prod (.self a.spec) q⟩, h.good_tensorSubobject ρ⟩

theorem Good.independent {X} (h : Good σ V w (Cat.tensorSubobject ι F Q) X) (s : Spectator (ι.obj Q)) :
    subobjectImage (ι.map (σ.T.obj w ◁ ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv))) (sectionsTensorRight X Q) = sectionsTensorRight X Q := by
  have h := h.good_tensorSubobject (.self s)
  have k := (Good.iso (α_ U Q Q ≪≫ whiskerLeftIso U (β_ Q Q) ≪≫ (α_ U Q Q).symm)).2 h
  have e : subobjectImage (ι.map ((α_ U Q Q).hom ≫ U ◁ (β_ Q Q).hom ≫ (α_ U Q Q).inv)) (Cat.tensorSubobject ι (Cat.tensorSubobject ι F Q) Q) = Cat.tensorSubobject ι (Cat.tensorSubobject ι F Q) Q := by
    rw [ι.map_comp, ι.map_comp, ← img_img, ← img_img, img_associator_cylinder_cylinder, img_cylinder_of_iso, ← img_associator_cylinder_cylinder, img_img, ← ι.map_comp]; simp
  exact (k.mono h e.le).antisymm (h.mono k e.ge)

/-- Construction for strict constants in terms of `Statement.Numbers`, `Statement.Rules`. -/
def _root_.GaussianFoundations.Cat.OnSums.sections (σ : OnSums ι A) : SectionSpaces ι A where
  T := σ.T
  increasing := σ.increasing
  rank_T := σ.rank_T
  Γ w _ F X := IsStrict ι X ∧ Has σ w F X
  exists_Γ := by
    rintro U' _ ⟨U, f, Y, s, r, b, rfl⟩
    obtain ⟨Q, V, q, ⟨ρ⟩, ⟨ρ'⟩⟩ := exists_common ι U U'
    obtain ⟨R, q', h⟩ := exists_good σ ρ ρ' (strict_beside Q s) (r.regAt ρ) (sat_rep ρ b)
    refine ⟨_, (spec_tensor q q').rank, fun w => ?_⟩
    obtain ⟨X, x, h⟩ := h w
    rw [← cylinder_img, ← Good.iso (α_ _ _ _), img_associator_cylinder_cylinder] at h
    exact ⟨_, ⟨strict_img _ x, h.has⟩, h.independent (spec_tensor q q')⟩
  strict h := h.1
  mono h k l := by
    obtain ⟨Q, V, h, k⟩ := h.2.common k.2
    have := h.good.mono k (by rw [← inf_eq_left, ← tensorSubobject_inf (bundle Q), inf_eq_left.2 l])
    rw [sectionsTensorRight, sectionsTensorRight, img_le_iff, preimg_subobjectImage] at this; exact le_of_cylinder_le h.spec this
  inf h k := have ⟨Q, V, ⟨s, q, a⟩, b⟩ := h.2.common k.2
    ⟨strict_inf h.1 k.1, Q, V, s, q, by rw [tensorSubobject_inf s.bundle, sectionsTensorRight_inf]; exact a.inf b⟩
  preimage {_ U _ _ _ _} f h := have ⟨Q, V, ⟨s, q, a⟩, ⟨ρ⟩⟩ := h.2.realise U
    ⟨strict_preimg (strict_whisker _ f) h.1, Q, V, s, q, ρ, by
      rw [cylinder_preimageSubobject ι s.bundle, sectionsTensorRight_preimg beside_whisker]; exact a.preimg (strict_beside Q f) ρ⟩
  product V h := ⟨strict_img _ (isStrict_cylinder V h.1), h.2.has_tensorSubobject V⟩
  constant := by
    rintro U _ w ⟨G, g, rfl⟩
    refine ⟨strict_img _ (isStrict_cylinder _ ⟨G, g, rfl⟩), ?_⟩
    convert has_strict σ w g using 1
    rw [cylinder_img, tensorSubobject_top, beside_map, img_img, img_top, img_top]
    exact image_eq (ι.map (β_ _ _).hom) (by simp only [← ι.map_comp, BraidedCategory.braiding_naturality_left])
  width l := fun ⟨x, Q, V, s, q, a⟩ => ⟨strict_preimg (strictMap _) x, Q, V, s, q, by rw [sectionsTensorRight_width]; exact a.width l⟩
  riemann_roch := fun ⟨_, _, _, s, _, a⟩ => by simpa only [rank_sectionsTensorRight s, h0_cylinder s] using a.riemann_roch
  generation {_ _ _ V _ _ _} l f h := by
    obtain ⟨Q, _, ⟨s, -, a⟩, ⟨ρ⟩⟩ := h.2.realise V
    have := a.generation l (strict_beside Q f) ρ
    rw [← cylinder_img, ← sectionsTensorRight_subobjectImage, ← sectionsTensorRight_width, rank_sectionsTensorRight s, rank_sectionsTensorRight s, h1_cylinder s, rank_cylinder, s.rank, one_mul] at this
    rwa [rank_modulo, inf_comm, ← subobjectImage_preimg, rank_img (ι.map _)]
  exactness f h k := by
    obtain ⟨Q, _, ⟨s, -, a⟩, b⟩ := h.2.common k.2
    rw [cylinder_img] at b
    have := a.exactness b (strict_beside Q f)
    rwa [rank_modulo, ← sectionsTensorRight_subobjectImage, ← sectionsTensorRight_inf, rank_sectionsTensorRight s, rank_sectionsTensorRight s, ← rank_modulo, ← tensorSubobject_bot ι Q, ← cylinder_preimageSubobject ι s.bundle, ← tensorSubobject_inf s.bundle,
      h1_cylinder s] at this

end GaussianFoundations.Cat.Sorts

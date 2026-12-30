-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.LimitCategory.FormalCokernelMaps

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits MonoidalCategory Bridge CoverKernelCategory Formal MonoidalPreadditive

/-- Conditions for tensor product with fields `cover`, `kernel`, `iso`. See `Cat.Build.flat`. -/
class Flat (T : Type) [SmallCategory T] [Preadditive T] [CoverKernelCategory T] [MonoidalCategory T] : Prop where
  cover (U : T) {E F : T} {c : E ⟶ F} : Cover c → Cover (U ◁ c)
  kernel (U : T) {E F : T} (f : E ⟶ F) : ∃ (K : T) (k : K ⟶ E), k ≫ f = 0 ∧ ∀ {S} (s : S ⟶ U ⊗ E), s ≫ U ◁ f = 0 → Within s (U ◁ k)
  iso {E F : T} (e : E ≅ F) : Cover e.hom

variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] [HasBinaryBiproducts T] [Nonempty T] [MonoidalCategory T] [SymmetricCategory T]
  [MonoidalPreadditive T] [Flat T] {E F R S P U : T} {M N M' N' Q : Formal T}

omit [HasBinaryBiproducts T] [Nonempty T] [MonoidalPreadditive T] in
theorem CoverKernelCategory.Cover.right {c : E ⟶ F} (h : Cover c) (U : T) : Cover (c ▷ U) := by
  simpa using cover_comp (Flat.iso (β_ E U)) (cover_comp (Flat.cover U h) (Flat.iso (β_ U F)))

omit [HasBinaryBiproducts T] [Nonempty T] [MonoidalPreadditive T] in
theorem CoverKernelCategory.Cover.tensor {c : E ⟶ F} {d : R ⟶ S} (h : Cover c) (k : Cover d) : Cover (c ⊗ₘ d) :=
  MonoidalCategory.tensorHom_def c d ▸ cover_comp (h.right _) (Flat.cover _ k)

omit [SymmetricCategory T] in
theorem flat {f : F ⟶ E} {r : R ⟶ E} {a b} (e : el (free.map (U ◁ f)) a = el (free.map (U ◁ r)) b) :
    ∃ (K : T) (k : K ⟶ F), Within (k ≫ f) r ∧ ∃ y, el (free.map (U ◁ k)) y = a := by
  obtain ⟨K, k, z, H⟩ := Flat.kernel U (biprod.fst ≫ f + biprod.snd ≫ r)
  obtain ⟨y, h⟩ := (exact_map_free (by rw [← whiskerLeft_comp, z, MonoidalPreadditive.whiskerLeft_zero]) H
    (el (free.map (U ◁ biprod.inl)) a - el (free.map (U ◁ biprod.inr)) b)).1
    (by simp only [map_sub, ← elementMap_comp₂, ← Functor.map_comp, ← whiskerLeft_comp]; simp [e])
  refine ⟨K, k ≫ biprod.fst, ⟨_, _, -k ≫ biprod.snd, cover_id _, by simpa [add_eq_zero_iff_eq_neg] using z⟩, y, ?_⟩
  rw [whiskerLeft_comp, Functor.map_comp, elementMap_comp₂, h]; simp only [map_sub, ← elementMap_comp₂, ← Functor.map_comp, ← whiskerLeft_comp]; simp

/-- `⟨biprod.fst ≫ M.r ▷ N.E + biprod.snd ≫ M.E ◁ N.r⟩`, as used in `Cat.Build.exists_tensorHom`, `Cat.Build.Lifts.mul`. -/
abbrev Formal.tensor (M N : Formal T) : Formal T := ⟨biprod.fst ≫ M.r ▷ N.E + biprod.snd ≫ M.E ◁ N.r⟩

omit [Nonempty T] [MonoidalPreadditive T] in
theorem Within.left {s : S ⟶ M.E} (h : Within s M.r) : Within (s ▷ N.E) (M.tensor N).r :=
  let ⟨_, c, u, h, e⟩ := h; ⟨_, _, u ▷ _ ≫ biprod.inl, h.right _, by simp [← comp_whiskerRight, e]⟩

omit [Nonempty T] [SymmetricCategory T] [MonoidalPreadditive T] in
theorem Within.right {s : S ⟶ N.E} (h : Within s N.r) : Within (M.E ◁ s) (M.tensor N).r :=
  let ⟨_, c, u, h, e⟩ := h; ⟨_, _, _ ◁ u ≫ biprod.inr, Flat.cover _ h, by simp [← whiskerLeft_comp, e]⟩

theorem exists_associator (M N Q : Formal T) : ∃ f : (M.tensor N).tensor Q ≅ M.tensor (N.tensor Q), Lifts f.hom (α_ _ _ _).hom := by
  refine exists_iso (M := (M.tensor N).tensor Q) (N := M.tensor (N.tensor Q)) (α_ _ _ _) ?_ ?_
  · conv => arg 1; simp only [Preadditive.add_comp, add_whiskerRight, comp_whiskerRight, Category.assoc, associator_naturality_left,
      associator_naturality_middle, associator_naturality_right]
    exact .add (.pre (.add (Within.refl.left (N := N.tensor Q)).pre.pre (Within.refl.left.right (N := N.tensor Q)).pre.pre))
      (Within.refl.right.right (N := N.tensor Q)).pre.pre
  · conv => arg 1; simp only [Preadditive.add_comp, whiskerLeft_add, whiskerLeft_comp, Category.assoc, associator_inv_naturality_left,
      associator_inv_naturality_middle, associator_inv_naturality_right]
    exact .add (Within.refl.left.left (M := M.tensor N)).pre.pre
      (.pre (.add (Within.refl.right.left (M := M.tensor N)).pre.pre (Within.refl.right (M := M.tensor N)).pre.pre))

omit [MonoidalPreadditive T] in
theorem exists_braiding (M N : Formal T) : ∃ f : M.tensor N ≅ N.tensor M, Lifts f.hom (β_ _ _).hom := by
  have h (M N : Formal T) : Within ((M.tensor N).r ≫ (β_ _ _).hom) (N.tensor M).r := by
    conv => arg 1; simp
    exact .add Within.refl.right.pre.pre Within.refl.left.pre.pre
  exact exists_iso (M := M.tensor N) (N := N.tensor M) _ (h M N) (SymmetricCategory.braiding_swap_eq_inv_braiding M.E N.E ▸ h N M)

omit [SymmetricCategory T] in
theorem exists_leftUnitor (M : Formal T) : ∃ f : (free.obj (𝟙_ T)).tensor M ≅ M, Lifts f.hom (λ_ M.E).hom :=
  exists_iso (M := .tensor ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩ M) (λ_ _) (by (conv => arg 1; simp); exact Within.refl.pre.pre)
    (by rw [leftUnitor_inv_naturality]; exact (Within.refl.right (M := ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩)).pre)

theorem exists_rightUnitor (M : Formal T) : ∃ f : M.tensor (free.obj (𝟙_ T)) ≅ M, Lifts f.hom (ρ_ M.E).hom :=
  exists_iso (M := M.tensor ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩) (ρ_ _) (by (conv => arg 1; simp); exact Within.refl.pre.pre)
    (by rw [rightUnitor_inv_naturality]; exact (Within.refl.left (N := ⟨(0 : 𝟙_ T ⟶ 𝟙_ T)⟩)).pre)

omit [SymmetricCategory T] [Flat T] in
theorem exists_product (E F : T) : ∃ f : (free.obj E).tensor (free.obj F) ≅ free.obj (E ⊗ F), Lifts f.hom (𝟙 (E ⊗ F)) :=
  exists_iso (M := .tensor ⟨(0 : E ⟶ E)⟩ ⟨(0 : F ⟶ F)⟩) (N := ⟨0⟩) (.refl _) (by simp [Within.zero]) (by simp [Within.zero])

theorem exists_whisker (M : Formal T) (g : N ⟶ N') : ∃ h : M.tensor N ⟶ M.tensor N', ∀ {S P : T} (c : S ⟶ _) {d : P ⟶ _} {v},
    Takes g d v → Takes h (c ⊗ₘ d) (c ⊗ₘ v) := by
  obtain ⟨P, d, v, e, k⟩ := exists_takes g
  have epi U := (Flat.cover U e).epi
  obtain ⟨h, H⟩ := exists_desc (free.map (M.E ◁ d) ≫ (M.tensor N).gen) (free.map (M.E ◁ v) ≫ (M.tensor N').gen) fun x z => by
    obtain ⟨b, z⟩ := (exact_gen _ _).1 ((elementMap_comp₂ ..).symm.trans z)
    obtain ⟨a, l⟩ := elements_surjective_of_epi (free.map (M.R ◁ d)) (el (free.map biprod.fst) b)
    have ex {F} (d : P ⟶ F) := congrArg (fun f => el (free.map f) a) (whisker_exchange M.r d).symm
    simp only [Functor.map_comp, elementMap_comp₂] at ex
    obtain ⟨K, t, w, y, m⟩ := flat (f := d) (r := N.r) (a := x - el (free.map (M.r ▷ P)) a) (b := el (free.map biprod.snd) b) (by simp [← z, ex, l])
    have u := congrArg (el · y) (within_iff.1 (((k.pre t).within w).right (M := M)))
    have u' := congrArg (el · (el (free.map (M.R ◁ v)) a)) (within_iff.1 (Within.left (M := M) (N := N') .refl))
    simp only [elementMap_comp₂, elementMap_zero] at u'
    simpa [m, ex, u'] using u
  refine ⟨h, fun c d' v' k' => ?_⟩
  obtain ⟨_, s, t, e, l⟩ := cover_pull d' e
  have w : Within (s ≫ v' - t ≫ v) N'.r := within_iff.2 (by
    rw [Functor.map_sub, Preadditive.sub_comp, ← (k.pre t : _ = _), ← (k'.pre s : _ = _), l, sub_self])
  have w := within_iff.1 (w.right (M := M))
  simp only [MonoidalCategory.tensorHom_def]
  refine Takes.pre ((Flat.cover M.E e).epi.1 _ _ ?_) _
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← whiskerLeft_comp, ← whiskerLeft_comp, l, ← sub_add_cancel (s ≫ v') (t ≫ v),
    whiskerLeft_add, Functor.map_add, Preadditive.add_comp, w]
  simp [← H]

theorem exists_tensorHom (f : M ⟶ M') (g : N ⟶ N') : ∃ h : M.tensor N ⟶ M'.tensor N', ∀ {S P : T} {c : S ⟶ _} {d : P ⟶ _} {u v},
    Takes f c u → Takes g d v → Takes h (c ⊗ₘ d) (u ⊗ₘ v) := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨a', ha'⟩, b', hb'⟩ := (⟨exists_whisker M g, exists_braiding M N', exists_whisker N' f, exists_braiding N' M'⟩ : _ ∧ _ ∧ _ ∧ _)
  exact ⟨a ≫ b.hom ≫ a' ≫ b'.hom, fun h k => (ha _ k).comp ((hb.takes (BraidedCategory.braiding_naturality ..)).comp
    (((ha' _ h).pre _).comp (hb'.takes (by simp))))⟩

instance : MonoidalCategoryStruct (Formal T) where
  tensorObj := Formal.tensor
  tensorHom f g := (exists_tensorHom f g).choose
  whiskerLeft M _ _ g := (exists_tensorHom (𝟙 M) g).choose
  whiskerRight f N := (exists_tensorHom f (𝟙 N)).choose
  tensorUnit := free.obj (𝟙_ T)
  associator M N Q := (exists_associator M N Q).choose
  leftUnitor M := (exists_leftUnitor M).choose
  rightUnitor M := (exists_rightUnitor M).choose

variable {f : M ⟶ M'} {g : N ⟶ N'}

theorem Takes.tensor {c : S ⟶ _} {d : P ⟶ _} {u v} (h : Takes f c u) (k : Takes g d v) : Takes (f ⊗ₘ g) (c ⊗ₘ d) (u ⊗ₘ v) :=
  (exists_tensorHom f g).choose_spec h k

theorem Takes.left {d : P ⟶ _} {v} (M : Formal T) (k : Takes g d v) : Takes (M ◁ g) (M.E ◁ d) (M.E ◁ v) := by
  rw [← id_tensorHom M.E, ← id_tensorHom M.E]; exact Takes.id.tensor k

namespace Lifts

theorem tensor {u v} (h : Lifts f u) (k : Lifts g v) : Lifts (f ⊗ₘ g) (u ⊗ₘ v) :=
  Eq.trans (by rw [id_tensorHom_id, free.map_id]; exact (Category.id_comp _).symm) ((h.takes (Category.id_comp _)).tensor (k.takes (Category.id_comp _)))

theorem left {v} (k : Lifts g v) : Lifts (M ◁ g) (M.E ◁ v) := id_tensorHom M.E v ▸ tensor .id k
theorem right {u} (h : Lifts f u) : Lifts (f ▷ N) (u ▷ N.E) := tensorHom_id u N.E ▸ h.tensor .id
theorem assoc : Lifts (α_ M N Q).hom (α_ M.E N.E Q.E).hom := (exists_associator ..).choose_spec
theorem lunit : Lifts (λ_ M).hom (λ_ M.E).hom := (exists_leftUnitor _).choose_spec
theorem lifts_rightUnitor : Lifts (ρ_ M).hom (ρ_ M.E).hom := (exists_rightUnitor _).choose_spec

end Lifts

omit [MonoidalCategory T] [SymmetricCategory T] [MonoidalPreadditive T] [Flat T] in
omit [HasBinaryBiproducts T] [Nonempty T] in
theorem Takes.natural {c : S ⟶ _} {d : P ⟶ _} {u v a a' b b' t} (e : Cover c) (h : Takes f c u) (k : Takes g d v) (ha : Lifts a a') (hb : Lifts b b')
    (l : c ≫ a' = t ≫ d) (m : u ≫ b' = t ≫ v) : f ≫ b = a ≫ g := (h.comp (hb.takes m)).ext e ((ha.takes l).comp (k.pre t))

instance : MonoidalCategory (Formal T) := .ofTensorHom
  (id_tensorHom_id := fun _ _ => (Lifts.tensor .id .id).ext .id (id_tensorHom_id ..))
  (id_tensorHom := fun _ _ _ _ => rfl) (tensorHom_id := fun _ _ => rfl)
  (tensorHom_comp_tensorHom := fun f f' g g' => by
    obtain ⟨⟨_, _, _, _, e, h, k⟩, _, _, _, _, e', h', k'⟩ := And.intro (exists_takes₂ f g) (exists_takes₂ f' g')
    exact ((h.tensor h').comp (k.tensor k')).ext (e.tensor e') ((h.comp k).tensor (h'.comp k')))
  (associator_naturality := fun f g h => by
    obtain ⟨⟨_, _, _, a, f⟩, ⟨_, _, _, b, g⟩, _, _, _, c, h⟩ := And.intro (exists_takes f) (And.intro (exists_takes g) (exists_takes h))
    exact ((f.tensor g).tensor h).natural ((a.tensor b).tensor c) (f.tensor (g.tensor h)) .assoc .assoc (associator_naturality ..) (associator_naturality ..))
  (leftUnitor_naturality := fun f => by
    obtain ⟨_, _, _, a, f⟩ := exists_takes f
    exact (f.left (𝟙_ _)).natural (Flat.cover _ a) f .lunit .lunit (leftUnitor_naturality _) (leftUnitor_naturality _))
  (rightUnitor_naturality := fun f => by
    obtain ⟨_, _, _, a, f⟩ := exists_takes f
    have e {E F : T} (c : E ⟶ F) : (c ⊗ₘ 𝟙 _) ≫ (ρ_ F).hom = (ρ_ E).hom ≫ c := by simp
    exact (f.tensor (.id (M := 𝟙_ _))).natural (a.tensor (cover_id _)) f .lifts_rightUnitor .lifts_rightUnitor (e _) (e _))
  (pentagon := fun _ _ _ _ => (Lifts.assoc.right.comp (.comp .assoc (.left .assoc))).ext (.comp .assoc .assoc) (pentagon ..))
  (triangle := fun _ _ => (Lifts.assoc.comp (.left .lunit)).ext (.right .lifts_rightUnitor) (triangle ..))

theorem Lifts.swap : Lifts (M := M ⊗ N) (N := N ⊗ M) (exists_braiding M N).choose.hom (β_ M.E N.E).hom := (exists_braiding M N).choose_spec

omit [HasBinaryBiproducts T] [Nonempty T] [MonoidalCategory T] [SymmetricCategory T] [MonoidalPreadditive T] [Flat T] in
theorem Lifts.inv {f : M ≅ N} {e : M.E ≅ N.E} (h : Lifts f.hom e.hom) : Lifts f.inv e.inv := by
  rw [Lifts, Iso.comp_inv_eq, Category.assoc, (h : _ = _)]; simp

instance : SymmetricCategory (Formal T) :=
  have h {M M' N N' : Formal T} (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g) ≫ (exists_braiding M' N').choose.hom = (exists_braiding M N).choose.hom ≫ (g ⊗ₘ f) := by
    obtain ⟨⟨_, _, _, a, f⟩, _, _, _, b, g⟩ := And.intro (exists_takes f) (exists_takes g)
    exact (f.tensor g).natural (a.tensor b) (g.tensor f) .swap .swap (BraidedCategory.braiding_naturality ..) (BraidedCategory.braiding_naturality ..)
  { braiding M N := (exists_braiding M N).choose
    braiding_naturality_right _ _ _ := h _
    braiding_naturality_left f _ := h f _
    hexagon_forward _ _ _ := (Lifts.assoc.comp (.comp .swap .assoc)).ext (.comp (.right .swap) (.comp .assoc (.left .swap))) (BraidedCategory.hexagon_forward ..)
    hexagon_reverse _ _ _ := (Lifts.assoc.inv.comp (.comp .swap (.inv .assoc))).ext (.comp (.left .swap) (.comp (.inv .assoc) (.right .swap)))
      (BraidedCategory.hexagon_reverse ..)
    symmetry _ _ := (Lifts.swap.comp .swap).ext .id (SymmetricCategory.symmetry ..) }

theorem Lifts.mul : Lifts (M := free.obj E ⊗ free.obj F) (exists_product E F).choose.hom (𝟙 (E ⊗ F)) := (exists_product E F).choose_spec

instance : (free (T := T)).Braided where
  toMonoidal := Functor.CoreMonoidal.toMonoidal
    { εIso := .refl _
      μIso E F := (exists_product E F).choose
      μIso_hom_natural_left f E := ((Lifts.map f).right.comp .mul).ext (.comp .mul (.map _)) (show f ▷ E ≫ 𝟙 _ = 𝟙 _ ≫ f ▷ E by simp)
      μIso_hom_natural_right E f := ((Lifts.map f).left.comp .mul).ext (.comp .mul (.map _)) (show E ◁ f ≫ 𝟙 _ = 𝟙 _ ≫ E ◁ f by simp)
      associativity E F G := (Lifts.mul.right.comp (.comp .mul (.map _))).ext (.comp .assoc (.comp (.left .mul) .mul))
        (show 𝟙 (E ⊗ F) ▷ G ≫ 𝟙 _ ≫ (α_ E F G).hom = (α_ E F G).hom ≫ E ◁ 𝟙 _ ≫ 𝟙 _ by simp)
      left_unitality E := Lifts.lunit.ext (.comp (.right .id) (.comp .mul (.map _))) (show (λ_ E).hom = 𝟙 (𝟙_ T) ▷ E ≫ 𝟙 _ ≫ (λ_ E).hom by simp)
      right_unitality E := Lifts.lifts_rightUnitor.ext (.comp (.left .id) (.comp .mul (.map _))) (show (ρ_ E).hom = E ◁ 𝟙 (𝟙_ T) ≫ 𝟙 _ ≫ (ρ_ E).hom by simp) }
  braided E F := (Lifts.mul.comp (.map _)).ext (.comp .swap .mul) (show 𝟙 _ ≫ (β_ E F).hom = (β_ E F).hom ≫ 𝟙 _ by simp)

instance : (tensorLeft M).PreservesZeroMorphisms := ⟨fun N N' =>
  (Lifts.left (v := 0) (by simp [Lifts])).ext (u' := 0) (by simp [Lifts]) MonoidalPreadditive.whiskerLeft_zero⟩

instance right_exact : PreservesFiniteColimits (tensorLeft M) := by
  suffices ∀ {N N'} (f : N ⟶ N'), PreservesColimit (parallelPair f 0) (tensorLeft M) from Functor.preservesFiniteColimits_of_preservesCokernels _
  intro N N' f
  obtain ⟨P, c, u, e, h⟩ := exists_takes f
  let r := biprod.fst ≫ N'.r + biprod.snd ≫ u
  have w : Within u r := ⟨_, _, biprod.inr, cover_id _, by simp [r]⟩
  obtain ⟨g, k⟩ := exists_gen_desc (M := N') (gen ⟨r⟩) ((within_iff (M := ⟨r⟩)).1 ⟨_, _, biprod.inl, cover_id _, by simp [r]⟩)
  have k : Lifts g (𝟙 _) := by simpa [Lifts]
  obtain ⟨z, ⟨l⟩⟩ := h.isCokernel e k w (by simp +contextual [r])
  obtain ⟨_, ⟨l'⟩⟩ := Takes.isCokernel (N := M.tensor N') (r := (M.tensor ⟨r⟩).r) (g := M ◁ g) (Flat.cover _ e) (h.left M)
    (whiskerLeft_id M.E N'.E ▸ k.left) (w.right (N := ⟨r⟩)) fun x a b => by
      have a₁ := free.map biprod.inl ≫= a
      have a₂ := free.map biprod.inr ≫= a
      simp only [← Functor.map_comp_assoc, Preadditive.comp_add, biprod.inl_fst_assoc, biprod.inl_snd_assoc, biprod.inr_fst_assoc,
        biprod.inr_snd_assoc, zero_comp, comp_zero, add_zero, zero_add] at a₁ a₂
      simp [r, a₁, a₂, b]
  exact preservesColimit_of_preserves_colimit_cocone l ((isColimitMapCoconeCoforkEquiv' _ z).symm l')

instance : PreservesFiniteLimits (tensorLeft (free.obj U)) := by
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts (tensorLeft (free.obj U))
  have := (tensorLeft (free.obj U)).additive_of_preservesBinaryBiproducts
  suffices (tensorLeft (free.obj U)).PreservesMonomorphisms from
    have := (tensorLeft (free.obj U)).preservesHomology_of_preservesMonos_and_cokernels; Functor.preservesFiniteLimits_of_preservesHomology _
  refine ⟨fun {N N'} g _ => ?_⟩
  obtain ⟨P, d, v, e, k⟩ := exists_takes g
  suffices ∀ h : Formal.tensor ⟨(0 : U ⟶ U)⟩ N ⟶ .tensor ⟨(0 : U ⟶ U)⟩ N', Takes h (U ◁ d) (U ◁ v) → Mono h from this _ (k.left (free.obj U))
  refine fun h l => mono_iff.2 ((injective_iff_map_eq_zero _).2 fun x z => ?_)
  obtain ⟨x, rfl⟩ := have := (Flat.cover U e).epi; elements_surjective_of_epi (free.map (U ◁ d) ≫ (Formal.tensor ⟨(0 : U ⟶ U)⟩ N).gen) x
  rw [← elementMap_comp₂, Category.assoc, (l : _ = _), elementMap_comp₂] at z
  obtain ⟨b, z⟩ := (exact_gen _ _).1 z
  obtain ⟨K, t, w, y, rfl⟩ := flat (f := v) (r := N'.r) (a := x) (b := el (free.map biprod.snd) b) (by simp [← z])
  have w : Within (t ≫ d) N.r := within_iff.2 (zero_of_comp_mono g (by rw [Category.assoc]; exact Eq.trans (k.pre t) (within_iff.1 w)))
  simpa using congrArg (el · y) (within_iff.1 (w.right (M := ⟨(0 : U ⟶ U)⟩)))

end GaussianFoundations.Cat.Build

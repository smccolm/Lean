-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.StrictConstants.Regular

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Statement Bridge
open scoped NNReal
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {T U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} (σ : OnSums ι A) {f : ι.obj U ⟶ ι.obj U'} {κ ν : Type} [Finite κ] [Finite ν] {w w' : ℝ≥0}

/-- `subobjectImage (ι.map (α_ T U Q).hom) (tensorSubobject ι X Q)`, as used in `Cat.Sorts.subobjectImage_sectionsTensorRight`, `Cat.Sorts.sectionsTensorRight_sectionsTensorRight`. -/
def sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) (Q : S) : Subobject (ι.obj (T ⊗ U ⊗ Q)) := subobjectImage (ι.map (α_ T U Q).hom) (tensorSubobject ι X Q)

omit [SymmetricCategory S] [Sorted ι] in
theorem sectionsTensorRight_sectionsTensorRight (X : Subobject (ι.obj (T ⊗ U))) (Q R) : subobjectImage (ι.map (T ◁ (α_ U Q R).hom)) (sectionsTensorRight (sectionsTensorRight X Q) R) = sectionsTensorRight X (Q ⊗ R) := by
  simp only [sectionsTensorRight, ← img_associator_cylinder_cylinder, cylinder_img, beside_map, img_img, ← ι.map_comp, Category.assoc, pentagon]

omit [SymmetricCategory S] [Sorted ι] in
theorem subobjectImage_sectionsTensorRight (e : Q ≅ Q') (X : Subobject (ι.obj (T ⊗ U))) : subobjectImage (ι.map (T ◁ U ◁ e.hom)) (sectionsTensorRight X Q) = sectionsTensorRight X Q' := by
  simp only [sectionsTensorRight, ← img_cylinder_of_iso ι e, img_img, ← ι.map_comp, associator_naturality_right]

instance mono_width (h : w ⟶ w') (U) : Mono (ι.map (σ.T.map h ▷ U)) := by
  have := σ.increasing h
  have := Rules.left_exact (bundle (ι := ι) U)
  have := preservesFiniteLimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight (ι.obj U))
  have : Mono (ι.map (σ.T.map h) ▷ ι.obj U) := (tensorRight _).map_mono _
  rw [← beside_map, beside]; infer_instance

/-- Construction for single factor sections used in `Cat.Sorts.Good.out`, `Cat.Sorts.holds_top`. -/
def Holds (w) (n : κ → (ι.obj U ⟶ ι.obj V)) (F X) := σ.Γ w (rep n F) (rep (fun i => whisker ι _ (n i)) X)

/-- `∃ ρ : Realisation ι U V, Holds σ w ρ.n F X`, as used in `Cat.Sorts.Good.out`, `Cat.Sorts.Good.iso`. -/
def Good (V w) (F : Subobject (ι.obj U)) (X) := ∃ ρ : Realisation ι U V, Holds σ w ρ.n F X

omit [SymmetricCategory S] [Sorted ι] in
theorem holds_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) (w) : Holds σ w (graph ρ f ρ') ⊤ ⊤ := by
  obtain ⟨G, g, e, e'⟩ := exists_graph ρ ρ' s
  rw [Holds, rep_top, rep_top, e, e']; exact σ.constant w g ρ.spec

omit [SymmetricCategory S] [Sorted ι] in
omit [SymmetricCategory D] [Rules D] in
theorem holds_strict (ρ : Realisation ι U V) (g : Q ⟶ U) (w) : Holds σ w ρ.n (subobjectImage (ι.map g) ⊤) (subobjectImage (ι.map (_ ◁ g)) ⊤) := by
  simpa only [Holds, rep_img, rep_top, sim, whisker_map, whiskerLeft_comp, ι.map_comp] using σ.constant w (g ≫ ρ.m ·) ρ.spec

omit [SymmetricCategory S] [Sorted ι] in
omit [SymmetricCategory D] [Rules D] in
theorem holds_top (ρ : Realisation ι U V) (w) : Holds σ w ρ.n ⊤ ⊤ := by simpa using holds_strict σ ρ (𝟙 U) w

omit [SymmetricCategory S] in
theorem push_width (ρ : Realisation ι U V) (h : w ⟶ w') (X) :
    push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) (preimg (ι.map (σ.T.map h ▷ U)) X)) =
      rep (fun i => whisker ι _ (ρ.n i)) X ⊓ push (ι.map (σ.T.map h ▷ V)) ⊤ := by
  have k Y : push (ι.map (σ.T.map h ▷ V)) (rep (fun i => whisker ι _ (ρ.n i)) Y) = rep (fun i => whisker ι _ (ρ.n i)) (subobjectImage (ι.map (σ.T.map h ▷ U)) Y) := by
    simp only [push_rep, rep_img, Realisation.n, whisker_map, ← ι.map_comp, whisker_exchange]
  obtain ⟨Y, y, e⟩ := σ.width h (holds_top σ ρ w')
  obtain rfl := (σ.mono y (holds_top σ ρ w) le_rfl).antisymm (σ.mono (holds_top σ ρ w) y le_rfl)
  rw [k, subobjectImage_preimg, rep_inf (inj_whisker ρ.inj _), ← k, e, inf_right_comm, ← rep_inf (inj_whisker ρ.inj _), top_inf_eq]

variable {σ} {F G : Subobject (ι.obj U)} {X Y : Subobject (ι.obj (σ.T.obj w ⊗ U))}

omit [SymmetricCategory S] in
theorem Holds.preimg {m : κ → (ι.obj U' ⟶ ι.obj V)} {n : ν → _} {F X} (h : Holds σ w m F X) (i : Injective (ev m)) (t : Holds σ w n ⊤ ⊤) (e : κ → ν)
    (k : ∀ i, n (e i) = f ≫ m i) : Holds σ w n (preimg f F) (preimg (whisker ι _ f) X) := by
  rw [Holds, rep_top, rep_top] at t
  rw [Holds, rep_preimg i e k, rep_preimg (inj_whisker i _) e fun i => by rw [k, whisker_comp]]; exact σ.inf t (σ.comap _ h)

omit [SymmetricCategory S] in
theorem Holds.graph {ρ : Realisation ι U V} (h : Holds σ w ρ.n F X) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) : Holds σ w (graph ρ f ρ') F X := by
  simpa [whisker] using h.preimg (f := 𝟙 _) ρ.inj (holds_graph σ ρ ρ' s w) .inl (by simp)

omit [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] in
theorem map_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) : (rep (graph ρ f ρ') F).map (.pull .inr) = rep ρ'.n (subobjectImage f F) := by
  rw [rep_map, rep_img]; rfl

omit [SymmetricCategory D] [Rules D] [SymmetricCategory S] [Sorted ι] in
theorem map_graph₂ (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (X) :
    (rep (fun i => whisker ι T (graph ρ f ρ' i)) X).map (.pull .inr) = rep (fun i => whisker ι T (ρ'.n i)) (subobjectImage (whisker ι T f) X) := by
  simp only [rep_map, rep_img, ← whisker_comp]; rfl

namespace Good

omit [SymmetricCategory S] in
theorem preimg {F X} (h : Good σ V w F X) (s : IsStrictMap ι f) (ρ : Realisation ι U V) :
    Holds σ w ρ.n (preimg f F) (preimg (whisker ι _ f) X) := by
  obtain ⟨ρ', h⟩ := h
  have := σ.map (.pull .inl) (h.preimg (f := f) ρ'.inj (holds_graph σ ρ ρ' s w) .inr fun _ => rfl) <| le_bot_iff.1 fun x m => by
    obtain ⟨a, -, rfl⟩ := mem_rep.1 m.1
    obtain rfl : a = 0 := ρ.inj (by simpa [funext_iff] using (Lin.Sub.mem_inf.1 m).2)
    simp
  rwa [rep_map, rep_map] at this

omit [SymmetricCategory S] in
theorem out (h : Good σ V w F X) (ρ : Realisation ι U V) : Holds σ w ρ.n F X := by simpa [whisker] using h.preimg (strictMap (𝟙 U)) ρ

omit [SymmetricCategory S] in
theorem iso (e : U ≅ U') : Good σ V w (subobjectImage (ι.map e.hom) F) (subobjectImage (ι.map (_ ◁ e.hom)) X) ↔ Good σ V w F X := by
  refine ⟨fun h => h.elim fun ρ _ => ⟨ρ.pull e, ?_⟩, fun h => h.elim fun ρ _ => ⟨ρ.pull e.symm, ?_⟩⟩
  · simpa only [whisker_map, preimg_subobjectImage] using h.preimg (strictMap e.hom) (ρ.pull e)
  · convert h.preimg (strictMap e.inv) (ρ.pull e.symm)
    exacts [img_iso (ι.mapIso e) F, (img_iso (ι.mapIso (whiskerLeftIso _ e)) X).trans (by rw [whisker_map]; rfl)]

omit [SymmetricCategory S] in
theorem assoc : Good σ V w (tensorSubobject ι (tensorSubobject ι F Q) Q') (sectionsTensorRight (sectionsTensorRight X Q) Q') ↔ Good σ V w (tensorSubobject ι F (Q ⊗ Q')) (sectionsTensorRight X (Q ⊗ Q')) := by
  rw [← img_associator_cylinder_cylinder, ← sectionsTensorRight_sectionsTensorRight, iso]

omit [SymmetricCategory S] in
theorem congr (h : Good σ V w (tensorSubobject ι F Q) (sectionsTensorRight X Q)) (e : Q ≅ Q') : Good σ V w (tensorSubobject ι F Q') (sectionsTensorRight X Q') := by
  rw [← img_cylinder_of_iso ι e, ← subobjectImage_sectionsTensorRight e]; exact (iso (whiskerLeftIso U e)).2 h

omit [SymmetricCategory S] in
theorem frame (h : Good σ V w F X) (e : V ≅ V') : Good σ V' w F X := h.elim fun ρ h => ⟨ρ.frame e, by
  have := σ.iso e h
  simp only [push_rep, ← whisker_map, ← whisker_comp, ← ι.map_comp] at this; exact this⟩

theorem good_tensorSubobject (h : Good σ V w F X) (ρ' : Realisation ι Q V') : Good σ (V ⊗ V') w (tensorSubobject ι F Q) (sectionsTensorRight X Q) := h.elim fun ρ h => ⟨ρ.prod ρ', by
  have := σ.product ρ'.m ρ'.spec h
  simpa only [Holds, Realisation.n, whisker_map, ← rep_tensor_cylinder, push_rep, sectionsTensorRight, rep_img, ← ι.map_comp, ← id_tensorHom, associator_naturality] using this⟩

omit [SymmetricCategory S] in
theorem inf (h : Good σ V w F X) (k : Good σ V w G Y) : Good σ V w (F ⊓ G) (X ⊓ Y) :=
  h.imp fun ρ h => by rw [Holds, rep_inf ρ.inj, rep_inf (inj_whisker ρ.inj _)]; exact σ.inf h (k.out ρ)

omit [SymmetricCategory S] in
theorem mono (h : Good σ V w F X) (k : Good σ V w G Y) (l : F ≤ G) : X ≤ Y := h.elim fun ρ h => le_iff_elems.2 fun a m =>
  have ⟨_, b, e⟩ := mem_rep.1 (σ.mono h (k.out ρ) (by rw [← inf_eq_left, ← rep_inf ρ.inj, inf_eq_left.2 l]) (mem_rep.2 ⟨a, m, rfl⟩))
  inj_whisker ρ.inj _ e ▸ b

omit [SymmetricCategory S] in
theorem width {X} (h : Good σ V w' F X) (l : w ⟶ w') : Good σ V w F (Cat.preimg (ι.map (σ.T.map l ▷ U)) X) := h.imp fun ρ h => by
  obtain ⟨Y, y, e⟩ := σ.width l h
  rw [← push_width] at e
  obtain rfl : Y = rep _ _ := SetLike.coe_injective ((el_injective₂ (ι.map (σ.T.map l ▷ V))).comp_left.image_injective (congrArg SetLike.coe e))
  exact y

omit [SymmetricCategory S] in
theorem riemann_roch (h : Good σ V w F X) : rank (X : D) = h₀ (F : D) w :=
  h.elim fun ρ h => by rw [← σ.riemann_roch h (isQuot_rep ρ.inj F), rank_rep_of_injective (inj_whisker ρ.inj _)]

omit [SymmetricCategory S] in
theorem generation {X} (h : Good σ V w' F X) (l : w ⟶ w') (s : IsStrictMap ι f) (ρ' : Realisation ι U' V) :
    ((w' : ℝ) - w) * rank (subobjectImage f F : D) - (rank (subobjectImage (whisker ι _ f) X : D) -
      rank (Cat.preimg (ι.map (σ.T.map l ▷ U')) (subobjectImage (whisker ι _ f) X) : D)) ∈ Set.Icc 0 (h₁ (F : D) w) := by
  obtain ⟨ρ, h⟩ := h
  have := σ.generation (.pull .inr) l (h.graph ρ' s) (isQuot_rep (inj_elim ρ.inj _) F)
  rwa [map_graph, map_graph₂, ← push_width, push_rep, rank_rep_of_injective ρ'.inj, rank_rep_of_injective (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_comp (inj_whisker ρ'.inj _) _)] at this

omit [SymmetricCategory S] in
theorem exactness {Y} (h : Good σ V w F X) (k : Good σ V w (subobjectImage f F) Y) (s : IsStrictMap ι f) :
    rank (modulo Y (subobjectImage (whisker ι _ f) X)) ≤ h₁ ((F ⊓ Cat.preimg f ⊥ : Subobject _) : D) w := by
  obtain ⟨⟨ρ, h⟩, ρ', k⟩ := And.intro h k
  have q := isQuot_rep (m := graph ρ f ρ') (inj_elim ρ.inj _) (F ⊓ Cat.preimg f ⊥)
  rw [rep_inf (inj_elim ρ.inj _), rep_graph_preimg, rep_bot, ← inf_assoc, inf_of_le_left (b := im _) rep_le] at q
  rw [Holds, ← map_graph ρ] at k
  have := σ.exactness (h.graph ρ' s) k q
  rwa [map_graph₂, ← rep_inf (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_whisker ρ'.inj _), rank_rep_of_injective (inj_whisker ρ'.inj _), ← rank_modulo] at this

end Good

variable (σ) in
theorem exists_good {Y : Subobject (ι.obj U)} (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (s : IsStrictMap ι f) (r : RegAt V σ Y)
    (b : Sat (rep ρ.n Y) ⊤) : ∃ Q, Spectator (ι.obj Q) ∧ ∀ w, ∃ X, IsStrict ι X ∧ Good σ (V ⊗ Q) w (tensorSubobject ι (subobjectImage f Y) Q) X := by
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have k := rep_graph (f := f) ρ ρ' Y
  have q : IsQuot (auxiliaryTransform Y) (auxiliaryTransform ⊤) (cokernel Y.arrow) := by simpa using isQuot_ofSubobject_cokernel Y
  have i : Injective (ev (graph ρ f ρ')) := inj_elim ρ.inj _
  rw [e] at k
  obtain ⟨Q, sp, h⟩ := σ.exists_Γ (Y := rep (graph ρ f ρ') Y) (.pull .inr) ρ.spec (k ▸ Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (r.out ρ))) <|
    ((q.along i).bundle_iff.1 ((q.along ρ.inj).bundle_iff.2 (b.mono (q.along ρ.inj).le le_top))).trans <| sat_top_of_dgr_eq_zero ρ.spec.const <| by
      rw [← rep, rep_top, size_im _ i, (constant_iff.1 (Sorted.const _)).2.1]
  refine ⟨Q, sp, fun w => ?_⟩
  obtain ⟨X, h⟩ := h w
  rw [map_graph, ← rep_tensor_id_cylinder] at h
  let a := ρ'.prod (.self sp)
  have l := σ.mono h (holds_top σ a w) (rep_le.trans rep_top.ge)
  obtain ⟨_, m, rfl⟩ := σ.strict h
  obtain ⟨X, x, e⟩ := Sorted.pull (ι := ι) (fun i => σ.T.obj w ◁ a.m i) m
  refine ⟨X, x, a, ?_⟩
  simp only [Holds, Realisation.n, whisker_map] at l ⊢
  convert h
  ext y; rw [mem_rep]
  exact ⟨by rintro ⟨b, m, rfl⟩; exact (e b).1 m, fun m => by obtain ⟨b, -, rfl⟩ := mem_rep.1 (l m); exact ⟨b, (e b).2 m, rfl⟩⟩

end GaussianFoundations.Cat.Sorts

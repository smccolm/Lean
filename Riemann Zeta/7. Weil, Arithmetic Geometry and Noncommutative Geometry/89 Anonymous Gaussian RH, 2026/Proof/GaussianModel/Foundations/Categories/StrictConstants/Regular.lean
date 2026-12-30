-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.StrictConstants.Realisation

noncomputable section
namespace GaussianFoundations.Cat.Sorts
open CategoryTheory Limits MonoidalCategory Function Filter Statement Bridge
variable {S D : Type} [SmallCategory D] [Abelian D] [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Statement.Rules D]
  [SmallCategory S] [MonoidalCategory S] [SymmetricCategory S] {ι : S ⥤ D} [ι.Monoidal] [Sorted ι] {U U' V V' Q Q' W : S} {Z : Flow}
  {A : Z → Subobject (ι.obj W)} {σ : OnSums ι A} {Y : Subobject (ι.obj U)} {f : ι.obj U ⟶ ι.obj U'}

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] in
@[simp] theorem preimg_id {E : D} (X : Subobject E) : preimg (𝟙 E) X = X := ext_elems (by simp)

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem rep_graph (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (Y) : rep (graph ρ f ρ') Y = im (graph ρ f ρ') ⊓ (rep ρ.n Y).comap (.pull .inl) := by
  simpa using rep_preimg ρ.inj (n := graph ρ f ρ') (f := 𝟙 _) .inl (by simp) Y

omit [MonoidalCategory D] [SymmetricCategory D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem rep_graph_preimg (ρ : Realisation ι U V) (ρ' : Realisation ι U' V) (Y) :
    rep (graph ρ f ρ') (preimg f Y) = im (graph ρ f ρ') ⊓ (rep ρ'.n Y).comap (.pull .inr) := rep_preimg ρ'.inj (n := graph ρ f ρ') .inr (fun _ => rfl) Y

/-- Construction for regular in terms of `Statement.Numbers`, `Statement.Rules`. -/
def Realisation.frame (ρ : Realisation ι U V) (e : V ≅ V') : Realisation ι U V' :=
  { ρ with m i := ρ.m i ≫ e.hom, spec := ⟨Sorted.const _, (adds_iso _ (ι.map e.inv)).trans ρ.spec.rank⟩
           injective := by simpa only [ι.map_comp] using inj_comp ρ.injective (ι.map e.hom) }

variable (ι U U') in
theorem exists_common : ∃ Q V, Spectator (ι.obj Q) ∧ Nonempty (Realisation ι (U ⊗ Q) V) ∧ Nonempty (Realisation ι (U' ⊗ Q) V) :=
  have ⟨Q, V, s, ⟨q⟩, ⟨ρ⟩⟩ := Sorted.enough (ι := ι) U
  have ⟨Q', V', s', ⟨q'⟩, ⟨ρ'⟩⟩ := Sorted.enough (ι := ι) U'
  ⟨Q ⊗ Q', V ⊗ V', spec_tensor s s', ⟨(ρ.prod q').pull (α_ _ _ _).symm⟩, ⟨((ρ'.prod q).pull (whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm)).frame (β_ _ _)⟩⟩

omit [MonoidalCategory D] [SymmetricCategory D] [Numbers D] [Rules D] [MonoidalCategory S] [SymmetricCategory S] [ι.Monoidal] [Sorted ι] in
theorem sim_id (Q) : sim ι (fun _ : Unit => 𝟙 Q) = ⊤ := im_epi _

omit [SymmetricCategory S] [Sorted ι] in
theorem rep_tensor_id_cylinder {κ : Type} [Finite κ] (m : κ → (U ⟶ V)) (X Q) :
    rep (fun p : κ × Unit => ι.map (m p.1 ⊗ₘ 𝟙 Q)) (tensorSubobject ι X Q) = subobjectTensor ι (rep (fun i => ι.map (m i)) X) ⊤ := sim_id (ι := ι) Q ▸ rep_tensor_cylinder m (fun _ => 𝟙 Q) X

omit [SymmetricCategory S] in
theorem sat_rep (ρ : Realisation ι (U ⊗ Q) V) (h : IsSubbundle Y) : Sat (rep ρ.n (tensorSubobject ι Y Q)) ⊤ := by
  have q : IsQuot (auxiliaryTransform Y) (auxiliaryTransform ⊤) (cokernel Y.arrow) := by simpa using isQuot_ofSubobject_cokernel Y
  refine (((isQuot_cylinder (bundle Q) (bundle U) q).along ρ.inj).bundle_iff.1 (Rules.bundle_tensor (bundle Q) h)).trans (sat_top_of_dgr_eq_zero ρ.spec.const ?_)
  rw [tensorSubobject_top, ← rep, rep_top, size_im _ ρ.inj, (constant_iff.1 (Sorted.const _)).2.1]

variable (σ V) in
/-- `∃ ρ : Realisation ι U V, σ.Reg V (rep ρ.n Y)`, as used in `Cat.Sorts.RegAt.out`, `Cat.Sorts.RegAt.img`. -/
def RegAt (Y : Subobject (ι.obj U)) : Prop := ∃ ρ : Realisation ι U V, σ.Reg V (rep ρ.n Y)

namespace RegAt

omit [SymmetricCategory S] [Sorted ι] in
theorem preimg {Y} (h : RegAt V σ Y) (s : IsStrictMap ι f) (ρ : Realisation ι U V) : σ.Reg V (rep ρ.n (preimg f Y)) := by
  obtain ⟨ρ', h⟩ := h
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have := Class.map _ (f := .pull .inl) (Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (f := .pull .inr) h))
  rwa [← e, ← rep_graph_preimg, rep_map] at this

omit [SymmetricCategory S] [Sorted ι] in
theorem out (h : RegAt V σ Y) (ρ : Realisation ι U V) : σ.Reg V (rep ρ.n Y) := by simpa using h.preimg (strictMap (𝟙 U)) ρ

omit [SymmetricCategory S] [Sorted ι] in
theorem img (h : RegAt V σ Y) (s : IsStrictMap ι f) (ρ' : Realisation ι U' V) : RegAt V σ (subobjectImage f Y) := by
  obtain ⟨ρ, h⟩ := h
  obtain ⟨G, g, e, -⟩ := exists_graph ρ ρ' s
  have := Class.map _ (f := .pull .inr) (Class.inf _ (σ.reg_sim g ρ.spec) (Class.comap _ (f := .pull .inl) h))
  rw [← e, ← rep_graph, rep_map] at this
  exact ⟨ρ', by rw [rep_img]; exact this⟩

omit [SymmetricCategory S] [Sorted ι] in
theorem iso (e : U ≅ U') : RegAt V σ (Cat.subobjectImage (ι.map e.hom) Y) ↔ RegAt V σ Y :=
  ⟨fun h => h.elim fun ρ _ => by simpa [img_img] using h.img (strictMap e.inv) (ρ.pull e), fun h => h.elim fun ρ _ => h.img (strictMap _) (ρ.pull e.symm)⟩

omit [SymmetricCategory S] [Sorted ι] in
theorem assoc : RegAt V σ (tensorSubobject ι (tensorSubobject ι Y Q) Q') ↔ RegAt V σ (tensorSubobject ι Y (Q ⊗ Q')) := by rw [← img_associator_cylinder_cylinder, iso]

omit [SymmetricCategory S] in
theorem frame (h : RegAt V σ Y) (e : V ≅ V') : RegAt V' σ Y := h.elim fun ρ h => ⟨ρ.frame e, by
  have := σ.reg_iso e ρ.spec h
  simp only [push_rep, ← ι.map_comp] at this; exact this⟩

theorem regAt_cylinder_iff (ρ : Realisation ι U V) (ρ' : Realisation ι Q V') : RegAt (V ⊗ V') σ (tensorSubobject ι Y Q) ↔ RegAt V σ Y ∨ rank (ι.obj Q) = 0 := by
  have := σ.regular_tensor (X := rep ρ.n Y) ρ'.m ρ.spec ρ'.spec
  rw [← rep_tensor_cylinder, sim, size_im _ ρ'.injective] at this
  exact ⟨fun h => (this.1 (h.out (ρ.prod ρ'))).imp_left (⟨ρ, ·⟩), fun h => ⟨ρ.prod ρ', this.2 (h.imp_left (·.out ρ))⟩⟩

theorem change (h : RegAt V σ (tensorSubobject ι Y Q)) (s : Spectator (ι.obj Q)) (ρ' : Realisation ι (U ⊗ Q') V') : RegAt V' σ (tensorSubobject ι Y Q') := by
  have ⟨ρ, _⟩ := h
  have := ((regAt_cylinder_iff ρ ρ').2 (.inl h)).frame (β_ _ _)
  rw [assoc, ← iso (whiskerLeftIso U (β_ Q _ ≪≫ whiskerRightIso (β_ U Q') Q ≪≫ α_ _ _ _)), whiskerLeftIso_hom, img_cylinder_of_iso, ← assoc, regAt_cylinder_iff ρ' ρ,
    rank_tensor, s.rank, mul_one] at this
  refine this.elim id fun z => ⟨ρ', ?_⟩
  obtain rfl : Y = ⊥ := bundle U Y ((Rules.rank_nonneg _).antisymm' (by simpa [z] using subobjectRank_mono (le_top (a := auxiliaryTransform Y))))
  simp

end RegAt

theorem _root_.GaussianFoundations.Cat.Regular.regAt (h : Regular ι A Y) (ρ : Realisation ι (U ⊗ Q) V) : RegAt V σ (Cat.tensorSubobject ι Y Q) := by
  induction h generalizing Q V with
  | code z =>
    refine ((RegAt.regAt_cylinder_iff (.self σ.spec) (.self σ.spec)).2 (.inl ⟨.self σ.spec, ?_⟩)).change σ.spec ρ
    simpa [rep, shf_eq_im_arrow, along_im, Realisation.n] using σ.reg_code z
  | strict h =>
    obtain ⟨G, g, e⟩ := isStrict_cylinder Q h
    exact ⟨ρ, by simpa [← e, rep_img, rep_top, sim] using σ.reg_sim (g ≫ ρ.m ·) ρ.spec⟩
  | inf _ _ h k => exact ⟨ρ, by rw [tensorSubobject_inf (bundle Q), rep_inf ρ.inj]; exact Class.inf _ ((h ρ).out ρ) ((k ρ).out ρ)⟩
  | cyl _ _ h => exact RegAt.assoc.2 (h (ρ.pull (α_ _ _ _).symm))
  | @img U U' Y f s _ h =>
    obtain ⟨R, _, r, ⟨a⟩, ⟨b⟩⟩ := exists_common ι U U'
    exact .change (cylinder_img ι f Y R ▸ (h a).img (strict_beside R s) b) r ρ
  | @preimg U U' Y f s _ h =>
    obtain ⟨R, _, r, ⟨a⟩, ⟨b⟩⟩ := exists_common ι U U'
    exact .change ⟨a, cylinder_preimageSubobject ι r.bundle f Y ▸ (h b).preimg (strict_beside R s) a⟩ r ρ
  | @limit U Y R X r _ t h =>
    refine ⟨ρ, σ.reg_closed ρ.spec fun ε p => ?_⟩
    obtain ⟨n, l⟩ := ((t.const_mul (rank (ι.obj Q))).eventually_lt_const (u := ε) (by simpa)).exists
    have s : Spectator (ι.obj (R n)) := ⟨Sorted.const _, r n⟩
    let a := (ρ.prod (.self s)).pull (α_ _ _ _ ≪≫ whiskerLeftIso U (β_ (R n) Q) ≪≫ (α_ _ _ _).symm)
    have e : rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q) = subobjectTensor ι (rep ρ.n (Cat.tensorSubobject ι Y Q)) ⊤ := by
      have : Cat.subobjectImage (ι.map (α_ U Q (R n)).inv) (Cat.tensorSubobject ι Y _) = Cat.tensorSubobject ι (Cat.tensorSubobject ι Y Q) (R n) := by simp [← img_associator_cylinder_cylinder, img_img]
      rw [← rep_tensor_id_cylinder, ← this, ← img_cylinder_of_iso ι (β_ (R n) Q), ← img_associator_cylinder_cylinder]
      simp only [rep_img, ← ι.map_comp, ← Category.assoc]; simp only [Category.assoc (α_ _ _ _).hom (U ◁ _)]; rfl
    refine ⟨R n, _, s, (h n a).out a, lt_of_eq_of_lt ?_ l⟩
    have k : rnk (rep a.n (Cat.tensorSubobject ι (X n) Q) ⊔ rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q)) -
        rnk (rep a.n (Cat.tensorSubobject ι (X n) Q) ⊓ rep a.n (Cat.tensorSubobject ι (Cat.tensorSubobject ι Y (R n)) Q)) = rank (ι.obj Q) * distance (X n) (Cat.tensorSubobject ι Y (R n)) := by
      rw [distance_eq, eq_sub_of_add_eq (size_modular ..), eq_sub_of_add_eq (size_modular ..), ← rep_inf a.inj, ← tensorSubobject_inf (bundle Q), ← ofSubobject_inf]
      simp only [rank_rep_of_injective a.inj, rank_cylinder _ Q, size_ofSubobject]; ring
    rwa [e] at k
  | @step U a Y' Y X _ _ s h k =>
    have q {X Y : Subobject (ι.obj U)} (l : X ≤ Y) : IsQuot (auxiliaryTransform X) (auxiliaryTransform Y) (modulo Y X) := by simpa [l] using isQuot_modulo Y X
    have e {X Y : Subobject (ι.obj U)} (l : X ≤ Y) (b : IsSubbundle X) := slopes_const_tensor (Sorted.const (ι := ι) Q)
      ((q l).bundle_iff.2 ((subbundle_iff.1 b).mono (q l).le le_top))
    obtain ⟨⟨b, b', b''⟩, ⟨l, l'⟩, x, y⟩ := s
    exact ⟨ρ, σ.reg_step (a := a) ρ.spec ((h ρ).out ρ) ((k ρ).out ρ) (sat_rep ρ b) (sat_rep ρ b') (sat_rep ρ b'')
      ((isQuot_cylinder (bundle Q) (bundle U) (q l)).along ρ.inj) ((isQuot_cylinder (bundle Q) (bundle U) (q l')).along ρ.inj)
      (e l b ▸ MeasureTheory.Measure.ae_smul_measure x _) (e l' b' ▸ MeasureTheory.Measure.ae_smul_measure y _)⟩

end GaussianFoundations.Cat.Sorts

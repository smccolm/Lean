-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cat.Build
open CategoryTheory Limits Opposite

/-- Structure for formal cokernels with fields including `Cover`, `cover_id`, `cover_comp`, `cover_pull`. See `Cat.Build.sec_rep`. -/
class CoverKernelCategory (T : Type) [SmallCategory T] [Preadditive T] where
  /-- Field of `CoverKernelCategory` used by `Cat.Build.rep_epi`, `Cat.Build.rep_lift`. -/
  Cover {E F : T} : (E ⟶ F) → Prop
  cover_id (E : T) : Cover (𝟙 E)
  cover_comp {E F G : T} {c : E ⟶ F} {d : F ⟶ G} : Cover c → Cover d → Cover (c ≫ d)
  cover_pull {E F G : T} {c : E ⟶ F} (g : G ⟶ F) : Cover c → ∃ (P : T) (d : P ⟶ G) (u : _), Cover d ∧ d ≫ g = u ≫ c
  exists_kernel {E F : T} (f : E ⟶ F) : ∃ (K : T) (k : K ⟶ E), k ≫ f = 0 ∧
    ∀ {S} (s : S ⟶ E), s ≫ f = 0 → ∃ (P : T) (d : P ⟶ S) (u : _), Cover d ∧ d ≫ s = u ≫ k

open CoverKernelCategory
variable {T : Type} [SmallCategory T] [Preadditive T] [CoverKernelCategory T] {E F R S : T}

/-- `∃ (P : T) (d : P ⟶ S) (u : _), Cover d ∧ d ≫ s = u ≫ r`, as used in `Cat.Build.within_iff_rep`, `Cat.Build.flat`. -/
def Within (s : S ⟶ E) (r : R ⟶ E) : Prop := ∃ (P : T) (d : P ⟶ S) (u : _), Cover d ∧ d ≫ s = u ≫ r

variable (T) in
/-- Construction for formal cokernels used in `Cat.Build.sec_rep`, `Cat.Build.sec_map`. -/
def topology : GrothendieckTopology T where
  sieves E := {S | ∃ (P : T) (c : P ⟶ E), Cover c ∧ S c}
  top_mem' E := ⟨E, _, cover_id E, trivial⟩
  pullback_stable' _ _ S g := fun ⟨_, _, h, m⟩ =>
    let ⟨P, d, u, k, e⟩ := cover_pull g h; ⟨P, d, k, show S (d ≫ g) from e ▸ S.downward_closed m u⟩
  transitive' _ _ := fun ⟨_, _, h, m⟩ _ H => let ⟨P, _, k, m⟩ := H m; ⟨P, _, cover_comp k h, m⟩

variable (T) in
/-- `Sheaf (topology T) AddCommGrpCat.{0}`, as used in `Cat.Build.sec_rep`, `Cat.Build.sec_map`. -/
abbrev AbelianSheaf := Sheaf (topology T) AddCommGrpCat.{0}

/-- `preadditiveYoneda ⋙ presheafToSheaf _ _`, as used in `Cat.Build.sec_rep`, `Cat.Build.rep_epi`. -/
def rep : T ⥤ AbelianSheaf T := preadditiveYoneda ⋙ presheafToSheaf _ _

instance : (rep (T := T)).Additive := by
  have := (presheafToSheaf (topology T) AddCommGrpCat).additive_of_preserves_binary_products
  have : (preadditiveYoneda (C := T)).Additive := ⟨by intros; ext; exact Preadditive.comp_add ..⟩
  unfold rep; infer_instance

variable {X Y Z : AbelianSheaf T}

/-- Construction for formal cokernels used in `Cat.Build.sec_rep`, `Cat.Build.sec_map`. -/
def sec (x : rep.obj E ⟶ X) : X.obj.obj (op E) := x.hom.app _ ((toSheafify (topology T) (preadditiveYoneda.obj E)).app (op E) (𝟙 E))

theorem sec_comp (x : rep.obj E ⟶ X) (g : X ⟶ Y) : sec (x ≫ g) = g.hom.app _ (sec x) := rfl

theorem sec_rep (s : S ⟶ E) : sec (rep.map s) = (toSheafify (topology T) (preadditiveYoneda.obj E)).app (op S) s :=
  congr($(toSheafify_naturality (topology T) (preadditiveYoneda.map s)).app (op S) (𝟙 S)).symm.trans
    (congrArg ((toSheafify (topology T) (preadditiveYoneda.obj E)).app (op S)) (Category.id_comp s))

theorem sec_map (s : S ⟶ E) (x : rep.obj E ⟶ X) : sec (rep.map s ≫ x) = X.obj.map s.op (sec x) := by
  rw [sec_comp, sec_rep]
  conv_lhs => rw [← Category.comp_id s]
  exact congr($((toSheafify (topology T) (preadditiveYoneda.obj E) ≫ x.hom).naturality s.op) (𝟙 E))

theorem sec_inj {x y : rep.obj E ⟶ X} (h : sec x = sec y) : x = y := by
  refine Sheaf.hom_ext (sheafify_hom_ext _ _ _ X.property ?_)
  ext ⟨S⟩ (s : S ⟶ E)
  have : sec (rep.map s ≫ x) = sec (rep.map s ≫ y) := by rw [sec_map, sec_map, h]
  rwa [sec_comp, sec_comp, sec_rep] at this

theorem exists_sec (a : (rep.obj E).obj.obj (op S)) : ∃ (P : T) (c : P ⟶ S) (s : P ⟶ E), Cover c ∧ sec (rep.map s) = (rep.obj E).obj.map c.op a :=
  let ⟨P, c, h, s, e⟩ := Presheaf.imageSieve_mem (topology T) (toSheafify (topology T) (preadditiveYoneda.obj E)) a
  ⟨P, c, s, h, (sec_rep s).trans e⟩

theorem separated {c : S ⟶ E} (h : Cover c) {a b : X.obj.obj (op E)} (e : X.obj.map c.op a = X.obj.map c.op b) : a = b := by
  refine Sheaf.isSeparated X E (.generate (.singleton c)) ⟨_, c, h, Sieve.le_generate _ _ _ .mk⟩ a b ?_
  rintro _ _ ⟨_, u, _, ⟨⟩, rfl⟩; simp [e]

theorem rep_epi {c : S ⟶ E} (h : Cover c) : Epi (rep.map c) := ⟨fun _ _ e => sec_inj (separated h (by rw [← sec_map, ← sec_map, e]))⟩

theorem rep_lift (p : rep.obj F ⟶ X) [Epi p] (x : rep.obj E ⟶ X) :
    ∃ (P : T) (c : P ⟶ E) (u : P ⟶ F), Cover c ∧ rep.map c ≫ x = rep.map u ≫ p := by
  have := (Sheaf.isLocallySurjective_iff_epi' _ p).2 ‹_›
  obtain ⟨_, c, h, a, e⟩ := Presheaf.imageSieve_mem (topology T) p.hom (sec x)
  obtain ⟨P, d, u, k, e'⟩ := exists_sec a
  exact ⟨P, _, u, cover_comp k h, sec_inj (by rw [sec_map, sec_comp, e', NatTrans.naturality_apply, e]; simp)⟩

theorem rep_generates {x : rep.obj E ⟶ Y} {z : rep.obj E ⟶ Z} (h : ∀ {S} (s : S ⟶ E), rep.map s ≫ x = 0 → rep.map s ≫ z = 0)
    {g : X ⟶ rep.obj E} (e : g ≫ x = 0) : g ≫ z = 0 := by
  ext ⟨S⟩ a
  obtain ⟨P, c, s, k, l⟩ := exists_sec (g.hom.app _ a)
  have key {Y} (y : _ ⟶ Y) : sec (rep.map s ≫ y) = Y.obj.map c.op ((g ≫ y).hom.app _ a) := by rw [sec_comp, l, NatTrans.naturality_apply]; rfl
  refine separated k ((key z).symm.trans ?_)
  rw [h s (sec_inj (by rw [key, e]; exact map_zero _))]; exact (map_zero _).symm

theorem within_iff_rep {s : S ⟶ E} {r : R ⟶ E} : Within s r ↔ rep.map s ≫ cokernel.π (rep.map r) = 0 := by
  refine ⟨fun ⟨_, d, u, h, e⟩ => (rep_epi h).1 _ _ (by rw [← Functor.map_comp_assoc, e]; simp), fun e => ?_⟩
  obtain ⟨P, c, u, h, e⟩ := rep_lift (Abelian.factorThruImage (rep.map r)) (kernel.lift _ _ e)
  have : sec (rep.map (c ≫ s)) = sec (rep.map (u ≫ r)) := congrArg sec (by simpa using e =≫ kernel.ι _)
  rw [sec_rep, sec_rep] at this
  obtain ⟨Q, d, k, (e : d ≫ c ≫ s = d ≫ u ≫ r)⟩ := Presheaf.equalizerSieve_mem (topology T) (toSheafify (topology T) _) _ _ this
  exact ⟨Q, _, d ≫ u, cover_comp k h, by simpa⟩

variable [HasBinaryBiproducts T]

theorem exists_relations {r : R ⟶ F} (x : rep.obj E ⟶ cokernel (rep.map r)) :
    ∃ (K : T) (k : K ⟶ E), rep.map k ≫ x = 0 ∧ ∀ {X} {g : X ⟶ _}, g ≫ x = 0 → g ≫ cokernel.π (rep.map k) = 0 := by
  obtain ⟨P, c, f, h, e⟩ := rep_lift (cokernel.π _) x
  obtain ⟨K, k, z, H⟩ := exists_kernel (biprod.fst ≫ f - biprod.snd ≫ r)
  refine ⟨K, k ≫ biprod.fst ≫ c, by simpa [e] using congrArg (rep.map · ≫ cokernel.π (rep.map r)) z, rep_generates fun s z => ?_⟩
  obtain ⟨_, d, t, h, l⟩ := cover_pull s h
  obtain ⟨_, d', u, h', l'⟩ : Within (t ≫ f) r := within_iff_rep.2 (by simpa [z, e] using congrArg (rep.map · ≫ x) l.symm)
  obtain ⟨_, d'', v, h'', l''⟩ := H (biprod.lift (d' ≫ t) u) (by simp [l'])
  exact within_iff_rep.1 ⟨_, _, v, cover_comp h'' (cover_comp h' h), by simp [← reassoc_of% l'', l]⟩

variable (T) in
/-- Structure for formal cokernels with fields `r`. See `Cat.Build.Formal.mem_inc`. -/
structure Formal where
  /-- Parameters of `Formal` shared by the fields that follow. -/
  {R E : T}
  /-- Field of `Formal` used by `Cat.Build.Within.right`, `Cat.Build.Takes.isCokernel`. -/
  r : R ⟶ E

namespace Formal

/-- `cokernel (rep.map M.r)`, as used in `Cat.Build.Formal.inc`. -/
abbrev sheaf (M : Formal T) := cokernel (rep.map M.r)

instance : SmallCategory (Formal T) := inferInstanceAs (Category (InducedCategory _ sheaf))
instance instPreadditive : Preadditive (Formal T) := inferInstanceAs (Preadditive (InducedCategory _ sheaf))

variable (T) in
/-- `inducedFunctor sheaf`, as used in `Cat.Build.Formal.mem_inc`, `Cat.Build.Formal.mem_inc'`. -/
def inc : Formal T ⥤ AbelianSheaf T := inducedFunctor sheaf

instance : (inc T).Full := InducedCategory.full _
instance : (inc T).Faithful := InducedCategory.faithful _

omit [HasBinaryBiproducts T] in
theorem mem_inc (r : R ⟶ E) (p : rep.obj E ⟶ X) (e : Epi p) (z : rep.map r ≫ p = 0) (φ) (h : p ≫ φ = cokernel.π (rep.map r)) : (inc T).essImage X :=
  ⟨⟨r⟩, ⟨show cokernel (rep.map r) ≅ X from ⟨cokernel.desc _ p z, φ, coequalizer.hom_ext (by simpa), e.1 _ _ (by simp [reassoc_of% h])⟩⟩⟩

omit [HasBinaryBiproducts T] in
theorem mem_inc' (h : (inc T).essImage X) : ∃ (R E : T) (r : R ⟶ E), Nonempty (cokernel (rep.map r) ≅ X) := let ⟨M, e⟩ := h; ⟨_, _, M.r, e⟩

instance : (inc T).essImage.IsClosedUnderKernels := ⟨by
  rintro _ ⟨f, ι, l, hX, hY⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' hX) (mem_inc' hY)
  obtain ⟨K, k, z, H⟩ := exists_relations (cokernel.π _ ≫ e.hom ≫ f ≫ e'.inv)
  obtain ⟨R, s, z', H'⟩ := exists_relations (rep.map k ≫ cokernel.π (rep.map r))
  obtain ⟨p, hp⟩ := kernel.lift' f (rep.map k ≫ cokernel.π _ ≫ e.hom) (by simpa using z =≫ e'.hom)
  have : Epi p := (epi_iff_surjective_up_to_refinements _).2 fun _ y => by
    obtain ⟨_, a, _, x, h⟩ := surjective_up_to_refinements_of_epi (cokernel.π _ ≫ e.hom) (y ≫ kernel.ι f)
    obtain ⟨_, b, _, v, h'⟩ := (ShortComplex.exact_cokernel (rep.map k)).exact_up_to_refinements x (H (by simp [← reassoc_of% h]))
    exact ⟨_, b ≫ a, inferInstance, v, equalizer.hom_ext (by simp [hp, h, reassoc_of% h'])⟩
  refine (inc T).essImage.prop_of_iso ((kernelIsKernel f).conePointUniqueUpToIso l) ?_
  exact mem_inc s p this (equalizer.hom_ext (by simp [hp, reassoc_of% z'])) _
    (Abelian.comp_epiDesc p _ (H' (by simpa using (kernel.ι p ≫= hp =≫ e.inv).symm)))⟩

instance : (inc T).essImage.IsClosedUnderCokernels := ⟨by
  rintro _ ⟨f, ι, l, hX, hY⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' hX) (mem_inc' hY)
  obtain ⟨P, c, u, h, k⟩ := rep_lift (cokernel.π _) (cokernel.π _ ≫ e.hom ≫ f ≫ e'.inv)
  have := rep_epi h
  obtain ⟨R, s, hs, z, z'⟩ : ∃ (R : T) (s : R ⟶ F), rep.map s ≫ cokernel.π _ ≫ e'.hom ≫ cokernel.π f = 0 ∧ Within r' s ∧ Within u s :=
    ⟨_, biprod.fst ≫ r' + biprod.snd ≫ u, by simp [← reassoc_of% k], ⟨_, _, biprod.inl, cover_id _, by simp⟩, _, _, biprod.inr, cover_id _, by simp⟩
  rw [within_iff_rep] at z z'
  refine (inc T).essImage.prop_of_iso ((cokernelIsCokernel f).coconePointUniqueUpToIso l) ?_
  have : f ≫ e'.inv ≫ cokernel.desc _ _ z = 0 := by rw [← cancel_epi (rep.map c ≫ cokernel.π _ ≫ e.hom)]; simpa [reassoc_of% k] using z'
  exact mem_inc (X := cokernel f) s _ inferInstance hs (cokernel.desc f _ this) (by simp)⟩

instance : (inc T).essImage.IsClosedUnderBinaryProducts := .mk' <| by
  rintro _ ⟨G, h⟩
  obtain ⟨⟨_, E, r, ⟨e⟩⟩, _, F, r', ⟨e'⟩⟩ := And.intro (mem_inc' (h ⟨.left⟩)) (mem_inc' (h ⟨.right⟩))
  refine (inc T).essImage.prop_of_iso (biprod.mapIso e e' ≪≫ biprod.isoProd _ _ ≪≫ HasLimit.isoOfNatIso (diagramIsoPair G).symm) ?_
  have z : Within (r ≫ biprod.inl) (biprod.map r r') := ⟨_, _, biprod.inl, cover_id _, by simp⟩
  have z' : Within (r' ≫ biprod.inr) (biprod.map r r') := ⟨_, _, biprod.inr, cover_id _, by simp⟩
  rw [within_iff_rep, Functor.map_comp_assoc] at z z'
  refine mem_inc (biprod.map r r') (biprod.lift (rep.map biprod.fst ≫ cokernel.π _) (rep.map biprod.snd ≫ cokernel.π _))
    (epi_of_epi_fac (f := biprod.desc (rep.map biprod.inl) (rep.map biprod.inr)) (h := biprod.map (cokernel.π _) (cokernel.π _)) ?_) ?_
    (biprod.desc (cokernel.desc _ _ z) (cokernel.desc _ _ z')) ?_
  · apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [← Functor.map_comp_assoc]
  · apply biprod.hom_ext <;> simp [← Functor.map_comp_assoc, -Functor.map_comp] <;> simp
  · simp [← Functor.map_comp_assoc, -Functor.map_comp, ← Preadditive.add_comp, ← Functor.map_add]

variable [Nonempty T]

instance : (inc T).essImage.ContainsZero := let ⟨E⟩ := ‹Nonempty T›; ⟨cokernel (rep.map (𝟙 E)), isZero_cokernel_of_epi _, ⟨𝟙 E⟩, ⟨.refl _⟩⟩

instance : Abelian (Formal T) :=
  have : (inc T).essImage.IsClosedUnderFiniteProducts := .mk'
  have : HasFiniteProducts (Formal T) := ⟨fun _ => Adjunction.hasLimitsOfShape_of_equivalence (inc T).toEssImage⟩
  { abelianOfEquivalence (inc T).toEssImage with toPreadditive := inferInstance }

end Formal
end GaussianFoundations.Cat.Build

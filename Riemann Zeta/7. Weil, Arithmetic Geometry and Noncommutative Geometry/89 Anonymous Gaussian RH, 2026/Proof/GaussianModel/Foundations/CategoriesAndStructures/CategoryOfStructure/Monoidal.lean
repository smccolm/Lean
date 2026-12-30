-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.Abelian
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.ProductOfFamilies

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits
open Shape (Map)
variable {L : Lin} [World L] [Sheaves L] {s t : Shape} {E F G H : Obj L} {P : Fam L s} {Q : Fam L t}

/-- Construction for monoidal used in `Converse.exists_tensorHom`, `Converse.Spans.mul`. -/
abbrev Obj.tensor (E F : Obj L) : Obj L :=
  ⟨_, E.bot.prod F.top ⊔ E.top.prod F.bot, E.top.prod F.top, sup_le (Fam.prod_mono E.le le_rfl) (Fam.prod_mono le_rfl F.le)⟩

variable (L) in
/-- `⟨s, ⊥, ⊤, bot_le⟩`, as used in `Converse.exists_unitor`, `Converse.unitor_selects`. -/
abbrev free (s : Shape) : Obj L := ⟨s, ⊥, ⊤, bot_le⟩

/-- Conditions for monoidal with fields `rel`, `onto`. See `Converse.spans`. -/
structure Spans (f : E ⟶ F) (P : Fam L s) (p : Map E.shape s) (q : Map F.shape s) : Prop where
  rel : ∀ z ∈ P, f.rel (pull p z) (pull q z)
  onto : P.map p = E.top

/-- `f.defn.choose`, as used in `Converse.mem_graph`, `Converse.map_graph`. -/
def graph (f : E ⟶ F) : Fam L (.sum E.shape F.shape) := f.defn.choose

@[simp] theorem mem_graph {f : E ⟶ F} {z} : z ∈ graph f ↔ f.rel (pull .inl z) (pull .inr z) := f.defn.choose_spec z

namespace Spans
variable {f g : E ⟶ F} {p : Map E.shape s} {q : Map F.shape s}

theorem of (rel : ∀ z ∈ P, f.rel (pull p z) (pull q z)) (onto : ∀ x ∈ E.top, ∃ z ∈ P, pull p z = x) : Spans f P p q :=
  ⟨rel, le_antisymm ((Fam.gc p).l_le fun z m => Fam.mem_comap.2 (f.mem (rel z m)).1) fun x m => Fam.mem_map.2 (onto x m)⟩

theorem ext (h : Spans f P p q) (k : ∀ z ∈ P, g.rel (pull p z) (pull q z)) : f = g := Arrow.ext fun x a => by
  obtain ⟨z, m, rfl⟩ := Fam.mem_map.1 (h.onto.ge a); exact ⟨_, h.rel z m, k z m⟩

theorem range_eq (h : Spans f P p q) : range f = P.map q ⊔ F.bot := by
  refine le_antisymm (fun y m => ?_) (sup_le ((Fam.gc q).l_le fun z m => Fam.mem_comap.2 (mem_range.2 ⟨_, h.rel z m⟩)) (le_range f))
  obtain ⟨x, a⟩ := mem_range.1 m
  obtain ⟨z, m, rfl⟩ := Fam.mem_map.1 (h.onto.ge (f.mem a).1)
  exact Fam.mem_sup.2 ⟨_, Fam.pull_mem q m, (Arrow.congr f a (by simp)).1 (h.rel z m)⟩

theorem natural {g : G ⟶ H} {a : E ⟶ G} {b : F ⟶ H} {p' q' i j} (h : Spans f P p q) (k : Spans g Q p' q') (ha : a.Selects i) (hb : b.Selects j)
    {m} (e : P.map m = Q) (u : m.comp p' = p.comp i) (v : m.comp q' = q.comp j) : f ≫ b = a ≫ g :=
  ext (q := q.comp j) ⟨fun z n => ⟨_, h.rel z n, hb _ (f.mem (h.rel z n)).2⟩, h.onto⟩ fun z n =>
    ⟨_, ha _ (f.mem (h.rel z n)).1, by rw [← pull_comp, ← u, ← v]; exact k.rel _ (e.le (Fam.pull_mem m n))⟩

end Spans

theorem spans (f : E ⟶ F) : Spans f (graph f) .inl .inr := .of (by simp) fun x m => (f.total m).elim fun y h => ⟨join x y, by simpa⟩

theorem Arrow.Selects.spans {f : E ⟶ F} {p} (h : f.Selects p) : Spans f E.top .id p := ⟨h, Fam.map_id⟩
theorem id_selects (E : Obj L) : Arrow.Selects (𝟙 E) .id := fun _ => Arrow.id_rel

theorem exists_tensorHom (f : E ⟶ F) (g : G ⟶ H) :
    ∃ h : E.tensor G ⟶ F.tensor H, ∀ z ∈ (graph f).prod (graph g), h.rel (pull (.prod .inl .inl) z) (pull (.prod .inr .inr) z) := by
  have top {E F : Obj L} (f : E ⟶ F) : (graph f).map .inr ≤ F.top := le_sup_left.trans ((spans f).range_eq ▸ range_le f)
  have bot {E F : Obj L} (f : E ⟶ F) : (graph f ⊓ E.bot.comap .inl).map .inr ≤ F.bot := (Fam.gc _).l_le fun z m => by
    simp only [Fam.mem_inf, mem_graph, Fam.mem_comap] at m ⊢; exact (f.null m.2).1 m.1
  let B := (graph f).prod (graph g)
  let A := (graph f ⊓ E.bot.comap .inl).prod (graph g) ⊔ (graph f).prod (graph g ⊓ G.bot.comap .inl)
  have onto : B.map (.prod .inl .inl) = (E.tensor G).top := by rw [Fam.map_prod, (spans f).onto, (spans g).onto]
  have step {s} (p : Map s _) (h : ∀ z ∈ B, pull p z = 0 → z ∈ A) {z} (m : z ∈ B) (k : pull p z ∈ A.map p) : z ∈ A := by
    obtain ⟨y, k, e⟩ := Fam.mem_map.1 k
    have l : A ≤ B := sup_le (Fam.prod_mono inf_le_left le_rfl) (Fam.prod_mono le_rfl inf_le_left)
    simpa using add_mem (h _ (sub_mem m (l k)) (by simp [e])) k
  refine (exists_arrow (E := E.tensor G) (F := F.tensor H) (Def₂.comp (r := fun x z => z ∈ B ∧ pull (.prod .inl .inl) z = x)
    ((B.def.app .inr).and (def_pull _).flip) (def_pull (.prod .inr .inr))) (fun x m => ?_) ?_).imp
      fun h k z m => k _ (onto.le (Fam.pull_mem _ m)) _ ⟨z, ⟨m, rfl⟩, rfl⟩
  · obtain ⟨z, h⟩ := Fam.mem_map.1 (onto.ge m)
    exact ⟨_, Fam.prod_mono (top f) (top g) ((Fam.map_prod ..).le (Fam.pull_mem _ h.1)), z, h, rfl⟩
  rintro _ n _ ⟨z, ⟨m, rfl⟩, rfl⟩
  have : A.map (.prod .inr .inr) ≤ (F.tensor H).bot := by
    rw [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod]; exact sup_le_sup (Fam.prod_mono (bot f) (top g)) (Fam.prod_mono (top f) (bot g))
  refine this (Fam.pull_mem _ (step (.prod .inl .inl) (fun z m e => step (.prod .inl .id) (fun z m e => ?_) m ?_) m ?_))
  · exact le_sup_left (α := Fam L _) (Fam.mem_of_pull_left m (E.le.trans (spans f).onto.ge) (by simp [e]))
  · rw [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod, Fam.map_id, Fam.map_id]
    refine le_sup_right (α := Fam L _) (Fam.mem_of_pull_right ?_ (G.le.trans (spans g).onto.ge) (show pull (.prod .inl .inl) z ∈ _ from e ▸ zero_mem _))
    simpa [B, Fam.map_prod] using Fam.pull_mem (.prod .inl .id) m
  · have e {E F : Obj L} (f : E ⟶ F) : (graph f ⊓ E.bot.comap .inl).map .inl = E.bot :=
      Fam.ext_fib fun T => (Lin.Sub.map_inf_comap ..).trans (inf_eq_right.2 (Fam.le_iff.1 (E.le.trans (spans f).onto.ge) T))
    rwa [(Fam.gc _).l_sup, Fam.map_prod, Fam.map_prod, e, e, (spans f).onto, (spans g).onto]

/-- `(exists_tensorHom f g).choose`, as used in `Converse.Spans.mul`, `Converse.range_mul`. -/
def mul (f : E ⟶ F) (g : G ⟶ H) : E.tensor G ⟶ F.tensor H := (exists_tensorHom f g).choose

theorem Spans.mul {f : E ⟶ F} {g : G ⟶ H} {p q p' q'} (h : Spans f P p q) (k : Spans g Q p' q') :
    Spans (mul f g) (P.prod Q) (p.prod p') (q.prod q') :=
  ⟨fun z m => (exists_tensorHom f g).choose_spec (pull (.prod (p.elim q) (p'.elim q')) z) <|
    Fam.prod_mono ((Fam.gc _).l_le fun z m => Fam.mem_comap.2 (mem_graph.2 (h.rel z m)))
      ((Fam.gc _).l_le fun z m => Fam.mem_comap.2 (mem_graph.2 (k.rel z m))) ((Fam.map_prod _ _ (p.elim q) (p'.elim q')).le (Fam.pull_mem _ m)),
    by rw [Fam.map_prod, h.onto, k.onto]⟩

namespace Arrow.Selects
variable {f f' : E ⟶ F} {p p' : Map F.shape E.shape}

theorem mul {g : G ⟶ H} {q} (h : f.Selects p) (k : g.Selects q) : (mul f g).Selects (p.prod q) := (h.spans.mul k.spans).rel
theorem comp {g : F ⟶ G} {q} (h : f.Selects p) (k : g.Selects q) : (f ≫ g).Selects (p.comp q) := fun x m => ⟨_, h x m, k _ (f.mem (h x m)).2⟩
theorem ext (h : f.Selects p) (k : f'.Selects p') (e : p = p') : f = f' := h.spans.ext (e ▸ k)

theorem mem_ker (h : f.Selects p) {x} : x ∈ ker f ↔ x ∈ E.top ∧ pull p x ∈ F.bot :=
  (and_iff_right_of_imp (ker_le f ·)).symm.trans (and_congr_right fun m => Arrow.ker_iff f (h x m))

end Arrow.Selects

theorem exists_iso (p : Map F.shape E.shape) (q : Map E.shape F.shape) (a : p.comp q = .id) (b : q.comp p = .id)
    (h : E.top.map p = F.top) (k : E.bot.map p = F.bot) : ∃ e : E ≅ F, e.hom.Selects p ∧ e.inv.Selects q := by
  have l (X : Fam L _) : (X.map p).map q ≤ X := fun x => by simp [Fam.mem_map, ← pull_comp, a]
  obtain ⟨⟨f, u⟩, g, v⟩ := And.intro (exists_select p h.le k.le) (exists_select q (h ▸ l _) (k ▸ l _))
  exact ⟨⟨f, g, (u.comp v).ext (id_selects _) a, (v.comp u).ext (id_selects _) b⟩, u, v⟩

theorem exists_assoc (E F G : Obj L) : ∃ e : (E.tensor F).tensor G ≅ E.tensor (F.tensor G), e.hom.Selects .prodAssocInv ∧ e.inv.Selects .assoc :=
  exists_iso _ _ rfl rfl Fam.map_prodAssocInv (by simp only [Fam.sup_prod, Fam.prod_sup, (Fam.gc _).l_sup, Fam.map_prodAssocInv, sup_assoc])

theorem exists_swap (E F : Obj L) : ∃ e : E.tensor F ≅ F.tensor E, e.hom.Selects .swap ∧ e.inv.Selects .swap :=
  exists_iso _ _ rfl rfl Fam.map_swap (by simp only [(Fam.gc _).l_sup, Fam.map_swap, sup_comm])

theorem exists_unitor (E : Obj L) : ∃ e : (free L .unit).tensor E ≅ E, e.hom.Selects .unit ∧ e.inv.Selects .snd :=
  exists_iso _ _ rfl rfl Fam.map_unit (by simpa using Fam.map_unit)

/-- `(exists_assoc E F G).choose`, as used in `Converse.assoc_selects`, `Converse.assoc_inv_selects`. -/
def assoc (E F G : Obj L) := (exists_assoc E F G).choose
/-- `(exists_swap E F).choose`, as used in `Converse.comm_selects`, `Converse.comm_natural`. -/
def comm (E F : Obj L) := (exists_swap E F).choose
/-- `(exists_unitor E).choose`, as used in `Converse.unitor_selects`, `Converse.unitor_natural`. -/
def unitor (E : Obj L) := (exists_unitor E).choose

theorem assoc_selects (E F G : Obj L) : (assoc E F G).hom.Selects .prodAssocInv := (exists_assoc E F G).choose_spec.1
theorem assoc_inv_selects (E F G : Obj L) : (assoc E F G).inv.Selects .assoc := (exists_assoc E F G).choose_spec.2
theorem comm_selects (E F : Obj L) : (comm E F).hom.Selects .swap := (exists_swap E F).choose_spec.1
theorem unitor_selects (E : Obj L) : (unitor E).hom.Selects .unit := (exists_unitor E).choose_spec.1

theorem comm_natural (f : E ⟶ F) (g : G ⟶ H) : mul f g ≫ (comm F H).hom = (comm E G).hom ≫ mul g f :=
  ((spans f).mul (spans g)).natural ((spans g).mul (spans f)) (comm_selects _ _) (comm_selects _ _) Fam.map_swap rfl rfl

theorem unitor_natural (f : E ⟶ F) : mul (𝟙 _) f ≫ (unitor F).hom = (unitor E).hom ≫ f :=
  ((id_selects _).spans.mul (spans f)).natural (spans f) (unitor_selects _) (unitor_selects _) Fam.map_unit rfl rfl

theorem exists_spans (f : E ⟶ F) (g : F ⟶ G) : ∃ (s : Shape) (P : Fam L s) (p q r : _), Spans f P p q ∧ Spans (f ≫ g) P p r ∧ P.map (q.elim r) ≤ graph g := by
  let P : Fam L (.sum E.shape (.sum F.shape G.shape)) := (graph f).comap (.elim .inl (.comp .inr .inl)) ⊓ (graph g).comap .inr
  have e {z} : z ∈ P ↔ f.rel (pull .inl z) (pull .inl (pull .inr z)) ∧ g.rel (pull .inl (pull .inr z)) (pull .inr (pull .inr z)) := by
    simp only [P, Fam.mem_inf, Fam.mem_comap, mem_graph]; rfl
  have onto x (m : x ∈ E.top) : ∃ z ∈ P, pull .inl z = x := let ⟨z, y, h⟩ := (f ≫ g).total m; ⟨join x (join y z), e.2 h, rfl⟩
  exact ⟨_, P, .inl, .comp .inr .inl, .comp .inr .inr, .of (fun _ m => (e.1 m).1) onto, .of (fun _ m => ⟨_, e.1 m⟩) onto,
    (Fam.gc _).l_le fun _ m => Fam.mem_comap.2 (mem_graph.2 (e.1 m).2)⟩

local macro (name := tacticSameCoordinates) "same_coordinates" : tactic => `(tactic| (
  intros; apply Arrow.Selects.ext
  iterate 2 focus repeat with_reducible first
    | exact id_selects _ | exact assoc_selects _ _ _ | exact assoc_inv_selects _ _ _ | exact comm_selects _ _ | exact unitor_selects _
    | apply Arrow.Selects.comp | apply Arrow.Selects.mul
  rfl))

instance instMonoidalCategoryStructObj : MonoidalCategoryStruct (Obj L) where
  tensorObj := .tensor
  whiskerLeft E _ _ := mul (𝟙 E)
  whiskerRight f E := mul f (𝟙 E)
  tensorHom := mul
  tensorUnit := free L .unit
  associator := assoc
  leftUnitor := unitor
  rightUnitor E := comm _ _ ≪≫ unitor E

open MonoidalCategory

instance : MonoidalCategory (Obj L) := .ofTensorHom
  (fun E F => ((id_selects E).mul (id_selects F)).ext (id_selects _) rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl)
  (fun f g f' g' => by
    obtain ⟨⟨_, P, p, q, r, a, b, l⟩, _, Q, p', q', r', a', b', l'⟩ := And.intro (exists_spans f f') (exists_spans g g')
    exact ((b.mul b').ext (g := mul f g ≫ mul f' g') fun z m => ⟨_, (a.mul a').rel z m,
      ((spans f').mul (spans g')).rel _ (Fam.prod_mono l l' ((Fam.map_prod ..).le (Fam.pull_mem _ m)))⟩).symm)
  (fun f g h => (((spans f).mul (spans g)).mul (spans h)).natural ((spans f).mul ((spans g).mul (spans h)))
    (assoc_selects _ _ _) (assoc_selects _ _ _) Fam.map_prodAssocInv rfl rfl)
  unitor_natural
  (fun f => show mul f (𝟙 _) ≫ (comm _ _).hom ≫ (unitor _).hom = ((comm _ _).hom ≫ (unitor _).hom) ≫ f by
    rw [reassoc_of% comm_natural, unitor_natural, Category.assoc])
  (by dsimp +instances only [instMonoidalCategoryStructObj]; same_coordinates)
  (by dsimp +instances only [instMonoidalCategoryStructObj, Iso.trans_hom]; same_coordinates)

instance : SymmetricCategory (Obj L) where
  braiding := comm
  braiding_naturality_right _ _ _ := comm_natural _
  braiding_naturality_left _ _ := comm_natural ..
  hexagon_forward E F G := by
    change (assoc E F G).hom ≫ (comm _ _).hom ≫ (assoc _ _ _).hom = mul (comm _ _).hom (𝟙 _) ≫ (assoc _ _ _).hom ≫ mul (𝟙 _) (comm _ _).hom
    same_coordinates
  hexagon_reverse E F G := by
    change (assoc E F G).inv ≫ (comm _ _).hom ≫ (assoc _ _ _).inv = mul (𝟙 _) (comm _ _).hom ≫ (assoc _ _ _).inv ≫ mul (comm _ _).hom (𝟙 _)
    same_coordinates
  symmetry E F := ((comm_selects E F).comp (comm_selects F E)).ext (id_selects _) rfl

theorem map_graph (f : E ⟶ F) : (graph f).map .inr = range f := (le_sup_left.trans (spans f).range_eq.ge).antisymm fun y m =>
  (mem_range.1 m).elim fun x h => Fam.mem_map.2 ⟨join x y, by simpa⟩

theorem range_mul (f : E ⟶ F) (g : G ⟶ H) : range (mul f g) = (range f).prod (range g) ⊔ (F.tensor H).bot := by
  rw [((spans f).mul (spans g)).range_eq, Fam.map_prod, map_graph, map_graph]

@[simp] theorem range_of_epi (f : E ⟶ F) [Epi f] : range f = F.top := (range_le f).antisymm (epi_iff.1 ‹_›)

instance : (tensorLeft E).Additive := ⟨fun {F G f g} => by
  let P : Fam L (.sum (.sum F.shape G.shape) (.sum G.shape G.shape)) :=
    (graph (f + g)).comap .inl ⊓ (graph f).comap (.elim (.comp .inl .inl) (.comp .inr .inl)) ⊓ (graph g).comap (.elim (.comp .inl .inl) (.comp .inr .inr))
  obtain ⟨Q, hQ⟩ : Def fun z : Vec L (.sum (.sum F.shape G.shape) (.sum G.shape G.shape)) =>
      ∃ w ∈ (⊥ : Fam L _), pull .inr (pull .inl z) - pull .inl (pull .inr z) = pull .inr (pull .inr z) - w :=
    Def₂.dom (((Fam.def ⊥).app .inr).and (Def.sub (def_pull .id) (.comp .inl (.elim (.comp .inl .inr) (.comp .inr .inr))) (.elim (.comp .inl (.comp .inr .inl)) .inr)))
  refine Arrow.ext (E := E.tensor F) (F := E.tensor G) fun x m => ?_
  have : F.top ≤ (P ⊓ Q).map (.comp .inl .inl) := fun x m => by
    obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (f.total m) (g.total m)
    refine Fam.mem_map.2 ⟨join (join x (y + y')) (join y y'), Fam.mem_inf.2 ⟨?_, by simp [hQ]⟩, rfl⟩
    simp only [P, Fam.mem_inf, Fam.mem_comap, mem_graph]; exact ⟨⟨add_rel a b, a⟩, b⟩
  obtain ⟨z, n, rfl⟩ := Fam.mem_map.1 ((Fam.map_prod ..).ge (Fam.prod_mono Fam.map_id.ge this m))
  have k (f : F ⟶ G) {p} (l : P ≤ (graph f).comap p) := ((id_selects E).spans.mul (spans f)).rel _
    (Fam.prod_mono Fam.map_id.le ((Fam.gc p).l_le (inf_le_left.trans l)) ((Fam.map_prod ..).le (Fam.pull_mem _ n)))
  have e := Fam.pull_add_pull (p := .comp .inr .inl) (q := .comp .inr .inr) (r := .comp .inl .inr)
    (fun y m => by simpa [hQ, sub_eq_iff_eq_add', eq_comm] using (Fam.mem_inf.1 m).2) n
  exact ⟨pull (.prod .id (.comp .inl .inr)) z, k _ (inf_le_left.trans inf_le_left), e ▸ add_rel (k f (inf_le_left.trans inf_le_right)) (k g inf_le_right)⟩⟩

instance : PreservesFiniteColimits (tensorLeft E) := by
  suffices ∀ {F G : Obj L} (f : F ⟶ G), PreservesColimit (parallelPair f 0) (tensorLeft E) from Functor.preservesFiniteColimits_of_preservesCokernels _
  intro F G f
  let q : G ⟶ ⟨_, _, _, range_le f⟩ := incl (a := G.le) (le_range f) le_rfl
  have : Epi q := epi_iff.2 (le_sup_left.trans (range_incl ..).ge)
  have : Epi (mul (𝟙 E) q) := epi_iff.2 (by simp [range_mul])
  refine preservesColimit_of_preserves_colimit_cocone (isCokernel (g := q) ((ker_incl ..).trans (inf_eq_right.2 (range_le f))).symm)
    ((CokernelCofork.isColimitMapCoconeEquiv _ _).symm (isCokernel (f := mul (𝟙 E) f) (g := mul (𝟙 E) q) (SetLike.ext fun x => ?_)))
  have s : q.Selects .id := incl_selects (le_range f) le_rfl
  rw [((id_selects E).mul s).mem_ker, range_mul, range_of_epi, show (E.tensor G).bot = _ ⊔ _ from rfl, sup_left_comm,
    sup_eq_left.2 (Fam.prod_mono le_rfl (le_range f))]
  exact (and_iff_right_of_imp fun m => (E.tensor ⟨_, _, _, range_le f⟩).le m).symm

theorem left_exact (h : E.bot.Saturated E.top) : PreservesFiniteLimits (tensorLeft E) := by
  suffices (tensorLeft E).PreservesMonomorphisms from
    have := (tensorLeft E).preservesHomology_of_preservesMonos_and_cokernels; Functor.preservesFiniteLimits_of_preservesHomology _
  refine ⟨fun {F G} f _ => ?_⟩
  let k : (⟨_, _, _, le_range f⟩ : Obj L) ⟶ G := incl (b := G.le) le_rfl (range_le f)
  have e : range k = range f := (range_incl ..).trans (sup_eq_left.2 (le_range f))
  obtain ⟨u, a⟩ := exists_lift (k := k) ((ker_incl ..).trans_le inf_le_right) e.ge
  obtain ⟨v, b⟩ := exists_lift (mono_iff.1 ‹_›) e.le
  have : IsSplitMono u := ⟨v, by simp [← cancel_mono f, a, b]⟩
  have : Mono ((tensorLeft E).map k) := mono_iff.2 fun x m => by
    have s : k.Selects .id := incl_selects le_rfl (range_le f)
    obtain ⟨a, b⟩ := ((id_selects E).mul s).mem_ker.1 m
    obtain ⟨y, b, c⟩ := Fam.mem_sup.1 b
    exact Fam.mem_sup.2 ⟨y, h.flat (range_le f) (sub_sub_cancel x y ▸ sub_mem a (Fam.prod_mono le_rfl (le_range f) c)) b, c⟩
  rw [← a, Functor.map_comp]; infer_instance

end GaussianFoundations.Converse

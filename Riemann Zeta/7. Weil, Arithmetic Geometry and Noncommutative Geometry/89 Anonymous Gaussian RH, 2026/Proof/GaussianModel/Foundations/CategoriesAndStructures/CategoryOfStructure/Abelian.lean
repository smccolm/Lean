-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.CategoryOfStructure.SymmetricFamilies

noncomputable section
namespace GaussianFoundations.Converse
open CategoryTheory Limits
open Shape (Map)
variable {L : Lin} [World L] [Sheaves L] {s t : Shape}

variable (L) in
/-- Structure for abelian with fields `shape`, `bot`, `top`, `le`. See `Converse.le_ker`. -/
structure Obj : Type where
  /-- Field of `Obj` used by `Converse.le_ker`, `Converse.ker_le`. -/
  shape : Shape
  /-- Field of `Obj` used by `Converse.le_ker`, `Converse.selects`. -/
  bot : Fam L shape
  /-- Field of `Obj` used by `Converse.ker_le`, `Converse.selects`. -/
  top : Fam L shape
  le : bot ≤ top

/-- Structure for abelian with fields including `rel`, `defn`, `total`, `mem`. See `Converse.exists_arrow`. -/
structure Arrow (E F : Obj L) where
  /-- Field of `Arrow` used by `Converse.Arrow.id_rel`, `Converse.Arrow.ker_iff`. -/
  rel : Vec L E.shape → Vec L F.shape → Prop
  defn : Def₂ rel
  total {x} : x ∈ E.top → ∃ y, rel x y
  mem {x y} : rel x y → x ∈ E.top ∧ y ∈ F.top
  null {x y} : x ∈ E.bot → (rel x y ↔ y ∈ F.bot)

variable {E F G : Obj L}

theorem Arrow.congr (f : Arrow E F) {x y x' y'} (h : f.rel x y) (a : x - x' ∈ E.bot) : f.rel x' y' ↔ y - y' ∈ F.bot := by
  rw [← f.null a]; exact ⟨f.defn.sub h, fun k => by simpa using f.defn.sub h k⟩

theorem Arrow.ext {f g : Arrow E F} (h : ∀ x ∈ E.top, ∃ y, f.rel x y ∧ g.rel x y) : f = g := by
  suffices f.rel = g.rel by cases f; cases g; congr
  ext x y
  by_cases m : x ∈ E.top
  · obtain ⟨z, a, b⟩ := h x m; rw [f.congr a (by simp), g.congr b (by simp)]
  · exact iff_of_false (m ∘ And.left ∘ f.mem) (m ∘ And.left ∘ g.mem)

theorem exists_arrow {r} (d : Def₂ r) (total : ∀ x ∈ E.top, ∃ y ∈ F.top, r x y) (null : ∀ x ∈ E.bot, ∀ y, r x y → y ∈ F.bot) :
    ∃ f : Arrow E F, ∀ x ∈ E.top, ∀ y, r x y → f.rel x y := by
  refine ⟨⟨fun x y => x ∈ E.top ∧ ∃ v, r x v ∧ v - y ∈ F.bot, (E.top.def.app .inl).and (d.comp (r' := (· - · ∈ F.bot)) (F.bot.def.sub .inl .inr)),
    fun m => (total _ m).imp fun y h => ⟨m, y, h.2, by simp⟩, fun ⟨m, v, h, k⟩ => ⟨m, ?_⟩, fun m => ⟨fun ⟨_, v, h, k⟩ => ?_, fun k => ?_⟩⟩,
    fun x m y h => ⟨m, y, h, by simp⟩⟩
  · obtain ⟨u, a, b⟩ := total _ m
    simpa using sub_mem a (F.le (add_mem (null _ (by simp) _ (d.sub b h)) k))
  · simpa using sub_mem (null _ m _ h) k
  · exact ⟨E.le m, (total _ (E.le m)).imp fun v h => ⟨h.2, sub_mem (null _ m _ h.2) k⟩⟩

/-- `∀ x ∈ E.top, f.rel x (pull p x)`, as used in `Converse.selects`, `Converse.incl_selects`. -/
def Arrow.Selects (f : Arrow E F) (p : Map F.shape E.shape) : Prop := ∀ x ∈ E.top, f.rel x (pull p x)

theorem exists_select (p : Map F.shape E.shape) (h : E.top.map p ≤ F.top) (k : E.bot.map p ≤ F.bot) : ∃ f : Arrow E F, f.Selects p :=
  (exists_arrow (def_pull p) (fun _ m => ⟨_, h (Fam.pull_mem p m), rfl⟩) fun _ m _ e => e ▸ k (Fam.pull_mem p m)).imp fun _ h x m => h x m _ rfl

/-- `(exists_select .id Fam.map_id.le Fam.map_id.le).choose`, as used in `Converse.Arrow.id_rel`. -/
def Arrow.id (E : Obj L) : Arrow E E := (exists_select .id Fam.map_id.le Fam.map_id.le).choose

theorem Arrow.id_rel {x} (m : x ∈ E.top) : (id E).rel x x := (exists_select .id Fam.map_id.le Fam.map_id.le).choose_spec x m

theorem Arrow.eq_of_le {f g : Arrow E F} (h : ∀ x y, g.rel x y → f.rel x y) : f = g := ext fun x m => (g.total m).imp fun y k => ⟨h x y k, k⟩

instance : SmallCategory (Obj L) where
  Hom := Arrow
  id := .id
  comp f g := ⟨_, f.defn.comp g.defn, fun m => (f.total m).elim fun y h => (g.total (f.mem h).2).imp fun _ k => ⟨y, h, k⟩,
    fun ⟨_, h, k⟩ => ⟨(f.mem h).1, (g.mem k).2⟩,
    fun m => ⟨fun ⟨_, h, k⟩ => (g.null ((f.null m).1 h)).1 k, fun k => ⟨0, (f.null m).2 (zero_mem _), (g.null (zero_mem _)).2 k⟩⟩⟩
  id_comp f := Arrow.eq_of_le fun x _ h => ⟨x, Arrow.id_rel (f.mem h).1, h⟩
  comp_id f := Arrow.eq_of_le fun _ y h => ⟨y, h, Arrow.id_rel (f.mem h).2⟩
  assoc _ _ _ := Arrow.eq_of_le fun _ _ ⟨y, a, z, b, c⟩ => ⟨z, ⟨y, a, b⟩, c⟩

/-- `(exists_select p h k).choose`, as used in `Converse.selects`, `Converse.incl`. -/
def select (p : Map F.shape E.shape) (h : E.top.map p ≤ F.top) (k : E.bot.map p ≤ F.bot) : E ⟶ F := (exists_select p h k).choose

theorem selects (p : Map F.shape E.shape) (h k) : (select p h k).Selects p := (exists_select p h k).choose_spec

theorem exists_sub (f g : E ⟶ F) : ∃ h : E ⟶ F, ∀ x y y', f.rel x y → g.rel x y' → h.rel x (y - y') := by
  have d : Def₂ fun x y => ∃ u, f.rel x u ∧ ∃ w ∈ E.bot, g.rel (x - w) (u - y) :=
    Def₂.dom (s := .sum _ _) (r := fun z u => f.rel (pull .inl z) u ∧ ∃ w ∈ E.bot, g.rel (pull .inl z - w) (u - pull .inr z)) <|
      (f.defn.app (.comp .inl .inl) .inr).and <| Def₂.dom <| (E.bot.def.app .inr).and <|
        Def.sub g.defn (.comp .inl (.elim (.comp .inl .inl) .inr)) (.elim .inr (.comp .inl (.comp .inl .inr)))
  refine (exists_arrow d (fun x m => ?_) fun x m y ⟨u, a, w, k, b⟩ => ?_).imp fun _ h x y y' a b => h x (f.mem a).1 _ ⟨y, a, 0, by simpa⟩
  · obtain ⟨⟨y, a⟩, y', b⟩ := And.intro (f.total m) (g.total m)
    exact ⟨_, sub_mem (f.mem a).2 (g.mem b).2, y, a, 0, by simpa⟩
  · simpa using sub_mem ((f.null m).1 a) ((g.null (sub_mem m k)).1 b)

instance : Zero (E ⟶ F) := ⟨fun x y => x ∈ E.top ∧ y ∈ F.bot, (E.top.def.app .inl).and (F.bot.def.app .inr), fun m => ⟨0, m, zero_mem _⟩,
  fun h => ⟨h.1, F.le h.2⟩, fun m => and_iff_right (E.le m)⟩
instance : Neg (E ⟶ F) := ⟨fun f => (exists_sub 0 f).choose⟩
instance : Add (E ⟶ F) := ⟨fun f g => (exists_sub f (-g)).choose⟩

variable {f g : E ⟶ F} {x : Vec L E.shape} {y y' : Vec L F.shape}

theorem zero_rel (m : x ∈ E.top) : (0 : E ⟶ F).rel x 0 := ⟨m, zero_mem _⟩
theorem neg_rel (h : f.rel x y) : (-f).rel x (-y) := zero_sub y ▸ (exists_sub 0 f).choose_spec _ _ _ (zero_rel (f.mem h).1) h
theorem add_rel (h : f.rel x y) (k : g.rel x y') : (f + g).rel x (y + y') := sub_neg_eq_add y y' ▸ (exists_sub f (-g)).choose_spec _ _ _ h (neg_rel k)

instance : AddGroup (E ⟶ F) := .ofLeftAxioms
  (fun f g h => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; let ⟨z, c⟩ := h.total m
    ⟨_, add_rel (add_rel a b) c, add_assoc x y z ▸ add_rel a (add_rel b c)⟩)
  (fun f => Arrow.eq_of_le fun _ _ a => by simpa using add_rel (zero_rel (f.mem a).1) a)
  fun f => Arrow.ext fun _ m => (f.total m).elim fun _ a => ⟨0, by simpa using add_rel (neg_rel a) a, zero_rel m⟩

instance : Preadditive (Obj L) where
  homGroup _ _ := ⟨fun f g => Arrow.ext fun _ m => let ⟨x, a⟩ := f.total m; let ⟨y, b⟩ := g.total m; ⟨_, add_rel a b, add_comm x y ▸ add_rel b a⟩⟩
  add_comp _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, _, a, a'⟩ := (f ≫ h).total m; let ⟨_, _, b, b'⟩ := (g ≫ h).total m
    ⟨_, ⟨_, add_rel a b, h.defn.add a' b'⟩, add_rel ⟨_, a, a'⟩ ⟨_, b, b'⟩⟩
  comp_add _ _ _ f g h := Arrow.ext fun _ m => let ⟨_, a⟩ := f.total m; let ⟨_, b⟩ := g.total (f.mem a).2; let ⟨_, c⟩ := h.total (f.mem a).2
    ⟨_, ⟨_, a, add_rel b c⟩, add_rel ⟨_, a, b⟩ ⟨_, a, c⟩⟩

/-- Construction for abelian used in `Converse.le_ker`, `Converse.ker_le`. -/
def ker (f : E ⟶ F) : Fam L E.shape := (Def₂.dom (r := fun x y => f.rel x y ∧ y ∈ (⊥ : Fam L _)) (Def.and f.defn ((Fam.def ⊥).app .inr))).choose
/-- `f.defn.flip.dom.choose`, as used in `Converse.le_range`, `Converse.range_le`. -/
def range (f : E ⟶ F) : Fam L F.shape := f.defn.flip.dom.choose

theorem mem_ker : x ∈ ker f ↔ f.rel x 0 := by unfold ker; generalize_proofs h; exact (h.choose_spec x).trans (by simp)
theorem mem_range : y ∈ range f ↔ ∃ x, f.rel x y := f.defn.flip.dom.choose_spec y
theorem Arrow.ker_iff (f : E ⟶ F) (h : f.rel x y) : x ∈ ker f ↔ y ∈ F.bot := by rw [mem_ker, f.congr h (by simp), sub_zero]

theorem le_ker (f : E ⟶ F) : E.bot ≤ ker f := fun _ m => mem_ker.2 ((f.null m).2 (zero_mem _))
theorem ker_le (f : E ⟶ F) : ker f ≤ E.top := fun _ m => (f.mem (mem_ker.1 m)).1
theorem le_range (f : E ⟶ F) : F.bot ≤ range f := fun _ m => mem_range.2 ⟨0, (f.null (zero_mem _)).2 m⟩
theorem range_le (f : E ⟶ F) : range f ≤ F.top := fun _ m => (f.mem (mem_range.1 m).choose_spec).2
theorem range_comp_le (f : E ⟶ F) (g : F ⟶ G) : range (f ≫ g) ≤ range g := fun _ m => let ⟨_, y, _, h⟩ := mem_range.1 m; mem_range.2 ⟨y, h⟩

theorem comp_eq_zero {g : F ⟶ G} : f ≫ g = 0 ↔ range f ≤ ker g := by
  refine ⟨fun e y m => ?_, fun l => Arrow.ext fun x m => ⟨0, (f.total m).imp fun y h => ⟨h, mem_ker.1 (l (mem_range.2 ⟨x, h⟩))⟩, zero_rel m⟩⟩
  obtain ⟨⟨x, h⟩, z, k⟩ := And.intro (mem_range.1 m) (g.total (range_le f m))
  exact (Arrow.ker_iff g k).2 (show (0 : E ⟶ G).rel x z from e ▸ ⟨y, h, k⟩).2

theorem exists_lift {k : G ⟶ F} (i : ker k ≤ G.bot) (l : range f ≤ range k) : ∃ u, u ≫ k = f := by
  have e {x y} (h : f.rel x y) := mem_range.1 (l (mem_range.2 ⟨x, h⟩))
  exact (exists_arrow (f.defn.comp k.defn.flip) (fun x m => (f.total m).elim fun y h => (e h).imp fun _ a => ⟨(k.mem a).1, y, h, a⟩)
    fun x m z ⟨y, a, b⟩ => i ((Arrow.ker_iff k b).2 ((f.null m).1 a))).imp fun u h =>
      Arrow.eq_of_le fun x y a => (e a).imp fun z b => ⟨h x (f.mem a).1 z ⟨y, a, b⟩, b⟩

theorem exists_desc {q : E ⟶ G} (i : G.top ≤ range q) (l : ker q ≤ ker f) : ∃ u, q ≫ u = f :=
  (exists_arrow (q.defn.flip.comp f.defn) (fun _ m => (mem_range.1 (i m)).elim fun x h => (f.total (q.mem h).1).imp fun _ a => ⟨(f.mem a).2, x, h, a⟩)
    fun _ m _ ⟨_, a, b⟩ => (Arrow.ker_iff f b).1 (l ((Arrow.ker_iff q a).2 m))).imp fun _ h =>
      Arrow.eq_of_le fun x y a => (q.total (f.mem a).1).imp fun z b => ⟨b, h z (q.mem b).2 y ⟨x, b, a⟩⟩

section
variable {X' X Y' Y : Fam L s} {a : X' ≤ X} {b : Y' ≤ Y}

/-- Construction for abelian used in `Converse.incl_rel`, `Converse.ker_incl`. -/
def incl (l' : X' ≤ Y') (l : X ≤ Y) : (⟨s, X', X, a⟩ : Obj L) ⟶ ⟨s, Y', Y, b⟩ := select .id (by simpa) (by simpa)

theorem incl_selects (l' : X' ≤ Y') (l : X ≤ Y) : (incl (a := a) (b := b) l' l).Selects .id := by apply selects

theorem incl_rel {l' : X' ≤ Y'} {l : X ≤ Y} {x y} : (incl (a := a) (b := b) l' l).rel x y ↔ x ∈ X ∧ x - y ∈ Y' :=
  ⟨fun h => ⟨(Arrow.mem _ h).1, (Arrow.congr _ (incl_selects l' l x (Arrow.mem _ h).1) (by simp)).1 h⟩,
    fun h => (Arrow.congr _ (incl_selects l' l x h.1) (by simp)).2 h.2⟩

@[simp] theorem ker_incl (l' : X' ≤ Y') (l : X ≤ Y) : ker (incl (a := a) (b := b) l' l) = X ⊓ Y' :=
  SetLike.ext fun _ => mem_ker.trans (by simp [incl_rel])
@[simp] theorem range_incl (l' : X' ≤ Y') (l : X ≤ Y) : range (incl (a := a) (b := b) l' l) = X ⊔ Y' :=
  SetLike.ext fun y => mem_range.trans (by simp only [incl_rel, Fam.mem_sup, sub_mem_comm_iff (a := y)])

end

theorem exists_sub_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (K : Obj L) (k : K ⟶ E), ker k ≤ K.bot ∧ range k = X :=
  ⟨⟨_, _, X, a⟩, incl (b := E.le) le_rfl b, (ker_incl ..).trans_le inf_le_right, (range_incl ..).trans (sup_eq_left.2 a)⟩

theorem exists_quot_of_le {X} (a : E.bot ≤ X) (b : X ≤ E.top) : ∃ (Q : Obj L) (q : E ⟶ Q), Q.top ≤ range q ∧ ker q = X :=
  ⟨⟨_, X, _, b⟩, incl (a := E.le) a le_rfl, le_sup_left.trans (range_incl ..).ge, (ker_incl ..).trans (inf_eq_right.2 b)⟩

theorem eq_zero_iff : f = 0 ↔ range f ≤ F.bot :=
  ⟨by rintro rfl y m; exact (mem_range.1 m).choose_spec.2, fun l => (Arrow.eq_of_le (f := (0 : E ⟶ F)) fun x _ h => ⟨(f.mem h).1, l (mem_range.2 ⟨x, h⟩)⟩).symm⟩

theorem eq_zero_iff' : f = 0 ↔ E.top ≤ ker f :=
  ⟨by rintro rfl x m; exact mem_ker.2 (zero_rel m), fun l => Arrow.ext fun _ m => ⟨0, mem_ker.1 (l m), zero_rel m⟩⟩

theorem mono_iff : Mono f ↔ ker f ≤ E.bot := by
  refine ⟨fun _ => ?_, fun l => Preadditive.mono_of_cancel_zero _ fun g e => eq_zero_iff.2 ((comp_eq_zero.1 e).trans l)⟩
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_ker f) (ker_le f)
  exact e ▸ eq_zero_iff.1 (zero_of_comp_mono f (comp_eq_zero.2 e.le))

theorem epi_iff : Epi f ↔ F.top ≤ range f := by
  refine ⟨fun _ => ?_, fun l => Preadditive.epi_of_cancel_zero _ fun g e => eq_zero_iff'.2 (l.trans (comp_eq_zero.1 e))⟩
  obtain ⟨Q, q, -, e⟩ := exists_quot_of_le (le_range f) (range_le f)
  exact e ▸ eq_zero_iff'.1 (zero_of_epi_comp f (comp_eq_zero.2 e.ge))

/-- Construction for abelian in terms of `Lin`, `World`. -/
def isKernel {g : F ⟶ G} [Mono f] (e : range f = ker g) : IsLimit (KernelFork.ofι f (comp_eq_zero.2 e.le)) :=
  KernelFork.IsLimit.ofι' _ _ fun _ h => Classical.indefiniteDescription _ (exists_lift (mono_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

/-- Construction for abelian in terms of `Lin`, `World`. -/
def isCokernel {g : F ⟶ G} [Epi g] (e : range f = ker g) : IsColimit (CokernelCofork.ofπ g (comp_eq_zero.2 e.le)) :=
  CokernelCofork.IsColimit.ofπ' _ _ fun _ h => Classical.indefiniteDescription _ (exists_desc (epi_iff.1 ‹_›) (e ▸ comp_eq_zero.1 h))

instance : HasZeroObject (Obj L) := ⟨⟨.unit, ⊥, ⊥, le_rfl⟩, (IsZero.iff_id_eq_zero _).2 (eq_zero_iff.2 (range_le _))⟩

instance : HasLimit (pair E F) := by
  let S : Obj L := ⟨.sum E.shape F.shape, E.bot.comap .inl ⊓ F.bot.comap .inr, E.top.comap .inl ⊓ F.top.comap .inr,
    inf_le_inf ((Fam.gc _).monotone_u E.le) ((Fam.gc _).monotone_u F.le)⟩
  obtain ⟨p : S ⟶ E, hp⟩ := exists_select (E := S) (F := E) .inl ((Fam.gc _).l_le inf_le_left) ((Fam.gc _).l_le inf_le_left)
  obtain ⟨q : S ⟶ F, hq⟩ := exists_select (E := S) (F := F) .inr ((Fam.gc _).l_le inf_le_right) ((Fam.gc _).l_le inf_le_right)
  have lift {G : Obj L} (f : G ⟶ E) (g : G ⟶ F) : ∃ u : G ⟶ S, u ≫ p = f ∧ u ≫ q = g := by
    have top {x y z} (a : f.rel x y) (b : g.rel x z) : join y z ∈ S.top := by simpa [S] using ⟨(f.mem a).2, (g.mem b).2⟩
    obtain ⟨u, h⟩ := exists_arrow (E := G) (F := S) (r := fun x z => f.rel x (pull .inl z) ∧ g.rel x (pull .inr z))
      ((f.defn.app .inl (.comp .inr .inl)).and (g.defn.app .inl (.comp .inr .inr)))
      (fun x m => let ⟨_, a⟩ := f.total m; let ⟨_, b⟩ := g.total m; ⟨_, top a b, a, b⟩) fun x m z => by simp [S, f.null m, g.null m]
    exact ⟨u, Arrow.eq_of_le fun x y a => (g.total (f.mem a).1).elim fun z b => ⟨join y z, h x (f.mem a).1 _ ⟨a, b⟩, hp _ (top a b)⟩,
      Arrow.eq_of_le fun x z b => (f.total (g.mem b).1).elim fun y a => ⟨join y z, h x (f.mem a).1 _ ⟨a, b⟩, hq _ (top a b)⟩⟩
  have uniq {G : Obj L} (u : G ⟶ S) (a : u ≫ p = 0) (b : u ≫ q = 0) : u = 0 := eq_zero_iff.2 fun z m => by
    simpa [S] using ⟨(Arrow.ker_iff p (hp z (range_le u m))).1 (comp_eq_zero.1 a m), (Arrow.ker_iff q (hq z (range_le u m))).1 (comp_eq_zero.1 b m)⟩
  choose u a b using @lift
  exact ⟨_, BinaryFan.IsLimit.mk (BinaryFan.mk (P := S) p q) u a b fun f g v h k => sub_eq_zero.1 (uniq _
    ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (h.trans (a f g).symm))) ((Preadditive.sub_comp ..).trans (sub_eq_zero.2 (k.trans (b f g).symm))))⟩

instance : Abelian (Obj L) where
  has_finite_products := have := hasBinaryProducts_of_hasLimit_pair (Obj L); hasFiniteProducts_of_has_binary_and_terminal
  has_kernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); have := mono_iff.2 i; ⟨_, isKernel e⟩⟩
  has_cokernels := ⟨fun f => let ⟨_, _, i, e⟩ := exists_quot_of_le (le_range f) (range_le f); have := epi_iff.2 i; ⟨_, isCokernel e.symm⟩⟩
  normalMonoOfMono f _ := let ⟨_, _, _, e⟩ := exists_quot_of_le (le_range f) (range_le f); ⟨_, _, _, isKernel e.symm⟩
  normalEpiOfEpi f _ := let ⟨_, _, _, e⟩ := exists_sub_of_le (le_ker f) (ker_le f); ⟨_, _, _, isCokernel e⟩

theorem range_epi_comp (f : E ⟶ F) [Epi f] (g : F ⟶ G) : range (f ≫ g) = range g := (range_comp_le f g).antisymm fun _ m =>
  let ⟨y, h⟩ := mem_range.1 m; mem_range.2 ((mem_range.1 (epi_iff.1 ‹_› (g.mem h).1)).imp fun _ k => ⟨y, k, h⟩)

theorem range_eq_ker {S : ShortComplex (Obj L)} (h : S.ShortExact) : range S.f = ker S.g := by
  obtain ⟨K, k, -, e⟩ := exists_sub_of_le (le_ker S.g) (ker_le S.g)
  have := h.mono_f
  obtain ⟨u, rfl⟩ := h.exact.lift' k (comp_eq_zero.2 e.le)
  exact (comp_eq_zero.1 S.zero).antisymm (e ▸ range_comp_le ..)

end GaussianFoundations.Converse

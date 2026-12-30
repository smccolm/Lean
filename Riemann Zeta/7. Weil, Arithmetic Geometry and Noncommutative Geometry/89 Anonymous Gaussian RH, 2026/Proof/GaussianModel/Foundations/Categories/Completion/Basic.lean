-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Categories.Defs
import GaussianModel.Foundations.Classes.Extension

noncomputable section
namespace GaussianFoundations.Cat
open CategoryTheory MonoidalCategory Function Filter Topology Statement Bridge Lin.Sub
open Colimit (sites countable_sites)
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Statement.Rules C] {L : Lin} [World L]
  {ι : Type} [Finite ι] {X Y : L.Sub ι} {S A : Set Site} {W W' : C} {ε : ℝ}

variable (C) in
/-- `Site × {W : C // Spectator W}`, as used in `Cat.Completion.has_on`, `Cat.Completion.has_mono`. -/
abbrev Letter := Site × {W : C // Spectator W}

variable (C) in
/-- Structure for completion with fields `site`, `inj`. See `Cat.Completion.rename_φ`. -/
structure Renaming where
  /-- Field of `Renaming` used by `Cat.Renaming.exists_away`, `Cat.Renaming.exists_extend`. -/
  site : Letter C → Site
  inj : Injective fun a => (site a, a.2)

namespace Renaming

/-- `(g.site a, a.2)`, as used in `Cat.Renaming.exists_away`, `Cat.Renaming.exists_extend`. -/
@[coe] abbrev toFun (g : Renaming C) (a : Letter C) : Letter C := (g.site a, a.2)
instance : CoeFun (Renaming C) fun _ => Letter C → Letter C := ⟨toFun⟩

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem injective (g : Renaming C) : Injective g := g.inj

/-- Construction for completion used in `Cat.Completion.rename_rename`. -/
def comp (g h : Renaming C) : Renaming C := ⟨fun a => g.site (h a), g.inj.comp h.inj⟩
/-- Construction for completion used in `Cat.Completion.rename_ofPerm`. -/
def ofPerm (g : Equiv.Perm Site) : Renaming C := ⟨fun a => g a.1, g.injective.prodMap injective_id⟩

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem exists_extend (F : Set (Letter C)) (f : Letter C → Site) (i : F.InjOn fun a => (f a, a.2)) (c : (f '' F).Countable) (hA : A.Countable) :
    ∃ g : Renaming C, (∀ a ∈ F, g a = (f a, a.2)) ∧ ∀ a ∉ F, g.site a ∉ A := by
  classical
  obtain ⟨e⟩ : Nonempty (Site ↪ ↥(f '' F ∪ A)ᶜ) := (Cardinal.le_def ..).1 (Cardinal.mk_compl_of_infinite _
    ((c.union hA).le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).ge
  refine ⟨⟨fun a => if a ∈ F then f a else e a.1, fun a b h => ?_⟩, fun a m => by simp [m], fun a m => by simpa [m] using fun h => (e a.1).2 (.inr h)⟩
  obtain ⟨h, k⟩ := Prod.mk.inj h
  split_ifs at h with p q q
  exacts [i p q (Prod.ext h k), ((e b.1).2 (.inl ⟨a, p, h⟩)).elim, ((e a.1).2 (.inl ⟨b, q, h.symm⟩)).elim, Prod.ext (e.injective (Subtype.ext h)) k]

omit [MonoidalCategory C] [SymmetricCategory C] [Rules C] in
theorem exists_away (F : Set (Letter C)) (c : (Prod.fst '' F).Countable) (hA : A.Countable) :
    ∃ g : Renaming C, (∀ a ∈ F, g a = a) ∧ ∀ a ∉ F, g.site a ∉ A := exists_extend F Prod.fst (fun _ _ _ _ => id) c hA

theorem exists_inverse (g : Renaming C) {F : Set (Letter C)} (c : F.Countable) : ∃ h : Renaming C, ∀ a ∈ F, h (g a) = a := by
  have : Nonempty (Letter C) := ⟨(0 : ℝ), _, .unit⟩
  obtain ⟨v, l⟩ := g.injective.hasLeftInverse
  obtain ⟨h, e, -⟩ := exists_extend (g '' F) (fun a => (v a).1)
    (by rintro _ ⟨a, -, rfl⟩ _ ⟨b, -, rfl⟩ e; simp only [l a, l b] at e; exact congrArg g e) ((c.image _).image _) Set.countable_empty
  exact ⟨h, fun a m => (e _ ⟨a, m, rfl⟩).trans (by rw [l])⟩

end Renaming

namespace Completion
variable (K : Completion C L) {l m : List (Letter C)} {F G : Set (Letter C)}

theorem has_mono (h : K.Has l Y) (d : m.Nodup) (sub : l ⊆ m) : K.Has m Y := h.mono (·.2.2) d sub

omit [Rules C] in
theorem bdl_of_has (h : K.Has l Y) : Bdl Y := by obtain ⟨h, X, rfl⟩ := h; exact K.bdl ..

theorem exists_sat (h : K.Has l Y) : ∃ d X, Sat X ⊤ ∧ K.φ l d X = Y := by
  obtain ⟨d, X, rfl⟩ := h
  obtain ⟨Z, le, r, s⟩ := Bridge.exists_sat (le_top (a := X))
  exact ⟨d, Z, s, (eq_of_le_of_rk_le (Lax.mono _ le) (by simp [r])).symm⟩

theorem ht_le (l h) (X : SumSubobject _ ι) : ht (K.φ l h X) ≤ -dgr X := by
  obtain ⟨Z, le, r, s⟩ := Bridge.exists_sat (le_top (a := X))
  rw [eq_of_le_of_rk_le ((K.φ l h).mono le) (by simp [r]), K.ht_eq l h s]; exact neg_le_neg (dgr_le_of_le_of_rnk_le le r.le)

/-- Construction for completion used in `Cat.Frames.Words.constants`. -/
def inWord (l : List (Letter C)) (d : l.Nodup) : Class L where
  Mem Y := K.Has l Y
  top := ⟨d, ⊤, by simp⟩
  inf := by rintro _ _ _ _ ⟨_, X, rfl⟩ ⟨_, Y, rfl⟩; exact ⟨d, _, Hom.map_inf ..⟩
  map := fun ⟨h, _, e⟩ => ⟨h, _, e ▸ Hom.map_map ..⟩
  comap := fun ⟨h, _, e⟩ => ⟨h, _, e ▸ Hom.map_comap ..⟩

/-- Construction for completion used in `Cat.Completion.uses_mono`, `Cat.Completion.uses_rename`. -/
def uses (F : Set (Letter C)) : Class L where
  Mem Y := ∃ l, K.Has l Y ∧ ∀ a ∈ l, a ∈ F
  top := ⟨[], (K.inWord [] .nil).top, by simp⟩
  inf := fun ⟨l, h, p⟩ ⟨m, k, q⟩ => by
    classical
    have d := (l ++ m).nodup_dedup
    exact ⟨_, (K.inWord _ d).inf (K.has_mono h d fun _ h => by simp [h]) (K.has_mono k d fun _ h => by simp [h]),
      fun a h => (List.mem_append.1 (List.mem_dedup.1 h)).elim (p a) (q a)⟩
  map := fun ⟨l, h, p⟩ => ⟨l, (K.inWord l h.1).map h, p⟩
  comap := fun ⟨l, h, p⟩ => ⟨l, (K.inWord l h.1).comap h, p⟩

theorem uses_mono (h : F ⊆ G) : K.uses F ≤ K.uses G := fun _ _ _ ⟨l, k, p⟩ => ⟨l, k, fun a m => h (p a m)⟩

omit [Rules C] in
theorem exists_near (Y : L.Sub ι) (p : 0 < ε) : ∃ l X, K.Has l X ∧ dist X Y < ε := by
  obtain ⟨Z, b, d⟩ := (Degrees.dense (L := L)).exists_dist_lt Y (half_pos p)
  obtain ⟨l, X, h, e, -⟩ := K.dense b _ (half_pos p)
  exact ⟨l, X, h, by linarith [dist_triangle_right X Y Z]⟩

omit [Rules C] in
theorem dense_has : Dense {Y : L.Sub ι | ∃ l, K.Has l Y} := Metric.dense_iff.2 fun Y _ p =>
  let ⟨l, X, h, d⟩ := K.exists_near Y p; ⟨X, d, l, h⟩

omit [Rules C] in
theorem induction {p : L.Sub ι → Prop} (Y) (closed : IsClosed {Y | p Y}) (word : ∀ l h X, p (K.φ l h X)) : p Y :=
  K.dense_has.induction (by rintro _ ⟨l, h, X, rfl⟩; apply word) closed Y

theorem exists_emb {L' : Lin} [Ranked L'] [Complete L'] (K' : Bridge.Cocone (factor C) L') :
    ∃ θ : Emb L L', ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι), θ (K.φ l h X) = K'.φ l h X := by
  let M : Matching L L' :=
    { Rel Y Y' := ∃ l h X, K.φ l h X = Y ∧ K'.φ l h X = Y'
      top := ⟨[], .nil, ⊤, by simp⟩
      inf := by
        rintro ι _ _ _ _ _ ⟨l, h, X, rfl, rfl⟩ ⟨m, k, Y, rfl, rfl⟩
        obtain ⟨s, d, a, b⟩ := Bridge.Cocone.exists_union l m
        obtain ⟨_, _, -, -, a⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) h d a
        obtain ⟨_, _, -, -, b⟩ := Bridge.Cocone.exists_move (U := factor C) (·.2.2) k d b
        rw [← a, ← a, ← b, ← b]; exact ⟨s, d, _, Hom.map_inf .., Hom.map_inf ..⟩
      map := by rintro ι κ _ _ f _ _ ⟨l, h, X, rfl, rfl⟩; exact ⟨l, h, X.map f, by simp⟩
      comap := by rintro ι κ _ _ f _ _ ⟨l, h, X, rfl, rfl⟩; exact ⟨l, h, X.comap f, by simp⟩
      rk_eq := by rintro ι _ _ _ ⟨l, h, X, rfl, rfl⟩; simp }
  obtain ⟨θ, e⟩ := M.exists_pEmb le_rfl
  have r {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι) : M.Rel (K.φ l h X) (K'.φ l h X) := ⟨l, h, X, rfl, rfl⟩
  exact ⟨θ.closure.compEmb (.id L) fun ι _ Y => K.induction (p := fun Y => M.dom.closure Y) Y isClosed_closure fun l h X => subset_closure ⟨_, r l h X⟩,
    fun l h X => (θ.closure_apply ⟨_, r l h X⟩).trans (e (r l h X))⟩

/-- Construction for completion used in `Cat.Completion.rename_φ`, `Cat.Completion.rename_on`. -/
def rename (g : Renaming C) : Emb L L := (K.exists_emb (K.renamed g.injective fun _ => rfl)).choose

theorem rename_φ (g : Renaming C) (l h) (X : SumSubobject _ ι) :
    K.rename g (K.φ l h X) = K.φ (l.map g) (h.map g.injective) (push (eqToHom (word_map (U := factor C) (g := g) (fun _ => rfl) l)) X) :=
  (K.exists_emb (K.renamed g.injective fun _ => rfl)).choose_spec ..

theorem rename_ofPerm (g) (Y : L.Sub ι) : K.rename (.ofPerm g) Y = perm g Y :=
  K.induction (p := fun Y => K.rename (.ofPerm g) Y = perm g Y) Y (isClosed_eq (by fun_prop) (by fun_prop))
    fun _ _ _ => (K.rename_φ ..).trans (K.perm_φ ..).symm

theorem rename_rename (g h) (Y : L.Sub ι) : K.rename g (K.rename h Y) = K.rename (g.comp h) Y :=
  K.induction (p := fun Y => K.rename g (K.rename h Y) = K.rename (g.comp h) Y) Y (isClosed_eq (by fun_prop) (by fun_prop)) fun l d X => by
    simp only [rename_φ, push_push, eqToHom_trans]; exact K.cast_eq (by rw [List.map_map]; rfl) ..

theorem has_rename (g : Renaming C) (h : K.Has l Y) : K.Has (l.map g) (K.rename g Y) := by
  obtain ⟨h, X, rfl⟩ := h; exact ⟨_, _, (K.rename_φ ..).symm⟩

theorem has_perm (g : Equiv.Perm Site) (h : K.Has l Y) : K.Has (l.map (Prod.map g id)) (perm g Y) := K.rename_ofPerm g Y ▸ K.has_rename (.ofPerm g) h

theorem uses_rename {g : Renaming C} (h : K.uses F Y) (e : ∀ a ∈ F, g a ∈ G) : K.uses G (K.rename g Y) :=
  h.elim fun _ h => ⟨_, K.has_rename g h.1, List.forall_mem_map.2 fun a m => e a (h.2 a m)⟩

theorem rename_congr {g g' : Renaming C} (h : (K.uses F).closure Y) (e : ∀ a ∈ F, g a = g' a) : K.rename g Y = K.rename g' Y := by
  refine (Class.closed_equalizer (K.rename g) (K.rename g')).closure_le.2 ?_ h
  rintro ι _ _ ⟨l, ⟨d, X, rfl⟩, p⟩
  exact (K.rename_φ ..).trans ((K.cast_eq (List.map_congr_left fun a m => e a (p a m)) ..).trans (K.rename_φ ..).symm)

theorem rename_fixed {g : Renaming C} (h : (K.uses F).closure Y) (e : ∀ a ∈ F, g a = a) : K.rename g Y = Y := by
  rw [K.rename_congr (g' := .ofPerm 1) h e, rename_ofPerm, perm_one]

theorem has_fixed {g : Renaming C} (h : K.Has l Y) (e : ∀ a ∈ l, g a = a) : K.rename g Y = Y :=
  K.rename_fixed (F := {a | a ∈ l}) (subset_closure ⟨l, h, fun _ => id⟩) e

theorem has_on (h : K.Has l Y) (sub : ∀ a ∈ l, a.1 ∈ S) : On S Y := ⟨sites l, Set.image_subset_iff.2 sub, countable_sites l, fun g e => by
  rw [← K.rename_ofPerm]; exact K.has_fixed h fun a m => Prod.ext (e _ ⟨a, m, rfl⟩) rfl⟩

theorem on_sites (h : K.Has l Y) : On (sites l) Y := K.has_on h fun a m => ⟨a, m, rfl⟩

theorem exists_support (o : On S Y) (hA : A.Countable) :
    ∃ F : Set (Letter C), F.Countable ∧ (∀ a ∈ F, a.1 ∈ A → a.1 ∈ S) ∧ (K.uses F).closure Y := by
  obtain ⟨X, h, t⟩ := mem_closure_iff_seq_limit.1 (K.dense_has Y)
  choose l h using h
  obtain ⟨T, sub, c, e⟩ := o
  have b := Set.countable_iUnion fun n => (l n).finite_toSet.countable
  obtain ⟨g, fix, k⟩ := exists_copy c ((b.image Prod.fst).mono Set.sdiff_subset) hA Set.disjoint_sdiff_right
  refine ⟨_, b.image (Prod.map g id), ?_, e g fix ▸ mem_closure_of_tendsto (((perm g).continuous.tendsto Y).comp t) (.of_forall fun n =>
    ⟨_, K.has_perm g (h n), List.forall_mem_map.2 fun a m => ⟨a, Set.mem_iUnion.2 ⟨n, m⟩, rfl⟩⟩)⟩
  rintro _ ⟨a, m, rfl⟩ n
  by_cases p : a.1 ∈ T
  exacts [by simpa [fix _ p] using sub p, (Set.disjoint_left.1 k n ⟨a.1, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩).elim]

theorem rename_congr_on {g g' : Renaming C} (o : On S Y) (e : ∀ a : Letter C, a.1 ∈ S → g a = g' a) : K.rename g Y = K.rename g' Y := by
  classical
  obtain ⟨F, c, -, h⟩ := K.exists_support o Set.countable_empty
  obtain ⟨G, c', p, h'⟩ := K.exists_support o ((c.union ((c.image g).preimage g'.injective)).image Prod.fst)
  have key {a b} (m : a ∈ F) (n : b ∈ G) (q : g a = g' b) : a = b := g.injective (q.trans (e b (p b n ⟨b, .inr ⟨a, m, q⟩, rfl⟩)).symm)
  obtain ⟨k, q, -⟩ := Renaming.exists_extend (F ∪ G) (fun a => if a ∈ F then g.site a else g'.site a) (fun a m b n q => by
    dsimp only at q; split_ifs at q with x y y
    exacts [g.injective q, key x (n.resolve_left y) q, (key y (m.resolve_left x) q.symm).symm, g'.injective q]) ((c.union c').image _) Set.countable_empty
  refine (K.rename_congr (g' := k) h fun a m => by rw [q a (.inl m), ite_eq_left m]).trans (K.rename_congr h' fun a m => ?_)
  rw [q a (.inr m)]; split_ifs with n
  exacts [e a (p a m ⟨a, .inl n, rfl⟩), rfl]

theorem rename_on {g : Renaming C} (o : On S Y) (e : ∀ a : Letter C, a.1 ∈ S → g a = a) : K.rename g Y = Y := by
  rw [K.rename_congr_on (g' := .ofPerm 1) o e, rename_ofPerm, perm_one]

theorem rename_le_iff (g : Renaming C) {c : ℝ} : Bdl (K.rename g Y) ∧ ht (K.rename g Y) ≤ c ↔ Bdl Y ∧ ht Y ≤ c := by
  have key g {Y : L.Sub ι} (h : Bdl Y ∧ ht Y ≤ c) : Bdl (K.rename g Y) ∧ ht (K.rename g Y) ≤ c := bdl_and_height_le_of_approximation fun ε p => by
    obtain ⟨l, _, x, near, low⟩ := K.dense h.1 ε p
    obtain ⟨d, X, s, rfl⟩ := K.exists_sat x
    refine ⟨_, K.bdl_of_has (K.has_rename g x), by simpa using near.le, ?_⟩
    grw [rename_φ, K.ht_le, size_push, ← K.ht_eq l d s, low, h.2]
  obtain ⟨F, n, -, h⟩ := K.exists_support (on_univ Y) Set.countable_empty
  obtain ⟨k, e⟩ := g.exists_inverse n
  exact ⟨fun p => by simpa only [rename_rename, K.rename_fixed (g := k.comp g) h e] using key k p, key g⟩

@[simp] theorem bundle_rename (g) : Bdl (K.rename g Y) ↔ Bdl Y :=
  ⟨fun h => ((K.rename_le_iff g).1 ⟨h, le_rfl⟩).1, fun h => ((K.rename_le_iff g).2 ⟨h, le_rfl⟩).1⟩

theorem ht_rename (g) (h : Bdl Y) : ht (K.rename g Y) = ht Y := eq_of_forall_ge_iff fun c => by simpa [h] using K.rename_le_iff (Y := Y) (c := c) g

@[simp] theorem neutral_rename (g) : Neutral (K.rename g Y) ↔ Neutral Y := by rw [neutral_iff_le, neutral_iff_le, rename_le_iff]

theorem exists_away (h : K.Has l X) (o : On S Y) (hA : A.Countable) :
    ∃ g : Equiv.Perm Site, perm g Y = Y ∧ K.uses {a | a.1 ∈ A → a.1 ∈ S ∧ a ∈ l} (perm g X) := by
  obtain ⟨T, sub, t, e⟩ := o
  obtain ⟨g, fix, k⟩ := exists_copy t ((countable_sites l).mono Set.sdiff_subset) hA Set.disjoint_sdiff_right
  refine ⟨g, e g fix, _, K.has_perm g h, List.forall_mem_map.2 fun a m n => ?_⟩
  by_cases p : a.1 ∈ T
  exacts [by simpa [Prod.map, fix _ p, m] using sub p, (Set.disjoint_left.1 k n ⟨a.1, ⟨⟨a, m, rfl⟩, p⟩, rfl⟩).elim]

theorem has_chart (s) (h : Spectator W) (X : SumSubobject W ι) : K.Has [(s, ⟨W, h⟩)] (K.chart s h X) := ⟨_, _, rfl⟩

theorem on_chart (s) (h : Spectator W) (X : SumSubobject W ι) : On {s} (K.chart s h X) := K.has_on (K.has_chart ..) (by simp)

@[simp] theorem perm_chart (g s) (h : Spectator W) (X : SumSubobject W ι) : perm g (K.chart s h X) = K.chart (g s) h X :=
  (K.perm_φ ..).trans (congrArg _ (push_id _))

@[simp] theorem rename_chart (g s) (h : Spectator W) (X : SumSubobject W ι) : K.rename g (K.chart s h X) = K.chart (g.site (s, ⟨W, h⟩)) h X :=
  (K.rename_φ ..).trans (congrArg _ (push_id _))

theorem chart_mem_bdl (s) (h : Spectator W) (X : SumSubobject W ι) : Bdl (K.chart s h X) := K.bdl ..

theorem ht_chart (s) (h : Spectator W) {X : SumSubobject W ι} (x : Sat X ⊤) : ht (K.chart s h X) = -dgr X :=
  (K.ht_eq [(s, ⟨W, h⟩)] _ (push_top (ι := ι) (ρ_ W).inv ▸ x.push _)).trans (by simp)

end Completion
end GaussianFoundations.Cat

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CategoriesAndStructures.SymmetricCoherence
import GaussianModel.Foundations.CategoriesAndStructures.DegreesFromCharts
import GaussianModel.Foundations.Ultralimits.Completeness

noncomputable section
namespace GaussianFoundations.Bridge
open CategoryTheory MonoidalCategory Lin.Sub Statement Filter
variable {C : Type} [SmallCategory C] [Abelian C] [MonoidalCategory C] [SymmetricCategory C] [Numbers C] [Rules C]
  {J ι κ : Type} [Finite ι] [Finite κ] {U : J → C} {a : J} {l l' m n s : List J} {A B S W W' : C} {L L' : Lin} [Ranked L] [Ranked L']

theorem constant_of_inj (h : IsConstant W) {f : ι → (A ⟶ W)} (hf : Function.Injective (ev f)) (d : degree A = 0) : IsConstant A :=
  constant_iff.2 ⟨bundle_of_inj h.1 hf, d, (isQuot_im hf).near_iff.2 fun Z _ _ => by simpa using dgr_nonpos_of_isConstant h Z⟩

theorem spectator_word (h : ∀ a, Spectator (U a)) : ∀ l, Spectator (word U l)
  | [] => .unit
  | a :: l => (h a).tensor (spectator_word h l)

/-- Construction for infinite product used in `Bridge.Chart.pull_apply`, `Cat.realizes_pull`. -/
def Chart.pull (c : Chart L W) (u : W' ⟶ W) [IsIso u] : Chart L W' := ⟨c.toHom.comp (pushHom u),
  ⟨constant_of_inj c.spec.const (ev_unit_inj u) ((adds_iso _ u).trans c.spec.degree), (adds_iso _ u).trans c.spec.rank⟩, by simp⟩

@[simp] theorem Chart.pull_apply (c : Chart L W) (u : W' ⟶ W) [IsIso u] (X : SumSubobject W' ι) : c.pull u X = c (push u X) := rfl

theorem push_sw_up_up (X : SumSubobject W ι) : push (sw A B W) (up A (up B X)) = up B (up A X) := by
  obtain ⟨E, f, -, rfl⟩ := exists_im X
  simp only [up_im, push_im]; exact im_eq_im (sw A B E) fun _ => whiskerLeft_comp_tensorSwap ..

variable (U s) in
/-- Stands in the construction of infinite product. See `Bridge.Stands.cons`. -/
inductive Stands (Y : SumSubobject (word U s) ι) : ∀ l, SumSubobject (word U l) ι → Prop
  | base {l : List J} {f X} : Canon U l s f → push f X = Y → Stands Y l X
  | step (a : J) {l : List J} {X} : Stands Y (a :: l) (up (U a) X) → Stands Y l X

namespace Stands
variable {Y Y' : SumSubobject (word U s) ι} {X : SumSubobject (word U l) ι}

omit [Numbers C] [Rules C] in
theorem subperm (h : Stands U s Y l X) : l.Subperm s := by
  induction h with
  | base c => exact c.perm.subperm
  | step a _ h => exact (List.sublist_cons_self ..).subperm.trans h

theorem canon {f X'} (h : Stands U s Y l X) (c : Canon U l' l f) (e : push f X' = X) : Stands U s Y l' X' := by
  induction h generalizing l' with
  | base c' e' => exact .base (c.trans c') (by rw [← push_push, e, e'])
  | step a _ h => exact .step a (h (c.cons a) (by rw [← e, up_push]))

theorem cons (h : Stands U s Y l X) (m : a ∈ s) (n : a ∉ l) : Stands U s Y (a :: l) (up (U a) X) := by
  induction h with
  | base c => exact (n (c.perm.symm.subset m)).elim
  | step b k h =>
    obtain rfl | e := eq_or_ne a b
    exacts [k, .step b ((h (by simp [e, n])).canon (.swap ..) (push_sw_up_up _))]

theorem unique (d : s.Nodup) (h : Stands U s Y l X) (k : Stands U s Y' l X) : Y = Y' := by
  have new {a l X Y} (h : Stands (ι := ι) U s Y (a :: l) X) : a ∈ s ∧ a ∉ l :=
    ⟨h.subperm.subset (by simp), h.subperm.elim fun _ p => (p.1.nodup (p.2.nodup d)).notMem⟩
  induction h with
  | base c e =>
    cases k with
    | base c' e' => rw [← e, ← e', c.unique c' d]
    | step a k => exact ((new k).2 (c.perm.symm.subset (new k).1)).elim
  | step a h ih => exact ih (k.cons (new h).1 (new h).2)

theorem exists_chart (sp : ∀ a, Spectator (U a)) (c : Chart L (word U s)) (p : (m ++ l).Perm s) :
    ∃ e : Chart L (word U l), ∀ {ι : Type} [Finite ι] (X : SumSubobject (word U l) ι), ∃ Y, Stands U s Y l X ∧ c Y = e X := by
  induction m generalizing l with
  | nil =>
    obtain ⟨f, k⟩ := exists_canon U (l := l) p
    have := k.isIso
    exact ⟨c.pull f, fun X => ⟨_, .base k rfl, rfl⟩⟩
  | cons a m h =>
    obtain ⟨e, h⟩ := h (l := a :: l) (List.perm_middle.trans p)
    have b := spectator_word sp l
    exact ⟨⟨e.toHom.comp (upHom (sp a) b.bundle), b, fun X => (e.rk_eq _).trans (subobjectRank_up (sp a) b.bundle X)⟩,
      fun X => (h (up (U a) X)).imp fun Y h => ⟨.step a h.1, h.2⟩⟩

end Stands

theorem exists_append (d : l.Nodup) (h : l ⊆ s) : ∃ m, (m ++ l).Perm s := by
  classical exact ⟨_, List.perm_append_comm.trans (List.subperm_append_diff_self_of_count_le fun a _ => (d.subperm h).count_le a)⟩

variable (U L) in
/-- Structure for infinite product with fields `φ`, `cons`, `canon`. See `Bridge.exists_cocone`. -/
structure Cocone where
  /-- Field of `Cocone` used by `Bridge.Cocone.cast_eq`, `Bridge.Cocone.join_left`. -/
  φ (l : List J) : l.Nodup → Chart L (word U l)
  cons {ι : Type} [Finite ι] {a : J} {l : List J} (h h') (X : SumSubobject (word U l) ι) : φ (a :: l) h (up (U a) X) = φ l h' X
  canon {ι : Type} [Finite ι] {l l' : List J} {f} (h' h) (X : SumSubobject (word U l) ι) : Canon U l l' f → φ l' h' (push f X) = φ l h X

theorem exists_cocone (sp : ∀ a, Spectator (U a)) : ∃ (L : Lin) (_ : Ranked L), Nonempty (Cocone U L) := by
  classical
  let r (s : Finset J) := (spectator_word sp s.toList).prerank
  let c s : Chart (r s).Quot (word U s.toList) := ⟨(r s).proj, spectator_word sp _, (r s).rk_proj⟩
  let 𝒰 : Ultrafilter (Finset J) := .of atTop
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun s => (r s).Quot
  let v {ι} [Finite ι] l (X : SumSubobject (word U l) ι) s := c s (Classical.epsilon (Stands U s.toList · l X))
  have hv {ι} [Finite ι] {l} {X : SumSubobject (word U l) ι} {s Y} (h : Stands U s.toList Y l X) : v l X s = c s Y :=
    congrArg (c s ·) ((Classical.epsilon_spec (p := (Stands U s.toList · l X)) ⟨Y, h⟩).unique s.nodup_toList h)
  clear_value v
  have ev {l : List J} (d : l.Nodup) : ∀ᶠ s in 𝒰, ∃ e : Chart (r s).Quot (word U l),
      ∀ {ι : Type} [Finite ι] (X : SumSubobject (word U l) ι), v l X s = e X ∧ ∃ Y, Stands U s.toList Y l X := by
    refine Ultrafilter.of_le _ ((eventually_ge_atTop l.toFinset).mono fun s h => ?_)
    obtain ⟨m, p⟩ := exists_append d (s := s.toList) fun a m => by simpa using h (List.mem_toFinset.2 m)
    exact (Stands.exists_chart sp (c s) p).imp fun e h ι _ X => (h X).elim fun Y h => ⟨(hv h.1).trans h.2, Y, h.1⟩
  refine ⟨L, _, ⟨fun l d => ⟨.mk' (fun X => Λ.lim (v l X)) (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, spectator_word sp l, fun X => ?_⟩,
    fun h _ X => ?_, fun h _ X k => ?_⟩⟩
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_inf trivial trivial)
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_map _ trivial)
  · exact (Λ.lim_congr ((ev d).mono fun s ⟨e, h⟩ => by simp [h])).trans (Λ.lim_comap _ trivial)
  · exact tendsto_nhds_unique (Λ.tendsto_rk _) (tendsto_const_nhds.congr' ((ev d).mono fun s ⟨e, h⟩ => by simp [h]))
  · exact Λ.lim_congr ((ev h).mono fun s ⟨e, h⟩ => (h _).2.elim fun Y h => (hv h).trans (hv (.step _ h)).symm)
  · exact Λ.lim_congr ((ev h).mono fun s ⟨e, h⟩ => (h _).2.elim fun Y h => (hv h).trans (hv (h.canon k rfl)).symm)

namespace Cocone
variable (K : Cocone U L)

theorem join_right {f} (j : Join U m l n f) (h h') (X : SumSubobject (word U l) ι) : K.φ n h (push f (up _ X)) = K.φ l h' X := by
  obtain ⟨E, g, -, rfl⟩ := exists_im X
  induction j with
  | nil l => rw [up_im, push_im, im_eq_im (λ_ E).hom (f := g) (by simp)]
  | cons a j ih =>
    rw [← ih h.of_cons h', ← K.cons h]; simp only [up_im, push_im]
    congr 1; exact im_eq_im (α_ _ _ _).hom (by simp)

theorem join_left (m l : List J) : ∃ n f, Join U m l n f ∧
    ∀ {ι : Type} [Finite ι] (h h') {A} (g : ι → (A ⟶ word U m)), K.φ n h (im fun i => g i ▷ _ ≫ f) = K.φ m h' (im g) := by
  induction l with
  | nil => exact ⟨_, _, join_nil m, fun h _ A g => by rw [im_eq_im (ρ_ A).hom (f := g) (by simp)]⟩
  | cons a l ih =>
    obtain ⟨n, f, j, ih⟩ := ih
    obtain ⟨n', f', u, j, c, e⟩ := j.insert a
    refine ⟨n', f', j, fun h h' A g => ?_⟩
    have d := c.perm.nodup h
    rw [← ih d.of_cons h', ← K.cons d, ← K.canon d h _ c]; simp only [up_im, push_im]
    congr 1; refine im_eq_im (sw A (U a) _) fun i => ?_
    simpa [e] using tensorSwap_naturality_assoc (g i) (𝟙 (U a)) (𝟙 _) (U a ◁ f)

theorem exists_move (sp : ∀ a, Spectator (U a)) (h : l.Nodup) (h' : s.Nodup) (sub : l ⊆ s) : ∃ (S : C) (f : S ⊗ word U l ⟶ word U s),
    Spectator S ∧ IsIso f ∧ ∀ {L : Lin} [Ranked L] (K : Cocone U L) {ι : Type} [Finite ι] (X : SumSubobject _ ι), K.φ s h' (push f (up S X)) = K.φ l h X := by
  obtain ⟨m, p⟩ := exists_append h sub
  obtain ⟨n, f, j⟩ : ∃ n f, Join U m l n f := ⟨_, exists_join U m l⟩
  rw [← j.eq] at p
  obtain ⟨g, c⟩ := exists_canon U p
  have := c.isIso; have := j.isIso
  exact ⟨_, f ≫ g, spectator_word sp m, inferInstance, fun K ι _ X => by rw [← push_push, K.canon _ (p.symm.nodup h') _ c, K.join_right j]⟩

/-- Construction for infinite product used in `Cat.Completion.rename`. -/
def renamed {g : J → J} (i : g.Injective) (e : ∀ a, U a = U (g a)) : Cocone U L := by
  refine ⟨fun l h => (K.φ (l.map g) (h.map i)).pull (eqToHom (word_map e l)), fun {ι _ a l} h h' X => ?_, fun {ι _ l l' f} h' h X c => ?_⟩
  · have key {A B W W' : C} (p : A = B) (q : W = W') (X : SumSubobject W ι) :
        push (eqToHom (congrArg₂ (fun A B : C => A ⊗ B) p q)) (up A X) = up B (push (eqToHom q) X) := by subst p q; simp
    exact (congrArg (K.φ (g a :: l.map g) (h.map i) ·) (key (e a) (word_map e l) X)).trans (K.cons ..)
  · obtain ⟨f', c, k⟩ := c.map e
    rw [Chart.pull_apply, Chart.pull_apply, ← K.canon (h'.map i) _ _ c, (conj_eqToHom_iff_heq f f' (word_map e l) (word_map e l')).2 k]; simp

omit [Rules C] in
theorem cast_eq {h k} (e : l = m) (p : W = word U l) (q) (X : SumSubobject W ι) : K.φ l h (push (eqToHom p) X) = K.φ m k (push (eqToHom q) X) := by
  subst e; rfl

/-- `∃ h X, K.φ l h X = Y`, as used in `Bridge.Cocone.Has.mono`, `Cat.Frames.Over.has`. -/
def Has (l : List J) (Y : L.Sub ι) : Prop := ∃ h X, K.φ l h X = Y

variable (sp : ∀ a, Spectator (U a))
include sp

variable {K} in
theorem Has.mono {Y : L.Sub ι} (h : K.Has l Y) (d : s.Nodup) (sub : l ⊆ s) : K.Has s Y := by
  obtain ⟨h, X, rfl⟩ := h
  obtain ⟨S, f, -, -, e⟩ := exists_move sp h d sub
  exact ⟨d, _, e K X⟩

omit sp in
theorem exists_union (l m : List J) : ∃ s : List J, s.Nodup ∧ l ⊆ s ∧ m ⊆ s := by
  classical exact ⟨(l ++ m).dedup, List.nodup_dedup _, fun _ h => by simp [h], fun _ h => by simp [h]⟩

/-- Construction for infinite product in terms of `Statement.Numbers`, `Statement.Rules`. -/
def range : Class L where
  Mem Y := ∃ l, K.Has l Y
  top := ⟨[], .nil, ⊤, by simp⟩
  inf := fun ⟨l, h⟩ ⟨m, k⟩ => by
    obtain ⟨s, d, a, b⟩ := exists_union l m
    obtain ⟨⟨_, X, rfl⟩, _, Y, rfl⟩ := And.intro (h.mono sp d a) (k.mono sp d b)
    exact ⟨s, d, _, Hom.map_inf ..⟩
  map := fun ⟨l, h, X, e⟩ => ⟨l, h, _, e ▸ Hom.map_map ..⟩
  comap := fun ⟨l, h, X, e⟩ => ⟨l, h, _, e ▸ Hom.map_comap ..⟩

end Cocone

variable (U L) in
/-- Structure for infinite product with fields `spec`, `onto`. See `Bridge.exists_colimit`. -/
structure Colimit extends Cocone U L where
  spec (a : J) : Spectator (U a)
  onto {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ l, toCocone.Has l Y

theorem exists_colimit (sp : ∀ a, Spectator (U a)) : ∃ (L : Lin) (_ : Ranked L), Nonempty (Colimit U L) := by
  obtain ⟨L, _, ⟨K⟩⟩ := exists_cocone sp
  let R := K.range sp
  have this (l h) : ∃ c : Chart R.lin (word U l), ∀ {ι : Type} [Finite ι] (X : SumSubobject _ ι), R.incl (c X) = K.φ l h X :=
    ⟨⟨.mk' (fun X => R.toLin (K.φ l h X) ⟨l, h, X, rfl⟩) (fun _ _ => R.incl_eq_iff.1 (Hom.map_inf (K.φ l h).toHom ..))
      (fun _ _ => R.incl_eq_iff.1 ((K.φ l h).map_map ..)) fun _ _ => R.incl_eq_iff.1 ((K.φ l h).map_comap ..), (K.φ l h).spec, (K.φ l h).rk_eq⟩, fun _ => rfl⟩
  choose φ e using this
  exact ⟨R.lin, inferInstance, ⟨⟨φ, fun h h' X => R.incl_eq_iff.1 (by rw [e, e, K.cons]), fun _ _ X c => R.incl_eq_iff.1 (by rw [e, e, K.canon _ _ _ c])⟩,
    sp, fun Y => (R.incl_mem Y).imp fun l ⟨h, X, k⟩ => ⟨h, X, R.incl_eq_iff.1 (by rw [e, k])⟩⟩⟩

namespace Colimit
variable (K : Colimit U L)

theorem exists_emb (K' : Cocone U L') : ∃ θ : Emb L L', ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι), θ (K.φ l h X) = K'.φ l h X := by
  have {ι : Type} [Finite ι] (Y : L.Sub ι) : ∃ Y', ∀ l h X, K.φ l h X = Y → Y' = K'.φ l h X := by
    obtain ⟨l, h, X, rfl⟩ := K.onto Y
    refine ⟨K'.φ l h X, fun m k Y e => ?_⟩
    obtain ⟨s, d, a, b⟩ := Cocone.exists_union l m
    obtain ⟨⟨_, _, -, -, a⟩, _, _, -, -, b⟩ := And.intro (Cocone.exists_move K.spec h d a) (Cocone.exists_move K.spec k d b)
    replace e := e.symm
    rw [← a, ← b, ← dist_eq_zero, dist_eq_rk, ← Hom.map_sup, ← Hom.map_inf, Chart.rk_eq, Chart.rk_eq] at e ⊢; exact e
  choose θ h using @this
  have e {ι : Type} [Finite ι] (l d) (X : SumSubobject _ ι) := h _ l d X rfl
  refine ⟨⟨.mk' θ (fun X Y => ?_) (fun f X => ?_) fun f X => ?_, fun X => show rk (θ X) = _ from ?_⟩, e⟩
  · obtain ⟨l, d, Z, k⟩ := K.onto (X.prod Y)
    rw [show X = K.φ l d (Z.map .fst) by simp [k], show Y = K.φ l d (Z.map .snd) by simp [k], ← Hom.map_inf, e, e, e, Hom.map_inf]
  all_goals obtain ⟨l, d, X, rfl⟩ := K.onto X
  · rw [← Hom.map_map, e, e, Hom.map_map]
  · rw [← Hom.map_comap, e, e, Hom.map_comap]
  · simp [e]

/-- Construction for infinite product used in `Bridge.Colimit.mem_atlas`, `Bridge.Colimit.atlasDegree_move`. -/
def atlas : Atlas C L where
  Mem {W} c := ∃ (l : List J) (h : l.Nodup) (f : W ⟶ word U l) (_ : IsIso f), c = (K.φ l h).pull f
  cover Y := by obtain ⟨l, h, X, rfl⟩ := K.onto Y; exact ⟨_, _, X, ⟨l, h, 𝟙 _, inferInstance, rfl⟩, by simp⟩
  directed := by
    rintro W W' _ _ ⟨l, h, f, _, rfl⟩ ⟨m, k, g, _, rfl⟩
    obtain ⟨s, d, a, b⟩ := Cocone.exists_union l m
    have key {W l} h (f : W ⟶ word U l) [IsIso f] (a : l ⊆ s) : ((K.φ l h).pull f).ExtendsBySpectator ((K.φ s d).pull (𝟙 _)) := by
      obtain ⟨S, u, sp, _, e⟩ := Cocone.exists_move K.spec h d a
      exact ⟨S, S ◁ f ≫ u, sp, inferInstance, fun X => by simp [← e, up_push]⟩
    exact ⟨_, _, ⟨s, d, 𝟙 _, inferInstance, rfl⟩, key h f a, key k g b⟩

theorem exists_rename {g : J → J} (i : g.Injective) (e : ∀ a, U a = U (g a)) : ∃ θ : Emb L L, ∀ {ι : Type} [Finite ι] (l h) (X : SumSubobject _ ι),
    θ (K.φ l h X) = K.φ (l.map g) (h.map i) (push (eqToHom (word_map e l)) X) := K.exists_emb (K.renamed i e)

end Colimit
end GaussianFoundations.Bridge

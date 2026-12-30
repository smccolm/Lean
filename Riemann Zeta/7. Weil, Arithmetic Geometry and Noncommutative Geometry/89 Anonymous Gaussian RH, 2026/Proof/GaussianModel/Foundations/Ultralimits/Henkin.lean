-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L : Lin} {ι κ : Type} [Finite ι] [Finite κ]

/-- Structure for henkin with fields including `le`, `of_le`, `trans`, `le_inf`. See `Null.inf`. -/
structure Null (L : Lin) where
  /-- Field of `Null` used by `Null.proj_le_iff`, `Null.inf`. -/
  le : ∀ {ι : Type} [Finite ι], L.Sub ι → L.Sub ι → Prop
  of_le {ι : Type} [Finite ι] {X Y : L.Sub ι} : X ≤ Y → le X Y
  trans {ι : Type} [Finite ι] {X Y Z : L.Sub ι} : le X Y → le Y Z → le X Z
  le_inf {ι : Type} [Finite ι] {X Y Z : L.Sub ι} : le X Y → le X Z → le X (Y ⊓ Z)
  map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub ι} : le X Y → le (X.map f) (Y.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X Y : L.Sub κ} : le X Y → le (X.comap f) (Y.comap f)

theorem Null.inf (N : Null L) {X X' Y Y' : L.Sub ι} (h : N.le X Y) (h' : N.le X' Y') : N.le (X ⊓ X') (Y ⊓ Y') :=
  N.le_inf (N.trans (N.of_le inf_le_left) h) (N.trans (N.of_le inf_le_right) h')

theorem Null.sup (N : Null L) {X X' Y Y' : L.Sub ι} (h : N.le X Y) (h' : N.le X' Y') : N.le (X ⊔ X') (Y ⊔ Y') := by
  simp only [Lin.Sub.sup_eq_map]; exact N.map _ (N.inf (N.comap _ h) (N.comap _ h'))

theorem Mat.exists_finite {V : Type} (t : Mat V ι) : ∃ (n : ℕ) (e : Fin n → V) (g : Mat (Fin n) ι), e.Injective ∧
    ∀ (M : Type) [AddCommGroup M] (x : V → M), t.app x = g.app fun j => x (e j) := by
  obtain ⟨n, e, inj, he⟩ := (Set.finite_iUnion fun i => (t.row i).support.finite_toSet).fin_param
  refine ⟨n, e, t.comp (.extend e), inj, fun M _ x => funext fun i => ?_⟩
  rw [comp_app, extend_app]
  refine Finsupp.sum_congr fun v h => ?_
  obtain ⟨j, rfl⟩ := he.ge (Set.mem_iUnion.2 ⟨i, h⟩)
  simp [inj.extend_apply]

namespace Henkin
open Classical

/-- Structure for henkin with fields including `level`, `n`, `m`, `arg`. See `Henkin.val_args`. -/
structure Node (L : Lin) : Type where
  /-- Field of `Node` used by `Henkin.Closed`. -/
  level : ℕ
  /-- Field of `Node` used by `Henkin.Holds.of_insert`, `Henkin.Closed.conservative`. -/
  n : ℕ
  /-- Field of `Node` used by `Henkin.val_own_eq`, `Henkin.Holds.of_insert`. -/
  m : ℕ
  /-- Field of `Node` used by `Henkin.val_args`, `Henkin.Holds.of_insert`. -/
  arg : Fin n → Node L
  /-- Field of `Node` used by `Henkin.val_args`, `Henkin.Node.args`. -/
  idx : Fin n → ℕ
  /-- Field of `Node` used by `Henkin.Holds.of_insert`, `Henkin.Sat`. -/
  X : L.Sub (Fin n ⊕ Fin m)

/-- `Node L × ℕ`, as used in `Henkin.val_var`, `Henkin.val_app`. -/
abbrev Var (L : Lin) := Node L × ℕ
/-- `Var L →₀ ℤ`, as used in `Henkin.val_var`, `Henkin.val_app`. -/
abbrev Term (L : Lin) := Var L →₀ ℤ

/-- `.single p 1`, as used in `Henkin.val_var`, `Henkin.Node.own`. -/
def var (p : Var L) : Term L := .single p 1

/-- `(Finsupp.linearCombination ℤ ω).toAddMonoidHom.compLeft ι`, as used in `Henkin.val_var`, `Henkin.val_app`. -/
def val (ω : Var L → L.M) : (ι → Term L) →+ (ι → L.M) := (Finsupp.linearCombination ℤ ω).toAddMonoidHom.compLeft ι

omit [Finite ι] in
@[simp] theorem val_var (ω : Var L → L.M) (e : ι → Var L) : val ω (fun i => var (e i)) = fun i => ω (e i) := by
  ext; simp [val, var]

omit [Finite ι] [Finite κ] in
theorem val_app (ω : Var L → L.M) (f : Mat ι κ) (t) : val ω (f.app t) = f.app (val ω t) :=
  funext fun k => (f.app_natural (Finsupp.linearCombination ℤ ω).toAddMonoidHom t k).symm

omit [Finite ι] [Finite κ] in
@[simp] theorem val_elim (ω : Var L → L.M) (t : ι → Term L) (u : κ → Term L) : val ω (Sum.elim t u) = Sum.elim (val ω t) (val ω u) := by
  ext (_ | _) <;> rfl

/-- Construction for henkin used in `Henkin.val_args`, `Henkin.Holds.of_insert`. -/
def Node.args (v : Node L) : Fin v.n → Term L := fun i => var (v.arg i, v.idx i)
/-- Construction for henkin used in `Henkin.val_own_eq`, `Henkin.Holds.of_insert`. -/
def Node.own (v : Node L) : Fin v.m → Term L := fun j => var (v, j)

@[simp] theorem val_args (ω : Var L → L.M) (v : Node L) : val ω v.args = fun i => ω (v.arg i, v.idx i) := val_var ..
@[simp] theorem val_own_eq (ω : Var L → L.M) (v : Node L) : val ω v.own = fun j : Fin v.m => ω (v, j) := val_var ..

/-- `∀ v ∈ S, val ω (Sum.elim v.args v.own) ∈ v.X`, as used in `Henkin.Sat.mono`, `Henkin.exists_type`. -/
def Sat (S : Finset (Node L)) (ω : Var L → L.M) : Prop := ∀ v ∈ S, val ω (Sum.elim v.args v.own) ∈ v.X

theorem Sat.mono {S T : Finset (Node L)} {ω} (h : Sat T ω) (s : S ⊆ T) : Sat S ω := fun v m => h v (s m)

theorem exists_type (S : Finset (Node L)) (t : ι → Term L) : ∃ X : L.Sub ι, ∀ x, x ∈ X ↔ ∃ ω, Sat S ω ∧ val ω t = x := by
  induction S using Finset.induction generalizing ι with
  | empty =>
    obtain ⟨n, e, g, inj, h⟩ := (Mat.mk t).exists_finite
    refine ⟨map g ⊤, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, -, rfl⟩; exact ⟨Function.extend e y 0, by simp [Sat], (h _ _).trans (by simp [inj.extend_apply])⟩
    · rintro ⟨ω, -, rfl⟩; exact ⟨_, trivial, (h _ _).symm⟩
  | insert v S _ ih =>
    obtain ⟨X, h⟩ := ih (Sum.elim (Sum.elim v.args v.own) t)
    refine ⟨(X ⊓ v.X.comap .fst).map .snd, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨y, ⟨m, m'⟩, rfl⟩; obtain ⟨ω, s, rfl⟩ := (h y).1 m
      exact ⟨ω, (Finset.forall_mem_insert ..).2 ⟨by simpa using m', s⟩, by simp⟩
    · rintro ⟨ω, s, rfl⟩
      exact ⟨_, ⟨(h _).2 ⟨ω, s.mono (by simp), rfl⟩, by simpa using s v (by simp)⟩, by simp⟩

variable (N : Null L)

/-- `∃ X, N.le X Y ∧ ∀ ω, Sat S ω → val ω t ∈ X`, as used in `Henkin.Holds.mono`, `Henkin.Holds.of_insert`. -/
def Holds (S : Finset (Node L)) (t : ι → Term L) (Y : L.Sub ι) : Prop := ∃ X, N.le X Y ∧ ∀ ω, Sat S ω → val ω t ∈ X

/-- Predicate for henkin used in `Henkin.Closed.union`, `Henkin.Closed.conservative`. -/
def Closed (S : Finset (Node L)) : Prop :=
  ∀ v ∈ S, (∀ i, (v.arg i).level < v.level) ∧ Holds N {w ∈ S | w.level < v.level} v.args (v.X.map .fst)

/-- `∃ S, Closed N S ∧ Holds N S t Y`, as used in `Henkin.Proves.inf`, `Henkin.proves_bot`. -/
def Proves (t : ι → Term L) (Y : L.Sub ι) : Prop := ∃ S, Closed N S ∧ Holds N S t Y

variable {N} {S T : Finset (Node L)} {t u : ι → Term L} {X Y : L.Sub ι}

theorem Holds.mono (h : Holds N S t Y) (s : S ⊆ T) : Holds N T t Y := h.imp fun _ h => ⟨h.1, fun ω m => h.2 ω (m.mono s)⟩

theorem Closed.union (h : Closed N S) (h' : Closed N T) : Closed N (S ∪ T) := fun v m =>
  (Finset.mem_union.1 m).elim (fun m => (h v m).imp_right (·.mono (by gcongr; simp))) fun m => (h' v m).imp_right (·.mono (by gcongr; simp))

theorem Holds.of_insert {v r : Node L} {Y} (hv : v ∉ S) (hr : r ≠ v) (fresh : ∀ w ∈ insert v S, ∀ i, w.arg i ≠ v)
    (h : Holds N S v.args (v.X.map .fst)) (h' : Holds N (insert v S) r.own Y) : Holds N S r.own Y := by
  obtain ⟨Z, hZ, h⟩ := h
  obtain ⟨W, hW, h'⟩ := h'
  obtain ⟨P, hP⟩ := exists_type S (Sum.elim v.args r.own)
  have : P ≤ Z.comap .fst := fun x m => by obtain ⟨ω, s, rfl⟩ := (hP x).1 m; simpa using h ω s
  refine ⟨P.map .snd, N.trans (N.map _ (N.le_inf (N.of_le le_rfl) (N.trans (N.of_le this) (N.comap _ hZ)))) (N.trans (N.of_le ?_) hW),
    fun ω s => ⟨_, (hP _).2 ⟨ω, s, rfl⟩, by simp⟩⟩
  rintro _ ⟨x, ⟨m, y, hy, e⟩, rfl⟩
  obtain ⟨ω, s, rfl⟩ := (hP x).1 m
  suffices s' : Sat (insert v S) fun p => if h : p.1 = v ∧ p.2 < v.m then y (.inr ⟨_, h.2⟩) else ω p by simpa [hr] using h' _ s'
  intro w m
  obtain rfl | m' := Finset.mem_insert.1 m
  · convert mem_group.1 hy using 1; ext (i | j)
    · simpa [fresh _ m] using (congrFun e i).symm
    · simp
  · simpa [fresh w m, ne_of_mem_of_not_mem m' hv] using s w m'

theorem Closed.conservative (h : Closed N S) {r : Node L} (hr : IsEmpty (Fin r.n)) {Y} (h' : Holds N (insert r S) r.own Y) :
    Holds N {r} r.own Y := by
  induction S using Finset.induction_on_max_value Node.level with
  | empty => exact h'
  | insert v S hv top ih =>
    refine ih (fun w m => (h w (by simp [m])).imp_right (·.mono (by have := top w m; intro; simp; grind))) ?_
    obtain rfl | e := eq_or_ne r v
    · simpa using h'
    refine .of_insert (v := v) (by simp [hv, e.symm]) e (fun w m i => ?_) ((h v (by simp)).2.mono (by intro; simp; grind))
      (by rwa [Finset.insert_comm])
    rw [Finset.insert_comm] at m
    obtain rfl | m := Finset.mem_insert.1 m
    · exact hr.elim i
    · have := (h w m).1 i; grind

theorem Proves.of_mem (h : ∀ ω, val ω t ∈ Y) : Proves N t Y := ⟨∅, by simp [Closed], Y, N.of_le le_rfl, fun ω _ => h ω⟩

theorem Proves.mono (h : Proves N t X) (l : N.le X Y) : Proves N t Y := let ⟨S, c, Z, l', h⟩ := h; ⟨S, c, Z, N.trans l' l, h⟩

theorem Proves.inf : Proves N t X → Proves N t Y → Proves N t (X ⊓ Y) := fun ⟨_, c, _, l, h⟩ ⟨_, c', _, l', h'⟩ =>
  ⟨_, c.union c', _, N.inf l l', fun ω s => ⟨h ω (s.mono (by simp)), h' ω (s.mono (by simp))⟩⟩

theorem proves_comap {f : Mat ι κ} {Y : L.Sub κ} : Proves N t (Y.comap f) ↔ Proves N (f.app t) Y :=
  ⟨fun ⟨S, c, Z, l, h⟩ => ⟨S, c, _, N.trans (N.map f l) (N.of_le (map_le_iff.2 le_rfl)), fun ω s => ⟨_, h ω s, (val_app ..).symm⟩⟩,
    fun ⟨S, c, Z, l, h⟩ => ⟨S, c, _, N.comap f l, by simpa [val_app] using h⟩⟩

variable (N) in
/-- Construction for henkin in terms of `Lin`, `Null`. -/
def proved (X : L.Sub ι) : AddSubgroup (ι → Term L) where
  carrier := {t | Proves N t X}
  zero_mem' := .of_mem (by simp)
  neg_mem' := fun ⟨S, c, Z, l, h⟩ => ⟨S, c, Z, l, by simpa using h⟩
  add_mem' := fun ⟨_, c, _, l, h⟩ ⟨_, c', _, l', h'⟩ => ⟨_, c.union c', _, sup_idem X ▸ N.sup l l',
    fun ω s => mem_sup.2 ⟨_, h ω (s.mono (by simp)), _, h' ω (s.mono (by simp)), by simp⟩⟩

theorem proves_bot : Proves N t ⊥ ↔ ∀ i, Proves N (fun _ : Unit => t i) ⊥ := by
  have (s : Finset ι) (X : ι → L.Sub ι) : Proves N t (s.inf X) ↔ ∀ i ∈ s, Proves N t (X i) :=
    ⟨fun h i m => h.mono (N.of_le (Finset.inf_le m)), Finset.inf_induction (.of_mem (by simp)) fun _ h _ => h.inf⟩
  rw [show (⊥ : L.Sub ι) = pow ι ⊥ by ext; simp [funext_iff]]
  simp [pow, inter, this, proves_comap]

theorem Proves.witness {f : Mat κ ι} {X : L.Sub κ} (h : Proves N t (X.map f)) : ∃ s, Proves N s X ∧ Proves N (f.app s - t) ⊥ := by
  obtain ⟨S, c, Z, l, h⟩ := h
  obtain ⟨n, e, g, -, hg⟩ := (Mat.mk t).exists_finite
  replace hg (ω) : val ω t = _ := hg L.M ω
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin κ
  obtain ⟨k, hS, he⟩ := ((S.eventually_all.2 fun w _ => Filter.eventually_gt_atTop w.level).and
    (Filter.eventually_all.2 fun i => Filter.eventually_gt_atTop (e i).1.level)).exists
  let p : Mat (Fin n ⊕ Fin m) κ := .pull fun k => .inr (ε k)
  let R := X.comap p ⊓ ker (f.comp p - g.comp .fst)
  let v : Node L := ⟨k, n, m, fun i => (e i).1, fun i => (e i).2, R⟩
  have le : (X.map f).comap g ≤ R.map .fst := fun x ⟨y, hy, q⟩ =>
    mem_map.2 ⟨Sum.elim x fun j => y (ε.symm j), by simpa [R, p, q] using hy, by simp⟩
  have c' : Closed N (insert v S) := (Finset.forall_mem_insert ..).2
    ⟨⟨he, Z.comap g, N.trans (N.comap g l) (N.of_le le), fun ω s => by
      rw [val_args]; exact (congrArg (· ∈ Z) (hg ω)).mp (h ω (s.mono fun w m => by simp [m, hS w m, v]))⟩,
    fun w m => (c w m).imp_right (·.mono (by gcongr; simp))⟩
  have key ω (s : Sat (insert v S) ω) : Sum.elim (fun i => ω (e i)) (fun j : Fin m => ω (v, j)) ∈ R := by
    have := s v (by simp); rwa [val_elim, val_args, val_own_eq] at this
  exact ⟨fun k => var (v, ε k), ⟨_, c', _, N.of_le le_rfl, fun ω s => by simpa [p] using (mem_inf.1 (key ω s)).1⟩,
    _, c', _, N.of_le le_rfl, fun ω s => by simpa [p, val_app, hg] using (mem_inf.1 (key ω s)).2⟩

variable (N) in
theorem exists_generic (X : L.Sub ι) : ∃ t, Proves N t X ∧ ∀ Y, Proves N t Y → N.le X Y := by
  obtain ⟨m, ⟨ε⟩⟩ := Finite.exists_equiv_fin ι
  let R : L.Sub (Fin 0 ⊕ Fin m) := X.comap (.pull fun k => .inr (ε k))
  let r : Node L := ⟨0, 0, m, Fin.elim0, Fin.elim0, R⟩
  have sat ω : Sat {r} ω ↔ (fun i => ω (r, ε i)) ∈ X := by
    simp only [Sat, Finset.mem_singleton, forall_eq, val_elim, val_own_eq]
    exact (mem_comap (X := X) (ι := Fin 0 ⊕ Fin m)).trans (by rw [Mat.pull_app]; rfl)
  have c : Closed N {r} := fun v m => by
    rw [Finset.mem_singleton.1 m]
    exact ⟨fun i => i.elim0, _, N.of_le le_rfl, fun ω _ => ⟨0, zero_mem _, funext fun i => i.elim0⟩⟩
  refine ⟨fun i => var (r, ε i), ⟨_, c, X, N.of_le le_rfl, by simp [sat]⟩, fun Y h => ?_⟩
  obtain ⟨S, c, h⟩ := (proves_comap (N := N) (t := fun j : Fin m => var (r, j)) (f := .pull ε) (Y := Y)).2 (by simpa using h)
  obtain ⟨Z, l, h⟩ : Holds N {r} (fun j : Fin m => var (r, j)) (Y.comap (.pull ε)) :=
    c.conservative (r := r) Fin.isEmpty' (h.mono (Finset.subset_insert ..))
  refine N.trans (N.of_le fun x hx => ?_) (N.trans (N.map (.pull ε) l) (N.of_le (map_le_iff.2 le_rfl)))
  exact ⟨_, h (fun p => if h : p.2 < m then x (ε.symm ⟨_, h⟩) else 0) (by simpa [sat] using hx), by simp⟩

end Henkin

open Henkin in
theorem Null.exists_quotient (N : Null L) :
    ∃ (L' : Lin) (φ : Hom L L'), φ.Surjective ∧ ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), φ X ≤ φ Y ↔ N.le X Y := by
  obtain ⟨M, _, π, onto, ker⟩ : ∃ (M : Type) (_ : AddCommGroup M) (π : Term L →+ M), Function.Surjective π ∧
      ∀ a, π a = 0 ↔ Proves N (fun _ : Unit => a) ⊥ :=
    ⟨_, _, QuotientAddGroup.mk' ((proved N ⊥).comap (Pi.constAddMonoidHom Unit _)), QuotientAddGroup.mk'_surjective _,
      QuotientAddGroup.eq_zero_iff⟩
  let F {ι : Type} [Finite ι] (X : L.Sub ι) := (proved N X).map (π.compLeft ι)
  have lift {ι : Type} (x : ι → M) : ∃ t, π.compLeft ι t = x := onto.comp_left x
  have app {ι κ : Type} (f : Mat ι κ) t : f.app (π.compLeft ι t) = π.compLeft κ (f.app t) := funext (f.app_natural π t)
  have eq {ι : Type} [Finite ι] (t u) : π.compLeft ι t = π.compLeft ι u ↔ Proves N (t - u) ⊥ := by
    rw [proves_bot]; simp [← ker, funext_iff, sub_eq_zero]
  have mem {ι : Type} [Finite ι] (X : L.Sub ι) t : π.compLeft ι t ∈ F X ↔ Proves N t X :=
    ⟨fun ⟨u, h, e⟩ => sub_add_cancel t u ▸ (proved N X).add_mem (((eq t u).1 e.symm).mono (N.of_le bot_le)) h, fun h => ⟨t, h, rfl⟩⟩
  clear_value F
  obtain ⟨L', φ, s, h⟩ := Lin.exists_image (L := L) F
    (fun X Y => by
      ext x; obtain ⟨t, rfl⟩ := lift x
      simp only [AddSubgroup.mem_inf, mem]
      exact ⟨fun h => ⟨h.mono (N.of_le inf_le_left), h.mono (N.of_le inf_le_right)⟩, fun h => h.1.inf h.2⟩)
    (fun f X => by
      refine le_antisymm (fun x h => ?_) ?_
      · obtain ⟨t, rfl⟩ := lift x
        obtain ⟨s, h, e⟩ := ((mem ..).1 h).witness
        exact ⟨_, (mem ..).2 h, by rwa [app, eq]⟩
      · rintro _ ⟨x, h, rfl⟩; obtain ⟨t, rfl⟩ := lift x
        rw [app, mem, ← proves_comap]; exact ((mem ..).1 h).mono (N.of_le (map_le_iff.1 le_rfl)))
    (fun f X => by ext x; obtain ⟨t, rfl⟩ := lift x; rw [AddSubgroup.mem_comap, app, mem, mem, proves_comap])
  refine ⟨L', φ, s, fun X Y => (h X Y).trans ⟨fun l => ?_, fun l x => ?_⟩⟩
  · obtain ⟨t, h, g⟩ := exists_generic N X
    exact g Y ((mem ..).1 (l ((mem ..).2 h)))
  · obtain ⟨t, rfl⟩ := lift x; rw [mem, mem]; exact (·.mono l)

namespace Null
variable (N : Null L) {X Y : L.Sub ι}

/-- `N.exists_quotient.choose`, as used in `Null.proj_le_iff`, `Null.proj_eq_iff`. -/
def Quot : Lin := N.exists_quotient.choose
/-- `N.exists_quotient.choose_spec.choose`, as used in `Null.proj_le_iff`, `Null.proj_eq_iff`. -/
def proj : Hom L N.Quot := N.exists_quotient.choose_spec.choose

theorem proj_surjective : N.proj.Surjective := N.exists_quotient.choose_spec.choose_spec.1
theorem proj_le_iff : N.proj X ≤ N.proj Y ↔ N.le X Y := N.exists_quotient.choose_spec.choose_spec.2 X Y
theorem proj_eq_iff : N.proj X = N.proj Y ↔ N.le X Y ∧ N.le Y X := by simp only [le_antisymm_iff, proj_le_iff]

end Null
end GaussianFoundations

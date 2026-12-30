-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Independence
import GaussianModel.Foundations.Classes.PartialEmbeddings

noncomputable section
namespace GaussianFoundations
open Lin.Sub Filter Topology
variable {L L' F : Lin} [Sited L] [Sited L'] [Sited F] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

/-- Structure for point with fields including `toFun`, `le`, `rk_eq`, `le_comap`. See `PPoint.on`. -/
structure PPoint (C P : Class L) (F : Lin) [Sited F] where
  /-- Field of `PPoint` used by `PPoint.on`, `PPoint.mono`. -/
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → F.Sub ι
  le : C ≤ P
  rk_eq {ι : Type} [Finite ι] {X : L.Sub ι} : P X → rk (toFun X) = rk X
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} :
    P X → P Y → X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f
  map_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → toFun (perm g X) = perm g (toFun X)
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι} : C X → toFun (X.map f) = (toFun X).map f

variable {C P C' P' : Class L} {X Y : L.Sub ι} {S : Set Site}

instance : CoeFun (PPoint C P F) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → F.Sub ι := ⟨fun x => @PPoint.toFun _ _ _ _ _ _ x⟩

namespace PPoint
variable (x : PPoint C P F)

@[simp] theorem map_top : x (⊤ : L.Sub ι) = ⊤ := eq_of_le_of_rk_le le_top (by simp [x.rk_eq])
@[simp] theorem map_bot : x (⊥ : L.Sub ι) = ⊥ := rk_eq_zero.1 (by rw [x.rk_eq P.bot, rk_bot])

theorem mono (h : P X) (h' : P Y) (l : X ≤ Y) : x X ≤ x Y := by simpa using x.le_comap (f := 1) h h' (by simpa using l)
theorem map_le (f : Mat ι κ) (h : P X) : (x X).map f ≤ x (X.map f) := map_le_iff.2 (x.le_comap h (P.map h) (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) (h : P X) : x (X.comap f) ≤ (x X).comap f := x.le_comap (P.comap h) h le_rfl
theorem inf_le (h : P X) (h' : P Y) : x (X ⊓ Y) ≤ x X ⊓ x Y :=
  le_inf (x.mono (P.inf h h') h inf_le_left) (x.mono (P.inf h h') h' inf_le_right)
theorem sup_le (h : P X) (h' : P Y) : x X ⊔ x Y ≤ x (X ⊔ Y) :=
  _root_.sup_le (x.mono h (P.sup h h') le_sup_left) (x.mono h' (P.sup h h') le_sup_right)

theorem exc_point_le₂ (h : P X) (h' : P Y) : exc (x X) (x Y) ≤ exc X Y := by
  simpa [exc, x.rk_eq h', x.rk_eq (P.sup h h')] using rk_mono (x.sup_le h h')
theorem dist_le (h : P X) (h' : P Y) : dist (x X) (x Y) ≤ dist X Y := add_le_add (x.exc_point_le₂ h h') (x.exc_point_le₂ h' h)
theorem lipschitzOn : LipschitzOnWith 1 (fun X : L.Sub ι => x X) {X | P X} := .mk_one fun _ h _ => x.dist_le h

protected theorem continuous {T : Type*} [TopologicalSpace T] {X : T → L.Sub ι} (h : ∀ t, P (X t)) (c : Continuous X) :
    Continuous fun t => x (X t) := x.lipschitzOn.continuousOn.comp_continuous c h

protected theorem tendsto {T : Type*} {l : Filter T} {Y : T → L.Sub ι} (h : ∀ᶠ t in l, P (Y t)) (h' : P X) (c : Tendsto Y l (𝓝 X)) :
    Tendsto (fun t => x (Y t)) l (𝓝 (x X)) := (x.lipschitzOn.continuousOn X h').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨c, h⟩)

theorem map_sum {κ : α → Type} [∀ a, Finite (κ a)] {p : ∀ a, Mat ι (κ a)} (hp : Mat.IsSum p) {X : ∀ a, L.Sub (κ a)} (m : ∀ a, P (X a)) :
    x (inter fun a => (X a).comap (p a)) = inter fun a => (x (X a)).comap (p a) := by
  obtain ⟨s, hs⟩ := hp
  have := Fintype.ofFinite α
  refine le_antisymm (le_inter_iff.2 fun a => x.le_comap (by in_class) (m a) (inter_le _ a)) fun y h => ?_
  rw [← (hs _).2.2 y, finsum_eq_sum_of_fintype]
  refine sum_mem fun a _ => x.le_comap (f := s a) (m a) (by in_class) (fun y hy => mem_inter.2 fun b => ?_) (mem_inter.1 h a)
  obtain rfl | e := eq_or_ne b a
  · rwa [Lin.Sub.mem_comap, (hs _).1]
  · rw [Lin.Sub.mem_comap, (hs _).2.1 _ _ _ e]; exact zero_mem _

theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) : x (sigma X) = sigma fun a => x (X a) :=
  x.map_sum (Mat.isSum_pull _ Function.bijective_id) h
theorem map_pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : x (.pi X) = .pi fun a => x (X a) :=
  x.map_sum (Mat.isSum_pull _ (Equiv.sigmaEquivProd α ι).bijective) h
theorem map_right (h : P X) : x (X.right κ) = (x X).right κ := x.map_pi fun _ => h
theorem map_left (h : P X) : x (X.left κ) = (x X).left κ :=
  x.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ ι).trans (.prodComm ..)).bijective) fun _ => h
theorem map_pow {Q : L.Sub Unit} (h : P Q) : x (Q.pow κ) = (x Q).pow κ :=
  x.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ Unit).trans (.prodPUnit _)).bijective) fun _ => h

theorem map_reindex (e : ι ≃ κ) (h : P X) : x (X.reindex e) = (x X).reindex e :=
  le_antisymm (x.comap_le _ h) (by simp only [reindex_eq_map]; exact x.map_le _ h)

theorem map_prod {Y : L.Sub κ} (h : P X) (h' : P Y) : x (X.prod Y) = (x X).prod (x Y) :=
  eq_of_le_of_rk_le (le_inf (x.le_comap (P.prod h h') h inf_le_left) (x.le_comap (P.prod h h') h' inf_le_right))
    (by simp [x.rk_eq, h, h', P.prod h h'])

protected theorem on (h : P X) : On S X → On S (x X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g hg => by rw [← x.map_perm g h, e g hg]⟩
protected theorem indep {Y : L.Sub κ} (h : P X) (h' : P Y) : Indep X Y → Indep (x X) (x Y) := fun ⟨S, o, o'⟩ => ⟨S, x.on h o, x.on h' o'⟩

theorem rk_const (h : C X) : rk (x X) = rk X := x.rk_eq (x.le h)

theorem map_sup (h : C X) (h' : C Y) : x (X ⊔ Y) = x X ⊔ x Y := by
  simp only [Lin.Sub.sup_eq_map, x.map_map _ (C.prod h h'), x.map_prod (x.le h) (x.le h')]

theorem map_inf (h : C X) (h' : C Y) : x (X ⊓ Y) = x X ⊓ x Y := eq_of_le_of_rk_le (x.inf_le (x.le h) (x.le h')) <| by
  have := rk_sup_add_inf (x X) (x Y)
  rw [← x.map_sup h h'] at this
  simp only [x.rk_const, h, h', C.sup, C.inf] at this ⊢
  linarith [rk_sup_add_inf X Y]

theorem map_comap (f : Mat κ ι) (h : C X) : x (X.comap f) = (x X).comap f := eq_of_le_of_rk_le (x.comap_le f (x.le h)) <| by
  rw [rk_comap, exc, ← x.map_top, ← x.map_map f C.top, ← x.map_sup (by in_class) h]
  rw [x.rk_const h, x.rk_const (C.comap h), x.rk_const (by in_class), rk_comap, exc]

/-- Construction for point used in `PPoint.const_apply`. -/
def const : PartialRankEmbedding C F := ⟨⟨fun X => x X, x.map_inf, x.map_map, fun f _ => x.map_comap f⟩, fun h => x.rk_eq (x.le h)⟩

@[simp] theorem const_apply : x.const X = x X := rfl

/-- Construction for point used in `PPoint.restrict_apply`. -/
def restrict (l : C' ≤ P') (hC : C' ≤ C) (hP : P' ≤ P) : PPoint C' P' F :=
  ⟨fun X => x X, l, fun h => x.rk_eq (hP h), fun h h' => x.le_comap (hP h) (hP h'), fun g _ h => x.map_perm g (hP h),
    fun f _ h => x.map_map f (hC h)⟩

@[simp] theorem restrict_apply (l : C' ≤ P') (hC hP) : x.restrict l hC hP X = x X := rfl

/-- Construction for point used in `PPoint.ofPEmb_apply`, `Fibres.shift`. -/
def ofPEmb (φ : PartialRankEmbedding P F) (l : C ≤ P) (h : ∀ {ι : Type} [Finite ι] (g) {X : L.Sub ι}, P X → φ (perm g X) = perm g (φ X)) : PPoint C P F :=
  ⟨fun X => φ X, l, φ.rk_eq, fun h h' l => (φ.mono h (P.comap h') l).trans (φ.map_comap _ h').le, h, fun f _ h => φ.map_map f (l h)⟩

@[simp] theorem ofPEmb_apply (φ : PartialRankEmbedding P F) (l : C ≤ P) (h) : ofPEmb φ l @h X = φ X := rfl

/-- Construction for point used in `PPoint.comp_apply`, `Fibres.shift`. -/
def comp {C' P' : Class L'} (x : PPoint C' P' F) (y : PPoint C P L') (hC : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, C X → C' (y X))
    (hP : ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → P' (y X)) : PPoint C P F where
  toFun X := x (y X)
  le := y.le
  rk_eq h := (x.rk_eq (hP h)).trans (y.rk_eq h)
  le_comap h h' l := x.le_comap (hP h) (hP h') (y.le_comap h h' l)
  map_perm g _ h := by rw [y.map_perm g h, x.map_perm g (hP h)]
  map_map f _ h := by rw [y.map_map f h, x.map_map f (hC h)]

@[simp] theorem comp_apply {C' P' : Class L'} (x : PPoint C' P' F) (y : PPoint C P L') (hC hP) : x.comp y hC hP X = x (y X) := rfl

end PPoint

namespace PPoint
variable {L F : Lin} [Tensor L] [Tensor F] {C P : Class L} (x : PPoint C P F) {X : L.Sub ι} {Y : L.Sub κ} {Q Q' : L.Sub Unit}

theorem map_tens (h : P X) (h' : P Y) (i : Indep X Y) : x (X.tens Y) = (x X).tens (x Y) := by
  refine eq_of_le_of_rk_le ((x.inf_le (P.left h) (P.right h')).trans (by rw [x.map_left h, x.map_right h', tens])) ?_
  rw [rk_tens (x.indep h h' i), x.rk_eq (P.tens h h'), rk_tens i, x.rk_eq h, x.rk_eq h']

theorem map_inf_pow (h : P X) (h' : P Q) (i : Indep X Q) : x (X ⊓ Q.pow ι) = x X ⊓ (x Q).pow ι := by
  refine eq_of_le_of_rk_le ((x.inf_le h (P.pow h')).trans (by rw [x.map_pow h'])) ?_
  rw [rk_inf_pow (x.indep h h' i), x.rk_eq (P.inf h (P.pow h')), rk_inf_pow i, x.rk_eq h, x.rk_eq h']

theorem map_inf_of_indep (h : P Q) (h' : P Q') (i : Indep Q Q') : x (Q ⊓ Q') = x Q ⊓ x Q' := by simpa using x.map_inf_pow h h' i

theorem map_left_sup_right (h : P X) (h' : P Y) (i : Indep X Y) : x (X.left κ ⊔ Y.right ι) = (x X).left κ ⊔ (x Y).right ι := by
  refine (eq_of_le_of_rk_le (le_trans (by rw [x.map_left h, x.map_right h']) (x.sup_le (P.left h) (P.right h'))) ?_).symm
  rw [rk_left_sup_right (x.indep h h' i), x.rk_eq (by in_class), rk_left_sup_right i, x.rk_eq h, x.rk_eq h']

end PPoint
end GaussianFoundations

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Rank

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {L L' L'' : Lin} {ι κ α : Type} [Finite ι] [Finite κ] [Finite α]

/-- Structure for homomorphisms with fields including `Mem`, `top`, `inf`, `map`. See `Class.pi`. -/
structure Class (L : Lin) where
  /-- Field of `Class` used by `Class.pi`, `Class.bot`. -/
  Mem : ∀ {ι : Type} [Finite ι], L.Sub ι → Prop
  top {ι : Type} [Finite ι] : Mem (⊤ : L.Sub ι)
  inf {ι : Type} [Finite ι] {X Y : L.Sub ι} : Mem X → Mem Y → Mem (X ⊓ Y)
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} : Mem X → Mem (X.map f)
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub κ} : Mem X → Mem (X.comap f)

instance : CoeFun (Class L) fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → Prop := ⟨@Class.Mem _⟩

namespace Class
variable (P : Class L) {X Y : L.Sub ι}

theorem bot : P (⊥ : L.Sub ι) := by convert P.map (f := (0 : Mat ι ι)) P.top; ext; simp [eq_comm]
attribute [simp] top bot
theorem prod {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.prod Y) := P.inf (P.comap h) (P.comap h')
theorem sup (h : P X) (h' : P Y) : P (X ⊔ Y) := X.sup_eq_map Y ▸ P.map (P.prod h h')
theorem finsetInf {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.inf X) :=
  Finset.inf_induction P.top (fun _ h _ h' => P.inf h h') h
theorem finsetSup {β : Type*} {s : Finset β} {X : β → L.Sub ι} (h : ∀ a ∈ s, P (X a)) : P (s.sup X) :=
  Finset.sup_induction P.bot (fun _ h _ h' => P.sup h h') h
theorem inter {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (inter X) := P.finsetInf fun a _ => h a
theorem reindex {e : ι ≃ κ} (h : P X) : P (X.reindex e) := P.comap h
theorem pi {X : α → L.Sub ι} (h : ∀ a, P (X a)) : P (pi X) := P.inter fun a => P.comap (h a)
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ a, L.Sub (ι a)} (h : ∀ a, P (X a)) : P (sigma X) := P.inter fun a => P.comap (h a)
theorem left (h : P X) : P (X.left κ) := P.inter fun _ => P.comap h
theorem right (h : P X) : P (X.right κ) := P.inter fun _ => P.comap h
theorem pow {Q : L.Sub Unit} (h : P Q) : P (Q.pow κ) := P.inter fun _ => P.comap h
theorem tens {Y : L.Sub κ} (h : P X) (h' : P Y) : P (X.tens Y) := P.inf (P.left h) (P.right h')

instance : Preorder (Class L) where
  le P Q := ∀ ⦃ι : Type⦄ [Finite ι] ⦃X : L.Sub ι⦄, P X → Q X
  le_refl _ _ _ _ h := h
  le_trans _ _ _ h h' _ _ _ x := h' (h x)

/-- `∀ (ι : Type) [Finite ι], IsClosed {X : L.Sub ι | P X}`, as used in `Class.closed_top`, `Class.Closed.inf`. -/
def Closed [Ranked L] : Prop := ∀ (ι : Type) [Finite ι], IsClosed {X : L.Sub ι | P X}

end Class

/-- Discharge class membership by closure under linear constructions. -/
macro (name := tacticInClass) "in_class" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Class.top _ | exact Class.bot _ | apply Class.inf | apply Class.sup | apply Class.map | apply Class.comap
  | apply Class.prod | apply Class.reindex | apply Class.left | apply Class.right | apply Class.pow | apply Class.tens
  | (apply Class.pi; intro) | (apply Class.sigma; intro) | (apply Class.inter; intro)
  | (apply Class.finsetInf; intro _ _) | (apply Class.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))

/-- Structure for homomorphisms with fields `toFun`, `map_top`, `map_bot`, `le_comap`. See `Lax.mono`. -/
structure Lax (L L' : Lin) where
  /-- Field of `Lax` used by `Lax.mono`, `Lax.map_le`. -/
  toFun : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι
  map_top {ι : Type} [Finite ι] : toFun (⊤ : L.Sub ι) = ⊤
  map_bot {ι : Type} [Finite ι] : toFun (⊥ : L.Sub ι) = ⊥
  le_comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : L.Sub ι} {Y : L.Sub κ} : X ≤ Y.comap f → toFun X ≤ (toFun Y).comap f

instance : CoeFun (Lax L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨@Lax.toFun _ _⟩

namespace Lax
variable (φ : Lax L L') (X Y : L.Sub ι)
attribute [simp] map_top map_bot

@[gcongr] theorem mono {X Y : L.Sub ι} (h : X ≤ Y) : φ X ≤ φ Y := by simpa using φ.le_comap (f := 1) (X := X) (Y := Y) (by simpa using h)
theorem map_le (f : Mat ι κ) : (φ X).map f ≤ φ (X.map f) := map_le_iff.2 (φ.le_comap (map_le_iff.1 le_rfl))
theorem comap_le (f : Mat κ ι) : φ (X.comap f) ≤ (φ X).comap f := φ.le_comap le_rfl
theorem inf_le : φ (X ⊓ Y) ≤ φ X ⊓ φ Y := le_inf (φ.mono inf_le_left) (φ.mono inf_le_right)
theorem sup_le : φ X ⊔ φ Y ≤ φ (X ⊔ Y) := _root_.sup_le (φ.mono le_sup_left) (φ.mono le_sup_right)

theorem map_sum {κ : α → Type} [∀ a, Finite (κ a)] {p : ∀ a, Mat ι (κ a)} (hp : Mat.IsSum p) (X : ∀ a, L.Sub (κ a)) :
    φ (inter fun a => (X a).comap (p a)) = inter fun a => (φ (X a)).comap (p a) := by
  obtain ⟨s, hs⟩ := hp
  have := Fintype.ofFinite α
  refine le_antisymm (fun x h => mem_inter.2 fun a => ?_) fun x h => ?_
  · refine φ.le_comap (f := p a) (Y := X a) (fun y hy => ?_) h
    rw [mem_inter] at hy; exact hy a
  rw [← (hs _).2.2 x, finsum_eq_sum_of_fintype]
  refine sum_mem fun a _ => φ.le_comap (f := s a) (X := X a) (fun y hy => mem_inter.2 fun b => ?_) (mem_inter.1 h a)
  obtain rfl | e := eq_or_ne b a
  · rwa [mem_comap, (hs _).1]
  · rw [mem_comap, (hs _).2.1 _ _ _ e]; exact zero_mem _

@[simp] theorem map_sigma {ι : α → Type} [∀ a, Finite (ι a)] (X : ∀ a, L.Sub (ι a)) : φ (sigma X) = sigma fun a => φ (X a) :=
  φ.map_sum (Mat.isSum_pull _ Function.bijective_id) X
@[simp] theorem map_pi (X : α → L.Sub ι) : φ (pi X) = pi fun a => φ (X a) :=
  φ.map_sum (Mat.isSum_pull _ (Equiv.sigmaEquivProd α ι).bijective) X
@[simp] theorem map_right : φ (X.right κ) = (φ X).right κ := φ.map_pi _
@[simp] theorem map_left : φ (X.left κ) = (φ X).left κ :=
  φ.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ ι).trans (.prodComm ..)).bijective) _
@[simp] theorem map_pow (Q : L.Sub Unit) : φ (Q.pow κ) = (φ Q).pow κ :=
  φ.map_sum (Mat.isSum_pull _ ((Equiv.sigmaEquivProd κ Unit).trans (.prodPUnit _)).bijective) _

@[simp] theorem map_reindex (e : ι ≃ κ) : φ (X.reindex e) = (φ X).reindex e :=
  le_antisymm (φ.comap_le ..) (by simp only [reindex_eq_map]; exact φ.map_le ..)

@[simp] theorem map_prod (Y : L.Sub κ) : φ (X.prod Y) = (φ X).prod (φ Y) := by
  refine le_antisymm (le_inf (φ.le_comap inf_le_left) (φ.le_comap inf_le_right)) fun x h => ?_
  convert add_mem (s := φ (X.prod Y)) (φ.le_comap (f := .inl) (X := X) (fun y hy => by simpa using hy) h.1)
    (φ.le_comap (f := .inr) (X := Y) (fun y hy => by simpa using hy) h.2)
  ext (i | i) <;> simp

/-- Construction for homomorphisms used in `Lax.comp_apply`, `Lax.Surjective.comp`. -/
def comp (ψ : Lax L' L'') (φ : Lax L L') : Lax L L'' := ⟨fun X => ψ (φ X), by simp, by simp, fun h => ψ.le_comap (φ.le_comap h)⟩

@[simp] theorem comp_apply (ψ : Lax L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Lax

/-- Structure for homomorphisms with fields `map_map`, `map_comap`. See `Hom.map_sup`. -/
structure Hom (L L' : Lin) extends Lax L L' where
  map_map {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι) : toFun (X.map f) = (toFun X).map f
  map_comap {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ) : toFun (X.comap f) = (toFun X).comap f

instance : CoeFun (Hom L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Hom
variable (φ : Hom L L') (X Y : L.Sub ι)
attribute [simp] map_map map_comap

/-- Construction for homomorphisms used in `Hom.toProduct`, `PHom.toHom`. -/
def mk' (F : ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι) (inf : ∀ {ι : Type} [Finite ι] (X Y : L.Sub ι), F (X ⊓ Y) = F X ⊓ F Y)
    (map : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub ι), F (X.map f) = (F X).map f)
    (comap : ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (X : L.Sub κ), F (X.comap f) = (F X).comap f) : Hom L L' where
  toFun := F
  map_top {ι} _ := (comap (0 : Mat ι ι) ⊤).trans (by ext; simp)
  map_bot {ι} _ := by rw [← Lin.Sub.map_bot (0 : Mat ι ι), map]; exact le_bot_iff.1 (map_le_iff.2 fun x _ => by simp)
  le_comap h := by rw [← comap, ← inf_eq_left, ← inf, inf_eq_left.2 h]
  map_map := map
  map_comap := comap

@[simp] theorem map_sup : φ (X ⊔ Y) = φ X ⊔ φ Y := by simp [Lin.Sub.sup_eq_map]
@[simp] theorem map_inf : φ (X ⊓ Y) = φ X ⊓ φ Y := by
  have e {L : Lin} (X Y : L.Sub ι) : X ⊓ Y = (X.prod Y).comap (.pair 1 1) := by ext; simp
  simp [e]
@[simp] theorem map_finsetInf {β : Type*} (s : Finset β) (X : β → L.Sub ι) : φ (s.inf X) = s.inf fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_finsetSup {β : Type*} (s : Finset β) (X : β → L.Sub ι) : φ (s.sup X) = s.sup fun a => φ (X a) := by
  induction s using Finset.cons_induction <;> simp [*]
@[simp] theorem map_inter (X : α → L.Sub ι) : φ (inter X) = inter fun a => φ (X a) := φ.map_finsetInf ..

/-- Construction for homomorphisms used in `Hom.id_apply`, `Emb.id`. -/
def id (L : Lin) : Hom L L := ⟨⟨fun X => X, rfl, rfl, fun h => h⟩, fun _ _ => rfl, fun _ _ => rfl⟩
/-- Construction for homomorphisms used in `Hom.comp_apply`, `Emb.comp`. -/
def comp (ψ : Hom L' L'') (φ : Hom L L') : Hom L L'' := ⟨ψ.toLax.comp φ.toLax, by simp, by simp⟩

@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (ψ : Hom L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Hom

variable [Ranked L] [Ranked L'] [Ranked L'']

/-- Structure for homomorphisms with fields `rk_eq`. See `Spec.dist_le`. -/
structure Spec (L L' : Lin) [Ranked L] [Ranked L'] extends Lax L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance : CoeFun (Spec L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩
attribute [simp] Spec.rk_eq

theorem Spec.excess_spec_le (φ : Spec L L') (X Y : L.Sub ι) : exc (φ X) (φ Y) ≤ exc X Y := by
  simpa [exc] using rk_mono (φ.sup_le X Y)
theorem Spec.dist_le (φ : Spec L L') (X Y : L.Sub ι) : dist (φ X) (φ Y) ≤ dist X Y := add_le_add (φ.excess_spec_le ..) (φ.excess_spec_le ..)
@[fun_prop] theorem Spec.continuous (φ : Spec L L') : Continuous fun X : L.Sub ι => φ X := (LipschitzWith.mk_one φ.dist_le).continuous

/-- Structure for homomorphisms with fields `rk_eq`. See `Emb.le_iff`. -/
structure Emb (L L' : Lin) [Ranked L] [Ranked L'] extends Hom L L' where
  rk_eq {ι : Type} [Finite ι] (X : L.Sub ι) : rk (toFun X) = rk X

instance : CoeFun (Emb L L') fun _ => ∀ {ι : Type} [Finite ι], L.Sub ι → L'.Sub ι := ⟨fun φ => @Lax.toFun _ _ φ.toLax⟩

namespace Emb
variable (φ : Emb L L') (X Y : L.Sub ι)
attribute [simp] rk_eq

@[simp] theorem excess_hom_eq : exc (φ X) (φ Y) = exc X Y := by simp only [exc, ← φ.map_sup, rk_eq]
@[simp] theorem dist_eq : dist (φ X) (φ Y) = dist X Y := by simp [dist_eq_excess_add_excess]
theorem isometry : Isometry fun X : L.Sub ι => φ X := .of_dist_eq φ.dist_eq
@[fun_prop] theorem continuous : Continuous fun X : L.Sub ι => φ X := φ.isometry.continuous
@[simp] theorem le_iff {X Y : L.Sub ι} : φ X ≤ φ Y ↔ X ≤ Y := by simp only [← excess_eq_zero₂, φ.excess_hom_eq]
@[simp] theorem eq_iff {X Y : L.Sub ι} : φ X = φ Y ↔ X = Y := φ.isometry.injective.eq_iff

/-- `⟨φ.toLax, φ.rk_eq⟩`, as used in `Emb.toSpec_apply`. -/
def toSpec : Spec L L' := ⟨φ.toLax, φ.rk_eq⟩
/-- Construction for homomorphisms used in `Emb.id_apply`, `Ext.id`. -/
def id (L : Lin) [Ranked L] : Emb L L := ⟨.id L, fun _ => rfl⟩
/-- Construction for homomorphisms used in `Emb.comp_apply`, `Ext.comp`. -/
def comp (ψ : Emb L' L'') (φ : Emb L L') : Emb L L'' := ⟨ψ.toHom.comp φ.toHom, by simp⟩

@[simp] theorem toSpec_apply : φ.toSpec X = φ X := rfl
@[simp] theorem id_apply : id L X = X := rfl
@[simp] theorem comp_apply (ψ : Emb L' L'') : ψ.comp φ X = ψ (φ X) := rfl

end Emb
end GaussianFoundations

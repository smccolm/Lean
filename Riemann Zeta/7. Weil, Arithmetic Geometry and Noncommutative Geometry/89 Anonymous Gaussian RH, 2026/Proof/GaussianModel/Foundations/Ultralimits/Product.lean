-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ultralimits.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub
variable {I ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {L : I → Lin}

private theorem app_eval {ι κ : Type} (f : Mat ι κ) (x : ι → ∀ i, (L i).M) (i : I) : (fun k => f.app x k i) = f.app fun k => x k i :=
  funext fun k => (f.app_natural (Pi.evalAddMonoidHom _ i) x k).symm

private theorem map_aux (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) (y : κ → ∀ i, (L i).M) :
    (∃ x : ι → ∀ i, (L i).M, (∀ i, (fun k => x k i) ∈ X i) ∧ f.app x = y) ↔ ∀ i, (fun k => y k i) ∈ (X i).map f := by
  refine ⟨by rintro ⟨x, h, rfl⟩ i; exact ⟨_, h i, (app_eval ..).symm⟩, fun h => ?_⟩
  choose x h e using h
  exact ⟨fun k i => x i k, h, funext₂ fun k i => congrFun ((app_eval f (fun k i => x i k) i).trans (e i)) k⟩

variable (L) in
/-- Construction for product used in `Lin.Sub.mem_family`, `Lin.Sub.family_inj`. -/
def Lin.product : Lin where
  M := ∀ i, (L i).M
  IsSub {ι} A := ∃ X : ∀ i, (L i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ X i
  top := ⟨fun _ => ⊤, by simp⟩
  inf := fun ⟨X, h⟩ ⟨Y, h'⟩ => ⟨fun i => X i ⊓ Y i, by simp [h, h', forall_and]⟩
  map f _ := fun ⟨X, h⟩ => ⟨fun i => (X i).map f, fun x => by simp only [AddSubgroup.mem_map, h, map_aux]⟩
  comap f _ := fun ⟨X, h⟩ => ⟨fun i => (X i).comap f, by simp [h, app_eval]⟩

namespace Lin.Sub

/-- Construction for product used in `Lin.Sub.mem_family`, `Lin.Sub.family_inj`. -/
def family {ι : Type} (X : ∀ i, (L i).Sub ι) : (Lin.product L).Sub ι where
  group :=
    { carrier := {x | ∀ i, (fun k => x k i) ∈ X i}
      zero_mem' i := zero_mem (X i)
      add_mem' h h' i := add_mem (h i) (h' i)
      neg_mem' h i := neg_mem (h i) }
  isSub := ⟨X, fun _ => .rfl⟩

omit [Finite ι] in
theorem mem_family {X : ∀ i, (L i).Sub ι} {x} : x ∈ family X ↔ ∀ i, (fun k => x k i) ∈ X i := .rfl

omit [Finite ι] in
theorem family_surjective (X : (Lin.product L).Sub ι) : ∃ Y, family Y = X := X.isSub.imp fun _ h => ext fun x => (h x).symm

omit [Finite ι] in
@[simp] theorem family_le_iff {X Y : ∀ i, (L i).Sub ι} : family X ≤ family Y ↔ X ≤ Y := by
  classical
  refine ⟨fun h i x m => ?_, fun h x m i => h i (m i)⟩
  have := @h (fun k => Pi.single (M := fun i => (L i).M) i (x k)) (fun j => by
    obtain rfl | e := eq_or_ne j i
    exacts [by simpa using m, by simp [e]]) i
  simpa using this

omit [Finite ι] in
@[simp] theorem family_inj {X Y : ∀ i, (L i).Sub ι} : family X = family Y ↔ X = Y := by simp only [le_antisymm_iff, family_le_iff]

theorem inf_family (X Y : ∀ i, (L i).Sub ι) : family X ⊓ family Y = family fun i => X i ⊓ Y i := ext fun _ => forall_and.symm
theorem map_family (f : Mat ι κ) (X : ∀ i, (L i).Sub ι) : (family X).map f = family fun i => (X i).map f := ext (map_aux f X)
theorem comap_family (f : Mat κ ι) (X : ∀ i, (L i).Sub ι) : (family X).comap f = family fun i => (X i).comap f :=
  ext fun x => forall_congr' fun i => .of_eq (congrArg (· ∈ X i) (app_eval f x i))

omit [Finite ι] in
private theorem choose_family (X : ∀ i, (L i).Sub ι) : (family_surjective (family X)).choose = X :=
  family_inj.1 (family_surjective _).choose_spec

/-- Construction for product used in `Lin.Sub.term_family`, `Lin.Sub.family_term`. -/
def term (i : I) : Hom (.product L) (L i) := .mk' (fun X => (family_surjective X).choose i)
  (fun X Y => by
    obtain ⟨X, rfl⟩ := family_surjective X; obtain ⟨Y, rfl⟩ := family_surjective Y
    rw [inf_family, choose_family, choose_family, choose_family])
  (fun f X => by obtain ⟨X, rfl⟩ := family_surjective X; rw [map_family, choose_family, choose_family])
  fun f X => by obtain ⟨X, rfl⟩ := family_surjective X; rw [comap_family, choose_family, choose_family]

@[simp] theorem term_family (X : ∀ i, (L i).Sub ι) (i) : term i (family X) = X i := congrFun (choose_family X) i
@[simp] theorem family_term (X : (Lin.product L).Sub ι) : (family fun i => term i X) = X := (family_surjective X).choose_spec

end Lin.Sub

/-- Construction for product used in `Hom.toProduct_apply`. -/
def Hom.toProduct {K : Lin} (φ : ∀ i, Hom K (L i)) : Hom K (.product L) :=
  .mk' (fun X => family fun i => φ i X) (by simp [inf_family]) (by simp [map_family]) (by simp [comap_family])

@[simp] theorem Hom.toProduct_apply {K : Lin} (φ : ∀ i, Hom K (L i)) (X : K.Sub ι) : toProduct φ X = family fun i => φ i X := rfl

/-- Structure for product with fields including `Mem`, `top`, `inf`, `map`. See `Families.pi`. -/
structure Families (L : I → Lin) where
  /-- Field of `Families` used by `Families.pi`, `Families.bot`. -/
  Mem : ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → Prop
  top {ι : Type} [Finite ι] : Mem fun i => (⊤ : (L i).Sub ι)
  inf {ι : Type} [Finite ι] {X Y : ∀ i, (L i).Sub ι} : Mem X → Mem Y → Mem fun i => X i ⊓ Y i
  map {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : ∀ i, (L i).Sub ι} : Mem X → Mem fun i => (X i).map f
  comap {ι κ : Type} [Finite ι] [Finite κ] {f : Mat ι κ} {X : ∀ i, (L i).Sub κ} : Mem X → Mem fun i => (X i).comap f

instance : CoeFun (Families L) fun _ => ∀ {ι : Type} [Finite ι], (∀ i, (L i).Sub ι) → Prop := ⟨@Families.Mem _ _⟩

namespace Families
variable (P Q : Families L) {X Y : ∀ i, (L i).Sub ι}

instance : Top (Families L) := ⟨⟨fun _ => True, trivial, fun h _ => h, id, id⟩⟩
instance : Min (Families L) := ⟨fun P Q => ⟨fun X => P X ∧ Q X, ⟨P.top, Q.top⟩, fun h h' => ⟨P.inf h.1 h'.1, Q.inf h.2 h'.2⟩,
  And.imp P.map Q.map, And.imp P.comap Q.comap⟩⟩

@[simp] theorem top_apply : (⊤ : Families L) X := trivial
@[simp] theorem inf_apply : (P ⊓ Q) X ↔ P X ∧ Q X := .rfl

/-- Construction for product used in `Families.toClass_apply`. -/
def toClass : Class (.product L) where
  Mem X := P fun i => term i X
  top := by simpa using fun {ι} [Finite ι] => P.top (ι := ι)
  inf h h' := by simpa using P.inf h h'
  map h := by simpa using P.map h
  comap h := by simpa using P.comap h

@[simp] theorem toClass_apply {X : (Lin.product L).Sub ι} : P.toClass X ↔ P fun i => term i X := .rfl

theorem bot : P fun i => (⊥ : (L i).Sub ι) := by simpa using P.toClass_apply.1 (P.toClass.bot (ι := ι))
attribute [simp] top bot
theorem prod {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : P fun i => (X i).prod (Y i) := P.inf (P.comap h) (P.comap h')
theorem sup (h : P X) (h' : P Y) : P fun i => X i ⊔ Y i := by simpa only [Lin.Sub.sup_eq_map] using P.map (P.prod h h')
theorem finsetInf {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) : P fun i => s.inf (X i) := by
  simpa using P.toClass.finsetInf (s := s) (X := fun a => family (X · a)) (by simpa using h)
theorem finsetSup {β : Type*} {s : Finset β} {X : ∀ i, β → (L i).Sub ι} (h : ∀ a ∈ s, P (X · a)) : P fun i => s.sup (X i) := by
  simpa using P.toClass.finsetSup (s := s) (X := fun a => family (X · a)) (by simpa using h)
theorem inter {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : P fun i => inter (X i) := P.finsetInf fun a _ => h a
theorem reindex {e : ι ≃ κ} (h : P X) : P fun i => (X i).reindex e := P.comap h
theorem pi {X : ∀ i, α → (L i).Sub ι} (h : ∀ a, P (X · a)) : P fun i => pi (X i) := P.inter fun a => P.comap (h a)
theorem sigma {ι : α → Type} [∀ a, Finite (ι a)] {X : ∀ i a, (L i).Sub (ι a)} (h : ∀ a, P (X · a)) : P fun i => sigma (X i) :=
  P.inter fun a => P.comap (h a)
theorem left (h : P X) : P fun i => (X i).left κ := P.inter fun _ => P.comap h
theorem right (h : P X) : P fun i => (X i).right κ := P.inter fun _ => P.comap h
theorem pow {Q : ∀ i, (L i).Sub Unit} (h : P Q) : P fun i => (Q i).pow κ := P.inter fun _ => P.comap h
theorem tens {Y : ∀ i, (L i).Sub κ} (h : P X) (h' : P Y) : P fun i => (X i).tens (Y i) := P.inf (P.left h) (P.right h')

end Families

/-- Propagate family membership through the closure rules for subspaces. -/
macro (name := tacticInFamilies) "in_families" : tactic => `(tactic| repeat' with_reducible first
  | assumption | exact Families.top _ | exact Families.bot _ | apply Families.inf | apply Families.sup | apply Families.map
  | apply Families.comap | apply Families.prod | apply Families.reindex | apply Families.left | apply Families.right
  | apply Families.pow | apply Families.tens | (apply Families.pi; intro) | (apply Families.sigma; intro) | (apply Families.inter; intro)
  | (apply Families.finsetInf; intro _ _) | (apply Families.finsetSup; intro _ _) | solve_by_elim (maxDepth := 2))

end GaussianFoundations

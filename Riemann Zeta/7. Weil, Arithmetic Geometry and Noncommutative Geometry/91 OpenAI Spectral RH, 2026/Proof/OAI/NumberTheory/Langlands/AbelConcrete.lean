-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Ac

/-!
# An abelian category equipped with coordinates for chasing

`ModelA C` is an additive functor to abelian groups. The `Abel C` class picks a faithful
model in which kernel and cokernel data exist and isomorphisms are reflected. These are
convenient axioms to express that C is abelian and the chosen faithful additive functor
is exact. E.g. for the embedding, one may use Freyd-Mitchell on an arbitrary Mathlib
abelian category (bridge separately). The elements in the chosen model are used as if the
objects were groups and arrows were maps. No compatibility with tensor products or functors
between categories should be assumed in these coordinates.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

/-- A representation in abelian groups. -/
structure ModelA (C : Ac.{u}) where
  /-- Field of `ModelA` with type `C → Type v`. See `ModelA.bip_eq`, `ModelA.act_inl`. -/
  El : C → Type v
  [group (X : C) : AddCommGroup (El X)]
  /-- Field of `ModelA` with type `∀ {X Y}, Mor X Y → El X →+ El Y`. See `ModelA.bip_eq`, `ModelA.act_inl`. -/
  act : ∀ {X Y}, Mor X Y → El X →+ El Y
  act_aid : ∀ {X} (x : El X), act (aid X) x = x
  act_seq : ∀ {X Y Z} (f : Mor X Y) (g : Mor Y Z) (x : El X),
    act (f ≫ₐ g) x = act g (act f x)
  act_add : ∀ {X Y} (f g : Mor X Y) (x : El X),
    act (f + g) x = act f x + act g x

attribute [instance] ModelA.group
attribute [simp] ModelA.act_aid ModelA.act_seq ModelA.act_add

variable {C : Ac}

namespace ModelA

variable (M : ModelA C)

/-- In abel concrete, `Faithful` denotes `∀ {X Y} (f g : Mor X Y), (∀ x, M.act f x = M.act g x) → f = g`. -/
def Faithful : Prop := ∀ {X Y} (f g : Mor X Y), (∀ x, M.act f x = M.act g x) → f = g

/-- Convenient formulation of abelianness with exact faithful coordinates. -/
structure Good : Prop where
  faithful : M.Faithful
  hasKer : ∀ {X Y} (f : Mor X Y), ∃ (K : C) (i : Mor K X),
    Function.Injective (M.act i) ∧
    (∀ x, M.act f x = 0 ↔ ∃ k, M.act i k = x)
  hasCoker : ∀ {X Y} (f : Mor X Y), ∃ (Q : C) (p : Mor Y Q),
    Function.Surjective (M.act p) ∧
    (∀ y, M.act p y = 0 ↔ ∃ x, M.act f x = y)
  reflects : ∀ {X Y} (f : Mor X Y), Function.Bijective (M.act f) →
    ∃ g : Mor Y X, f ≫ₐ g = aid _ ∧ g ≫ₐ f = aid _

end ModelA

/-- An abelian category, equipped with faithful exact coordinates for element chasing. -/
class Abel (C : Ac.{u}) where
  /-- Field of `Abel` with type `ModelA.{u,u} C`. See `El`, `Mor.act`. -/
  model : ModelA.{u,u} C
  good : model.Good

variable [Abel C] {X Y Z : C}

/-- Elements in the chosen model. -/
def El (X : C) : Type _ := (Abel.model (C := C)).El X

instance : AddCommGroup (El X) := (Abel.model (C := C)).group _

/-- Realize a morphism as a function on elements. -/
def Mor.act (f : Mor X Y) (x : El X) : El Y :=
  (Abel.model (C := C)).act f x

instance : CoeFun (Mor X Y) (fun _ => El X → El Y) := ⟨Mor.act⟩

namespace Mor

@[simp] theorem aid_apply (x : El X) : aid X x = x := Abel.model.act_aid x

@[simp] theorem seq_apply (f : Mor X Y) (g : Mor Y Z) (x : El X) :
    (f ≫ₐ g) x = g (f x) := Abel.model.act_seq f g x

@[simp] theorem add_apply (f g : Mor X Y) (x : El X) :
    (f + g) x = f x + g x := Abel.model.act_add f g x

@[simp] theorem zero_apply (Y) (x : El X) :
    (0 : Mor X Y) x = 0 :=
  add_left_cancel ((add_apply (0 : Mor X Y) 0 x).symm.trans (by simp))

@[simp] theorem neg_apply (f : Mor X Y) (x : El X) :
    (-f) x = -f x :=
  add_left_cancel ((add_apply f (-f) x).symm.trans (by simp))

@[simp] theorem sub_apply (f g : Mor X Y) (x : El X) :
    (f - g) x = f x - g x := by simp [sub_eq_add_neg]

/-- Construction for abel concrete used in `Mor.qLinear`, `CharOp.dual`. -/
def addHom (f : Mor X Y) : El X →+ El Y where
  toFun := f
  map_add' := (Abel.model.act f).map_add
  map_zero' := (Abel.model.act f).map_zero

@[simp] theorem map_add (f : Mor X Y) (a b : El X) :
    f (a + b) = f a + f b := f.addHom.map_add a b

@[simp] theorem map_zero (f : Mor X Y) : f 0 = 0 := f.addHom.map_zero

@[simp] theorem map_neg (f : Mor X Y) (a : El X) :
    f (-a) = - f a := f.addHom.map_neg a

@[simp] theorem map_sub (f : Mor X Y) (a b : El X) :
    f (a - b) = f a - f b := f.addHom.map_sub a b

/-- Equality in coordinates detects equality of morphisms. -/
theorem ext {f g : Mor X Y} (h : ∀ x, f x = g x) : f = g :=
  Abel.good.faithful f g h

/-- In abel concrete, `Monic` denotes `Function.Injective f`. See `Mor.epic_op`, `Mor.monic_op`. -/
def Monic (f : Mor X Y) : Prop := Function.Injective f
/-- In abel concrete, `Epic` denotes `Function.Surjective f`. See `Mor.epic_op`, `Mor.Epic.seq`. -/
def Epic (f : Mor X Y) : Prop := Function.Surjective f

end Mor

/-- Exactness, equivalently `f.range = g.ker`. -/
def ExactA (f : Mor X Y) (g : Mor Y Z) : Prop :=
  ∀ y, g y = 0 ↔ ∃ x, f x = y

/-- Conditions for abel concrete with fields `monic`, `exact`. See `Sb.short`, `short_iff`. -/
structure ShortExactA (f : Mor X Y) (g : Mor Y Z) : Prop where
  monic : f.Monic
  exact : ExactA f g
  epic : g.Epic

namespace AF

variable {D : Ac} [Abel D]

/-- Exactness: preserves short exact sequences. -/
def Exact (F : AF C D) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    ShortExactA (F.map f) (F.map g)

/-- Predicate for abel concrete used in `AF.leftExact_op`, `AF.rightExact_op`. -/
def RightExact (F : AF C D) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ExactA f g → g.Epic →
    ExactA (F.map f) (F.map g) ∧ (F.map g).Epic

/-- Predicate for abel concrete used in `AF.leftExact_op`, `AF.LeftExact.seq`. -/
def LeftExact (F : AF C D) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ExactA f g → f.Monic →
    ExactA (F.map f) (F.map g) ∧ (F.map f).Monic

end AF

end OAI.NumberTheory.Langlands

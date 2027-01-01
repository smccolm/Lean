-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum

/-!
# Tensor positions

A shape is an unlabelled tensor tree. Its position type is finite, definitionally
a sum in the pair constructor. We then equip positions with labels to obtain a context
`Ctx α`; relabelling preserves the position type by definition.

* `Shape.eval` : evaluate the iterated tensor in a tensor category
* `Shape.map` : tensor arrows
* `Ctx.eval` : evaluate, given a map from labels to objects
* `Ctx.Emb` : label-preserving embedding of positions
* `Ctx.Iso` : label-preserving bijection of positions

This file has the core definitions only. Coherence isomorphisms for `Iso`s, and
cylinder actions (e.g. on predicates) for `Emb`s, are in separate modules.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

universe u v

/-- Unlabelled tensor tree. -/
inductive Shape
  | one
  | leaf
  | pair (s t : Shape)

namespace Shape

/-- Type of positions (the leaves). -/
abbrev pos (s : Shape) : Type :=
  Shape.rec Empty Unit (fun _ _ X Y => X ⊕ Y) s

instance (s : Shape) : Fintype s.pos :=
  Shape.rec (motive := fun s => Fintype s.pos)
    (inferInstanceAs (Fintype Empty)) (inferInstanceAs (Fintype Unit))
    (fun s t _ _ => inferInstanceAs (Fintype (s.pos ⊕ t.pos))) s

variable {α : Type u}

/-- Fold with given unit and product (nonassociative), labelling the positions. -/
abbrev fold (unit : α) (mul : α → α → α) (s : Shape) : (s.pos → α) → α :=
  Shape.rec (motive := fun t => (t.pos → α) → α)
    (fun _ => unit)
    (fun f => f ())
    (fun _ _ l r f => mul (l (fun i => f (.inl i))) (r (fun i => f (.inr i))))
    s

variable {C : Ac} [Tensor C]

/-- Evaluate the tensor tree. -/
abbrev eval (s : Shape) (X : s.pos → C) : C := s.fold (tUnit C) tObj X

/-- Tensor arrows. -/
def map (s : Shape) {X Y : s.pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    Mor (s.eval X) (s.eval Y) :=
  Shape.rec (motive := fun t => (X Y : t.pos → C) → (∀ i, Mor (X i) (Y i)) →
      Mor (t.eval X) (t.eval Y))
    (fun _ _ _ => aid (tUnit C))
    (fun _ _ g => g ())
    (fun _ _ l r X Y g =>
      l (fun i => X (.inl i)) (fun i => Y (.inl i)) (fun i => g (.inl i)) ⊗ₐ
      r (fun i => X (.inr i)) (fun i => Y (.inr i)) (fun i => g (.inr i)))
    s X Y f

theorem eval_one (X : one.pos → C) : one.eval X = tUnit C := rfl
theorem eval_leaf (X : leaf.pos → C) : leaf.eval X = X () := rfl
theorem eval_pair (s t : Shape) (X : (s.pair t).pos → C) :
    (s.pair t).eval X =
      s.eval (fun i => X (.inl i)) ⊗ₒ t.eval (fun i => X (.inr i)) :=
  rfl

theorem map_one {X Y : one.pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    one.map f = aid (tUnit C) :=
  rfl

theorem map_leaf {X Y : leaf.pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    leaf.map f = f () :=
  rfl

theorem map_pair (s t : Shape) {X Y : (s.pair t).pos → C} (f : ∀ i, Mor (X i) (Y i)) :
    (s.pair t).map f = s.map (fun i => f (.inl i)) ⊗ₐ t.map (fun i => f (.inr i)) :=
  rfl

@[simp] theorem map_aid (s : Shape) (X : s.pos → C) :
    s.map (fun i => aid (X i)) = aid (s.eval X) := by
  induction s with
  | one | leaf => rfl
  | pair s t p q =>
    rw [map_pair, p, q, tMap_aid]

theorem map_seq (s : Shape) {X Y Z : s.pos → C}
    (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i)) :
    s.map (fun i => f i ≫ₐ g i) = s.map f ≫ₐ s.map g := by
  induction s with
  | one => exact (Mor.aid_seq (aid (tUnit C))).symm
  | leaf => rfl
  | pair s t p q => rw [map_pair, p, q, tMap_seq, map_pair, map_pair]

/-- Construction for shape used in `tAllIso`. -/
def iso (s : Shape) {X Y : s.pos → C} (f : ∀ i, IsoA (X i) (Y i)) :
    IsoA (s.eval X) (s.eval Y) :=
  ⟨s.map (fun i => (f i).hom), s.map (fun i => (f i).inv),
    by rw [← map_seq]; simp, by rw [← map_seq]; simp⟩

end Shape

/-- A tensor shape with positions labelled in `α`. -/
structure Ctx (α : Type u) where
  /-- Field of `Ctx` with type `Shape`. See `Ctx.pluck_left`, `Ctx.pluck_pair`. -/
  shape : Shape
  /-- Field of `Ctx` with type `shape.pos → α`. See `Ctx.pluck_left`, `Ctx.pluck_pair`. -/
  lab : shape.pos → α

namespace Ctx

variable {α : Type u} {β : Type v} {C : Ac} [Tensor C]

/-- In shape, `pos` denotes `X.shape.pos`. See `Ctx.pluck_left`, `Ctx.erased_self`. -/
abbrev pos (X : Ctx α) : Type := X.shape.pos

/-- In shape, `one` denotes `⟨.one, Empty.elim⟩`. See `Ctx.eval_one`, `Ctx.collapse_one`. -/
abbrev one : Ctx α := ⟨.one, Empty.elim⟩
/-- In shape, `leaf` denotes `⟨.leaf, fun _ => a⟩`. See `Ctx.eval_leaf`, `Ctx.Iso.gen_leaf`. -/
abbrev leaf (a : α) : Ctx α := ⟨.leaf, fun _ => a⟩
/-- Construction for shape used in `Ctx.map_pair`, `Ctx.eval_pair`. -/
abbrev pair (X Y : Ctx α) : Ctx α :=
  ⟨.pair X.shape Y.shape, Sum.rec (motive := fun _ => α) X.lab Y.lab⟩

/-- Relabel. Preserves positions definitionally. -/
abbrev relabel (X : Ctx α) (f : α → β) : Ctx β := ⟨X.shape, fun i => f (X.lab i)⟩

/-- Evaluate with an assignment of objects to labels. -/
abbrev eval (X : Ctx α) (F : α → C) : C := X.shape.eval (fun i => F (X.lab i))

theorem eval_one (F : α → C) : one.eval F = tUnit C := rfl
theorem eval_leaf (F : α → C) (a : α) : (leaf a).eval F = F a := rfl
theorem eval_pair (X Y : Ctx α) (F : α → C) :
    (X.pair Y).eval F = X.eval F ⊗ₒ Y.eval F :=
  rfl

/-- A label-preserving embedding of positions. -/
structure Emb (X Y : Ctx α) where
  /-- Field of `Emb` with type `X.pos → Y.pos`. See `Ctx.Emb.join_inl`, `Ctx.Emb.join_inr`. -/
  toFun : X.pos → Y.pos
  injective : Function.Injective toFun
  lab : ∀ i, Y.lab (toFun i) = X.lab i

/-- A label-preserving bijection of positions. -/
structure Iso (X Y : Ctx α) where
  /-- Field of `Iso` with type `X.pos ≃ Y.pos`. See `Ctx.Iso.gen_leaf`, `Ctx.Iso.pair_inl`. -/
  equiv : X.pos ≃ Y.pos
  lab : ∀ i, Y.lab (equiv i) = X.lab i

variable {W X Y Z : Ctx α}

namespace Emb

instance : CoeFun (Emb X Y) (fun _ => X.pos → Y.pos) := ⟨toFun⟩

theorem ext {e e' : Emb X Y} (h : ∀ i, e i = e' i) : e = e' := by
  cases e; cases e'
  cases funext h
  rfl

/-- In shape, `refl` denotes `⟨id, fun _ _ h => h, fun _ => rfl⟩`. See `Ctx.Emb.refl_apply`, `Ctx.Emb.refl_trans`. -/
def refl (X : Ctx α) : Emb X X := ⟨id, fun _ _ h => h, fun _ => rfl⟩

/-- In shape, `trans` denotes `⟨fun i => e' (e i), e'.injective.comp e.injective, fun _ => (e'.lab _).trans (e.lab _)⟩`. See `Ctx.Emb.sub_trans`, `Ctx.Emb.refl_trans`. -/
def trans (e : Emb X Y) (e' : Emb Y Z) : Emb X Z :=
  ⟨fun i => e' (e i), e'.injective.comp e.injective, fun _ => (e'.lab _).trans (e.lab _)⟩

/-- In shape, `inl` denotes `⟨Sum.inl, Sum.inl_injective, fun _ => rfl⟩`. See `Ctx.Emb.inl_apply`, `Ctx.Emb.disjoint_inl_inr`. -/
def inl (X Y : Ctx α) : Emb X (X.pair Y) :=
  ⟨Sum.inl, Sum.inl_injective, fun _ => rfl⟩

/-- In shape, `inr` denotes `⟨Sum.inr, Sum.inr_injective, fun _ => rfl⟩`. See `Ctx.Emb.inr_apply`, `Ctx.Emb.disjoint_inl_inr`. -/
def inr (X Y : Ctx α) : Emb Y (X.pair Y) :=
  ⟨Sum.inr, Sum.inr_injective, fun _ => rfl⟩

/-- Construction for shape used in `Ctx.Emb.pair_inl`, `Ctx.Emb.pair_inr`. -/
def pair (e : Emb X Y) (e' : Emb W Z) : Emb (X.pair W) (Y.pair Z) where
  toFun := Sum.map e e'
  injective := Sum.map_injective.mpr ⟨e.injective, e'.injective⟩
  lab := by
    rintro (i | i)
    · exact e.lab i
    · exact e'.lab i

/-- In shape, `relabel` denotes `⟨e, e.injective, fun _ => congrArg f (e.lab _)⟩`. -/
def relabel (e : Emb X Y) (f : α → β) : Emb (X.relabel f) (Y.relabel f) :=
  ⟨e, e.injective, fun _ => congrArg f (e.lab _)⟩

end Emb

namespace Iso

instance : CoeFun (Iso X Y) (fun _ => X.pos → Y.pos) := ⟨fun e => e.equiv⟩

theorem ext {e e' : Iso X Y} (h : ∀ i, e i = e' i) : e = e' := by
  cases e; cases e'
  cases Equiv.ext h
  rfl

/-- In shape, `emb` denotes `⟨e, e.equiv.injective, e.lab⟩`. See `Ctx.Iso.emb_apply`. -/
def emb (e : Iso X Y) : Emb X Y := ⟨e, e.equiv.injective, e.lab⟩

/-- In shape, `refl` denotes `⟨Equiv.refl _, fun _ => rfl⟩`. See `Ctx.Iso.coh_refl`, `Ctx.Iso.gcoh_refl`. -/
def refl (X : Ctx α) : Iso X X := ⟨Equiv.refl _, fun _ => rfl⟩

/-- In shape, `trans` denotes `⟨e.equiv.trans e'.equiv, fun _ => (e'.lab _).trans (e.lab _)⟩`. See `Ctx.Iso.coh_trans`, `Ctx.Iso.gcoh_trans`. -/
def trans (e : Iso X Y) (e' : Iso Y Z) : Iso X Z :=
  ⟨e.equiv.trans e'.equiv, fun _ => (e'.lab _).trans (e.lab _)⟩

/-- In shape, `symm` denotes `⟨e.equiv.symm, fun _ => (e.lab _).symm.trans (congrArg _ (e.equiv.apply_symm_apply _))⟩`. See `Ctx.Iso.coh_symm`, `Ctx.Iso.gcoh_symm`. -/
def symm (e : Iso X Y) : Iso Y X :=
  ⟨e.equiv.symm, fun _ => (e.lab _).symm.trans (congrArg _ (e.equiv.apply_symm_apply _))⟩

/-- In shape, `pair` denotes `⟨Equiv.sumCongr e.equiv e'.equiv, (e.emb.pair e'.emb).lab⟩`. See `Ctx.Iso.coh_pair`, `Ctx.Iso.pair_inl`. -/
def pair (e : Iso X Y) (e' : Iso W Z) : Iso (X.pair W) (Y.pair Z) :=
  ⟨Equiv.sumCongr e.equiv e'.equiv, (e.emb.pair e'.emb).lab⟩

/-- Construction for shape used in `Ctx.Iso.coh_assoc`, `Ctx.Iso.gcoh_assoc`. -/
def assoc (X Y Z : Ctx α) : Iso ((X.pair Y).pair Z) (X.pair (Y.pair Z)) :=
  ⟨Equiv.sumAssoc .., by rintro ((_ | _) | _) <;> rfl⟩

/-- Construction for shape used in `Ctx.Iso.coh_braid`, `Ctx.Iso.braid_symm`. -/
def braid (X Y : Ctx α) : Iso (X.pair Y) (Y.pair X) :=
  ⟨Equiv.sumComm .., by rintro (_ | _) <;> rfl⟩

/-- Construction for shape used in `Ctx.Iso.coh_lunit`, `Ctx.Iso.gcoh_lunit`. -/
def lunit (X : Ctx α) : Iso (one.pair X) X :=
  ⟨Equiv.emptySum Empty _, by rintro (_ | _) <;> first | rfl | contradiction⟩

/-- Construction for shape used in `Ctx.Iso.coh_runit`, `Ctx.Iso.gcoh_runit`. -/
def runit (X : Ctx α) : Iso (X.pair one) X :=
  ⟨Equiv.sumEmpty _ Empty, by rintro (_ | _) <;> first | rfl | contradiction⟩

/-- In shape, `relabel` denotes `⟨e.equiv, fun _ => congrArg f (e.lab _)⟩`. See `Ctx.Iso.coh_relabel`, `Ctx.Iso.gcoh_relabel`. -/
def relabel (e : Iso X Y) (f : α → β) : Iso (X.relabel f) (Y.relabel f) :=
  ⟨e.equiv, fun _ => congrArg f (e.lab _)⟩

end Iso
end Ctx
end OAI.NumberTheory.Langlands

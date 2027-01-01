-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.LabelCat.Backend.Mat.LabelCatMatrixTensor

/-!
# Singleton arrays

We allow different shapes even on singletons. This makes tensoring them
literal, while arrows are canonically entry arrows.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


/-- Unit shape in the construction of label cat dot. See `LabelCat.Backend.shape`, `LabelCat.Backend.UnitShape.shape`. -/
inductive UnitShape
  | atom
  | prod (s t : UnitShape)

/-- Construction for label cat dot used in `LabelCat.Backend.UnitShape.unique`, `LabelCat.Backend.Dot.i`. -/
@[instance_reducible]
def UnitShape.shape : UnitShape → Shape
  | .atom => .atom
  | .prod s t => .prod s.shape t.shape

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.i`. -/
@[instance_reducible]
def UnitShape.unique : (s : UnitShape) → Unique (Shape.Pos.{u} s.shape)
  | .atom => ⟨⟨PUnit.unit⟩, fun _ => rfl⟩
  | .prod s t =>
      ⟨⟨(s.unique.default, t.unique.default)⟩, fun (i, j) =>
        Prod.ext (s.unique.uniq i) (t.unique.uniq j)⟩

/-- Data for label cat dot with fields `shape`, `key`. See `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.all_i`. -/
structure Dot (C : Ac.{u}) (G : SG.{v,w}) where
  /-- Field of `Dot` with type `UnitShape`. See `LabelCat.Backend.Dot.i`, `LabelCat.Backend.Dot.obj`. -/
  shape : UnitShape
  /-- Field of `Dot` with type `Key C G`. See `LabelCat.Backend.Dot.s_pair`, `LabelCat.Backend.Dot.val_id`. -/
  key : Key C G

namespace Dot

open scoped Entry

variable {C : Ac.{u}} {G : SG.{v,w}}

/-- In label cat dot, `obj` denotes `(⟨x.shape.shape, fun _ => x.key⟩ : Arr C G)`. See `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.s_seq`. -/
@[instance_reducible]
def obj (x : Dot C G) : Mat.cat C G := (⟨x.shape.shape, fun _ => x.key⟩ : Arr C G)

/-- In label cat dot, `arr` denotes `x.obj`. See `LabelCat.Backend.Dot.all_i`, `LabelCat.Backend.Dot.i`. -/
abbrev arr (x : Dot C G) : Arr C G := x.obj

/-- In label cat dot, `i` denotes `x.shape.unique.default`. See `LabelCat.Backend.Dot.all_i`, `LabelCat.Backend.Dot.dec`. -/
abbrev i (x : Dot C G) : x.arr.Ix := x.shape.unique.default

/-- In label cat dot, `base` denotes `x.key.base`. See `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.s_seq`. -/
abbrev base (x : Dot C G) := x.key.base
/-- In label cat dot, `lab` denotes `x.key.lab`. See `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.s_seq`. -/
abbrev lab (x : Dot C G) := x.key.lab

/-- In label cat dot, `val` denotes `(fun _ _ => e : Mat x.arr y.arr)`. See `LabelCat.Backend.Dot.val_id`, `LabelCat.Backend.Dot.val_seq`. -/
def val (x y : Dot C G) (e : Entry x.key y.key) : Mor x.obj y.obj :=
  (fun _ _ => e : Mat x.arr y.arr)

theorem all_i (x : Dot C G) (j : x.arr.Ix) : j = x.i := x.shape.unique.uniq j


theorem ext (x y : Dot C G) {f g : Mor x.obj y.obj}
    (h : (show Mat x.arr y.arr from f) x.i y.i = (show Mat x.arr y.arr from g) x.i y.i) :
    f = g := by
  change (show Mat x.arr y.arr from f) = _
  funext i j
  rw [all_i x i, all_i y j]
  exact h

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.s`, `LabelCat.Backend.Packet.dec`. -/
def dec (x y : Dot C G) : Mor x.obj y.obj ≃+ Entry x.key y.key where
  toFun f := (show Mat x.arr y.arr from f) x.i y.i
  invFun := val x y
  left_inv _ := ext x y rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

theorem val_id (x : Dot C G) :
    val x x (.id _) = aid x.obj :=
  ext x x (Mat.row_id x.arr x.i).eq.symm

theorem val_seq (x y z : Dot C G) (a : Entry x.key y.key) (b : Entry y.key z.key) :
    val x y a ≫ₐ val y z b = val x z (a ≫ₑ b) := by
  apply ext
  change ∑ _ : y.arr.Ix, a ≫ₑ b = _
  let : Unique y.arr.Ix := y.shape.unique
  exact Fintype.sum_unique _

/-- In label cat dot, `s` denotes `(dec x y).symm.toAddMonoidHom.comp (Entry.single x.key y.key g)`. See `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.s_seq`. -/
def s (x y : Dot C G) (g : GA x.lab y.lab) : Mor x.base y.base →+ Mor x.obj y.obj :=
  (dec x y).symm.toAddMonoidHom.comp (Entry.single x.key y.key g)

@[simp] theorem s_id (x : Dot C G) : s x x (.id _) (aid _) = aid _ :=
  val_id x

theorem s_seq (x y z : Dot C G) (g f g' f') :
    s x y g f ≫ₐ s y z g' f' = s x z (g ≫₉ g') (f ≫ₐ f') :=
  (val_seq _ _ _ (Entry.single x.key y.key g f) (Entry.single y.key z.key g' f')).trans
    (congrArg _ (Entry.single_seq ..))

section
variable [Tensor C]

instance : Mul (Dot C G) := ⟨fun x y => ⟨.prod x.shape y.shape, x.key*y.key⟩⟩
instance : One (Dot C G) := ⟨⟨.atom, 1⟩⟩

theorem s_pair (x y x' y' : Dot C G) (g f g' f') :
    s x y g f ⊗ₐ s x' y' g' f' = s (x*x') (y*y') (g ⊗₉ g') (f ⊗ₐ f') :=
  congrArg (val (x*x') (y*y')) (Entry.single_pair (X := x.key) (Y := x'.key)
    (X' := y.key) (Y' := y'.key) g f g' f')

theorem s_assoc (x y z : Dot C G) :
    s (x*y*z) (x*(y*z)) (.assoc x.lab y.lab z.lab)
      (tAssoc x.base y.base z.base).hom =
    (tAssoc x.obj y.obj z.obj).hom :=
  ext (x*y*z) (x*(y*z)) ((Mat.assoc x.arr y.arr z.arr).row ((x.i,y.i),z.i)).eq.symm

theorem s_braid (x y : Dot C G) :
    s (x*y) (y*x) (.braid x.lab y.lab) (tBraid x.base y.base).hom =
    (tBraid x.obj y.obj).hom :=
  ext (x*y) (y*x) ((Mat.braid x.arr y.arr).row (x.i,y.i)).eq.symm

theorem s_lUnit (x : Dot C G) :
    s ((1 : Dot C G)*x) x (.lUnit x.lab) (tLUnit x.base).hom =
    (tLUnit x.obj).hom :=
  ext (1*x) x ((Mat.lUnit x.arr).row (PUnit.unit,x.i)).eq.symm

theorem s_rUnit (x : Dot C G) :
    s (x*(1 : Dot C G)) x (.rUnit x.lab) (tRUnit x.base).hom =
    (tRUnit x.obj).hom :=
  ext (x*1) x ((Mat.rUnit x.arr).row (x.i,PUnit.unit)).eq.symm

end

section Sum

/-- In label cat dot, `sum` denotes `⟨.atom, ⟨bip x.base y.base, x.lab⟩⟩`. See `LabelCat.Backend.Dot.lab_sum`, `LabelCat.Backend.Dot.base_sum`. -/
@[instance_reducible]
def sum (x y : Dot C G) : Dot C G :=
  ⟨.atom, ⟨bip x.base y.base, x.lab⟩⟩

variable (x y : Dot C G) (g : GA x.lab y.lab)

open bip

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.pack_left`, `LabelCat.Backend.Dot.pack`. -/
def left : Mor x.obj (sum x y).obj :=
  s x (sum x y) (.id x.lab) (inl (X := x.base) (Y := y.base))

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.pack_right`, `LabelCat.Backend.Dot.pack`. -/
def right : Mor y.obj (sum x y).obj :=
  s y (sum x y) g.inv (inr (X := x.base) (Y := y.base))

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.pack_first`, `LabelCat.Backend.Dot.pack`. -/
def first : Mor (sum x y).obj x.obj :=
  s (sum x y) x (.id x.lab) (fst (X := x.base) (Y := y.base))

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.pack_second`, `LabelCat.Backend.Dot.pack`. -/
def second : Mor (sum x y).obj y.obj :=
  s (sum x y) y g (snd (X := x.base) (Y := y.base))

theorem base_sum : (sum x y).base = bip x.base y.base := rfl
theorem lab_sum : (sum x y).lab = x.lab := rfl

/-- Construction for label cat dot used in `LabelCat.Backend.Dot.pack_left`, `LabelCat.Backend.Dot.pack_first`. -/
def pack : IsoA (bip x.obj y.obj) (sum x y).obj where
  hom := desc (left x y) (right x y g)
  inv := lift (first x y) (second x y g)
  hom_inv := by
    apply ext_out <;> apply ext_in <;> simp <;>
      dsimp only [left, right, first, second] <;> rw [s_seq] <;>
      dsimp only [lab_sum, base_sum] <;> simp
  inv_hom := by
    rw [lift_desc, first, second, left, right, s_seq, s_seq]
    dsimp only [lab_sum, base_sum]
    rw [GA.seq_inv, GA.id_seq, ← map_add, total]
    apply s_id

theorem pack_left : inl ≫ₐ (pack x y g).hom = left x y :=
  inl_desc ..

theorem pack_right : inr ≫ₐ (pack x y g).hom = right x y g :=
  inr_desc ..

theorem pack_first : (pack x y g).inv ≫ₐ fst = first x y :=
  lift_fst ..

theorem pack_second : (pack x y g).inv ≫ₐ snd = second x y g :=
  lift_snd ..

end Sum
end Dot
end OAI.NumberTheory.Langlands.LabelCat.Backend

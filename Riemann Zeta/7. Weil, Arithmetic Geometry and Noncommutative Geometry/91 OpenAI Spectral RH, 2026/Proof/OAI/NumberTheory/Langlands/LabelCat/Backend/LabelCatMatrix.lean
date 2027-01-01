-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LabelCat.Backend.LabelCatEntry
public import Mathlib.Data.Fintype.BigOperators

/-!
# Matrices over keyed objects

The additive envelope for labelled homogeneous objects. Shapes instead
of arbitrary finite types keep universes small. Tensor structure in
`Mat.LabelCatMatrixTensor`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LabelCat.Backend

universe u v w
open scoped Ac SG


/-- Shape in the construction of label cat matrix. See `LabelCat.Backend.Shape.Pos`, `LabelCat.Backend.Shape.finPos`. -/
inductive Shape : Type
  | empty
  | atom
  | sum (s t : Shape)
  | prod (s t : Shape)

namespace Shape

/-- Construction for label cat matrix used in `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.add_seq`. -/
@[instance_reducible]
def Pos : Shape → Type u
  | .empty => PEmpty
  | .atom => PUnit
  | .sum s t => s.Pos ⊕ t.Pos
  | .prod s t => s.Pos × t.Pos

instance finPos : (s : Shape) → Fintype (Pos.{u} s)
  | .empty => inferInstanceAs (Fintype PEmpty)
  | .atom => inferInstanceAs (Fintype PUnit)
  | .sum s t =>
      letI := finPos s; letI := finPos t
      inferInstanceAs (Fintype (s.Pos ⊕ t.Pos))
  | .prod s t =>
      letI := finPos s; letI := finPos t
      inferInstanceAs (Fintype (s.Pos × t.Pos))

end Shape

/-- Data for label cat matrix with fields `shape`, `key`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.col_id`. -/
structure Arr (C : Ac.{u}) (G : SG.{v,w}) where
  /-- Field of `Arr` with type `Shape`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.add_seq`. -/
  shape : Shape
  /-- Field of `Arr` with type `Shape.Pos.{max u v w} shape → Key C G`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.col_id`. -/
  key : Shape.Pos.{max u v w} shape → Key C G

variable {C : Ac.{u}} {G : SG.{v,w}}
  {A B D E : Arr C G}

/-- In label cat matrix, `Ix` denotes `Shape.Pos.{max u v w} A.shape`. See `LabelCat.Backend.Dot.all_i`, `LabelCat.Backend.Mat.col_id`. -/
abbrev Arr.Ix (A : Arr C G) := Shape.Pos.{max u v w} A.shape

/-- In label cat matrix, `Mat` denotes `∀ i j, Entry (A.key i) (B.key j)`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.id_seq`. -/
abbrev Mat (A B : Arr C G) :=
  ∀ i j, Entry (A.key i) (B.key j)

namespace Mat

open scoped Entry


/-- Conditions for label cat matrix with fields `eq`, `zero`. See `LabelCat.Backend.Mat.row_id`, `LabelCat.Backend.Mat.Row.seq`. -/
structure Row (f : Mat A B) (i : A.Ix) (j : B.Ix) (e : Entry (A.key i) (B.key j)) : Prop where
  eq : f i j = e
  zero (k : B.Ix) : k ≠ j → f i k = 0

/-- Conditions for label cat matrix with fields `eq`, `zero`. See `LabelCat.Backend.Mat.col_id`, `LabelCat.Backend.Mat.Perm.col`. -/
structure Col (f : Mat A B) (i : A.Ix) (j : B.Ix) (e : Entry (A.key i) (B.key j)) : Prop where
  eq : f i j = e
  zero (k : A.Ix) : k ≠ i → f k j = 0

open Classical in
/-- In label cat matrix, `graph` denotes `fun i j => if h : s i = j then h ▸ e i else 0`. See `LabelCat.Backend.Mat.col_graph`, `LabelCat.Backend.Mat.row_graph`. -/
def graph (s : A.Ix → B.Ix) (e : ∀ i, Entry (A.key i) (B.key (s i))) :
    Mat A B :=
  fun i j => if h : s i = j then h ▸ e i else 0

theorem row_graph (s : A.Ix → B.Ix) (e : ∀ i, Entry (A.key i) (B.key (s i))) (i) :
    Row (graph s e) i (s i) (e i) := by
  refine ⟨by simp [graph], fun k hk => ?_⟩
  exact dite_eq_right hk.symm

theorem col_graph (s : A.Ix → B.Ix) (hs : Function.Injective s)
    (e : ∀ i, Entry (A.key i) (B.key (s i))) (i) :
    Col (graph s e) i (s i) (e i) :=
  ⟨(row_graph s e i).eq, fun k hk => (row_graph s e k).zero _ ((hs.ne hk).symm)⟩

/-- In label cat matrix, `id` denotes `graph (fun i => i) fun i => .id (A.key i)`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.col_id`. -/
def id (A : Arr C G) : Mat A A := graph (fun i => i) fun i => .id (A.key i)

theorem row_id (A : Arr C G) (i) : Row (id A) i i (.id _) :=
  row_graph ..

theorem col_id (A : Arr C G) (i) : Col (id A) i i (.id _) :=
  col_graph _ Function.injective_id ..

/-- Extensionality for a row with a specified potential nonzero entry. -/
theorem Row.ext {f g : Mat A B} {i j x y}
    (hf : Row f i j x) (hg : Row g i j y) (h : x = y) :
    f i = g i := by
  funext k
  by_cases he : k = j
  · subst k; rw [hf.eq, hg.eq, h]
  · rw [hf.zero k he, hg.zero k he]

/-- In label cat matrix, `seq` denotes `fun i k => ∑ j, f i j ≫ₑ g j k`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.id_seq`. -/
def seq (f : Mat A B) (g : Mat B D) : Mat A D :=
  fun i k => ∑ j, f i j ≫ₑ g j k

theorem Row.seq_apply {f : Mat A B} {i j e} (h : Row f i j e)
    (g : Mat B D) (k) : seq f g i k = e ≫ₑ g j k := by
  unfold seq
  rw [Finset.sum_eq_single j, h.eq]
  · intro j' _ ne; rw [h.zero _ ne, Entry.zero_seq]
  · simp

theorem Col.seq_apply {g : Mat B D} {j k e} (h : Col g j k e)
    (f : Mat A B) (i) : seq f g i k = f i j ≫ₑ e := by
  unfold seq
  rw [Finset.sum_eq_single j, h.eq]
  · intro j' _ ne; rw [h.zero _ ne, Entry.seq_zero]
  · simp

theorem Row.seq {f : Mat A B} {g : Mat B D} {i j k x y}
    (hf : Row f i j x) (hg : Row g j k y) :
    Row (seq f g) i k (x ≫ₑ y) := by
  refine ⟨by rw [hf.seq_apply, hg.eq], fun k' hk => ?_⟩
  rw [hf.seq_apply, hg.zero _ hk, Entry.seq_zero]

theorem id_seq (f : Mat A B) : seq (id A) f = f := by
  funext i j; rw [(row_id _ i).seq_apply, Entry.id_seq]

theorem seq_id (f : Mat A B) : seq f (id B) = f := by
  funext i j; rw [(col_id _ j).seq_apply, Entry.seq_id]

theorem seq_assoc (f : Mat A B) (g : Mat B D) (h : Mat D E) :
    seq (seq f g) h = seq f (seq g h) := by
  funext i l
  simp only [seq, Entry.sum_seq, Entry.seq_sum, Entry.seq_assoc]
  rw [Finset.sum_comm]

theorem add_seq (f f' : Mat A B) (g : Mat B D) :
    seq (f + f') g = seq f g + seq f' g := by
  funext i j; simp [seq, Finset.sum_add_distrib]

theorem seq_add (f : Mat A B) (g g' : Mat B D) :
    seq f (g + g') = seq f g + seq f g' := by
  funext i j; simp [seq, Finset.sum_add_distrib]

/-- In label cat matrix, `empty` denotes `⟨.empty, fun i => PEmpty.elim i⟩`. See `LabelCat.Backend.Mat.cat`. -/
@[instance_reducible]
def empty : Arr C G :=
  ⟨.empty, fun i => PEmpty.elim i⟩

/-- In label cat matrix, `sum` denotes `⟨.sum A.shape B.shape, Sum.elim A.key B.key⟩`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.inl_fst`. -/
@[instance_reducible]
def sum (A B : Arr C G) : Arr C G :=
  ⟨.sum A.shape B.shape, Sum.elim A.key B.key⟩

section Sum
variable (A B : Arr C G)

/-- In label cat matrix, `inl` denotes `graph Sum.inl fun i => .id (A.key i)`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.inl_fst`. -/
def inl : Mat A (sum A B) :=
  graph Sum.inl fun i => .id (A.key i)
/-- In label cat matrix, `inr` denotes `graph Sum.inr fun i => .id (B.key i)`. See `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.inr_fst`. -/
def inr : Mat B (sum A B) :=
  graph Sum.inr fun i => .id (B.key i)

/-- Construction for label cat matrix used in `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.inl_fst`. -/
def fst : Mat (sum A B) A
  | .inl i => id A i
  | .inr _ => 0

/-- Construction for label cat matrix used in `LabelCat.Backend.Mat.total`, `LabelCat.Backend.Mat.inl_snd`. -/
def snd : Mat (sum A B) B
  | .inl _ => 0
  | .inr i => id B i

theorem row_inl (i) :
    Row (inl A B) i (.inl i) (.id (A.key i)) :=
  row_graph ..

theorem row_inr (i) :
    Row (inr A B) i (.inr i) (.id (B.key i)) :=
  row_graph ..

theorem inl_fst : seq (inl A B) (fst A B) = id A := by
  funext i j; exact ((row_inl A B i).seq_apply ..).trans (Entry.id_seq (id A i j))

theorem inr_snd : seq (inr A B) (snd A B) = id B := by
  funext i j; exact ((row_inr A B i).seq_apply ..).trans (Entry.id_seq (id B i j))

theorem inl_snd : seq (inl A B) (snd A B) = 0 := by
  funext i j; exact ((row_inl A B i).seq_apply ..).trans (Entry.id_seq 0)

theorem inr_fst : seq (inr A B) (fst A B) = 0 := by
  funext i j; exact ((row_inr A B i).seq_apply ..).trans (Entry.id_seq 0)

theorem sum_ext {f g : Mat (sum A B) D}
    (hl : seq (inl A B) f = seq (inl A B) g)
    (hr : seq (inr A B) f = seq (inr A B) g) : f = g := by
  funext i j; cases i with
  | inl i =>
    have h := congrFun (congrFun hl i) j
    rw [(row_inl ..).seq_apply, (row_inl ..).seq_apply] at h
    exact (Entry.id_seq _).symm.trans (h.trans (Entry.id_seq _))
  | inr i =>
    have h := congrFun (congrFun hr i) j
    rw [(row_inr ..).seq_apply, (row_inr ..).seq_apply] at h
    exact (Entry.id_seq _).symm.trans (h.trans (Entry.id_seq _))

theorem zero_seq (g : Mat B D) : seq (0 : Mat A B) g = 0 := by
  funext i j; simp [seq]

theorem total : seq (fst A B) (inl A B) + seq (snd A B) (inr A B) = id (sum A B) := by
  apply sum_ext
  · rw [seq_add, ← seq_assoc, ← seq_assoc, inl_fst, inl_snd, id_seq, zero_seq, add_zero, seq_id]
  · rw [seq_add, ← seq_assoc, ← seq_assoc, inr_fst, inr_snd, id_seq, zero_seq, zero_add, seq_id]

end Sum

/-- Construction for label cat matrix used in `LabelCat.Backend.Dot.s_id`, `LabelCat.Backend.Dot.s_seq`. -/
@[instance_reducible]
def cat (C : Ac.{u}) (G : SG.{v,w}) : Ac.{max u v w} where
  Carrier := Arr C G
  Hom := Mat
  id := id
  seq := seq
  id_seq := id_seq
  seq_id := seq_id
  seq_assoc := seq_assoc
  add_seq := add_seq
  seq_add := seq_add
  zero := empty
  id_zero := by funext i; exact PEmpty.elim i
  plus := sum
  fst := fst _ _
  snd := snd _ _
  inl := inl _ _
  inr := inr _ _
  inl_fst := inl_fst
  inl_snd := inl_snd
  inr_fst := inr_fst
  inr_snd := inr_snd
  total := total

/-- An isomorphism over a permutation of the coordinates. -/
structure Perm (A B : Arr C G) where
  /-- Field of `Perm` with type `A.Ix ≃ B.Ix`. See `LabelCat.Backend.Mat.Perm.col`, `LabelCat.Backend.Mat.Perm.row`. -/
  s : A.Ix ≃ B.Ix
  /-- Field of `Perm` with type `A.Ix) : Entry.Gate (A.key i) (B.key (s i))`. See `LabelCat.Backend.Mat.Perm.col`, `LabelCat.Backend.Mat.Perm.row`. -/
  gate (i : A.Ix) : Entry.Gate (A.key i) (B.key (s i))

namespace Perm

variable (p : Perm A B)

/-- In label cat matrix, `hom` denotes `graph p.s (fun i => (p.gate i).hom)`. See `LabelCat.Backend.Mat.Perm.col`, `LabelCat.Backend.Mat.Perm.row`. -/
def hom : Mat A B :=
  graph p.s (fun i => (p.gate i).hom)

open Classical in
/-- In label cat matrix, `inv` denotes `fun j i => if h : p.s i = j then h ▸ (p.gate i).inv else 0`. See `LabelCat.Backend.Mat.Perm.hom_inv`, `LabelCat.Backend.Mat.Perm.inv_hom`. -/
def inv : Mat B A :=
  fun j i => if h : p.s i = j then h ▸ (p.gate i).inv else 0

theorem row (i) : Row p.hom i (p.s i) (p.gate i).hom := row_graph ..

theorem col (i) : Col p.hom i (p.s i) (p.gate i).hom := col_graph _ p.s.injective ..

theorem row_inv (i) : Row p.inv (p.s i) i (p.gate i).inv := by
  refine ⟨by simp [inv], fun k hk => ?_⟩
  exact dite_eq_right (p.s.injective.ne hk)

theorem hom_inv : seq p.hom p.inv = id A := by
  funext i
  exact ((p.row i).seq (p.row_inv i)).ext (row_id _ _) (Entry.single_inv ..).1

theorem inv_hom : seq p.inv p.hom = id B := by
  funext j
  obtain ⟨i, rfl⟩ := p.s.surjective j
  exact ((p.row_inv i).seq (p.row i)).ext (row_id _ _) (Entry.single_inv ..).2

/-- Construction for label cat matrix in terms of `Ac`, `SG`. -/
def iso : IsoA (C := cat C G) A B :=
  ⟨p.hom, p.inv, p.hom_inv, p.inv_hom⟩

/-- Commutation across permutation isomorphisms, given entrywise
commutation at the coordinates. -/
theorem square (q : Perm D E) (f : Mat A D) (g : Mat B E)
    (h : ∀ i j, f i j ≫ₑ (q.gate j).hom =
      (p.gate i).hom ≫ₑ g (p.s i) (q.s j)) :
    seq f q.hom = seq p.hom g := by
  funext i k
  obtain ⟨j, rfl⟩ := q.s.surjective k
  rw [(q.col j).seq_apply, (p.row i).seq_apply, h]

end Perm
end Mat
end OAI.NumberTheory.Langlands.LabelCat.Backend

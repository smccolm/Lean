-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Prod

/-!
# Unbundled array lenses

For coherent tensor-factor bookkeeping in the MatIso and array API.
Similar to `GaloisReciprocity.Port` but we need to work directly on unbundled types.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Data for array lens with fields including `get`, `put`. See `Score.L2.flag`, `Sq.pushScore_flag`. -/
structure ArrayLens (I J : Type*) where
  /-- Field of `ArrayLens` with type `J → I`. See `ArrayLens.mat_aux`, `ArrayLens.cut_apply`. -/
  get : J → I
  /-- Field of `ArrayLens` with type `J → I → J`. See `ArrayLens.mat_aux`, `ArrayLens.mem_flag`. -/
  put : J → I → J
  get_put : ∀ j i, get (put j i) = i
  put_get : ∀ j, put j (get j) = j
  put_put : ∀ j a b, put (put j a) b = put j b

namespace ArrayLens

attribute [simp] get_put put_get put_put

variable {I J K A B : Type*}

@[ext]
theorem ext {p q : ArrayLens I J} (h : ∀ j i, p.put j i = q.put j i) : p = q := by
  have g : p.get = q.get := funext fun j => calc
    p.get j = q.get (q.put j (p.get j)) := (q.get_put ..).symm
    _ = q.get j := by rw [← h, put_get]
  have m : p.put = q.put := funext (fun j => funext (h j))
  cases p; cases q; congr

/-- Construction for array lens used in `ArrayLens.mat_whole`, `ArrayLens.flag_whole`. -/
@[simps get put]
def whole (I : Type*) : ArrayLens I I where
  get i := i
  put _ i := i
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Construction for array lens used in `ArrayLens.Apart.pre`, `ArrayLens.left_prod`. -/
@[simps get put]
def trans (p : ArrayLens I J) (q : ArrayLens J K) : ArrayLens I K where
  get k := p.get (q.get k)
  put k i := q.put k (p.put (q.get k) i)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

/-- Construction for array lens used in `ArrayLens.mat_ofEquiv`, `ArrayLens.flag_ofEquiv`. -/
@[simps get put]
def ofEquiv (e : I ≃ J) : ArrayLens I J where
  get j := e.symm j
  put _ i := e i
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

/-- Construction for array lens used in `ArrayLens.mul_lr`, `ArrayLens.apart_lr`. -/
@[simps get put]
def left (I J : Type*) : ArrayLens I (I × J) where
  get z := z.1
  put z i := (i, z.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Construction for array lens used in `ArrayLens.mul_lr`, `ArrayLens.apart_lr`. -/
@[simps get put]
def right (I J : Type*) : ArrayLens J (I × J) where
  get z := z.2
  put z j := (z.1, j)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

/-- Construction for array lens used in `ArrayLens.mat_prod`, `ArrayLens.left_prod`. -/
@[simps get put]
def prod (p : ArrayLens I A) (q : ArrayLens J B) : ArrayLens (I × J) (A × B) where
  get z := (p.get z.1, q.get z.2)
  put z i := (p.put z.1 i.1, q.put z.2 i.2)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := by simp

@[simp] theorem whole_trans (p : ArrayLens I J) : (whole I).trans p = p := rfl
@[simp] theorem trans_whole (p : ArrayLens I J) : p.trans (whole J) = p := rfl

theorem trans_assoc (p : ArrayLens I J) (q : ArrayLens J K) (r : ArrayLens K A) :
    (p.trans q).trans r = p.trans (q.trans r) := rfl

@[simp] theorem left_prod (p : ArrayLens I A) (q : ArrayLens J B) :
    (left I J).trans (p.prod q) = p.trans (left A B) := by
  ext <;> simp

@[simp] theorem right_prod (p : ArrayLens I A) (q : ArrayLens J B) :
    (right I J).trans (p.prod q) = q.trans (right A B) := by
  ext <;> simp

/-- In array lens, `Apart` denotes `∀ k i j, q.put (p.put k i) j = p.put (q.put k j) i`. See `ArrayLens.apart_lr`, `ArrayLens.Apart.pre`. -/
def Apart (p : ArrayLens I K) (q : ArrayLens J K) : Prop :=
  ∀ k i j, q.put (p.put k i) j = p.put (q.put k j) i

namespace Apart

variable {p : ArrayLens I K} {q : ArrayLens J K}

theorem symm (h : p.Apart q) : q.Apart p := fun k j i => (h k i j).symm

theorem read (h : p.Apart q) (k j) : p.get (q.put k j) = p.get k := by
  simpa using congrArg p.get (h k (p.get k) j)

theorem pre (h : p.Apart q) (r : ArrayLens A I) : (r.trans p).Apart q := by
  intro k i j
  simp only [trans_put, h.read]
  exact h ..

theorem post (h : p.Apart q) (r : ArrayLens K A) : (p.trans r).Apart (q.trans r) := by
  intro k i j
  simp only [trans_put, get_put, put_put, h ..]

/-- Construction for array lens used in `ArrayLens.Apart.left_pair`, `ArrayLens.Apart.right_pair`. -/
@[simps get put]
def pair (h : p.Apart q) : ArrayLens (I × J) K where
  get k := (p.get k, q.get k)
  put k z := p.put (q.put k z.2) z.1
  get_put _ _ := by simp [h.symm.read]
  put_get _ := by simp
  put_put _ _ _ := by simp [h ..]

@[simp] theorem left_pair (h : p.Apart q) : (left I J).trans h.pair = p := by
  ext; simp

@[simp] theorem right_pair (h : p.Apart q) : (right I J).trans h.pair = q := by
  ext; simp [← h ..]

end Apart

theorem apart_lr (I J : Type*) : (left I J).Apart (right I J) := fun _ _ _ => rfl

/-- In array lens, `split` denotes `(right K I).trans (ofEquiv e.symm)`. See `ArrayLens.mat_aux`, `ArrayLens.get_split`. -/
def split (e : J ≃ K × I) : ArrayLens I J :=
  (right K I).trans (ofEquiv e.symm)

@[simp] theorem get_split (e : J ≃ K × I) (j : J) : (split e).get j = (e j).2 := rfl
@[simp] theorem put_split (e : J ≃ K × I) (j : J) (i : I) :
    (split e).put j i = e.symm ((e j).1, i) := rfl

variable (p : ArrayLens I J)

/-- Complementary index lines, realized as range to give uniformity
including the empty case. -/
def Rest : Type _ := Set.range p.put

/-- In array lens, `rest` denotes `⟨p.put j, j, rfl⟩`. See `ArrayLens.rest_put`, `ArrayLens.cut_apply`. -/
def rest (j : J) : p.Rest := ⟨p.put j, j, rfl⟩

instance [Nonempty J] : Nonempty p.Rest := Nonempty.map p.rest inferInstance

instance [Finite J] : Finite p.Rest := Finite.of_surjective p.rest (by
  rintro ⟨_, j, rfl⟩; exact ⟨j, rfl⟩)

@[simp] theorem rest_put (j i) : p.rest (p.put j i) = p.rest j :=
  Subtype.ext (funext (p.put_put j i))

/-- Construction for array lens used in `ArrayLens.cut_apply`, `ArrayLens.split_cut`. -/
def cut : J ≃ p.Rest × I where
  toFun j := (p.rest j, p.get j)
  invFun z := z.1.1 z.2
  left_inv j := p.put_get j
  right_inv := by
    rintro ⟨⟨_, j, rfl⟩, i⟩
    exact Prod.ext (p.rest_put j i) (p.get_put ..)

@[simp] theorem split_cut : split p.cut = p := rfl

@[simp] theorem cut_apply (j) : p.cut j = (p.rest j, p.get j) := rfl

@[simp] theorem cut_symm_rest (j i) : p.cut.symm (p.rest j, i) = p.put j i := rfl

end OAI.NumberTheory.Langlands.ArrayLens

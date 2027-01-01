-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Basic.Real.Basic

/-!
# Rows

Rows as used throughout metric systems are a positively ranked,
graded part of a symmetric monoidal additive category.
Only the morphisms *within* each grade feature in the definition.
See Paper 1 realization Q (Metric systems on rows), Paper 7 wave-gaussian G1.

Use `(C : Ac) [Tensor C] [Rows C]`, then

* `Rows.Grade C` the commutative monoid of grades (not necessarily all occupied).
* `Row C` the rows (`A.obj`, `A.grade`, `A.dim`).
* `Row.Same A B` equality of grades.
* `A * B`, `1` tensor product and unit.
* `h.sum` direct sum of `A` and `B` for `h : A.Same B`.
* `Row.Iso A B` same-grade iso.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands
open scoped Ac

universe u

/-- Specifies the admissible rows and their dimensions in each grade.
It is possible for the *same* object to represent a row at several grades, and to
have different dimensions there. -/
class Rows (C : Ac.{u}) [Tensor C] where
  /-- Field of `Rows` with type `Type u`. See `Row.cl_lLab`, `Row.grade_mul`. -/
  Grade : Type u
  [monoid : CommMonoid Grade]
  /-- Field of `Rows` with type `Grade → C → Prop`. See `Row.Same.active`, `Rows.op`. -/
  Active : Grade → C → Prop
  active_one : Active 1 (tUnit C)
  active_mul {g h X Y} : Active g X → Active h Y → Active (g * h) (X ⊗ₒ Y)
  active_sum {g X Y} : Active g X → Active g Y → Active g (bip X Y)
  /-- Field of `Rows` with type `Grade → C → ℝ`. See `Rows.op`, `Row.dim`. -/
  dim : Grade → C → ℝ
  dim_pos {g X} : Active g X → 0 < dim g X
  dim_one : dim 1 (tUnit C) = 1
  dim_mul {g h X Y} : Active g X → Active h Y →
    dim (g * h) (X ⊗ₒ Y) = dim g X * dim h Y
  dim_sum {g X Y} : Active g X → Active g Y → dim g (bip X Y) = dim g X + dim g Y
  dim_iso {g X Y} : Active g X → Active g Y → IsoA X Y → dim g X = dim g Y

attribute [instance_reducible, instance] Rows.monoid

/-- A row. Objects are not identified up to iso. -/
@[ext] structure Row (C : Ac) [Tensor C] [Rows C] where
  /-- Field of `Row` with type `C`. See `Row.pure`, `Row.of_obj`. -/
  obj : C
  /-- Field of `Row` with type `Rows.Grade C`. See `Row.cl_lLab`, `Row.grade_mul`. -/
  grade : Rows.Grade C
  active : Rows.Active grade obj

variable {C : Ac} [Tensor C] [Rows C]
namespace Row

/-- In lmsrows, `dim` denotes `Rows.dim A.grade A.obj`. See `Row.dim_add`, `Row.dim_mul`. -/
def dim (A : Row C) : ℝ := Rows.dim A.grade A.obj

lemma dim_pos (A : Row C) : 0 < A.dim := Rows.dim_pos A.active

lemma dim_ne_zero (A : Row C) : A.dim ≠ 0 := A.dim_pos.ne'

instance : One (Row C) := ⟨⟨tUnit C, 1, Rows.active_one⟩⟩
instance : Mul (Row C) := ⟨fun A B => ⟨_, _, Rows.active_mul A.active B.active⟩⟩

theorem obj_one : (1 : Row C).obj = tUnit C := rfl
theorem obj_mul (A B : Row C) : (A * B).obj = A.obj ⊗ₒ B.obj := rfl

@[simp] theorem grade_one : (1 : Row C).grade = 1 := rfl
@[simp] theorem grade_mul (A B : Row C) : (A * B).grade = A.grade * B.grade := rfl

@[simp] theorem dim_one : (1 : Row C).dim = 1 := Rows.dim_one
@[simp] theorem dim_mul (A B : Row C) : (A * B).dim = A.dim * B.dim :=
  Rows.dim_mul A.active B.active

/-- In lmsrows, `Same` denotes `A.grade = B.grade`. See `Row.same`, `Row.Same.op`. -/
def Same (A B : Row C) : Prop := A.grade = B.grade

variable {A B D E : Row C}
namespace Same

theorem grade_eq (h : A.Same B) : A.grade = B.grade := h
@[refl] theorem refl (A : Row C) : A.Same A := rfl
theorem rfl : A.Same A := .refl _
@[symm] theorem symm (h : A.Same B) : B.Same A := h.grade_eq.symm
theorem trans (h : A.Same B) (k : B.Same D) : A.Same D := h.grade_eq.trans k
instance : Trans (@Same C _ _) Same Same := ⟨trans⟩

theorem mul (h : A.Same B) (k : D.Same E) : (A * D).Same (B * E) := by
  simp [Same, h.grade_eq, k.grade_eq]

theorem active (h : A.Same B) : Rows.Active A.grade B.obj := by rw [h.grade_eq]; exact B.active

/-- Direct sum of rows of the same grade (the argument is a proof of homogeneity). -/
@[instance_reducible] def sum (h : A.Same B) : Row C :=
  ⟨bip A.obj B.obj, A.grade, Rows.active_sum A.active h.active⟩

theorem left (h : A.Same B) : A.Same h.sum := Same.rfl
theorem right (h : A.Same B) : B.Same h.sum := h.symm.trans h.left

end Same

theorem obj_sum (h : A.Same B) : h.sum.obj = bip A.obj B.obj := rfl
@[simp] theorem grade_sum (h : A.Same B) : h.sum.grade = A.grade := rfl

@[simp] theorem dim_sum (h : A.Same B) : h.sum.dim = A.dim + B.dim := by
  simpa [dim, obj_sum, h.grade_eq] using Rows.dim_sum A.active h.active

/-- An isomorphism of like-graded rows. -/
structure Iso (A B : Row C) extends IsoA A.obj B.obj where
  same : A.Same B

namespace Iso

/-- In lmsrows, `refl` denotes `⟨.refl _, .rfl⟩`. See `Row.Iso.ofEq_rfl`, `Row.Iso.shear_inl`. -/
def refl (A : Row C) : Iso A A := ⟨.refl _, .rfl⟩

/-- In lmsrows, `symm` denotes `⟨e.toIsoA.symm, e.same.symm⟩`. See `Row.Iso.shear_neg`, `Row.Iso.symm_symm`. -/
def symm (e : Iso A B) : Iso B A := ⟨e.toIsoA.symm, e.same.symm⟩

/-- In lmsrows, `trans` denotes `⟨e.toIsoA.trans f.toIsoA, e.same.trans f.same⟩`. See `Row.Iso.shear_add`, `Row.Iso.shear_inl`. -/
def trans (e : Iso A B) (f : Iso B D) : Iso A D :=
  ⟨e.toIsoA.trans f.toIsoA, e.same.trans f.same⟩

theorem dim_eq (e : Iso A B) : A.dim = B.dim := by
  simpa [dim, e.same.grade_eq] using Rows.dim_iso A.active e.same.active e.toIsoA

/-- In lmsrows, `mul` denotes `⟨e.toIsoA.tensor f.toIsoA, e.same.mul f.same⟩`. See `SGFun.mulIso_nat`, `SGFun.mulIso_assoc`. -/
def mul (e : Iso A B) (f : Iso D E) : Iso (A * D) (B * E) :=
  ⟨e.toIsoA.tensor f.toIsoA, e.same.mul f.same⟩

/-- Construction for lmsrows used in `SGFun.mulIso_assoc`, `Charts.Volume.act_mulAssoc`. -/
def mulAssoc (A B D : Row C) : Iso ((A * B) * D) (A * (B * D)) :=
  ⟨tAssoc .., by simp [Same, mul_assoc]⟩
/-- Construction for lmsrows used in `SGFun.mulIso_braid`, `Charts.Volume.Good.q_comm`. -/
def mulComm (A B : Row C) : Iso (A * B) (B * A) :=
  ⟨tBraid .., by simp [Same, mul_comm]⟩
/-- Construction for lmsrows used in `SGFun.mulIso_lUnit`, `Charts.Volume.act_oneMul`. -/
def oneMul (A : Row C) : Iso (1 * A) A :=
  ⟨tLUnit .., by simp [Same]⟩
/-- Construction for lmsrows used in `SGFun.mulIso_rUnit`, `Charts.Volume.act_mulOne`. -/
def mulOne (A : Row C) : Iso (A * 1) A :=
  ⟨tRUnit .., by simp [Same]⟩

end Iso
end Row
end OAI.NumberTheory.Langlands

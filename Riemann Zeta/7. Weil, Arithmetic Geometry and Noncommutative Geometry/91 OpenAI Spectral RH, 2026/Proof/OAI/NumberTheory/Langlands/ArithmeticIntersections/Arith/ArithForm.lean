-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.ArithBasic

/-!
# Bundle forms

A form on generic object P is a bundle presented on P up to equality (identity integral
both ways). Implement via incoming integral arrows from each test bundle. No commensurability
imposed.

File `FormMap` provides the first layer of API.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith} {P Q : R.G}

/-- Bundle presented on P. -/
structure Frame (P : R.G) where
  /-- Field of `Frame` with type `R.C`. See `ArithmeticIntersections.Arith.Frame.bundle`. -/
  obj : R.C
  /-- Field of `Frame` with type `IsoA (R.η obj) P`. See `ArithmeticIntersections.Arith.Frame.bundle`. -/
  iso : IsoA (R.η obj) P
  isBundle : IsBundle obj

/-- In arith form, `bundle` denotes `⟨X.obj, P, X.iso, X.isBundle⟩`. See `ArithmeticIntersections.Arith.Form.rep`. -/
@[instance_reducible] def Frame.bundle (X : Frame P) : R.Bundle :=
  ⟨X.obj, P, X.iso, X.isBundle⟩

/-- Form represented by a bundle. -/
@[ext] structure Form (P : R.G) where
  /-- Integral arrows into this form. -/
  accepts (A : R.Bundle) (f : Mor A.gen P) : Prop
  represented : ∃ X : Frame P, accepts = fun A => A.Integral X.bundle

instance : PartialOrder (Form P) :=
  PartialOrder.lift Form.accepts fun _ _ => Form.ext

/-- In arith form, `form` denotes `⟨fun B => B.Integral A, ⟨⟨A.obj, A.iso, inferInstance⟩, rfl⟩⟩`. See `ArithmeticIntersections.Arith.Bundle.bip_form`, `ArithmeticIntersections.Arith.Bundle.deg_form`. -/
def Bundle.form (A : R.Bundle) : Form A.gen :=
  ⟨fun B => B.Integral A, ⟨⟨A.obj, A.iso, inferInstance⟩, rfl⟩⟩

namespace Form

variable (L : Form P) (M : Form Q)

/-- Arbitrary representative. -/
@[instance_reducible] def rep : R.Bundle :=
  L.represented.choose.bundle

@[simp] theorem form_rep : L.rep.form = L := by
  symm
  apply Form.ext
  exact L.represented.choose_spec

@[elab_as_elim] theorem induction
    {motive : ∀ {P : R.G}, Form P → Prop} (L : Form P)
    (h : ∀ A : R.Bundle, motive A.form) : motive L := by
  rw [← form_rep L]; exact h _

/-- Integral generic arrow. -/
def Integral (f : Mor P Q) : Prop :=
  L.rep.Integral M.rep f

/-- In arith form, `deg` denotes `L.rep.deg`. See `ArithmeticIntersections.Arith.Form.deg_bip`, `ArithmeticIntersections.Arith.Form.Edge.deg`. -/
def deg : ℝ := L.rep.deg

/-- In arith form, `d` denotes `L.rep.d`. See `ArithmeticIntersections.Arith.Form.pole`. -/
def d : Sb P → EReal := L.rep.d

/-- Transport along generic isomorphism. -/
def reframe (e : IsoA P Q) : Form Q :=
  (L.rep.reframe e).form

/-- Tensor product. -/
def tensor : Form (P ⊗ₒ Q) :=
  (L.rep.tensor M.rep).form

/-- Direct sum. -/
def bip : Form (Langlands.bip P Q) :=
  (L.rep.bip M.rep).form

end Form
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

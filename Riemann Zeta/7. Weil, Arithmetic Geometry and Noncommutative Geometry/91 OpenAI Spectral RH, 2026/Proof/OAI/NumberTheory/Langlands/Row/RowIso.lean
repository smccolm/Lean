-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.LMSRows
public import OAI.NumberTheory.Langlands.AbelShear

/-! Structural isomorphisms of rows. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.Row

variable {C : Ac} [Tensor C] [Rows C] {A B D E : Row C}
open scoped Ac

namespace Same

theorem sumLeft (h : A.Same B) (k : B.Same D) : h.sum.Same D :=
  h.right.symm.trans k
theorem sumRight (h : A.Same B) (k : B.Same D) : A.Same k.sum :=
  h.trans k.left

theorem via (h : A.Same B) (e : A.Iso D) (f : B.Iso E) : D.Same E :=
  e.same.symm.trans (h.trans f.same)

end Same
namespace Iso

/-- In row iso, `sum` denotes `⟨bip.iso e.toIsoA f.toIsoA, h.left.symm.trans (e.same.trans (h.via e f).left)⟩`. See `Row.Iso.shear_inl`, `Row.Iso.shear_snd`. -/
def sum (e : A.Iso D) (f : B.Iso E) (h : A.Same B) : h.sum.Iso (h.via e f).sum :=
  ⟨bip.iso e.toIsoA f.toIsoA, h.left.symm.trans (e.same.trans (h.via e f).left)⟩

/-- In row iso, `sumComm` denotes `⟨bip.swap .., h.left.symm.trans h.symm.right⟩`. See `LMS.le_rest_swap`, `LMS.proj_swap_le`. -/
def sumComm (h : A.Same B) : h.sum.Iso h.symm.sum :=
  ⟨bip.swap .., h.left.symm.trans h.symm.right⟩

/-- Construction for row iso used in `Row.Iso.shear_inl`, `Row.Iso.shear_snd`. -/
def sumAssoc (h : A.Same B) (k : B.Same D) :
    Iso (h.sumLeft k).sum (h.sumRight k).sum :=
  ⟨bip.assoc .., by simp [Same]⟩

/-- Construction for row iso used in `LMS.proj_act_sumMul`, `LMS.rest_act_sumMul`. -/
def sumMul (h : A.Same B) (D : Row C) :
    Iso (h.sum * D) (h.mul (.refl D)).sum :=
  ⟨(tRight D.obj).bipIso .., by simp [Same]⟩

/-- Construction for row iso used in `LMS.proj_act_mulSum`, `LMS.rest_act_mulSum`. -/
def mulSum (A : Row C) (h : B.Same D) :
    Iso (A * h.sum) ((Same.refl A).mul h).sum :=
  ⟨(tLeft A.obj).bipIso .., by simp [Same]⟩

/-- Lower shear. -/
def shear (h : A.Same B) (f : Mor A.obj B.obj) : Iso h.sum h.sum :=
  ⟨bip.shear f, .rfl⟩

theorem ext_iso {e e' : Iso A B} (h : e.toIsoA = e'.toIsoA) : e = e' := by
  cases e; cases e'; congr

theorem ext {e e' : Iso A B} (h : e.hom = e'.hom) : e = e' := ext_iso (IsoA.ext h)

@[simp] theorem refl_toIsoA (A : Row C) : (refl A).toIsoA = IsoA.refl _ := rfl
@[simp] theorem symm_toIsoA (e : Iso A B) : e.symm.toIsoA = e.toIsoA.symm := rfl
@[simp] theorem trans_toIsoA (e : Iso A B) (f : Iso B D) :
    (e.trans f).toIsoA = e.toIsoA.trans f.toIsoA := rfl

@[simp] theorem symm_symm (e : Iso A B) : e.symm.symm = e := rfl
@[simp] theorem refl_trans (e : Iso A B) : (refl A).trans e = e := ext_iso (by simp)
@[simp] theorem trans_refl (e : Iso A B) : e.trans (refl B) = e := ext_iso (by simp)
@[simp] theorem symm_trans_self (e : Iso A B) : e.symm.trans e = refl B := ext_iso (by simp)
@[simp] theorem self_trans_symm (e : Iso A B) : e.trans e.symm = refl A := ext_iso (by simp)

/-- In row iso, `ofEq` denotes `h ▸ refl A`. See `Row.Iso.ofEq_rfl`. -/
def ofEq (h : A = B) : Iso A B := h ▸ refl A
@[simp] theorem ofEq_rfl : ofEq (A := A) rfl = refl A := rfl

end Iso
end OAI.NumberTheory.Langlands.Row

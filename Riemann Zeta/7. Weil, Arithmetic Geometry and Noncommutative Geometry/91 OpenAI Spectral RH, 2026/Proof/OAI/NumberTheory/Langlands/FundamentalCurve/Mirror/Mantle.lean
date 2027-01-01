-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Sheet.StripeProduct
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mosaic

/-! Passive-slot sector tile fields. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open CategoryTheory.Langlands

open ED Code Torsion
open scoped Ac Space

set_option autoImplicit false
variable {L : Type} [AddCommGroup L]
variable [Phases]

open Var
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}
variable {X Y : C} {s : Sheet S X} {t : Sheet S Y}


/-- Conditions for mantle with fields `linear`. See `FundamentalCurve.Mirror.acc`, `FundamentalCurve.Mirror.cost`. -/
class Wired (S : Stage M N C) : Prop where
  linear : Linear S.amp.toAF

/-- Data for mantle with fields `valid`, `tile`. See `FundamentalCurve.Mirror.Lamp.cap`, `FundamentalCurve.Mirror.Lamp.lit`. -/
structure Mantle (L : Type) [AddCommGroup L] (s : Sheet S X) where
  valid : s.Valid
  /-- Field of `Mantle` with type `s.ι) : Tile L (s.r.p i)`. See `FundamentalCurve.Mirror.Mantle.feed`, `FundamentalCurve.Mirror.Mantle.trim`. -/
  tile (i : s.ι) : Tile L (s.r.p i)

variable [TensorExact C] [SpaceTensor C] [Wired S]

namespace Sheet

omit [Phases] [TensorExact C] in
lemma linear (s : Sheet S X) (i : s.ι) : Linear (s.stripe i) := by
  intro a Z
  change _ ◁ₐ S.amp.map _ = _
  rw [Wired.linear (S:=S)]
  exact wl_scalar ..

/-- Construction for mantle used in `FundamentalCurve.Mirror.Mantle.room`. -/
def Valid.channels (h : s.Valid) :
    BiproData.On (fun i : s.ι => s.stripe i (s.r.p i)) X where
  incl := h.exit
  proj i := h.bipro_iso.iso.inv ≫ₐ bipro.proj _ i
  diag i := by
    rw [← bipro.incl_desc h.exit i]
    change (_ ≫ₐ h.bipro_iso.iso.hom) ≫ₐ _ = _
    rw [Mor.seq_assoc]; simp
  off {i j} hij := by
    rw [← bipro.incl_desc h.exit i]
    change (_ ≫ₐ h.bipro_iso.iso.hom) ≫ₐ _ = _
    rw [Mor.seq_assoc]; simp; exact bipro.incl_proj_ne _ hij
  ext_out he := h.bipro_iso.epic.cancel.mp <| bipro.ext_out (by simp [he])

end Sheet

namespace Mantle

variable (m : Mantle L s)

/-- Construction for mantle used in `FundamentalCurve.Mirror.Mantle.len`, `FundamentalCurve.Mirror.Mantle.feed`. -/
@[instance_reducible] def room : Mosaic L X where
  ι := s.ι
  piece i := s.stripe i (s.r.p i)
  tile i := (m.tile i).map _ (s.linear i)
  split := m.valid.channels

/-- In mantle, `Backed` denotes `∀ i, W.good (m.tile i)`. See `FundamentalCurve.Mirror.Mantle.trim`, `FundamentalCurve.Mirror.Mantle.Backed.pad`. -/
def Backed (W : Bank N) := ∀ i, W.good (m.tile i)
/-- In mantle, `Iso` denotes `∀ i x, (m.tile i).q x = 0`. See `FundamentalCurve.Mirror.Mantle.trim`, `FundamentalCurve.Mirror.Mantle.Iso.pre`. -/
def Iso := ∀ i x, (m.tile i).q x = 0

variable {L' : Type} [AddCommGroup L']

/-- Construction for mantle used in `FundamentalCurve.Mirror.Mantle.q_pre`, `FundamentalCurve.Mirror.Mantle.Iso.pre`. -/
@[instance_reducible] def pre (w : L' →+ L) : Mantle L' s where
  valid := m.valid
  tile i := (m.tile i).pre w

section
omit [Space C] [TensorExact C] [SpaceTensor C] [Wired S]
variable {m}

lemma Iso.pre (h : m.Iso) (w : L' →+ L) : (m.pre w).Iso := fun _ _ => h _ _

lemma Backed.pre {W : Bank N} (h : m.Backed W) (w : L' →+ L) :
    (m.pre w).Backed W := fun _ => h _

end

lemma ribbon_pre [Division] [TorsionData] [UnaryLaws] (w : L' →+ L) (x) :
    (m.pre w).room.ribbon x = m.room.ribbon (w x) := rfl

omit [Space C] [TensorExact C] [SpaceTensor C] [Wired S] in
lemma q_pre (w : L' →+ L) (i x) : ((m.pre w).tile i).q x = (m.tile i).q (w x) := rfl

lemma sector (i : s.ι) : (m.room.split.incl i).range = s.sector i :=
  m.valid.range_exit _

end Mantle

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

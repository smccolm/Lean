-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Shell
public import OAI.NumberTheory.Langlands.Meter.Push

/-! Meter transport along tight lenses. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Down

open scoped Ac

namespace Lens

variable {C D : Ac} [Abel C] [Measured C] [Abel D] [Measured D]
  {F : AF C D} {X : C} {Y : D} (x : Lens F X Y) (h : TightAF F)

/-- Construction for reduction used in `FundamentalCurve.Down.Lens.transfer`. -/
def digit (h : TightAF F) : RankHom (Sb X) (Sb Y) where
  toFun := x.cut
  map_sup' := x.cut_sup h.exact
  map_inf' := x.cut_inf h.exact
  map_top' := x.cut_top
  map_bot' := x.cut_bot
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' U := by rw [one_mul,h.cut_rk]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- In reduction, `transfer` denotes `m.push (x.digit h)`. See `FundamentalCurve.Down.Lens.transfer_cell`, `FundamentalCurve.Down.Lens.transfer_measure`. -/
def transfer (h : TightAF F) (m : Meter (Sb X) Ω) : Meter (Sb Y) Ω :=
  m.push (x.digit h)

theorem transfer_cell (m : Meter (Sb X) Ω) (E) :
    (x.transfer h m).cell E = x.cut (m.cell E) := rfl

theorem transfer_measure (m : Meter (Sb X) Ω) :
    (x.transfer h m).measure = m.measure := by
  simp [transfer,Meter.measure_push,digit]

end Lens
end OAI.NumberTheory.Langlands.FundamentalCurve.Down

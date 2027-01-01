-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.HeckeChar.Euler
public import OAI.NumberTheory.Langlands.EulerData.LFuncDefs

/-! Hecke nonvanishing on the boundary (unconditional). -/

public section

namespace OAI.NumberTheory.Langlands.PNT

open Langlands

/-- Conditions for hecke boundary with fields `completed`, `uncompleted`. See `PNT.HeckeVP.boundary`. -/
class HeckeBoundary : Prop where
  completed {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}
    (hu : χ.IsUnitary) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.euler.completed.ord s ≤ 0
  uncompleted {F : Type} [Field F] [NumberField F] {χ : HeckeChar F}
    (hu : χ.IsUnitary) {s : ℂ} (hs : 1 ≤ s.re) :
    χ.euler.L.ord s ≤ 0

end OAI.NumberTheory.Langlands.PNT

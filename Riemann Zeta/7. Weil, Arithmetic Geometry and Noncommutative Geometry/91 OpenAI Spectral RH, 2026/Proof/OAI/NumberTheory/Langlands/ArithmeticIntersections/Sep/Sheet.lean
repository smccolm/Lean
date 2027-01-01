-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Assay.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw

/-!
# Limiting raw volumes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Filter Topology Tensor

/-- A sheet collects one nonarchimedean volume law at each scale K.
The costs of fixed denominators tend to zero along the ultrafilter. -/
structure Sheet (F : Type) [Field F] where
  /-- Field of `Sheet` with type `Ultrafilter ℕ+`. See `ArithmeticIntersections.Sep.Sheet.Witness.ev`, `ArithmeticIntersections.Sep.Sheet.tendsto_vol`. -/
  U : Ultrafilter ℕ+
  /-- Field of `Sheet` with type `ℕ+ → AbsoluteValue F ℝ`. See `ArithmeticIntersections.Sep.Sheet.log_mono`, `ArithmeticIntersections.Sep.Sheet.log`. -/
  abs : ℕ+ → AbsoluteValue F ℝ
  nonarch (K) : IsNonarchimedean (abs K)
  /-- Field of `Sheet` with type `ℕ+ → ℝ`. See `ArithmeticIntersections.Sep.Sheet.log`, `ArithmeticIntersections.Sep.Sheet.tariff`. -/
  scale : ℕ+ → ℝ
  pos (K) : 0 < scale K
  tiny (d : ℕ+) : Tendsto (fun K => scale K * Real.log (abs K (d.val : F)⁻¹)) U (𝓝 0)
  /-- Field of `Sheet` with type `ℕ+ → Raw F`. See `ArithmeticIntersections.Sep.Sheet.Cols.le`, `ArithmeticIntersections.Sep.Sheet.tendsto_vol`. -/
  raw : ℕ+ → Raw F
  law (K) : (raw K).Law (.finite (abs K) (nonarch K) (scale K) (pos K))

namespace Sheet

variable {F : Type} [Field F] (S : Sheet F) {B : Type}
  {s : Assay F B} {p : B → ℕ+} {A : Row s.C}

/-- In sheet, `tariff` denotes `.finite (S.abs K) (S.nonarch K) (S.scale K) (S.pos K)`. See `ArithmeticIntersections.Sep.Sheet.charge`, `ArithmeticIntersections.Sep.Sheet.charge_zero`. -/
def tariff (K : ℕ+) : Tariff F :=
  .finite (S.abs K) (S.nonarch K) (S.scale K) (S.pos K)

/-- Raw volume of a page. -/
def vol (x : s.Page p A) : ℝ := limUnder S.U (fun K => (S.raw K).val (x.tri K))

end Sheet
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

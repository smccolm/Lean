-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Basic.Real.Basic

/-!
# Chart style selector

Light type for radius schedules. `none` requests the matrix-entry Lie
chart. Otherwise request a warp and unwarp of it; invalid requests are
ignored (see `FieldSetup.chartAt`). We accept functions indexed by
dimension, so schedules can be specified without static field setup.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

/-- In style, `CubeStyle` denotes `Option ((g : ℕ) → ((Fin g → ℝ) → (Fin g → ℝ)) × ((Fin g → ℝ) → (Fin g → ℝ)))`. See `LatticeModifications.Chip.style`. -/
abbrev CubeStyle :=
  Option ((g : ℕ) →
    ((Fin g → ℝ) → (Fin g → ℝ)) × ((Fin g → ℝ) → (Fin g → ℝ)))

end OAI.NumberTheory.Langlands.LatticeModifications

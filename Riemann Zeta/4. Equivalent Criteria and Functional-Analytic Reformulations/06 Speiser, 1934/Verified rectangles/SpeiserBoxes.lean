module

public import SpeiserCompute.Core

@[expose] public section

namespace Roadmap.Speiser
open SpeiserCompute

/-- A positive-area rectangle inside the upper band, in the upstream fixed-point coordinates. -/
theorem upper_cell : cellOK (D / 4) (D / 4 + D / 4096) (4 * D) (4 * D + D / 4096) = true := by
  decide +kernel

/-- The reflected rectangle in the lower band. -/
theorem lower_cell : cellOK (D / 4) (D / 4 + D / 4096) (-4 * D - D / 4096) (-4 * D) = true := by
  decide +kernel

#print axioms upper_cell
#print axioms lower_cell
end Roadmap.Speiser

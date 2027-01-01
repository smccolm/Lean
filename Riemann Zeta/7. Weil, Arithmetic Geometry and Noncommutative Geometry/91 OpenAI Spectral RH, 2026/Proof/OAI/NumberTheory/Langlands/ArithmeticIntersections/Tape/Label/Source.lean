-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel

/-! A labeled tape as an abstract kernel source. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Construction for source used in `ArithmeticIntersections.Tape.Label.Phase.affine`, `ArithmeticIntersections.Tape.Label.Phase.height_law`. -/
abbrev source (l : t.Label G) : KernelSource R G where
  toTapeSource := t.toTapeSource
  ker := l.kernel

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

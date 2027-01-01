-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.LabelLocal

/-! Validity at one prime. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

open Arith Profile Set
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- Conditions for valid at with fields `tape`, `label`. See `ArithmeticIntersections.Tape.Label.ValidAt.row`, `ArithmeticIntersections.Tape.Label.Tariff.bound`. -/
structure ValidAt (l : t.Label G) (p : Nat.Primes) (h : P.Eval p → G) : Prop where
  tape : t.Valid
  label : l.Valid
  mem : p ∈ t.uses
  localAt : l.LocalAt p h

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label

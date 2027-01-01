-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Tape

/-! Abbreviations for reductions. `radTR` and `radSR` put the **window prime first**. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} (t : Tape P L)

/-- In red, `evR` denotes `(P.reduce p a b).map (t.ev B w)`. See `ArithmeticIntersections.Tape.Valid.ev_resR`, `ArithmeticIntersections.Tape.Valid.evR_epic`. -/
abbrev evR (p : Nat.Primes) (B : Box L) (w a b : ℝ) :=
  (P.reduce p a b).map (t.ev B w)

/-- In red, `resR` denotes `(P.reduce p a b).map (t.res B C w)`. See `ArithmeticIntersections.Tape.Valid.ev_resR`, `ArithmeticIntersections.Tape.Valid.res_resR`. -/
abbrev resR (p : Nat.Primes) (B C : Box L) (w a b : ℝ) :=
  (P.reduce p a b).map (t.res B C w)

/-- In red, `radTR` denotes `(P.reduce p a b).map (t.radT q u w)`. See `ArithmeticIntersections.Tape.Valid.radT_evR`, `ArithmeticIntersections.Tape.Valid.radTR_monic`. -/
abbrev radTR (p q : Nat.Primes) (u w a b : ℝ) :=
  (P.reduce p a b).map (t.radT q u w)

/-- In red, `radSR` denotes `(P.reduce p a b).map (t.radS q B u w)`. See `ArithmeticIntersections.Tape.Valid.radT_evR`, `ArithmeticIntersections.Tape.Valid.radSR_iso`. -/
abbrev radSR (p q : Nat.Primes) (B : Box L) (u w a b : ℝ) :=
  (P.reduce p a b).map (t.radS q B u w)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape

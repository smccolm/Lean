-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeSource
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box

/-!
# Emitter tape

P1, `toric:tape`, cf. `transfer:tape`. Emitter-side analogue of `Tape`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open scoped Ac

variable {R : Arith}

/-- Restriction tape in **emitter** orientation. Compared to `Tape`, directions are
reversed, argument order is the same, and we use all rational primes.
`L` denotes bandwidth on the log-frequency axis. -/
structure ETape (P : PrimePlaces R) (L : ℝ) extends TapeSource R where
  /-- Field of `ETape` with type `Box L → ℝ → R.Bundle`. See `ArithmeticIntersections.ETape.rev_S`, `ArithmeticIntersections.ETape.rev_ev`. -/
  S : Box L → ℝ → R.Bundle
  /-- Field of `ETape` with type `Box L) (w : ℝ) : Mor (S B w).obj (T w).obj`. See `ArithmeticIntersections.ETape.rev_ev`, `ArithmeticIntersections.ETape.evG`. -/
  ev (B : Box L) (w : ℝ) : Mor (S B w).obj (T w).obj
  /-- Field of `ETape` with type `Box L) (w : ℝ) : Mor (S C w).obj (S B w).obj`. See `ArithmeticIntersections.ETape.rev_res`, `ArithmeticIntersections.ETape.resG`. -/
  res (B C : Box L) (w : ℝ) : Mor (S C w).obj (S B w).obj
  /-- Field of `ETape` with type `Nat.Primes) (u w : ℝ) : Mor (T w).obj (T u).obj`. See `ArithmeticIntersections.ETape.rev_radT`, `ArithmeticIntersections.ETape.radTG`. -/
  radT (p : Nat.Primes) (u w : ℝ) : Mor (T w).obj (T u).obj
  /-- Field of `ETape` with type `Nat.Primes) (B : Box L) (u w : ℝ) : Mor (S B w).obj (S B u).obj`. See `ArithmeticIntersections.ETape.rev_radS`, `ArithmeticIntersections.ETape.lane`. -/
  radS (p : Nat.Primes) (B : Box L) (u w : ℝ) : Mor (S B w).obj (S B u).obj
  /-- Field of `ETape` with type `Nat.Primes) (B C : Box L) (w a b : ℝ) :`. -/
  cross (p : Nat.Primes) (B C : Box L) (w a b : ℝ) :
    Mor (P.reduce p a b (S C w).obj) (P.reduce p a b (S B w).obj)

namespace ETape

variable {P : PrimePlaces R} {L : ℝ} (t : ETape P L)

/-- In etape, `evG` denotes `(t.S B w).map _ (t.ev B w)`. See `ArithmeticIntersections.ETape.rev_evG`, `ArithmeticIntersections.Mixed.Spindle.color`. -/
abbrev evG (B : Box L) (w : ℝ) : Mor (t.S B w).gen (t.T w).gen :=
  (t.S B w).map _ (t.ev B w)

/-- In etape, `resG` denotes `(t.S C w).map _ (t.res B C w)`. See `ArithmeticIntersections.ETape.rev_resG`. -/
abbrev resG (B C : Box L) (w : ℝ) : Mor (t.S C w).gen (t.S B w).gen :=
  (t.S C w).map _ (t.res B C w)

/-- In etape, `radTG` denotes `(t.T w).map _ (t.radT p u w)`. See `ArithmeticIntersections.ETape.rev_radTG`. -/
abbrev radTG (p : Nat.Primes) (u w : ℝ) : Mor (t.T w).gen (t.T u).gen :=
  (t.T w).map _ (t.radT p u w)

/-- In etape, `radSG` denotes `(t.S B w).map _ (t.radS p B u w)`. See `ArithmeticIntersections.ETape.rev_radSG`, `ArithmeticIntersections.ETape.CutFam.Invariant`. -/
abbrev radSG (p : Nat.Primes) (B : Box L) (u w : ℝ) :
    Mor (t.S B w).gen (t.S B u).gen :=
  (t.S B w).map _ (t.radS p B u w)

end ETape

end OAI.NumberTheory.Langlands.ArithmeticIntersections

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.VerticalAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask.Config.Flight
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Vertical.Record

/-!
Mask implementation. A run is specified by oscillator names and the core prefix.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

open Vertical Literal Oscillator OC Filter

variable {p : ℕ} [Fact p.Prime] {I J W N L : Type}

/-- In run, `ink` denotes `fun l => MvPolynomial.C (t.y i l)`. See `ArithmeticIntersections.Measurements.Mask.Tape.supply`, `ArithmeticIntersections.Measurements.Mask.fleet`. -/
def Tape.ink (t : Tape I L (QpBar p)) (i : I) : Signal p L := fun l => MvPolynomial.C (t.y i l)

/-- In run, `scroll` denotes `⋃ w, slate (a.site (r.w w)) id`. See `ArithmeticIntersections.Measurements.Mask.Config.ink_control`, `ArithmeticIntersections.Measurements.Mask.Config.slate_scroll`. -/
def Config.scroll {s : Scale} (r : Config I J W) (a : Apt N) :
    Set (Offer s p N L) :=
  ⋃ w, slate (a.site (r.w w)) id

/-- In run, `index` denotes `⨆ w, c.D.record (a.site (r.w w)) id`. See `ArithmeticIntersections.Measurements.Mask.fleet`, `ArithmeticIntersections.Measurements.Mask.Reel.absorb`. -/
def Config.index (r : Config I J W) (a : Apt N) (c : LocalScene p N)
    (L : Type) [Finite L] : State c.D.data L :=
  ⨆ w, c.D.record (a.site (r.w w)) id

/-- Mask realization. Core kit uses only record stock and cut oscillators.
We allow any core satisfying the given conditions; in particular needn't
specify auxiliary level/base data in advance. -/
structure Run [Fintype I] [Fintype J] [Fintype W] [Finite L]
    (r : Config I J W) (t : Tape I L (QpBar p)) (a : Apt N)
    (c : LocalScene p N) (m n : ℕ) where
  hr : r.Valid
  ht : t.Valid r.h
  long : r.Long n
  /-- Field of `Run` with type `Wire I J ↪ Var`. See `ArithmeticIntersections.Measurements.Mask.Run.flew`, `ArithmeticIntersections.Measurements.Mask.Run.knobs`. -/
  wire : Wire I J ↪ Var
  /-- Field of `Run` with type `Kit c.s p N L`. See `ArithmeticIntersections.Measurements.Mask.Run.fresh`, `ArithmeticIntersections.Measurements.Mask.Run.boost_fresh`. -/
  core : Kit c.s p N L
  good : core.Good
  dom (o) : o ∈ core.osc.dom ↔ ∃ i s, wire (i,s,none) = o
  fly (i s) : (r.flight n i s).Installed core (wire (i,s,none)) (t.ink i)
  stock : core.stock = r.scroll a
  cost : bill c core .one = (r.index a c L).val.shift (r.fuel n c.frame.m)


end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Mask

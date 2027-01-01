-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Speaks
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.Intensity
public import OAI.NumberTheory.Langlands.Valid
public import OAI.NumberTheory.Langlands.Base.Prime
public import OAI.NumberTheory.Langlands.Profile.OpenStep

/-!
# Packet prerequisites

A small list of regularity facts frequently used in braid arguments.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands

open ArithmeticIntersections Profile
open scoped NNReal

namespace ArithmeticIntersections.Tape.Label

variable {R : Arith} {P : PrimePlaces R} {G : Type} [Group G] [TopologicalSpace G]
  [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {L : ℝ} {t : Tape P L}

/-- Conditions for braid prep with fields including `slots`, `zero`. See `ArithmeticIntersections.Tape.Label.BraidPrep.infChart`, `ArithmeticIntersections.Tape.Label.BraidPrep.subChart`. -/
structure BraidPrep (l : t.Label G) : Prop where
  slots : l.HasSlots
  zero : l.RegularLsc 0
  add {f g} : l.Regular f → l.Regular g → l.Regular (f + g)
  inf {f g} : l.Regular f → l.Regular g → l.Regular (f ⊓ g)
  sup {f g} : l.Regular f → l.Regular g → l.Regular (f ⊔ g)
  sub {f g} : l.Regular f → l.Regular g → l.Regular (f - g)
  smul {f} : l.Regular f → ∀ c : ℝ≥0, l.Regular (c • f)
  smooth {f : Profile G} : IsGroupTest f.toFun → l.RegularLsc f
  step [DiscreteTopology G] {f} : OpenStep f → l.RegularLsc f

end ArithmeticIntersections.Tape.Label

namespace FundamentalCurve

/-- Conditions for braid prep with fields `braidPrep`. -/
class BraidPrepTheory : Prop where
  braidPrep {B : Base} [B.Valid] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsCompactLie G]
      {m : PrimeMotion B.P G} {L : ℝ} {t : Tape B.P L} {l : t.Label G} :
    l.Speaks m → l.BraidPrep

export BraidPrepTheory (braidPrep)
end FundamentalCurve
end OAI.NumberTheory.Langlands

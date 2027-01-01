-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Tent
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reading

/-!
# Sharp or tent
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Real

/-- Crest in the construction of crest. See `ArithmeticIntersections.Meters.Crest.σ`, `ArithmeticIntersections.Meters.Reading.long`. -/
inductive Crest
  | sharp
  | tent (u : Rise)

/-- Construction for crest in terms of `ArithmeticIntersections.Meters.Crest`, `ArithmeticIntersections.Meters.Rise`. -/
def Crest.σ (c : Crest) (s : ℕ) : Rise :=
  match c with
  | .sharp => rise s
  | .tent u => u

/-- Construction for crest in terms of `ArithmeticIntersections.Meters.Reading`, `ArithmeticIntersections.Meters.Crest`. -/
def Reading.mass (x : Reading) : Crest → ℝ
  | .sharp => x.width
  | .tent u => ∫ v in Set.Ioc (-log x.b) (-log x.a), latch u x.a x.b v ^ 2

/-- Construction for crest in terms of `ArithmeticIntersections.Meters.Reading`, `ArithmeticIntersections.Meters.Crest`. -/
def Reading.long (x : Reading) : Crest → ℝ
  | .sharp => x.width
  | .tent u => ∫ v in Set.Ioc (-log x.b) (-log x.a), latch u x.a x.b v

/-- Gram cost for a displacement with components `m` heat, `t` reading. -/
def warmth (mass long bulk m t : ℝ) : ℝ :=
  t^2 * mass + 2*m*(t*long) + m^2 * bulk

lemma warmth_scale (a b c z m t) :
    z * warmth a b c m t = warmth (z*a) (z*b) (z*c) m t := by
  unfold warmth; ring

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

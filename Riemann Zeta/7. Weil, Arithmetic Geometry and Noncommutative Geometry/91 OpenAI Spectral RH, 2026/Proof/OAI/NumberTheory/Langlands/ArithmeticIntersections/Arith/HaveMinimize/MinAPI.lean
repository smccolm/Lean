-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Setup
public import OAI.NumberTheory.Langlands.LMS.ArithSetup.ArithStrong

/-!
# Arithmetic minimization

Kit of minimization laws in an ambient dense setup.
-/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Conditions for min api with fields `strong`. See `ArithmeticIntersections.Arith.stock_of_inputs`, `ArithmeticIntersections.Carry.Enamel.toHaveMinimize`. -/
class HaveMinimize : Prop where
  strong [HaveSun] {R : Arith} [Full R] (ha : Ambient R) {V : Type} (p : V → R.Place)
    (hc : Pairwise fun i j => (p i).Coprime (p j)) : (R.setup p).StrongTheory

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

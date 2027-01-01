-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Strong
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! # Tensor compatibility reflected by strong maps -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Conditions for reflection api with fields `compatible`, `ambient`. See `ArithmeticIntersections.Arith.cones`, `ArithmeticIntersections.Arith.ECClosure.hullAPI`. -/
class ReflectionAPI : Prop where
  compatible {R S : Arith} [Coherent R] [Compatible S]
    {m : Map R S} (hm : m.Strong) : Compatible R
  ambient {R S : Arith} [Coherent R] [Complete R] [Ambient S]
    {m : Map R S} (hm : m.Strong) : Ambient R

namespace Map.Strong
export ReflectionAPI (compatible ambient)

end Map.Strong
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

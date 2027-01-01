-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.Raw.HasPG
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep.TriAPI

/-! PG for raw geometric volume. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

open Tensor

/-- Conditions for raw pg with fields `price`. See `ArithmeticIntersections.Sep.rawPG`, `ArithmeticIntersections.Sep.Spin.field`. -/
class RawPG : Prop where
  price {F : Type} [Field F] {p : Price ℂ F} :
    p.MetricLaw .trivial → (Raw.ofPrice p).HasPG

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sep

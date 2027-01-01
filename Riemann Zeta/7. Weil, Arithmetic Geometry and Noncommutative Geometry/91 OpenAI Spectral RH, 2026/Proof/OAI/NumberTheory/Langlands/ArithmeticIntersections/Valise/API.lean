-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise.ExtensionCore
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Return interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

open Arith Set Filter Topology Cardinal
open scoped Ac

/-- Conditions for api with fields `loop`. See `ArithmeticIntersections.Valise.api`, `ArithmeticIntersections.Valise.API.proved`. -/
class API : Prop where
  loop {R : Arith} {Λ} : EC R Λ → Nonempty (Loop R Λ.ord.cof)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Valise

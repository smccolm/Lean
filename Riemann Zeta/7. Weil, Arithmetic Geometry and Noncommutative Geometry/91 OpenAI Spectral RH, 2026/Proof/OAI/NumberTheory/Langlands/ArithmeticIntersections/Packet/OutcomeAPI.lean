-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Outcome
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient

/-! # Arithmetic stabilization theorem, statement -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Arithmetic stabilization theorem. -/
class OutcomeAPI : Prop where
  build {R : Arith} [Arith.Ambient R] (S : Wires R) : Nonempty (Outcome S)

/-- In outcome api, `outcome` denotes `Classical.choice (OutcomeAPI.build S)`. -/
noncomputable def Wires.outcome [OutcomeAPI] {R : Arith} [Arith.Ambient R] (S : Wires R) :
    Outcome S :=
  Classical.choice (OutcomeAPI.build S)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

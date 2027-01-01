-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.Replay
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet.ReplayFoil

/-!
# Replay closure
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

/-- Construction for replay closure in terms of `ArithmeticIntersections.Packet.Zoom`, `ArithmeticIntersections.Packet.Space`. -/
opaque replayer [Zoom] (S : Space) (k : ℕ) : Replay S k := by
  exact Side.frames.replay

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Packet

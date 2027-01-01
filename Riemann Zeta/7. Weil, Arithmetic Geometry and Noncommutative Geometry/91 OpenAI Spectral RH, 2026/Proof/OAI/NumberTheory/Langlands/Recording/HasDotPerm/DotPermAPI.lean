-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Recording.Permutations
public import OAI.NumberTheory.Langlands.SeparatingFlags

/-!
# Separator input for calibration in P2
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

universe u
open Filter

/-- Conditions for dot perm api with fields `get`. See `Recording.SP.dotPerm`, `Recording.HasDotPerm.proved`. -/
class HasDotPerm : Prop where
  get : ∃ H : ℝ, 1 ≤ H ∧
    ∀ᶠ b in atTop, ∀ (C : Ac.{u}) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      Separating C → DotPerm C (Places b) (Sectors b) b H

end OAI.NumberTheory.Langlands.Recording

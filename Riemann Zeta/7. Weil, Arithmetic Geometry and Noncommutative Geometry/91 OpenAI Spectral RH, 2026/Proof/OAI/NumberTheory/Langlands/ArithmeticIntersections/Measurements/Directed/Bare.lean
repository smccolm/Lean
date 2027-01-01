-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.Rack

/-!
# Predicate `Bare`: no vertical factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac

variable {I V H : Type}

/-- In bare, `Bare` denotes `Loom.rec True (fun _ _ => False) (fun _ _ => True) (fun _ _ => And)`. See `ArithmeticIntersections.Measurements.Directed.Rack.Bare`. -/
def Loom.Bare : Loom I V → Prop :=
  Loom.rec True (fun _ _ => False) (fun _ _ => True) (fun _ _ => And)

/-- Purely horizontal. -/
abbrev Rack.Bare (r : Rack I V H) : Prop := r.shape.Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

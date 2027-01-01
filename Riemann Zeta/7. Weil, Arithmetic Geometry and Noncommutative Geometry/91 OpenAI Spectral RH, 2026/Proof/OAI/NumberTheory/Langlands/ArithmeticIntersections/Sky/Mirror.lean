-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Sky
public import OAI.NumberTheory.Langlands.EN.Replication

/-!
# Simultaneous replication law
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

open EN

variable {K : LabelKit} {R : Arith}

/-- Conditions for mirror with fields `replicates`. See `ArithmeticIntersections.Sky.replicates`, `ArithmeticIntersections.Selection.Kiln.mirror`. -/
class Mirror (N : Sky K R) : Prop where
  replicates {V : Type} (f : V → R.Place) : Replicates (N.world f)

theorem replicates (N : Sky K R) [N.Mirror] {V : Type} (f : V → R.Place) :
    Replicates (N.world f) :=
  Mirror.replicates f

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky

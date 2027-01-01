-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place

/-! Hypotheses for descent. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Predicate for scope used in `Base.descentScope`, `Base.descentScope_of_ordinary`. -/
def DescentScope (R : Arith) : Prop :=
  (∃ Λ, R.EC Λ) ∧
  (∃ v : ℕ → R.Place, Pairwise (fun i j ↦ (v i).Coprime (v j))) ∧
  (∀ r : ℝ, 0 < r → ∃ A : R.Bundle, A.Neutral ∧ A.rank = r)

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

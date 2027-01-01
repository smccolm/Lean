-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormPole
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Limit
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EC

/-!
# Completeness on forms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Conditions for form complete api with fields `limit`, `ec`. See `ArithmeticIntersections.Arith.FormCompleteAPI.proved`. -/
class FormCompleteAPI : Prop where
  limit {I : Type} {U : UFrame I} {R : I → Arith} {T L : Arith} {s : Map T L} :
    ALim U R s → [U.CI] → FormComplete T
  ec {R : Arith} {Λ} : EC R Λ → FormComplete R

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

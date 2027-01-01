-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithLimWindow
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed.World

/-! # A world over a place bridge -/

public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

open scoped Ac Topology
open MeasureTheory Arith Filter

variable {I : Type} {U : UFrame I} {R : I → Arith} {S : Arith}
  {p : Passage U R S} {v : ∀ i, (R i).Place} {w : S.Place}
  {R₀ : Arith} {v₀ : R₀.Place}

/-- A world coupling the old-place evaluations and the new-place evaluations.
`δ` identifies how old evaluations become input-place evaluations (e.g. rescaling). -/
structure Sea (br : PlaceBridge p v w) (δ : ∀ i, v₀.Eval → (v i).Eval) where
  /-- Field of `Sea` with type `World v₀`. -/
  base : World v₀
  /-- Field of `Sea` with type `base → w.Eval`. -/
  atNew : base → w.Eval
  continuous : Continuous atNew
  map : base.law.map atNew = w.law
  /-- Field of `Sea` with type `base → Ultrafilter (I × v₀.Eval)`. -/
  clock : base → Ultrafilter (I × v₀.Eval)
  proj : ∀ z, Tendsto Prod.fst (clock z).toFilter U.f
  old : ∀ z, Tendsto Prod.snd (clock z).toFilter (𝓝 (base.eval z))
  len {A : ∀ i, (R i).Bundle} {B : S.Bundle} (q : Bridge p A B)
    (a b : ℝ) (X : ∀ i, Sb ((v i).reduce a b (A i).obj)) (z : base) :
    Tendsto (fun y ↦ (δ y.1 y.2).len (X y.1).obj) (clock z).toFilter
      (𝓝 ((atNew z).len (br.win q a b X).obj))

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Measurements.Directed

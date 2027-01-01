-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Evaluation
public import OAI.NumberTheory.Langlands.EN.EntropyWorld

/-!
# Skies

A `Sky` is the data of the entropy geometries of Paper 1
(`realization:ordinary`, `realization:physical-states`) at once: any
place, evaluations, generic cone. This has not yet specified how
these geometries lift into the arithmetic.

Use `N.world f` for the `World` on places indexed by `f`. Grouping
will allow regarding a full place as an average of its sectors.
See `Sky.Good` and `GLift` for the requirements.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections

open EN Lab

/-- Data for sky with fields including `gen`, `height`. See `ArithmeticIntersections.Sky.world`. -/
structure Sky (K : LabelKit) (R : Arith) where
  /-- Field of `Sky` with type `Geo K`. See `ArithmeticIntersections.Sky.world`. -/
  gen : Geo K
  /-- Field of `Sky` with type `State gen A → EReal`. See `ArithmeticIntersections.Sky.world`. -/
  height {A} : State gen A → EReal
  /-- Field of `Sky` with type `R.Place) : Geo K`. See `ArithmeticIntersections.Sky.world`. -/
  loc (v : R.Place) : Geo K
  /-- Field of `Sky` with type `R.Place} (ω : v.Eval) : Geo K`. -/
  fiber {v : R.Place} (ω : v.Eval) : Geo K
  /-- Field of `Sky` with type `Solar gen (loc v)`. See `ArithmeticIntersections.Sky.world`. -/
  sun (v) : Solar gen (loc v)
  /-- Field of `Sky` with type `R.Place} (ω : v.Eval) : Solar gen (fiber ω)`. -/
  fiberSun {v : R.Place} (ω : v.Eval) : Solar gen (fiber ω)
  /-- Only specified if w is a component of v. -/
  res {v} (w : R.Place) {A} : State (loc v) A → State (loc w) A
  /-- Field of `Sky` with type `State (loc v) A → Prop`. -/
  reg {v A} : State (loc v) A → Prop
  /-- Only specified on regular states. -/
  eval {v : R.Place} (ω : v.Eval) {A} : State (loc v) A → State (fiber ω) A

namespace Sky

variable {K : LabelKit} {R : Arith} (N : Sky K R)

/-- The world for a list of places. Use for pairwise coprime places.
For example, `N.world B.prime`. -/
abbrev world {V : Type} (f : V → R.Place) : World K V where
  gen := N.gen
  height := N.height
  loc v := N.loc (f v)
  sun v := N.sun (f v)
  wt v := (f v).weight

end Sky

end OAI.NumberTheory.Langlands.ArithmeticIntersections

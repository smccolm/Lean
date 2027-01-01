-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalProfile

/-!
# Lower and upper depth

Paper 2 `fc:O7:displacement`. For subobject U of X, including where
U is the image of an isogeny, write:

* `e.Lower U s` — lower depth s, i.e., evaluated reduction vanishes.
* `e.Done U.quot s` — upper depth s, i.e., evaluated loss stabilized.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

variable {R : Arith} {v : Place R} (e : Eval v) {X : R.C}

/-- In prefix, `Lower` denotes `e.trace U.quot s = e.trace X s`. -/
def Lower (U : Sb X) (s : ℝ) : Prop :=
  e.trace U.quot s = e.trace X s

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval

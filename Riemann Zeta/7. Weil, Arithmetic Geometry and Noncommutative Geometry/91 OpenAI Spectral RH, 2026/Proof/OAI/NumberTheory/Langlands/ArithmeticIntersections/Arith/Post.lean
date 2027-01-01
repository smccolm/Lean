-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Liftable
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.AF.AFDefs

/-!
# Through a sequence of additive maps

Abbreviations for recovering relations after applying additive maps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

variable {I : Type} {R : I → Arith}

/-- In post, `RelSeq` denotes `∀ i, RelA (A i).gen (B i).gen`. See `ArithmeticIntersections.Arith.Post.dist_rel`, `ArithmeticIntersections.Arith.Post.near_rel`. -/
abbrev RelSeq (A B : ∀ i, (R i).Bundle) :=
  ∀ i, RelA (A i).gen (B i).gen

namespace Post

variable {S : I → Arith}
variable (F : ∀ i, AddMap (R i) (S i))

/-- In post, `bundles` denotes `(F i).bundle (A i)`. See `ArithmeticIntersections.Arith.Post.dist_rel`, `ArithmeticIntersections.Arith.Post.near_rel`. -/
abbrev bundles (A : ∀ i, (R i).Bundle) (i) :=
  (F i).bundle (A i)

variable {A B : ∀ i, (R i).Bundle}

/-- In post, `rel` denotes `fun i => (F i).g.relMap (r i)`. See `ArithmeticIntersections.Arith.Post.dist_rel`, `ArithmeticIntersections.Arith.Post.near_rel`. -/
abbrev rel (r : RelSeq A B) : RelSeq (bundles F A) (bundles F B) :=
  fun i => (F i).g.relMap (r i)

/-- Liftability through additive maps. -/
abbrev Liftable (U : UFrame I) (r : RelSeq A B) : Prop :=
  Arith.Liftable U (bundles F A) (bundles F B) (rel F r)

end Post
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSys
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.AmbientAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Solar

/-!
# Bundle prerequisites for using arithmetic systems and specialization

Only theorem dependencies, not properties of an arithmetic.
-/

public section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

/-- Have sun in the construction of have sun. See `ArithmeticIntersections.Arith.HaveSun.make`, `ArithmeticIntersections.Arith.Place.rep_canSun`. -/
class HaveSun : Prop extends HaveSys, HaveCanSpec

theorem HaveSun.make [HaveSys] [HaveCanSpec] : HaveSun := {}

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

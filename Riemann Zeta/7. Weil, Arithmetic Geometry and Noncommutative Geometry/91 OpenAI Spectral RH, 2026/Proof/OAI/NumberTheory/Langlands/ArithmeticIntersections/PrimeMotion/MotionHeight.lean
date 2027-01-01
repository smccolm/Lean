-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion.PrimeHorizontal
public import OAI.NumberTheory.Langlands.WireSys.HorizontalHeight

/-! The height space associated to a prime motion. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

open ED

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {G : Type} [Group G] [TopologicalSpace G]
variable (m : PrimeMotion P G) (s : Scalar R) (close : Bool)

/-- In motion height, `scalar` denotes `m.D.sub.scalar s close`. -/
abbrev scalar : Scalar (m.horiz close).R := m.D.sub.scalar s close

variable [Division]

/-- In motion height, `height` denotes `m.D.sub.height s close`. -/
abbrev height : Submodule ℂ s.H := m.D.sub.height s close

/-- In motion height, `heightRep` denotes `m.D.heightRep s close`. See `ArithmeticIntersections.PrimeMotion.unitary_heightRep`. -/
abbrev heightRep : HilbRep (TimeGroup G) := m.D.heightRep s close

theorem unitary_heightRep : (m.heightRep s close).Unitary := m.D.unitary_heightRep s close

end OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion

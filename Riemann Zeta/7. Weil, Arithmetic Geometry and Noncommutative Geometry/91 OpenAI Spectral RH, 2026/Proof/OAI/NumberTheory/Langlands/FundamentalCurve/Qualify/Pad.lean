-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCat

/-!
# Coefficient moves
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith}

/-- A shifted cylinder between bundles. -/
structure Pad (A B : R.Bundle) where
  /-- Field of `Pad` with type `R.N`. See `FundamentalCurve.Qualify.Pad.spec_unpack`, `FundamentalCurve.Qualify.Pad.pad`. -/
  Z : R.N
  /-- Field of `Pad` with type `IsoA ((R.ofN Z).obj ⊗ₒ A.obj) B.obj`. See `FundamentalCurve.Qualify.Pad.spec_unpack`, `FundamentalCurve.Qualify.Pad.iso`. -/
  e : IsoA ((R.ofN Z).obj ⊗ₒ A.obj) B.obj

namespace Pad

variable {A B : R.Bundle} (p : Pad A B)

/-- In pad, `carrier` denotes `(R.ofN p.Z)`. See `FundamentalCurve.Qualify.Pad.formula`, `FundamentalCurve.Qualify.Pad.extend_iso`. -/
abbrev carrier := (R.ofN p.Z)

/-- In pad, `rank` denotes `p.carrier.rank`. See `FundamentalCurve.Qualify.Pad.d_pad`, `FundamentalCurve.Qualify.Pad.degree`. -/
def rank : ℝ := p.carrier.rank

/-- In pad, `pad` denotes `((p.carrier.tensor A).map B p.e.hom).push ((tLeft p.carrier.gen).sub X)`. See `FundamentalCurve.Qualify.Pad.bot`, `FundamentalCurve.Qualify.Pad.top`. -/
def pad (X : A.Cut) : B.Cut :=
  ((p.carrier.tensor A).map B p.e.hom).push ((tLeft p.carrier.gen).sub X)

/-- Construction for pad used in `FundamentalCurve.Qualify.Pad.tail`, `FundamentalCurve.Qualify.Pad.coeff`. -/
def extend (C : R.Bundle) : Pad (A.tensor C) (B.tensor C) where
  Z := p.Z
  e := (tAssoc _ _ _).symm.trans ((tRight C.obj).iso p.e)

variable [R.NeutralTensor]

/-- In pad, `left` denotes `⟨Z, IsoA.refl _⟩`. See `FundamentalCurve.Qualify.Pad.left_pad`, `FundamentalCurve.Qualify.Pad.unpack_left`. -/
def left (Z X : R.N) : Pad (R.ofN X) (R.ofN (Z ⊗ₒ X)) :=
  ⟨Z, IsoA.refl _⟩

/-- In pad, `right` denotes `⟨Z, tBraid _ _⟩`. See `FundamentalCurve.Qualify.Pad.right_pad`, `FundamentalCurve.Qualify.Pad.unpack_left`. -/
def right (X Z : R.N) : Pad (R.ofN X) (R.ofN (X ⊗ₒ Z)) :=
  ⟨Z, tBraid _ _⟩

end Pad

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

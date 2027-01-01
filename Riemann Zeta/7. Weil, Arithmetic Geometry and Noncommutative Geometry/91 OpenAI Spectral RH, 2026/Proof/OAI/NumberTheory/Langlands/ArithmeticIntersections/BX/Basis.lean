-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.AtlasCounts

/-! # Factorial-level bookkeeping -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

open Filter

/-- Data for basis with fields `U`, `free`. See `ArithmeticIntersections.BX.Basis.rate_atlas`, `ArithmeticIntersections.BX.PhysProto.Valid.toReady`. -/
structure Basis where
  /-- Field of `Basis` with type `UFrame ℕ`. See `ArithmeticIntersections.BX.Basis.atlas`, `ArithmeticIntersections.BX.Basis.single`. -/
  U : UFrame ℕ
  free : U.f ≤ atTop

/-- Choices of ordinary growth. -/
abbrev Frame (u : Basis) := {o : OrdFrame // o.U = u.U}

namespace Basis
variable (u : Basis)

/-- In basis, `ofFrame` denotes `⟨o.U, o.free⟩`. -/
def ofFrame (o : OrdFrame) : Basis := ⟨o.U, o.free⟩

instance : Nonempty Basis := ⟨ofFrame (Classical.ofNonempty)⟩

/-- In basis, `single` denotes `OrdFrame.single u.U u.free`. See `ArithmeticIntersections.BX.Basis.rate_atlas`, `ArithmeticIntersections.BX.Basis.atlas`. -/
def single : OrdFrame := OrdFrame.single u.U u.free

instance : Nonempty (Frame u) := ⟨⟨u.single, rfl⟩⟩

/-- In basis, `atlas` denotes `(OrdFrame.counts u.U u.free).atlas`. See `ArithmeticIntersections.BX.Basis.rate_atlas`, `ArithmeticIntersections.BX.PhysProto.marking`. -/
def atlas : RateAtlas u.single.kit := (OrdFrame.counts u.U u.free).atlas

theorem rate_atlas (w) (L) :
    u.single.labScale.rate (u.atlas w L) = w * Real.log (Nat.card L) :=
  (OrdFrame.counts u.U u.free).rate ..

end Basis
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

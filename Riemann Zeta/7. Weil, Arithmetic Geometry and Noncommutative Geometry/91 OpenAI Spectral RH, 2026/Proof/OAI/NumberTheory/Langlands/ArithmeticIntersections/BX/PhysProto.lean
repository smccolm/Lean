-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Swatch
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.MultiStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Physical.PhysicalStencil
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.BX.Basis
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OrdFrame.Loom

/-! # Proto-physical payload before selection -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.BX
open Arith Selection

/-- Data for phys proto with fields `swatch`. See `ArithmeticIntersections.BX.PhysProto.Valid.toReady`, `ArithmeticIntersections.BX.PhysProto.marking`. -/
structure PhysProto (B : Base) [HaveSys] [LengthComplete B.R.G]
    (T : PlaceTower) (u : Basis) where
  /-- Field of `PhysProto` with type `Swatch B u.single.loom ((Meters.Physical.script T).multi u.atlas)`. See `ArithmeticIntersections.BX.PhysProto.marking`. -/
  swatch : Swatch B u.single.loom ((Meters.Physical.script T).multi u.atlas)

namespace PhysProto
variable {B : Base} {T : PlaceTower} {u : Basis}

/-- In phys proto, `marking` denotes `P.swatch.mark (Meters.Physical.stencil.multi u.atlas)`. -/
def marking [HaveSys] [LengthComplete B.R.G] (P : PhysProto B T u) : Marking B :=
  P.swatch.mark (Meters.Physical.stencil.multi u.atlas)

variable [HaveSun] [Full B.R]

/-- `Level` can also be recovered on a selecting base,
so not assumed here. -/
structure Ready (P : PhysProto B T u) (E : Set Nat.Primes) : Prop where
  swatch : P.swatch.Valid E
  tight : P.swatch.Tight E

/-- Data for phys proto with fields `level`. See `ArithmeticIntersections.BX.PhysProto.Valid.toReady`. -/
structure Valid (P : PhysProto B T u) : Prop extends P.Ready Set.univ where
  level : P.swatch.Level

end PhysProto
end OAI.NumberTheory.Langlands.ArithmeticIntersections.BX

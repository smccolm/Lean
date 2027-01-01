-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LatToFormal
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.BoundedSlopes

/-!
# Frames through a local port
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B : R.Bundle}

/-- A bounded lattice displayed by an invertible local port connector. -/
structure Crate (A : R.Bundle) where
  /-- Field of `Crate` with type `R.Bundle`. See `ArithmeticIntersections.Meters.Crate.Good`. -/
  port : R.Bundle
  /-- Field of `Crate` with type `IsoA (v.atL port.inB) (v.atL A.inB)`. -/
  g : IsoA (v.atL port.inB) (v.atL A.inB)
  /-- Field of `Crate` with type `v.Lat A`. -/
  x : v.Lat A
  act : BF.act (v.bounded.iso g) (BL.base _) = v.formalLat A x

namespace Crate

variable {v}

/-- In crate, `Good` denotes `C.port.BoundedSlopes`. -/
abbrev Good (C : Crate v A) := C.port.BoundedSlopes

/-- Construction for crate in terms of `ArithmeticIntersections.Arith`, `ArithmeticIntersections.Arith.Place`. -/
@[instance_reducible] def origin (v : R.Place) [v.Central] (A : R.Bundle) : Crate v A where
  port := A
  g := .refl _
  x := 0
  act := (BF.act_refl _).trans (v.formalLat_zero A).symm

/-- Construction for crate in terms of `ArithmeticIntersections.Arith`, `ArithmeticIntersections.Arith.Place`. -/
@[instance_reducible] def canonical (x : v.Lat A) : Crate v A where
  port := x.form.rep
  g := ⟨x.repIso.hom, x.repIso.inv, x.repIso.hom_inv, x.repIso.inv_hom⟩
  x := x
  act := rfl

end Crate
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

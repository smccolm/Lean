-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Patch

/-!
# Old ports and patches
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Patchwork
open scoped Ac

variable {C : Ac.{0}}

/-- Solo port panel with trivial score and state. -/
@[instance_reducible] def panel (K : Canvas C) (P : C) :=
  Panel.of K ⟨.unit,P⟩ 0 ⊥

/-- Data for reed with fields `port`, `f`. See `ArithmeticIntersections.Meters.Crate.In`. -/
structure Inlet {C : Ac.{0}} (A : C) where
  /-- Field of `Inlet` with type `C`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  port : C
  /-- Field of `Inlet` with type `Mor port A`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  f : Mor port A

/-- Data for reed with fields `port`, `f`. See `ArithmeticIntersections.Meters.Crate.Out`. -/
structure Outlet {C : Ac.{0}} (A : C) where
  /-- Field of `Outlet` with type `C`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  port : C
  /-- Field of `Outlet` with type `Mor A port`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  f : Mor A port

/-- One inlet, one outlet. -/
structure Reed {C : Ac.{0}} (A : C) where
  /-- Field of `Reed` with type `Inlet A`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  inlet : Inlet A
  /-- Field of `Reed` with type `Outlet A`. See `ArithmeticIntersections.Meters.Reed.patch`. -/
  outlet : Outlet A

namespace Reed

/-- In reed, `patch` denotes `⟨panel K r.inlet.port, panel K r.outlet.port, fun _ _ => r.inlet.f, fun _ _ => r.outlet.f⟩`. -/
@[instance_reducible] def patch (K : Canvas C) (A : Space C) (r : Reed A.port) : Patch K A :=
  ⟨panel K r.inlet.port, panel K r.outlet.port, fun _ _ => r.inlet.f, fun _ _ => r.outlet.f⟩

end Reed
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

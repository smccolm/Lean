-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Crate
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters.Reed
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.LocalSingular

/-!
# Price-equivalent old ports
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

open Arith
open scoped Ac

variable {R : Arith} (v : R.Place) [v.Central] {A B : R.Bundle}

variable {v}

namespace Crate

/-- In resonates, `In` denotes `Inlet (v.atL A.inB)`. -/
abbrev In (v : R.Place) [v.Central] (A : R.Bundle) :=
  Inlet (v.atL A.inB)

/-- In resonates, `Out` denotes `Outlet (v.atL A.inB)`. -/
abbrev Out (v : R.Place) [v.Central] (A : R.Bundle) :=
  Outlet (v.atL A.inB)

/-- Conditions for resonates with fields `ok`, `eq`. -/
structure Rings (c : Crate v A) (i : In v A) : Prop where
  ok : Bundle.BoundedSlopes i.port
  eq (e : v.Eval) {P : v.L} (f : Mor (v.atL A.inB) P) :
    v.singLaw e (i.f ≫ₐ f) = v.singLaw e (c.g.hom ≫ₐ f)

/-- Conditions for resonates with fields `ok`, `eq`. -/
structure Hears (c : Crate v A) (o : Out v A) : Prop where
  ok : Bundle.BoundedSlopes o.port
  eq (e : v.Eval) {P : v.L} (f : Mor P (v.atL A.inB)) :
    v.singLaw e (f ≫ₐ o.f) = v.singLaw e (f ≫ₐ c.g.inv)

/-- Conditions for resonates with fields `rings`, `hears`. -/
structure Resonates (c : Crate v A) (r : Reed (v.atL A.inB)) : Prop where
  rings : c.Rings r.inlet
  hears : c.Hears r.outlet

end Crate

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Meters

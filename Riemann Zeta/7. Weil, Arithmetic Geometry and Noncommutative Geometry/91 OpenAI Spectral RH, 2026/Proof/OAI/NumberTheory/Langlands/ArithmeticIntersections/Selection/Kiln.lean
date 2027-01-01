-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection.Porcelain.Lamp.PorcelainSolar
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sky.Grouped

/-!
# The selected sky
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

open EN

/-- Data for kiln with fields including `gen`, `height`. See `ArithmeticIntersections.Selection.Kiln.Groups.toGrouped`, `ArithmeticIntersections.Selection.Kiln.sky`. -/
structure Kiln (L : LabelKit) (R : Arith) where
  /-- Field of `Kiln` with type `Geo L`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.ambient`. -/
  gen : Geo L
  /-- Field of `Kiln` with type `State gen A → EReal`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.ambient`. -/
  height {A} : State gen A → EReal
  /-- Field of `Kiln` with type `R.Place) : Geo L`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.down`. -/
  loc (v : R.Place) : Geo L
  /-- Field of `Kiln` with type `R.Place} (ω : v.Eval) : Geo L`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.down`. -/
  fiber {v : R.Place} (ω : v.Eval) : Geo L
  /-- Field of `Kiln` with type `Dye gen`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.ambient`. -/
  dye : Dye gen
  /-- Field of `Kiln` with type `Porcelain (loc v) v.law fiber`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.down`. -/
  tile (v) : Porcelain (loc v) v.law fiber
  /-- Field of `Kiln` with type `(tile v).Lamp dye`. See `ArithmeticIntersections.Selection.Kiln.sky`, `ArithmeticIntersections.Selection.Kiln.ambient`. -/
  lamp (v) : (tile v).Lamp dye
  /-- Field of `Kiln` with type `R.Place) {A} : State (loc v) A → State (loc w) A`. See `ArithmeticIntersections.Selection.Kiln.down`, `ArithmeticIntersections.Selection.Kiln.ambient`. -/
  res {v} (w : R.Place) {A} : State (loc v) A → State (loc w) A

namespace Kiln

variable {K L : LabelKit} {R : Arith} (M : Kiln L R) (g : Grid K L)
    {v w : R.Place}

/-- Raw sky. Its "regularity" is regularity plus cleanliness. -/
abbrev ambient : Sky L R where
  gen := M.gen
  height := M.height
  loc := M.loc
  fiber := M.fiber
  sun v := (M.lamp v).sun
  fiberSun {v} := (M.lamp v).fiber
  res := M.res
  reg {v _} x := (M.tile v).tint.clean x ∧ (M.tile v).Reg x
  eval {v} ω {_} x := (M.tile v).image x ω

/-- Data for kiln with fields `clean_iff`. See `ArithmeticIntersections.Selection.Kiln.Groups.toGrouped`. -/
class Groups : Prop extends M.ambient.Grouped where
  clean_iff {ι : Type} {v : R.Place} {f : ι → R.Place} (h : v.Groups f)
      {A} (x : State (M.loc v) A) :
    (M.tile v).tint.clean x ↔ ∀ i, (M.tile (f i)).tint.clean (M.res (f i) x)

/-- Construction for kiln in terms of `LabelKit`, `ArithmeticIntersections.Arith`. -/
abbrev worldPool {V : Type} (f : V → R.Place) : WorldPool g (M.ambient.world f) where
  gen := M.dye.pool g
  loc i := (M.tile (f i)).pool g
  stable i := (M.lamp (f i)).stable g

open Classical in
/-- Construction for kiln used in `ArithmeticIntersections.Selection.Kiln.sky`. -/
def down (w : R.Place) {A} (x : State ((M.tile v).pool g).geo A) :
    State ((M.tile w).pool g).geo A :=
  if h : ((M.tile w).pool g).mem
    (fun t => M.res w (((M.tile v).pool g).rep x t)) then
      ((M.tile w).pool g).ofFamily h else 0

/-- The result of selection. -/
def sky : Sky K R where
  gen := (M.dye.pool g).geo
  height x := M.height (repeated x.1)
  loc v := ((M.tile v).pool g).geo
  fiber {v} := ((M.tile v).pixels g).fiber
  sun v := (M.lamp v).solar g
  fiberSun {v} := (M.lamp v).fiberSolar g
  res := M.down g
  reg {v} := ((M.tile v).pixels g).Reg
  eval {v} ω := ((M.tile v).pixels g).eval ω

end Kiln
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Selection

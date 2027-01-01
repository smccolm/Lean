-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic
public import OAI.NumberTheory.Langlands.TensorTransformations
public import OAI.NumberTheory.Langlands.EquivDefs

/-! # Isomorphism and equivalence of arithmetic maps -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac
variable {R S : Arith}

/-- Data for iso with fields `c`, `g`. See `ArithmeticIntersections.Arith.TMap.Iso.ext_g`, `ArithmeticIntersections.Arith.TMap.Iso.pre_c`. -/
structure TMap.Iso (m n : TMap R S) where
  /-- Field of `Iso` with type `TI m.cT n.cT`. See `ArithmeticIntersections.Arith.TMap.Iso.pre_c`, `ArithmeticIntersections.Arith.TMap.Iso.post_c`. -/
  c : TI m.cT n.cT
  /-- Field of `Iso` with type `TI m.gT n.gT`. See `ArithmeticIntersections.Arith.TMap.Iso.ext_g`, `ArithmeticIntersections.Arith.TMap.Iso.pre_g`. -/
  g : TI m.gT n.gT
  fiber (X : R.C) :
    S.η.map (c.app X).hom ≫ₐ (n.fiber.app X).hom =
      (m.fiber.app X).hom ≫ₐ (g.app (R.η X)).hom

/-- In iso, `MapIso` denotes `TMap.Iso m.toTMap n.toTMap`. -/
abbrev MapIso (m n : Map R S) := TMap.Iso m.toTMap n.toTMap

/-- Conditions for iso with fields `c`, `g`. -/
structure AddMap.IsEquiv (m : AddMap R S) : Prop where
  c : m.c.IsEquiv
  g : m.g.IsEquiv

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

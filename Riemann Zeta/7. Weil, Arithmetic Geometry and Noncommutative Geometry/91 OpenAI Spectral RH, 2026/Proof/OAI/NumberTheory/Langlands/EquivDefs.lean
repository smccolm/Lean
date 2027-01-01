-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AcBasic

/-!
# Equivalence of additive categories
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {D : Ac}

/-- Property of being an equivalence. -/
structure AF.IsEquiv (F : AF C D) : Prop where
  full : F.Full
  faithful : F.Faithful
  essSurj : F.EssSurj

/-- Equivalence with inverse data satisfying the triangle identity. -/
structure EquivA (C : Ac) (D : Ac) where
  /-- Field of `EquivA` with type `AF C D`. See `EquivA.full`, `EquivA.exact`. -/
  functor : AF C D
  /-- Field of `EquivA` with type `AF D C`. See `EquivA.triangle'`, `EquivA.pull_sub_sub`. -/
  inverse : AF D C
  /-- Field of `EquivA` with type `AI (AF.id C) (functor.seq inverse)`. See `EquivA.triangle'`, `EquivA.pull_sub_sub`. -/
  unit : AI (AF.id C) (functor.seq inverse)
  /-- Field of `EquivA` with type `AI (inverse.seq functor) (AF.id D)`. See `EquivA.triangle'`, `EquivA.triangle_inv`. -/
  counit : AI (inverse.seq functor) (AF.id D)
  triangle : ∀ X, functor.map (unit.app X).hom = (counit.app (functor X)).inv

end OAI.NumberTheory.Langlands

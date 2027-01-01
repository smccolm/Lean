-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AbelConcrete
public import Mathlib.Order.Filter.Basic

/-!
# Eventual tensor functors

An `ETFun L C D` is a tensor functor C → germs of D along filter L.
We use raw operations and eventual axioms.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open Filter

variable {I : Type*}

/-- Data for etfun with fields including `obj`, `map`. See `EAF.Exact`, `ETFun.toEAF`. -/
structure EAF (L : Filter I) (C : Ac) (D : Ac) where
  /-- Field of `EAF` with type `C → I → D`. See `Stalks.Unback.mul`, `Stalks.Unback.unit`. -/
  obj : C → I → D
  /-- Field of `EAF` with type `Mor X Y) (i) : Mor (obj X i) (obj Y i)`. See `ETFun.stage_map`, `Stalks.Unback.mul`. -/
  map {X Y} (f : Mor X Y) (i) : Mor (obj X i) (obj Y i)
  map_aid (X) : ∀ᶠ i in L, map (aid X) i = aid _
  map_seq {X Y Z} (f : Mor X Y) (g : Mor Y Z) :
    ∀ᶠ i in L, map (f ≫ₐ g) i = map f i ≫ₐ map g i
  map_add {X Y} (f g : Mor X Y) :
    ∀ᶠ i in L, map (f + g) i = map f i + map g i

/-- Data for etfun with fields including `mul`, `unit`. See `ETFun.stage_map`, `ETFun.stage_mul`. -/
structure ETFun (L : Filter I) (C : Ac) (D : Ac) [Tensor C] [Tensor D] extends EAF L C D where
  /-- Field of `ETFun` with type `Mor (obj X i ⊗ₒ obj Y i) (obj (X ⊗ₒ Y) i)`. See `ETFun.stage_mul`, `Stalks.Unback.mul`. -/
  mul (X Y) (i) : Mor (obj X i ⊗ₒ obj Y i) (obj (X ⊗ₒ Y) i)
  /-- Field of `ETFun` with type `Mor (tUnit D) (obj (tUnit C) i)`. See `ETFun.stage_unit`, `Stalks.Unback.unit`. -/
  unit (i) : Mor (tUnit D) (obj (tUnit C) i)
  iso_mul (X Y) : ∀ᶠ i in L, (mul X Y i).IsIso
  iso_unit : ∀ᶠ i in L, (unit i).IsIso
  mul_nat {X X' Y Y'} (f : Mor X X') (g : Mor Y Y') :
    ∀ᶠ i in L, map f i ⊗ₐ map g i ≫ₐ mul _ _ i = mul _ _ i ≫ₐ map (f ⊗ₐ g) i
  assoc (X Y Z) : ∀ᶠ i in L,
    mul X Y i ▷ₐ obj Z i ≫ₐ mul _ _ i ≫ₐ map (tAssoc X Y Z).hom i =
    (tAssoc _ _ _).hom ≫ₐ obj X i ◁ₐ mul Y Z i ≫ₐ mul _ _ i
  braid (X Y) : ∀ᶠ i in L,
    mul X Y i ≫ₐ map (tBraid X Y).hom i = (tBraid _ _).hom ≫ₐ mul Y X i
  lunit (X) : ∀ᶠ i in L,
    unit i ▷ₐ obj X i ≫ₐ mul _ _ i ≫ₐ map (tLUnit X).hom i = (tLUnit _).hom
  runit (X) : ∀ᶠ i in L,
    obj X i ◁ₐ unit i ≫ₐ mul _ _ i ≫ₐ map (tRUnit X).hom i = (tRUnit _).hom

variable {L : Filter I} {C : Ac} {D : Ac}

instance : CoeFun (EAF L C D) (fun _ => C → I → D) := ⟨fun F => F.obj⟩

instance [Tensor C] [Tensor D] : CoeFun (ETFun L C D) (fun _ => C → I → D) := ⟨fun F => F.obj⟩

/-- Eventual exactness. -/
def EAF.Exact [Abel C] [Abel D] (F : EAF L C D) : Prop :=
  ∀ ⦃X Y Z⦄ ⦃f : Mor X Y⦄ ⦃g : Mor Y Z⦄, ShortExactA f g →
    ∀ᶠ i in L, ShortExactA (F.map f i) (F.map g i)

end OAI.NumberTheory.Langlands

-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Tensor categories sharing an object signature

For strict morphisms of categories where the objects, tensor product
etc. do not change *at all*, it is convenient to factor those out of the data.
This file is intentionally a near-exact duplicate of the fields of
`Ac`, `SemTensor`, `Tensor`, simply fibered.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor

open scoped Ac

universe u

/-- Data for on stamp with fields including `Carrier`, `zero`. See `Tensor.stamp`, `Tensor.AcOn.cat`. -/
structure Stamp where
  /-- Field of `Stamp` with type `Type u`. See `Tensor.AcOn.cat`. -/
  Carrier : Type u
  /-- Field of `Stamp` with type `Carrier`. See `Tensor.AcOn.cat`. -/
  zero : Carrier
  /-- Field of `Stamp` with type `Carrier → Carrier → Carrier`. See `Tensor.AcOn.cat`. -/
  plus : Carrier → Carrier → Carrier
  /-- Field of `Stamp` with type `Carrier`. See `Tensor.AcOn.unit`. -/
  unit : Carrier
  /-- Field of `Stamp` with type `Carrier → Carrier → Carrier`. See `Tensor.AcOn.mul`. -/
  mul : Carrier → Carrier → Carrier

/-- In on stamp, `stamp` denotes `⟨C, 0, bip, Langlands.tUnit C, tObj⟩`. See `Ribbon.Tie.across`, `Ribbon.Tie.over_eq`. -/
abbrev stamp (C : Ac) [Tensor C] : Stamp :=
  ⟨C, 0, bip, Langlands.tUnit C, tObj⟩

/-- Data for on stamp with fields including `Hom`, `group`. See `Tensor.AcOn.cat`, `Tensor.AcOn.mul`. -/
structure AcOn (s : Stamp.{u}) where
  /-- Field of `AcOn` with type `s.Carrier → s.Carrier → Type u`. See `Tensor.AcOn.cat`. -/
  Hom : s.Carrier → s.Carrier → Type u
  /-- Instance of `AcOn` with type `s.Carrier) : AddCommGroup (Hom X Y)`. See `Tensor.AcOn.cat`. -/
  [group (X Y : s.Carrier) : AddCommGroup (Hom X Y)]
  /-- Field of `AcOn` with type `∀ X, Hom X X`. See `Tensor.AcOn.cat`. -/
  id : ∀ X, Hom X X
  /-- Field of `AcOn` with type `{X Y Z : s.Carrier} → Hom X Y → Hom Y Z → Hom X Z`. See `Tensor.AcOn.cat`. -/
  seq : {X Y Z : s.Carrier} → Hom X Y → Hom Y Z → Hom X Z
  id_seq : ∀ {X Y} (f : Hom X Y), seq (id _) f = f
  seq_id : ∀ {X Y} (f : Hom X Y), seq f (id _) = f
  seq_assoc : ∀ {X Y Z W} (f : Hom X Y) (g : Hom Y Z) (h : Hom Z W),
    seq (seq f g) h = seq f (seq g h)
  add_seq : ∀ {X Y Z} (f f' : Hom X Y) (g : Hom Y Z), seq (f + f') g = seq f g + seq f' g
  seq_add : ∀ {X Y Z} (f : Hom X Y) (g g' : Hom Y Z), seq f (g + g') = seq f g + seq f g'
  id_zero : id s.zero = 0
  /-- Field of `AcOn` with type `∀ {X Y}, Hom (s.plus X Y) X`. See `Tensor.AcOn.cat`. -/
  fst : ∀ {X Y}, Hom (s.plus X Y) X
  /-- Field of `AcOn` with type `∀ {X Y}, Hom (s.plus X Y) Y`. See `Tensor.AcOn.cat`. -/
  snd : ∀ {X Y}, Hom (s.plus X Y) Y
  /-- Field of `AcOn` with type `∀ {X Y}, Hom X (s.plus X Y)`. See `Tensor.AcOn.cat`. -/
  inl : ∀ {X Y}, Hom X (s.plus X Y)
  /-- Field of `AcOn` with type `∀ {X Y}, Hom Y (s.plus X Y)`. See `Tensor.AcOn.cat`. -/
  inr : ∀ {X Y}, Hom Y (s.plus X Y)
  inl_fst : ∀ X Y, seq (@inl X Y) fst = id _
  inl_snd : ∀ X Y, seq (@inl X Y) snd = 0
  inr_fst : ∀ X Y, seq (@inr X Y) fst = 0
  inr_snd : ∀ X Y, seq (@inr X Y) snd = id _
  total : ∀ X Y, seq fst inl + seq snd inr = id (s.plus X Y)

variable {s : Stamp}

/-- In on stamp, `cat` denotes `{ a, s with }`. See `Tensor.AcOn.mul`, `Tensor.AcOn.unit`. -/
def AcOn.cat (a : AcOn s) : Ac :=
  { a, s with }

/-- In on stamp, `mul` denotes `s.mul`. -/
abbrev AcOn.mul (a : AcOn s) : a.cat → a.cat → a.cat := s.mul
/-- In on stamp, `unit` denotes `s.unit`. -/
abbrev AcOn.unit (a : AcOn s) : a.cat := s.unit

/-- Data for on stamp with fields including `a`, `tMap`. See `Ribbon.Tie.across`, `Ribbon.Tie.over_eq`. -/
structure OnStamp (s : Stamp) where
  /-- Field of `OnStamp` with type `AcOn s`. See `Tensor.OnStamp.cat`. -/
  a : AcOn s
  /-- Field of `OnStamp` with type `∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (a.mul X Y) (a.mul X' Y')`. -/
  tMap : ∀ {X X' Y Y'}, Mor X X' → Mor Y Y' → Mor (a.mul X Y) (a.mul X' Y')
  tMap_aid : ∀ X Y, tMap (aid X) (aid Y) = aid (a.mul X Y)
  tMap_seq : ∀ {X X' X'' Y Y' Y''} (f : Mor X X') (f' : Mor X' X'')
      (g : Mor Y Y') (g' : Mor Y' Y''),
    tMap (f ≫ₐ f') (g ≫ₐ g') = tMap f g ≫ₐ tMap f' g'
  add_tMap : ∀ {X X' Y Y'} (f f' : Mor X X') (g : Mor Y Y'),
    tMap (f + f') g = tMap f g + tMap f' g
  tMap_add : ∀ {X X' Y Y'} (f : Mor X X') (g g' : Mor Y Y'),
    tMap f (g + g') = tMap f g + tMap f g'
  /-- Field of `OnStamp` with type `∀ X Y Z, IsoA (a.mul (a.mul X Y) Z) (a.mul X (a.mul Y Z))`. -/
  tAssoc : ∀ X Y Z, IsoA (a.mul (a.mul X Y) Z) (a.mul X (a.mul Y Z))
  tAssoc_nat : ∀ {X X' Y Y' Z Z'} (f : Mor X X') (g : Mor Y Y') (h : Mor Z Z'),
    tMap (tMap f g) h ≫ₐ (tAssoc _ _ _).hom = (tAssoc _ _ _).hom ≫ₐ tMap f (tMap g h)
  tPentagon : ∀ W X Y Z,
    tMap (tAssoc W X Y).hom (aid Z) ≫ₐ (tAssoc W (a.mul X Y) Z).hom ≫ₐ
      tMap (aid W) (tAssoc X Y Z).hom =
    (tAssoc (a.mul W X) Y Z).hom ≫ₐ (tAssoc W X (a.mul Y Z)).hom
  /-- Field of `OnStamp` with type `∀ X Y, IsoA (a.mul X Y) (a.mul Y X)`. -/
  tBraid : ∀ X Y, IsoA (a.mul X Y) (a.mul Y X)
  tBraid_nat : ∀ {X X' Y Y'} (f : Mor X X') (g : Mor Y Y'),
    tMap f g ≫ₐ (tBraid _ _).hom = (tBraid _ _).hom ≫ₐ tMap g f
  tSymmetry : ∀ X Y, (tBraid X Y).hom ≫ₐ (tBraid Y X).hom = aid _
  tHexagon : ∀ X Y Z,
    (tAssoc X Y Z).hom ≫ₐ (tBraid X (a.mul Y Z)).hom ≫ₐ (tAssoc Y Z X).hom =
    tMap (tBraid X Y).hom (aid Z) ≫ₐ (tAssoc Y X Z).hom ≫ₐ tMap (aid Y) (tBraid X Z).hom
  /-- Field of `OnStamp` with type `∀ X, IsoA (a.mul a.unit X) X`. -/
  tLUnit : ∀ X, IsoA (a.mul a.unit X) X
  /-- Field of `OnStamp` with type `∀ X, IsoA (a.mul X a.unit) X`. -/
  tRUnit : ∀ X, IsoA (a.mul X a.unit) X
  tLUnit_nat : ∀ {X X'} (f : Mor X X'),
    tMap (aid a.unit) f ≫ₐ (tLUnit X').hom = (tLUnit X).hom ≫ₐ f
  tRUnit_nat : ∀ {X X'} (f : Mor X X'),
    tMap f (aid a.unit) ≫ₐ (tRUnit X').hom = (tRUnit X).hom ≫ₐ f
  tTriangle : ∀ X Y,
    (tAssoc X a.unit Y).hom ≫ₐ tMap (aid X) (tLUnit Y).hom =
      tMap (tRUnit X).hom (aid Y)

/-- In on stamp, `cat` denotes `c.a.cat`. See `Ribbon.Tie.across`, `Ribbon.Tie.over_eq`. -/
def OnStamp.cat (c : OnStamp s) : Ac := c.a.cat

instance (c : OnStamp s) : Tensor c.cat :=
  { c with tUnit := s.unit, tObj := s.mul }

/-- Construction for on stamp in terms of `Ac`, `Tensor`. -/
abbrev onStamp (C : Ac) [t : Tensor C] : OnStamp (stamp C) :=
  { t with a := { C with } }

end OAI.NumberTheory.Langlands.Tensor

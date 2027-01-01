-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.SatArrow
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Algebra.Group.Prod
import OAI.NumberTheory.Langlands.ShortExactA.Three

/-!
# The page category

Each page carries a wire type and an inscription (rational subbundle).
Morphisms carry a wire map, required to preserve the inscriptions.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith
open scoped Ac

/-- Data for page with fields `F`, `ink`. See `FundamentalCurve.Quill.ok`, `FundamentalCurve.Quill.nat`. -/
structure Quill (R : Arith) (C : Ac.{0}) [Tensor C] where
  /-- Field of `Quill` with type `TFun C R.C`. See `FundamentalCurve.Quill.ok`, `FundamentalCurve.Quill.i_full`. -/
  F : TFun C R.C
  ink (X : C) : IsBundle (F X)

namespace Quill

attribute [instance] ink

variable {R : Arith} {C : Ac.{0}} [Tensor C] (q : Quill R C)

open bip

theorem satMono_map {X Y Z W : R.C} {f : Mor X Y} {g : Mor Z W}
    (hf : f.SatMono) (hg : g.SatMono) : (map f g).SatMono := by
  have := hf.bundle
  have := hg.bundle
  exact (ShortExactA.bip ⟨hf.monic, f.exact_range, f.range.proj_epic⟩
    ⟨hg.monic, g.exact_range, g.range.proj_epic⟩).satMono

/-- Data for page with fields `X`, `Y`. See `FundamentalCurve.Quill.hom_ext`, `FundamentalCurve.Quill.hom_nat`. -/
structure Page where
  /-- Field of `Page` with type `C`. See `FundamentalCurve.Quill.hom_ext`, `FundamentalCurve.Quill.hom_nat`. -/
  X : C
  /-- Field of `Page` with type `R.C`. See `FundamentalCurve.Quill.hom_ext`, `FundamentalCurve.Quill.hom_nat`. -/
  Y : R.C
  /-- Field of `Page` with type `Mor Y (q.F X)`. See `FundamentalCurve.Quill.hom_nat`, `FundamentalCurve.Quill.i`. -/
  i : Mor Y (q.F X)
  ok : i.SatMono

/-- In page, `full` denotes `⟨X, q.F X, aid _, (IsoA.refl _).hom_isIso.satMono⟩`. See `FundamentalCurve.Quill.D`, `FundamentalCurve.Quill.J`. -/
abbrev full (X : C) : q.Page :=
  ⟨X, q.F X, aid _, (IsoA.refl _).hom_isIso.satMono⟩

/-- Construction for page used in `FundamentalCurve.Quill.D`. -/
def plus (a b : q.Page) : q.Page :=
  ⟨bip a.X b.X, bip a.Y b.Y, map a.i b.i ≫ₐ (q.F.bipIso ..).inv,
    (satMono_map a.ok b.ok).seq (q.F.bipIso ..).inv_isIso.satMono⟩

/-- Construction for page used in `FundamentalCurve.Quill.hom_ext`, `FundamentalCurve.Quill.hom_nat`. -/
def hom (a b : q.Page) : AddSubgroup (Mor a.X b.X × Mor a.Y b.Y) where
  carrier := {f | f.2 ≫ₐ b.i = a.i ≫ₐ q.F.map f.1}
  add_mem' := by
    rintro ⟨_, _⟩ ⟨_, _⟩ h h'
    simp only [Set.mem_ofPred_eq] at h h'
    simp [Mor.add_seq, Mor.seq_add, h, h']
  zero_mem' := by simp
  neg_mem' := by
    rintro ⟨_, _⟩ h
    simp only [Set.mem_ofPred_eq] at h
    simp [h]

theorem hom_nat {a b : q.Page} (f : q.hom a b) :
    f.val.2 ≫ₐ b.i = a.i ≫ₐ q.F.map f.val.1 := f.property

theorem hom_ext {a b : q.Page} {f g : q.hom a b} (h : f.val.1 = g.val.1) : f = g :=
  Subtype.ext (Prod.ext h (b.ok.monic.cancel.mp (by rw [q.hom_nat, q.hom_nat, h])))

/-- In page, `pair` denotes `⟨(f, g), h⟩`. See `FundamentalCurve.Quill.D`, `FundamentalCurve.Quill.arr`. -/
def pair {a b : q.Page} (f : Mor a.X b.X) (g : Mor a.Y b.Y)
    (h : g ≫ₐ b.i = a.i ≫ₐ q.F.map f) : q.hom a b := ⟨(f, g), h⟩

/-- Book: category of pages. -/
def D : Ac where
  Carrier := q.Page
  Hom a b := q.hom a b
  id _ := q.pair (aid _) (aid _) (by simp)
  seq f g := q.pair (f.val.1 ≫ₐ g.val.1) (f.val.2 ≫ₐ g.val.2)
    (by rw [Mor.seq_assoc, q.hom_nat, ← Mor.seq_assoc, q.hom_nat, AF.map_seq, Mor.seq_assoc])
  id_seq f := q.hom_ext (Mor.aid_seq f.val.1)
  seq_id f := q.hom_ext (Mor.seq_aid f.val.1)
  seq_assoc f g h := q.hom_ext (Mor.seq_assoc f.val.1 g.val.1 h.val.1)
  add_seq f g h := q.hom_ext (Mor.add_seq f.val.1 g.val.1 h.val.1)
  seq_add f g h := q.hom_ext (Mor.seq_add f.val.1 g.val.1 h.val.1)
  zero := q.full 0
  id_zero := q.hom_ext (Mor.aid_zero C)
  plus := q.plus
  fst := q.pair fst fst (by simp [plus])
  snd := q.pair snd snd (by simp [plus])
  inl := q.pair inl inl (by simp [plus])
  inr := q.pair inr inr (by simp [plus])
  inl_fst a b := q.hom_ext (bip.inl_fst a.X b.X)
  inl_snd a b := q.hom_ext (bip.inl_snd a.X b.X)
  inr_fst a b := q.hom_ext (bip.inr_fst a.X b.X)
  inr_snd a b := q.hom_ext (bip.inr_snd a.X b.X)
  total a b := q.hom_ext (bip.total a.X b.X)

/-- Construction for page used in `FundamentalCurve.Quill.ok`, `FundamentalCurve.Quill.nat`. -/
abbrev P : AF q.D C where
  obj a := Page.X a
  map f := (Subtype.val f).1
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

/-- Construction for page used in `FundamentalCurve.Quill.ok`, `FundamentalCurve.Quill.encode`. -/
abbrev U : AF q.D R.C where
  obj a := Page.Y a
  map f := (Subtype.val f).2
  map_aid _ := rfl
  map_seq _ _ := rfl
  map_add _ _ := rfl

variable {a b : q.D}

theorem ext {f g : Mor a b} (h : q.P.map f = q.P.map g) : f = g := q.hom_ext h

/-- In page, `i` denotes `Page.i a`. See `FundamentalCurve.Quill.ok`, `FundamentalCurve.Quill.i_full`. -/
def i (a : q.D) : Mor (q.U a) (q.F (q.P a)) := Page.i a

theorem natural (f : Mor a b) :
    q.U.map f ≫ₐ q.i b = q.i a ≫ₐ q.F.map (q.P.map f) := q.hom_nat f

theorem ok (a : q.D) : (q.i a).SatMono := Page.ok a

instance (a : q.D) : IsBundle (q.U a) :=
  IsBundle.of_monic (q.ok a).monic

/-- In page, `arr` denotes `q.pair f g h`. See `FundamentalCurve.Quill.J`, `FundamentalCurve.Quill.inc`. -/
def arr (f : Mor (q.P a) (q.P b)) (g : Mor (q.U a) (q.U b))
    (h : g ≫ₐ q.i b = q.i a ≫ₐ q.F.map f) : Mor a b := q.pair f g h

/-- In page, `spell` denotes `⟨X, Y, i, hi⟩`. See `FundamentalCurve.Quill.join`, `FundamentalCurve.Quill.start`. -/
abbrev spell (X) (Y) (i : Mor Y (q.F X)) (hi : i.SatMono) : q.D :=
  ⟨X, Y, i, hi⟩

/-- Construction for page used in `FundamentalCurve.Quill.jMul`, `FundamentalCurve.Quill.assoc`. -/
def link (f : IsoA (q.P a) (q.P b)) (g : IsoA (q.U a) (q.U b))
    (h : g.hom ≫ₐ q.i b = q.i a ≫ₐ q.F.map f.hom) : IsoA a b where
  hom := q.arr f.hom g.hom h
  inv := q.arr f.inv g.inv (g.hom_isIso.cancel_left.mp (by
    rw [g.hom_inv_seq, ← Mor.seq_assoc, h, Mor.seq_assoc, ← AF.map_seq]; simp))
  hom_inv := q.ext f.hom_inv
  inv_hom := q.ext f.inv_hom

/-- Construction for page used in `FundamentalCurve.Quill.nat`, `FundamentalCurve.Quill.i_full`. -/
abbrev J : AF C q.D where
  obj X := q.full X
  map f := q.arr f (q.F.map f) (show q.F.map f ≫ₐ aid _ = aid _ ≫ₐ q.F.map f by simp)
  map_aid _ := q.ext rfl
  map_seq _ _ := q.ext rfl
  map_add _ _ := q.ext rfl

/-- Construction for page used in `FundamentalCurve.Quill.nat`, `FundamentalCurve.Quill.inc_tensor`. -/
def inc (a : q.D) : Mor a (q.J (q.P a)) :=
  q.arr (aid _) (q.i a) (by rw [AF.map_aid]; rfl)

theorem nat (f : Mor a b) :
    f ≫ₐ q.inc b = q.inc a ≫ₐ q.J.map (q.P.map f) :=
  q.ext ((Mor.seq_aid _).trans (Mor.aid_seq _).symm)

end Quill
end OAI.NumberTheory.Langlands.FundamentalCurve

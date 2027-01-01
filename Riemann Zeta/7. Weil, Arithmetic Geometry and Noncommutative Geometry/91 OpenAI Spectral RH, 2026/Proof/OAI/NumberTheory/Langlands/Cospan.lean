-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.RawPP.Free
public import OAI.NumberTheory.Langlands.CutsModel

/-!
# Cospans: pp pairs as bundled syntax

Operations on pp pairs, with evaluation rules.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac
open bip

variable {C : Ac} {X X' Y Z : C}

/-- A pp pair on X presented by a cospan of arrows out of X and out of Z. -/
structure Cospan (X : C) where
  /-- Field of `Cospan` with type `C`. See `RawPP.Model.mem_eval`, `RawPP.Model.mem_eval_iff`. -/
  Y : C
  /-- Field of `Cospan` with type `C`. See `RawPP.Model.mem_eval`, `RawPP.Model.mem_eval_iff`. -/
  Z : C
  /-- Field of `Cospan` with type `Mor X Y`. See `RawPP.Model.mem_eval`, `Cospan.inf`. -/
  f : Mor X Y
  /-- Field of `Cospan` with type `Mor Z Y`. See `RawPP.Model.mem_eval`, `Cospan.inf`. -/
  g : Mor Z Y

namespace Cospan

/-- The pp pair presented by `f,g`. -/
def of (f : Mor X Y) (g : Mor Z Y) : Cospan X :=
  ⟨Y, Z, f, g⟩

/-- Its interpretation in a given system: preimage under f of the range of g. -/
def eval (p : Cospan X) (S : RawPP C) : S.pred X :=
  S.ppair p.f p.g

theorem eval_of (f : Mor X Y) (g : Mor Z Y) (S : RawPP C) :
    (of f g).eval S = S.ppair f g := rfl

theorem presented (p : Cospan X) (S : RawPP C) : S.Presented (p.eval S) :=
  S.presented_ppair _ _

/-- In cospan, `push` denotes `of (F.map p.f) (F.map p.g)`. -/
def push {D : Ac} (F : AF C D) (p : Cospan X) : Cospan (F X) :=
  of (F.map p.f) (F.map p.g)

/-- Combined map for a presentation (with positive signs). -/
def matrix (p : Cospan X) : Mor (bip X p.Z) p.Y :=
  desc p.f p.g

/-- In cospan, `range` denotes `of (aid X) f`. See `Cospan.eval_range`, `Cospan.bot`. -/
def range (f : Mor Y X) : Cospan X := of (aid X) f

/-- In cospan, `top` denotes `range (aid X)`. See `Cospan.eval_top`. -/
def top (X : C) : Cospan X := range (aid X)

/-- In cospan, `bot` denotes `range (0 : Mor X X)`. See `Cospan.eval_bot`. -/
def bot (X : C) : Cospan X := range (0 : Mor X X)

/-- In cospan, `inf` denotes `of (lift p.f q.f) (bip.map p.g q.g)`. See `Cospan.eval_inf`, `Cospan.sup`. -/
def inf (p q : Cospan X) : Cospan X :=
  of (lift p.f q.f) (bip.map p.g q.g)

/-- In cospan, `pre` denotes `of (h ≫ₐ p.f) p.g`. See `Cospan.eval_pre`, `Cospan.sup`. -/
def pre (h : Mor X' X) (p : Cospan X) : Cospan X' :=
  of (h ≫ₐ p.f) p.g

/-- Augment the constraint by h. -/
def aug (h : Mor X X') (p : Cospan X) :
    Mor (bip X p.Z) (bip p.Y X') :=
  lift p.matrix (fst ≫ₐ h)

/-- In cospan, `map` denotes `of inr (p.aug h)`. See `Cospan.eval_map`, `Cospan.sup`. -/
def map (h : Mor X X') (p : Cospan X) : Cospan X' :=
  of inr (p.aug h)

/-- Intersect with the kernel of h. -/
def kernel (h : Mor X X') (p : Cospan X) : Cospan X :=
  of (lift p.f h) (p.g ≫ₐ inl)

/-- In cospan, `sup` denotes `map (desc (aid X) (aid X)) ((p.pre fst).inf (q.pre snd))`. See `Cospan.eval_sup`. -/
def sup (p q : Cospan X) : Cospan X :=
  map (desc (aid X) (aid X)) ((p.pre fst).inf (q.pre snd))

end Cospan

namespace RawPP

variable {S T : RawPP C}

@[simp] theorem Hom.app_eval (h : S.Hom T) (p : Cospan X) :
    h (p.eval S) = p.eval T :=
  h.app_ppair ..

theorem presented_iff {p : S.pred X} :
    S.Presented p ↔ ∃ a : Cospan X, a.eval S = p := by
  constructor
  · rintro ⟨_,_,f,g,rfl⟩; exact ⟨.of f g,rfl⟩
  · rintro ⟨a,rfl⟩; exact a.presented _

theorem Free.exists_eval (hs : S.Free) (p : S.pred X) :
    ∃ a : Cospan X, a.eval S = p :=
  presented_iff.mp (hs p)

namespace Model

variable (M : S.Model)

@[ppChase] theorem mem_ppair (f : Mor X Y) (g : Mor Z Y) (x) :
    M.mem (S.ppair f g) x ↔ ∃ z, M.act g z = M.act f x := by
  simp [ppair, mem_map]

theorem mem_eval (p : Cospan X) (x) :
    M.mem (p.eval S) x ↔ ∃ z, M.act p.g z = M.act p.f x :=
  M.mem_ppair ..

theorem mem_eval_iff (p : Cospan X) (x) :
    M.mem (p.eval S) x ↔ ∃ z, M.act p.matrix (M.pair x z) = 0 := by
  simp only [mem_eval, Cospan.matrix, ppChase]
  constructor
  · rintro ⟨z,hz⟩; exact ⟨-z, by simp [hz]⟩
  · rintro ⟨z,hz⟩; exact ⟨-z, by rw [map_neg]; exact (eq_neg_of_add_eq_zero_left hz).symm⟩

end Model
end RawPP

namespace Cospan

variable (S : PP C)

theorem eval_range (f : Mor Y X) :
    (range f).eval S = S.map f ⊤ := by
  simp [range, eval_of, ppChase]

theorem eval_top (X : C) : (top X).eval S = ⊤ := by
  simp [top, eval_range, ppChase]

theorem eval_bot (X : C) : (bot X).eval S = ⊥ := by
  simp [bot, eval_range, ppChase, eq_comm (a := (0 : S.model.El X))]

theorem eval_pre (p : Cospan X) (h : Mor X' X) :
    (p.pre h).eval S = S.pre h (p.eval S) := by
  rw [pre, eval_of]
  simp [ppChase, RawPP.Model.mem_eval]

theorem eval_inf (p q : Cospan X) :
    (p.inf q).eval S = p.eval S ⊓ q.eval S := by
  rw [inf, eval_of]
  simp [ppChase, RawPP.Model.mem_eval]

theorem eval_kernel (p : Cospan X) (h : Mor X X') :
    (p.kernel h).eval S = p.eval S ⊓ S.pre h ⊥ := by
  rw [kernel, eval_of]
  simp [ppChase, RawPP.Model.mem_eval, eq_comm (a := (0 : S.model.El X'))]

theorem eval_map (p : Cospan X) (h : Mor X X') :
    (p.map h).eval S = S.map h (p.eval S) := by
  rw [map, eval_of]
  simp [aug, ppChase, RawPP.Model.mem_eval_iff]

theorem eval_sup (p q : Cospan X) :
    (p.sup q).eval S = p.eval S ⊔ q.eval S := by
  rw [sup, eval_map, eval_inf, eval_pre, eval_pre]
  simp [ppChase, and_assoc]

end Cospan

end OAI.NumberTheory.Langlands

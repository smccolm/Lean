-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Charts.SeamDefs

/-!
# Volumes of chart projections

Intermediate interface for recovery of local metrics from priced seams. Also used
independently of paired charts: a *single* chart system and projection volumes give
a local metric system via tensor minimization (P1 separation construction).
See P1 realization:Q:recover, “Valuation on subquotients” through “The tensor valuation”.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands
open scoped Ac
variable {C : Ac} [Tensor C] [Rows C]

namespace Row

/-- A split quotient of a positive-rank row, within one grade. -/
structure Proj (A B : Row C) where
  /-- Field of `Proj` with type `Mor A.obj B.obj`. See `Row.Proj.fst_hom`, `Row.Proj.mul_hom`. -/
  hom : Mor A.obj B.obj
  same : A.Same B
  split : ∃ g, g ≫ₐ hom = aid _

variable {A B D E : Row C}

/-- In seam volume, `proj` denotes `⟨e.hom, e.same, e.inv, e.inv_hom⟩`. See `Charts.Volume.proj_hom`, `ArithmeticIntersections.Sep.Sheet.Pool.q_post`. -/
def Iso.proj (e : A.Iso B) : A.Proj B :=
  ⟨e.hom, e.same, e.inv, e.inv_hom⟩

namespace Proj

/-- In seam volume, `refl` denotes `(Iso.refl A).proj`. See `Row.Proj.refl_hom`, `Charts.Volume.val_fst`. -/
def refl (A : Row C) : A.Proj A := (Iso.refl A).proj

/-- Construction for seam volume used in `Row.Proj.seq_hom`, `Charts.Volume.proj_seq`. -/
def seq (p : A.Proj B) (q : B.Proj D) : A.Proj D :=
  ⟨p.hom ≫ₐ q.hom, p.same.trans q.same, by
    obtain ⟨g, hg⟩ := p.split
    obtain ⟨h, hh⟩ := q.split
    exact ⟨h ≫ₐ g, by rw [Mor.seq_assoc, ← Mor.seq_assoc g, hg, Mor.aid_seq, hh]⟩⟩

/-- In seam volume, `fst` denotes `⟨bip.fst, h.left.symm, bip.inl, bip.inl_fst ..⟩`. See `Row.Proj.fst_hom`, `Charts.Volume.axes`. -/
def fst (h : A.Same B) : h.sum.Proj A :=
  ⟨bip.fst, h.left.symm, bip.inl, bip.inl_fst ..⟩
/-- In seam volume, `snd` denotes `⟨bip.snd, h.right.symm, bip.inr, bip.inr_snd ..⟩`. See `Row.Proj.snd_hom`, `Row.Proj.take₁₃`. -/
def snd (h : A.Same B) : h.sum.Proj B :=
  ⟨bip.snd, h.right.symm, bip.inr, bip.inr_snd ..⟩

/-- In seam volume, `fold` denotes `⟨bip.desc (aid _) (aid _), (Same.refl A).left.symm, bip.inl, bip.inl_desc ..⟩`. See `Row.Proj.fold_hom`, `Charts.Volume.sup_eq`. -/
def fold (A : Row C) : Proj (Same.refl A).sum A :=
  ⟨bip.desc (aid _) (aid _), (Same.refl A).left.symm, bip.inl, bip.inl_desc ..⟩

/-- Construction for seam volume used in `Row.Proj.mul_hom`, `Charts.Volume.tensor_proj`. -/
def mul (p : A.Proj B) (q : D.Proj E) : Proj (A * D) (B * E) :=
  ⟨p.hom ⊗ₐ q.hom, p.same.mul q.same, by
    obtain ⟨g, hg⟩ := p.split
    obtain ⟨h, hh⟩ := q.split
    exact ⟨g ⊗ₐ h, by rw [tMap_seq_tMap, hg, hh, tMap_aid]; rfl⟩⟩

/-- Construction for seam volume used in `Row.Proj.sum_hom`, `Charts.Volume.vol_proj`. -/
def sum (p : A.Proj D) (q : B.Proj E) (h : A.Same B) (k : D.Same E) :
    h.sum.Proj k.sum :=
  ⟨bip.map p.hom q.hom, h.left.symm.trans (p.same.trans k.left), by
    obtain ⟨f, hf⟩ := p.split
    obtain ⟨g, hg⟩ := q.split
    exact ⟨bip.map f g, by rw [bip.map_seq_map, hf, hg, bip.map_aid]; rfl⟩⟩

end Proj
end Row

namespace Charts

namespace Rel
/-- A witness relation. -/
structure Theory {H : Charts C} (R : H.Rel) : Prop extends R.Stable, R.Structural where
  aid {A} (x : H A) : R x (aid _) x
  seq {A B D} (h : A.Same B) (k : B.Same D) {x : H A} {y : H B} {z : H D} {f g} :
    R x f y → R y g z → R x (f ≫ₐ g) z

end Rel

/-- Volume data. Values are in **total** units.
Witness monotonicity only compares prices when both arrows are split epi.
Triangular dominance uses just one orientation. -/
structure Volume (H : Charts C) where
  /-- Field of `Volume` with type `H.Rel`. See `Charts.Volume.chart_eq`, `Charts.Volume.Pres.lift`. -/
  W : H.Rel
  theory : W.Theory
  /-- Field of `Volume` with type `H A → A.Proj B → ℝ`. See `Charts.Volume.val_fst`, `Charts.Volume.vol_proj`. -/
  val {A B} : H A → A.Proj B → ℝ
  origin (A) : val (H.origin A) (.refl A) = 0
  shift {A B} (x : H A) (p : A.Proj B) (t : ℝ) :
    val (H.shift x t) p = val x p + B.dim * t
  pre {A B D} {x : H A} {y : H B} {f} (w : W x f y) (p : A.Proj D) (q : B.Proj D)
      (he : p.hom = f ≫ₐ q.hom) :
    val x p ≤ val y q
  post {A B D} (x : H A) (p : A.Proj B) (e : B.Iso D) :
    val x (p.seq e.proj) = val x p
  mul {A B D E} (x : H A) (y : H B) (p : A.Proj D) (q : B.Proj E) :
    val (H.mul x y) (p.mul q) = E.dim * val x p + D.dim * val y q
  sum {A B D E} (x : H A) (y : H B) (p : A.Proj D) (q : B.Proj E)
      (h : A.Same B) (k : D.Same E) :
    val (H.sum h x y) (p.sum q h k) = val x p + val y q
  tri {A B D E} (x : H A) (y : H B) (p : A.Proj D) (q : B.Proj E)
      (h : A.Same B) (k : D.Same E) (r : h.sum.Proj k.sum)
      (hp : bip.inl ≫ₐ r.hom ≫ₐ bip.fst = p.hom)
      (hq : bip.inr ≫ₐ r.hom ≫ₐ bip.snd = q.hom)
      (hz : bip.inl ≫ₐ r.hom ≫ₐ bip.snd = 0) :
    val x p + val y q ≤ val (H.sum h x y) r

namespace Volume

variable {H : Charts C} (V : H.Volume)

/-- Value per unit rank. -/
noncomputable def v {A B} (x : H A) (p : A.Proj B) := V.val x p / B.dim

/-- Directed chart gap of `x` over `y`, probability units. -/
noncomputable def gap {A} (x y : H A) : ℝ :=
  V.v (H.sum .rfl x y) (.fold _) - V.v y (.refl _)

/-- A sufficient integrability hypothesis on chart gaps.
E.g. boundedness of each chart between scalar shifts, or exponential tails. -/
def Tails : Prop :=
  ∀ {A} (x y : H A), ∃ c : ℝ, ∀ t : ℝ, 0 ≤ t →
    V.gap x (H.shift y t) ≤ c * Real.exp (-t)

end Volume

end Charts
end OAI.NumberTheory.Langlands

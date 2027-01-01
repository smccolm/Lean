-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.SectionContext
public import OAI.NumberTheory.Langlands.Charges

/-!
# Payout masks

A mask uses an auxiliary bundle of rank one. For an interval (a,b] in [0,w],
`seed a b` is a core cut in the auxiliary bundle. `keep a b` is the section
space for the seed. It is clear; think of its quotient as the payout on the
interval. Requiring a clear target on each payout yields a rank whose
approximation by a pressure (penalized capacity) is specified in `Mask.Laws`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.VTape

open ArithmeticIntersections Filter Topology TimeGroup
open scoped Ac

variable {R : Arith} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R]

open Ctx

/-- One interval with target. -/
structure MaskJob (B : R.Bundle) where
  /-- Field of `MaskJob` with type `ℝ`. See `FundamentalCurve.VTape.Mesh.atPoint_eq`, `FundamentalCurve.VTape.Mesh.atPoint_top`. -/
  lo : ℝ
  /-- Field of `MaskJob` with type `ℝ`. See `FundamentalCurve.VTape.Mesh.atPoint_eq`, `FundamentalCurve.VTape.Mesh.atPoint_top`. -/
  hi : ℝ
  /-- Field of `MaskJob` with type `B.Cut`. See `FundamentalCurve.VTape.Mesh.atPoint_eq`, `FundamentalCurve.Var.Build.Reservoir.box`. -/
  target : B.Cut

namespace MaskJob

variable {B : R.Bundle}

/-- In mask, `Valid` denotes `0 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ w ∧ B.Clear p.target`. See `FundamentalCurve.VTape.MaskJob.ValidList`. -/
def Valid (p : MaskJob B) (w : ℝ) : Prop :=
  0 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ w ∧ B.Clear p.target

/-- In mask, `ValidList` denotes `(∀ p ∈ I, p.Valid w) ∧ I.Pairwise fun p q => Disjoint (Set.Ioc p.lo p.hi) (Set.Ioc q.lo q.hi)`. See `FundamentalCurve.VTape.Mesh.lift_eq`, `FundamentalCurve.Var.Build.Trim.valid`. -/
def ValidList (I : List (MaskJob B)) (w : ℝ) : Prop :=
  (∀ p ∈ I, p.Valid w) ∧
  I.Pairwise fun p q => Disjoint (Set.Ioc p.lo p.hi) (Set.Ioc q.lo q.hi)

/-- In mask, `fees` denotes `I.map fun p => ((p.hi - p.lo).toNNReal, p.target)`. See `FundamentalCurve.Var.Build.Trim.bound`, `FundamentalCurve.Var.Build.Trim.charge`. -/
def fees (I : List (MaskJob B)) : CutTilt B.Cut :=
  I.map fun p => ((p.hi - p.lo).toNNReal, p.target)

/-- In mask, `pressure` denotes `(B.degree + (fees I).charges).capacity X w`. See `FundamentalCurve.Var.Build.price`, `FundamentalCurve.Var.Build.Trim.bound`. -/
def pressure (I : List (MaskJob B)) (X : B.Cut) (w : ℝ) : ℝ :=
  (B.degree + (fees I).charges).capacity X w

end MaskJob

/-- Data for mask with fields `aux`, `seed`. See `FundamentalCurve.VTape.Valid.maskLaws`, `FundamentalCurve.VTape.Valid.locus_sections`. -/
structure Mask (t : VTape R G) (w : ℝ) where
  /-- Field of `Mask` with type `R.Bundle`. See `FundamentalCurve.VTape.Mesh.seed_self`, `FundamentalCurve.VTape.Mesh.seed_split`. -/
  aux : R.Bundle
  /-- Field of `Mask` with type `ℝ → ℝ → aux.Cut`. See `FundamentalCurve.VTape.Mesh.seed_self`, `FundamentalCurve.VTape.Mesh.seed_split`. -/
  seed : ℝ → ℝ → aux.Cut

namespace Mask

variable {t : VTape R G} {w : ℝ} (m : Mask t w)

/-- In mask, `space` denotes `m.aux.tensor (t.k.T w)`. See `FundamentalCurve.VTape.Mask.keep`. -/
abbrev space := m.aux.tensor (t.k.T w)

/-- In mask, `keep` denotes `t.k.sections t.s w m.aux (m.seed a b)`. See `FundamentalCurve.Var.Build.Reservoir.kernel`, `FundamentalCurve.VTape.Mask.rule`. -/
def keep (a b : ℝ) : m.space.Cut :=
  t.k.sections t.s w m.aux (m.seed a b)

variable (B : R.Bundle)

/-- In mask, `onBundle` denotes `(B.tensor m.aux).tensor (t.k.T w)`. See `FundamentalCurve.Var.Build.Reservoir.den`, `FundamentalCurve.Var.Build.Reservoir.cons`. -/
abbrev onBundle := (B.tensor m.aux).tensor (t.k.T w)

/-- Construction for mask used in `FundamentalCurve.VTape.Mask.locus`. -/
def sample (X : B.Cut) : (m.onBundle B).Cut :=
  ((Emb.inl (.leaf B) (.leaf m.aux)).pair (.refl (t.leaf w))).insertA
    (fun A => A) (t.k.sections t.s w B X)

/-- In mask, `rule` denotes `(tAssoc _ _ _).hom.pull (C.boxPlus (m.keep a b))`. See `FundamentalCurve.Var.Build.Reservoir.box`, `FundamentalCurve.Var.Build.Reservoir.cons`. -/
def rule (C : B.Cut) (a b : ℝ) : (m.onBundle B).Cut :=
  (tAssoc _ _ _).hom.pull (C.boxPlus (m.keep a b))

/-- In mask, `locus` denotes `m.sample B X ⊓ ⨅ p ∈ I, m.rule B p.target p.lo p.hi`. See `FundamentalCurve.Var.Build.Reservoir.den`, `FundamentalCurve.Var.Build.Reservoir.cons`. -/
def locus (X : B.Cut) (I : List (MaskJob B)) : (m.onBundle B).Cut :=
  m.sample B X ⊓ ⨅ p ∈ I, m.rule B p.target p.lo p.hi

/-- In mask, `input` denotes `(tRight _).sub X ⊓ ⨅ p ∈ I, p.target.boxPlus (m.seed p.lo p.hi)`. See `FundamentalCurve.VTape.Mesh.lift_eq`, `FundamentalCurve.VTape.Valid.locus_sections`. -/
def input (X : B.Cut) (I : List (MaskJob B)) : (B.tensor m.aux).Cut :=
  (tRight _).sub X ⊓ ⨅ p ∈ I, p.target.boxPlus (m.seed p.lo p.hi)

/-- Conditions for mask with fields including `neutral`, `rank`. See `FundamentalCurve.VTape.Mask.StrongLaws.toLaws`, `FundamentalCurve.VTape.Valid.maskLaws`. -/
structure Laws (ε : ℝ) : Prop where
  neutral : m.aux.Neutral
  rank : m.aux.rank = 1
  core (a b : ℝ) : t.s.Core m.aux (m.seed a b)
  clear (a b : ℝ) : m.space.Clear (m.keep a b)
  keep_self (a : ℝ) : m.keep a a = ⊤
  keep_split {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    m.keep a b ⊓ m.keep b c = m.keep a c
  keep_rank {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ w) :
    |rk (m.keep a b) / t.k.mult - (w - (b - a))| ≤ 2 * ε
  locus_eq {B : R.Bundle} (hB : B.Neutral) {X : B.Cut} (hX : t.s.Core B X)
      {I : List (MaskJob B)} (hI : ∀ p ∈ I, B.Clear p.target) :
    m.locus B X I = t.k.sections t.s w (B.tensor m.aux) (m.input B X I)
  estimate {B : R.Bundle} (hB : B.Neutral) {X : B.Cut} (hX : t.s.Core B X)
      {I : List (MaskJob B)} (hI : MaskJob.ValidList I w) :
    |rk (m.locus B X I) / t.k.mult - MaskJob.pressure I X w| ≤
      ε * (1 + I.length) * B.rank

end Mask

/-- Arbitrarily fine payout masks. -/
def HasMasks (t : VTape R G) : Prop :=
  ∀ {w : ℝ}, 0 ≤ w → ∀ {ε : ℝ}, 0 < ε → ∃ m : Mask t w, m.Laws ε

end OAI.NumberTheory.Langlands.FundamentalCurve.VTape

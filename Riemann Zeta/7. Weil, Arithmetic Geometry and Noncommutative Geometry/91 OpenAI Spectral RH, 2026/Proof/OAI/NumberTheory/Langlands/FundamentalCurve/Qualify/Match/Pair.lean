-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Chart
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.CorrPatch

/-!
# Sparing two charts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {γ : ReturnGerm B.P}

/-- Data for pair with fields `A`, `Y`. See `FundamentalCurve.Qualify.Match.strip`, `FundamentalCurve.Qualify.Match.total`. -/
structure Probe (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) where
  /-- Field of `Probe` with type `B.R.N`. See `FundamentalCurve.Qualify.Match.Probe.face_mem`, `FundamentalCurve.Qualify.Match.Probe.face_one`. -/
  A : B.R.N
  /-- Field of `Probe` with type `NC A`. See `FundamentalCurve.Qualify.Match.Probe.face_one`, `FundamentalCurve.Qualify.Match.strip`. -/
  Y : NC A
  mem : Member D A Y

/-- In pair, `face` denotes `turn D p.A (kLift k) p.Y`. See `FundamentalCurve.Qualify.Match.Probe.face_mem`, `FundamentalCurve.Qualify.Match.Probe.face_one`. -/
def Probe.face (p : Probe B D) (k : G) : NC p.A :=
  turn D p.A (kLift k) p.Y

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem Probe.face_one (p : Probe B D) : p.face 1 = p.Y :=
  p.mem.one

omit [TopologicalSpace G] [MeasurableSpace G] in
theorem Probe.face_mem (p : Probe B D) (k) : Member D p.A (p.face k) :=
  p.mem.move _

/-- Data for pair with fields including `l`, `r`. See `FundamentalCurve.Qualify.Match.total`, `FundamentalCurve.Qualify.Match.L`. -/
structure Pair (D : B.R.wires.SubRightAct (TimeGroup G)) (γ : ReturnGerm B.P) where
  /-- Field of `Pair` with type `Chart D γ`. See `FundamentalCurve.Qualify.Match.L`, `FundamentalCurve.Qualify.Match.fee`. -/
  l : Chart D γ
  /-- Field of `Pair` with type `Chart D γ`. See `FundamentalCurve.Qualify.Match.R`, `FundamentalCurve.Qualify.Match.cost`. -/
  r : Chart D γ
  /-- Field of `Pair` with type `ℝ`. See `FundamentalCurve.Qualify.Match.total`, `FundamentalCurve.Qualify.Match.L`. -/
  b : ℝ
  /-- Field of `Pair` with type `ℝ`. See `FundamentalCurve.Qualify.Match.cost`. -/
  d : ℝ
  wide : 0 < b
  pos : 0 < d

variable (p : Pair D γ)

/-- Directed discrepancy (normalized). -/
def cost (q : Probe B D) (k : G) : ℝ :=
  gap (p.l.atWin p.d q.A q.Y) (p.r.atWin p.d q.A (q.face k)) / p.d

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {C : B.R.N}

variable (s : Stage B D C) (I : Set G)

/-- In pair, `L` denotes `p.l.atWin p.b C (s.film (tauBack 0) I)`. See `FundamentalCurve.Qualify.Match.mass`. -/
def L := p.l.atWin p.b C (s.film (tauBack 0) I)

/-- In pair, `R` denotes `p.r.atWin p.b C (s.film (tauBack 0) E)`. See `FundamentalCurve.Qualify.Match.mass`, `FundamentalCurve.Qualify.Match.zone`. -/
def R (E : Set G) := p.r.atWin p.b C (s.film (tauBack 0) E)

/-- In pair, `mass` denotes `rk (L p s I ⊓ R p s E)`. -/
def mass (E) := rk (L p s I ⊓ R p s E)

/-- In pair, `spot` denotes `p.l.atWin p.b (q.A ⊗ₒ C) (tile q.A C q.Y (s.film (tauBack 0) I))`. See `FundamentalCurve.Qualify.Match.potential`. -/
def spot (q : Probe B D) :=
  p.l.atWin p.b (q.A ⊗ₒ C) (tile q.A C q.Y (s.film (tauBack 0) I))

/-- In pair, `backdrop` denotes `p.r.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)`. See `FundamentalCurve.Qualify.Match.fee`, `FundamentalCurve.Qualify.Match.potential`. -/
def backdrop (q : Probe B D) :=
  p.r.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)

/-- In pair, `zone` denotes `γ.right (B.R.ofN q.A) (B.R.ofN C) p.b (R p s E)`. See `FundamentalCurve.Qualify.Match.potential`. -/
def zone (q : Probe B D) (E) :=
  γ.right (B.R.ofN q.A) (B.R.ofN C) p.b (R p s E)

/-- In pair, `potential` denotes `gap (spot p s I q ⊓ zone p s q E) (backdrop p s q)`. See `FundamentalCurve.Qualify.Match.total`. -/
def potential (q : Probe B D) (E) :=
  gap (spot p s I q ⊓ zone p s q E) (backdrop p s q)

/-- In pair, `fee` denotes `gap (p.l.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)) (backdrop p s q)`. See `FundamentalCurve.Qualify.Match.total`. -/
def fee (q : Probe B D) :=
  gap (p.l.atWin p.b (q.A ⊗ₒ C) (s.corr 0 q.A q.Y)) (backdrop p s q)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Match

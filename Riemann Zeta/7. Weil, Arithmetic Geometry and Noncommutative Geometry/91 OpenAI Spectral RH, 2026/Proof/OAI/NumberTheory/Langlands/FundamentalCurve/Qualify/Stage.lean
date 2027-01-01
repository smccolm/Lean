-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.NC
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.QualifyTurn
public import OAI.MeasureTheory.Langlands.HaarProb

/-!
# Phase marker and its regular correlations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open MeasureTheory.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


/-- In stage, `kLift` denotes `(1,k)`. See `FundamentalCurve.Qualify.near`, `FundamentalCurve.Qualify.Stage.error`. -/
def kLift {G : Type} (k : G) : TimeGroup G := (1,k)

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- In stage, `vol` denotes `(haarProb G).real E`. See `FundamentalCurve.Qualify.vol_all`, `FundamentalCurve.Qualify.vol_union`. -/
abbrev vol (E : Set G) : ℝ := (haarProb G).real E

/-- A full marker in a cover with regular correlations.

`tag A Y` on `A ⊗ C` carries `Y·k` in cell k. -/
structure Stage (B : Base) [B.R.NeutralTensor]
    (D : B.R.wires.SubRightAct (TimeGroup G)) (C : B.R.N) where
  cover : IsCover B D
  unit : (B.R.ofN C).rank = 1
  /-- Field of `Stage` with type `Set G → NC C`. See `FundamentalCurve.Qualify.Stage.film`. -/
  cell : Set G → NC C
  empty : cell ∅ = ⊥
  all : cell univ = ⊤
  member (E) : Member D C (cell E)
  size {E} : MeasurableSet E → rk (cell E) = vol E
  union {E F} : MeasurableSet E → MeasurableSet F → cell (E ∪ F) = cell E ⊔ cell F
  inter {E F} : MeasurableSet E → MeasurableSet F → cell (E ∩ F) = cell E ⊓ cell F
  rotate (k : G) (E) : turn D C (kLift k) (cell E) = cell ((· * k⁻¹) ⁻¹' E)
  /-- Field of `Stage` with type `B.R.N) : NC A → NC (A ⊗ₒ C)`. See `FundamentalCurve.Qualify.Stage.corr`. -/
  tag (A : B.R.N) : NC A → NC (A ⊗ₒ C)
  tag_scalar {A Y} : Member D A Y → Member B.D (A ⊗ₒ C) (tag A Y)
  tag_size {A Y E} : Member D A Y → MeasurableSet E →
    rk (tag A Y ⊓ wr A C (cell E)) = vol E * rk Y
  tag_slice {A Y E ε} (k : G) :
    Member D A Y → MeasurableSet E →
    (∀ u ∈ E, dist (turn D A (kLift u) Y) (turn D A (kLift k) Y) ≤ ε) →
    dist (tag A Y ⊓ wr A C (cell E))
      (tile A C (turn D A (kLift k) Y) (cell E)) ≤ vol E * ε

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

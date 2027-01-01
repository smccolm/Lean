-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt
public import OAI.NumberTheory.Langlands.Base.Coherent
public import OAI.NumberTheory.Langlands.FundamentalCurve.Valid
public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.PrimeHorizon.Horizon

/-!
# Stabilizers spine

`[FundamentalCurve.HaveStabilizers]` makes the compact factor of the tower available for
the stabilizers API, with `PlacePt T.K` definitionally the full level's
`CompactPt`. Cf. fc:orb:stabilizers.

Caution about diamonds: if transporting a tower to another base with
definitionally the same `T.K`, the `Stabilizers` instance is **not** the same.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

section

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K]
    (X : Type) [TopologicalSpace X] [MulAction (TimeGroup K) X]

/-- Stabilizers data on a given space. -/
structure PlaceLabels where
  /-- Field of `PlaceLabels` with type `X → AbsoluteValue (AlgClosure ℚ) ℝ`. See `FundamentalCurve.PlaceLabels.stabilizers`. -/
  abv : X → AbsoluteValue (AlgClosure ℚ) ℝ
  /-- Field of `PlaceLabels` with type `Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : X → Place F`. See `FundamentalCurve.PlaceLabels.stabilizers`. -/
  place {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) : X → Place F
  equivariant (z : TimeGroup K) (x : X) (a : AlgClosure ℚ) :
    abv (z • x) (TimeGroup.gal K z a) = abv x a
  label {F : Type} [Field F] [NumberField F] (ι : ClosureHom ℚ F) :
    PlaceOrbitLabel K abv ι (place ι)

variable [T2Space X] [ContinuousSMul (TimeGroup K) X]


variable {K X}

/-- Construction for stabilizers used in `FundamentalCurve.PlaceLabels.Projects`. -/
@[instance_reducible] def PlaceLabels.stabilizers (l : PlaceLabels K X) : Stabilizers K where
  Pt := X
  abv := l.abv
  place := l.place
  equivariant := l.equivariant
  label := l.label

/-- Predicate for stabilizers in terms of `GalCompact`, `TimeGroup`. -/
def PlaceLabels.Projects (l : PlaceLabels K X) : Prop :=
  letI := l.stabilizers
  StabProjection K

end

/-- Conditions for stabilizers with fields `exists_labels`. See `FundamentalCurve.Tower.compat`, `FundamentalCurve.Tower.compactLaw_eq_placeProb`. -/
class HaveStabilizers : Prop where
  exists_labels {B : Base} [B.Valid] (T : Tower B) [T.Valid] :
    ∃ l : PlaceLabels T.K (Tower.Level.full (T := T)).CompactPt, l.Projects

section
variable [HaveStabilizers] {B : Base} [B.Valid] (T : Tower B) [T.Valid]

instance : Stabilizers T.K :=
  (HaveStabilizers.exists_labels T).choose.stabilizers

instance : StabProjection T.K :=
  (HaveStabilizers.exists_labels T).choose_spec


variable {T}

/-- Identity, to switch APIs by dot notation. -/
abbrev Tower.Level.CompactPt.asPlacePt (x : (Tower.Level.full (T := T)).CompactPt) :
    PlacePt T.K := x

/-- Identity, to switch APIs by dot notation. -/
abbrev _root_.OAI.NumberTheory.Langlands.PlacePt.asCompactPt (x : PlacePt T.K) :
    (Tower.Level.full (T := T)).CompactPt := x

end

/-- Data for stabilizers with fields `distribution`, `horizon`. See `FundamentalCurve.HavePrimeDistribution.toHaveStabilizers`. -/
class HavePrimeDistribution : Prop extends HaveStabilizers where
  distribution {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PrimeDistribution T.K
  horizon {B : Base} [B.Valid] (T : Tower B) [T.Valid] : PrimeHorizon T.K

attribute [instance] HavePrimeDistribution.distribution HavePrimeDistribution.horizon

end OAI.NumberTheory.Langlands.FundamentalCurve

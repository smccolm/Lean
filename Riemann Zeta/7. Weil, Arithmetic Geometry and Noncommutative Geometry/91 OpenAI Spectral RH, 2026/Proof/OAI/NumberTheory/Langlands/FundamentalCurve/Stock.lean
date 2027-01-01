-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.WireSys.SubRightAct.CompactPrinciple
public import OAI.NumberTheory.Langlands.TowerSpectrum

/-! Lie and Tower levels both have complete compact-orbit structure. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections WireSys.SubRightAct

/-- Data for stock with fields `calibrated`, `wandering`. See `FundamentalCurve.OrbitStock.toStructured`, `FundamentalCurve.OrbitStock.toCompactPrinciple`. -/
structure OrbitStock (B : Base) [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
    (D : B.R.wires.SubRightAct (TimeGroup G)) : Prop extends D.Structured,
    CompactPrinciple B D where
  calibrated (v) : D.Calibrated (B.compact v)
  wandering {x : D.Pt} : ¬ IsCompact (MulAction.orbit (TimeGroup G) x) →
    ∀ z : TimeGroup G, z • x = x → z = 1

/-- Conditions for stock with fields `lie`. -/
class LieOrbitAPI : Prop where
  lie {B : Base} [B.Valid] [B.R.NeutralTensor] {G : Type} [Group G] [TopologicalSpace G]
      [MeasurableSpace G] [BorelSpace G] [IsCompactLie G] {m : PrimeMotion B.P G} :
    m.IsLevel → OrbitStock B m.D

/-- Conditions for stock with fields `level`. -/
class TowerOrbitAPI : Prop where
  level {B : Base} [B.Valid] [B.R.NeutralTensor] {T : Tower B} [T.Valid] (L : T.Level) :
    OrbitStock B L.D

end OAI.NumberTheory.Langlands.FundamentalCurve

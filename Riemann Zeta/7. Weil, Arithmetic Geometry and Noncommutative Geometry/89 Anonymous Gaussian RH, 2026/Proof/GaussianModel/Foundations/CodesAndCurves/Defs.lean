-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.Length
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations
open Filter Topology Set
variable {Z : Flow} {L : Lin} [World L]

namespace Probe

/-- Structure for codes and curves with fields including `part`, `nonneg`, `union`, `inf`. See `Probe.Window.mono`. -/
structure Window (L : Lin) [World L] (K : Set Z) where
  /-- Field of `Window` used by `Probe.Window.mono`, `Probe.Window.empty`. -/
  part : Set Z → L.Div
  nonneg (S) : 0 ≤ part S
  union {S T} : Disjoint S T → part (S ∪ T) = part S + part T
  inf {S T} : Disjoint S T → part S ⊓ part T = 0
  compl : part Kᶜ = 0
  divisorDegree_part_univ : ddeg (part univ) = 1

/-- Predicate for codes and curves used in `Probe.Window.Crosses.cell`, `Probe.Window.Crosses.mono`. -/
def Window.Crosses {K : Set Z} (J : Window L K) (t : ℝ) (X : L.Sub Unit) (Y : Z → L.Sub Unit) (ε : ℝ) : Prop :=
  ∀ (q : Z → Z) (s : Finset Z) (r : ℝ), (∀ σ ∈ K, dist (Y σ) (Y (q σ)) ≤ r) →
    ∑ τ ∈ s, lenDist (t • J.part (q ⁻¹' {τ})) X (Y τ) ≤ t * (ε + r * ddeg (J.part (q ⁻¹' s)))

/-- Structure for codes and curves with fields including `sites`, `countable`, `rank`, `gap`. See `Probe.Shape.Fits.map`. -/
structure Shape (Z : Flow) where
  /-- Field of `Shape` with values in `Set Site`. -/
  sites : Set Site
  countable : sites.Countable
  /-- Field of `Shape` used by `Probe.lipschitzAt`. -/
  rank : ℝ
  /-- Field of `Shape` with values in `Z → ℝ`. -/
  gap : Z → ℝ
  tendsto_gap : Tendsto gap (𝓝 1) (𝓝 0)

/-- Conditions for codes and curves with fields including `on`, `rk_eq`, `dist_eq`, `bdl`. See `Probe.Rich.toFits`. -/
structure Shape.Fits (b : Shape Z) (C : ℝ) (A : Z → L.Sub Unit) : Prop where
  on (z) : On b.sites (A z)
  rk_eq (z) : rk (A z) = b.rank
  dist_eq (z z') : dist (A z) (A z') = b.gap (z / z')
  bdl (z) : Bdl (A z)
  ht_le (z) : ht (A z) ≤ C * Z.exp z

/-- Structure for codes and curves with fields including `height`, `offsets`, `isCompact`, `depth`. See `Probe.Rich.toFits`. -/
structure Bounds (Z : Flow) extends Shape Z where
  /-- Field of `Bounds` used by `Probe.Rich.toFits`, `Probe.Windows.rich`. -/
  height : ℝ
  /-- Field of `Bounds` used by `Probe.ae_pure`, `Probe.lipschitz`. -/
  offsets : Set Z
  isCompact : IsCompact offsets
  /-- Field of `Bounds` used by `Probe.exists_limit`, `Probe.exists_partition`. -/
  depth : ℝ → ℝ
  depth_pos {ε} : 0 < ε → 0 < depth ε

/-- `∃ C > 0, ∀ ε, b.depth ε = ε / C`, as used in `Probe.lipschitz`, `Probe.lipschitzAt`. -/
def Bounds.Lipschitz (b : Bounds Z) : Prop := ∃ C > 0, ∀ ε, b.depth ε = ε / C

end Probe
open Probe

/-- Structure for codes and curves with fields `Y`, `fits`, `crosses`. See `Probe.ae_pure`. -/
structure Probe (b : Bounds Z) (A : Z → L.Sub Unit) extends Window L b.offsets where
  /-- Field of `Probe` used by `Probe.ae_pure`, `Probe.lipschitz`. -/
  Y : Z → L.Sub Unit
  fits : b.Fits 0 Y
  crosses {ε} : 0 < ε → ∀ z, toWindow.Crosses (b.depth ε * Z.exp z) (A z) (fun σ => Y (z * σ)) ε

namespace Probe

/-- Structure for codes and curves with fields `probes`. See `Probe.Rich.toFits`. -/
structure Rich (b : Bounds Z) (P : Class L) (A : Z → L.Sub Unit) : Prop extends b.Fits b.height A where
  probes : ∃ p : ℝ → Probe b A, (∀ i z, P ((p i).Y z)) ∧ Separate fun i => (p i).part univ

/-- Predicate for codes and curves used in `Probe.Congruences.exists_neutral`. -/
def Congruences (S : Set Site) (A : Z → L.Sub Unit) : Prop :=
  ∀ ε > 0, ∃ c > 0, ∀ n : ℕ, ∃ (V : Fin n → L.Div) (Y : Fin n → Z → L.Sub Unit), Pairwise (fun i j => V i ⊓ V j = 0) ∧
    ∀ i, 0 ≤ V i ∧ c ≤ ddeg (V i) ∧
      ∀ z, Neutral (Y i z) ∧ On S (Y i z) ∧ rk (Y i z) = rk (A z) ∧ distAt (Z.exp z • V i) (A z) (Y i z) ≤ ε

end Probe
end GaussianFoundations

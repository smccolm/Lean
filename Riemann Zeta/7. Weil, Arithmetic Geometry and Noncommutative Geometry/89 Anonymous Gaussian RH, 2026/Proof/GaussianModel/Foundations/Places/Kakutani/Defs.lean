-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations.Places
open MeasureTheory
open scoped ENNReal

/-- Structure for kakutani with fields including `le_iff_exists_add`, `add_inf`, `le_of_add_le_add`, `size`. See `Places.Kakutani.le_part`. -/
class Cone (D : Type) extends AddCommMonoid D, Lattice D where
  le_iff_exists_add {J K : D} : J ≤ K ↔ ∃ E, K = J + E
  add_inf (J K E : D) : J + K ⊓ E = (J + K) ⊓ (J + E)
  le_of_add_le_add {J K E : D} : J + K ≤ J + E → K ≤ E
  /-- Field of `Cone` used by `Places.Kakutani.size_zero`, `Places.Kakutani.size_nonneg`. -/
  size : D → ℝ
  size_add (J K : D) : size (J + K) = size J + size K
  size_strictMono : StrictMono size
  complete {J : ℕ → D} : Antitone J → ∃ K, (∀ n, K ≤ J n) ∧ Filter.Tendsto (fun n => size (J n)) .atTop (nhds (size K))

/-- Structure for kakutani with fields including `Ω`, `semifinite`, `ord`, `continuous_ord`. See `Places.idealSpectrum_def`. -/
structure Spectrum (D : Type) [Cone D] where
  /-- Field of `Spectrum` used by `Places.Spot`. -/
  Ω : Type
  [topology : TopologicalSpace Ω]
  [measure : MeasureSpace Ω]
  [opensMeasurable : OpensMeasurableSpace Ω]
  [openPos : (volume : Measure Ω).IsOpenPosMeasure]
  semifinite {s : Set Ω} : MeasurableSet s → volume s ≠ 0 → ∃ t ⊆ s, MeasurableSet t ∧ volume t ≠ 0 ∧ volume t ≠ ∞
  /-- Field of `Spectrum` used by `Places.ord`. -/
  ord : D → Ω → ℝ≥0∞
  continuous_ord (J) : Continuous (ord J)
  ord_add (J K v) : ord (J + K) v = ord J v + ord K v
  ord_inf (J K v) : ord (J ⊓ K) v = min (ord J v) (ord K v)
  ord_sup (J K v) : ord (J ⊔ K) v = max (ord J v) (ord K v)
  lintegral_ord (J) : ∫⁻ v, ord J v = ENNReal.ofReal (Cone.size J)
  exists_restrict (J) {s : Set Ω} : MeasurableSet s → ∃ K, ∀ᵐ v, ord K v = s.indicator (ord J) v
  exists_ord_ne {s : Set Ω} : IsOpen s → s.Nonempty → ∃ J, ∃ v ∈ s, ord J v ≠ 0
  exists_continuous {f : Ω → ℝ≥0∞} : Measurable f → ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v

attribute [instance] Spectrum.topology Spectrum.measure Spectrum.opensMeasurable Spectrum.openPos

end GaussianFoundations.Places

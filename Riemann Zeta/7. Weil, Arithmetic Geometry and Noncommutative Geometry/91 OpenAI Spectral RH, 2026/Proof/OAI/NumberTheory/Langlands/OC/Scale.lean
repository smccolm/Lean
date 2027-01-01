-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Ordinary coordinates: scales

For Paper 1 Def. `amb:ordinary` and Thm `exist:prescribed`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

/-- A coordinate ultrafilter and sequence of positive integers. -/
structure Scale where
  /-- Field of `Scale` with type `Type`. See `OC.Scale.K_pos`, `OC.Scale.lim_eq`. -/
  ι : Type
  /-- Field of `Scale` with type `Ultrafilter ι`. See `OC.Scale.lim_eq`, `OC.Scale.grows_K`. -/
  U : Ultrafilter ι
  /-- Field of `Scale` with type `ι → ℕ`. See `OC.Scale.K`. -/
  D : ι → ℕ
  D_pos i : 0 < D i
  grows : Tendsto D U atTop
  dvd (m : ℕ) : 0 < m → ∀ᶠ i in U, m ∣ D i

namespace Scale

variable (s : Scale)

/-- In scale, `K` denotes `s.D i ^ 2`. See `OC.Scale.K_pos`, `OC.Scale.grows_K`. -/
def K (i : s.ι) : ℕ := s.D i ^ 2

lemma K_pos (i : s.ι) : 0 < s.K i := pow_pos (s.D_pos i) _

/-- In scale, `lim` denotes `limUnder s.U f`. See `OC.Scale.lim_eq`, `OC.Scale.tendsto_lim`. -/
def lim (f : s.ι → ℝ) : ℝ := limUnder s.U f

end Scale

end OAI.NumberTheory.Langlands.OC

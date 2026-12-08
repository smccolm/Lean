module

public import Speiser.Band.Check
public import SpeiserBoxes

@[expose] public section

namespace Roadmap.Speiser

open SpeiserCompute _root_.Speiser.Band

/-- The upper fixed-point cell gives a region where the zeta derivative is nonzero. -/
theorem upper_deriv_ne_zero (s : ℂ)
    (hs₀ : ((D / 4 : ℤ) : ℝ) / δ ≤ s.re)
    (hs₁ : s.re ≤ ((D / 4 + D / 4096 : ℤ) : ℝ) / δ)
    (ht₀ : ((4 * D : ℤ) : ℝ) / δ ≤ s.im)
    (ht₁ : s.im ≤ ((4 * D + D / 4096 : ℤ) : ℝ) / δ) :
    deriv riemannZeta s ≠ 0 :=
  deriv_ne_zero_of_cellOK upper_cell hs₀ hs₁ ht₀ ht₁

/-- The reflected fixed-point cell gives the lower region. -/
theorem lower_deriv_ne_zero (s : ℂ)
    (hs₀ : ((D / 4 : ℤ) : ℝ) / δ ≤ s.re)
    (hs₁ : s.re ≤ ((D / 4 + D / 4096 : ℤ) : ℝ) / δ)
    (ht₀ : ((-4 * D - D / 4096 : ℤ) : ℝ) / δ ≤ s.im)
    (ht₁ : s.im ≤ ((-4 * D : ℤ) : ℝ) / δ) :
    deriv riemannZeta s ≠ 0 :=
  deriv_ne_zero_of_cellOK lower_cell hs₀ hs₁ ht₀ ht₁

#print axioms upper_deriv_ne_zero
#print axioms lower_deriv_ne_zero
end Roadmap.Speiser

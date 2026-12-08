module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Goldston, Timothy S. Trudgian,
   Caroline L. Turnage-Butterbaugh, "On the Montgomery–Odlyzko method regarding gaps between
   zeros of the zeta-function", arXiv:2201.10676, https://arxiv.org/abs/2201.10676, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127548. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10676.AbelSummation

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Envelope Functions, Case Analysis, and Section 3 Comparison (`arXiv:2201.10676`)

This module develops the Montgomery–Odlyzko envelope `moG`, its scale-normalized concave variant
`normalizedBound`, the Section 2 case analysis (`\eqref{CGG.5}` via Case 1 and critical-point
analysis `\eqref{w0}`, `\eqref{phi0}`, `\eqref{Sbound4}` via Case 2), the formal Lean
counterexample to the line 165 monotonicity claim (`main.tex:165`), and the Section 3
Conrey–Ghosh–Gonek comparison.

## Main declarations

* `Papers.«arxiv-2201.10676».moG`,
  `Papers.«arxiv-2201.10676».moGDeriv`,
  `Papers.«arxiv-2201.10676».hasDerivAt_moG`,
  `Papers.«arxiv-2201.10676».moMajorantSum_le_weighted_moG`,
  `Papers.«arxiv-2201.10676».exists_isMaxOn_moG`,
  `Papers.«arxiv-2201.10676».moMajorantSum_div_le_of_moG_le`,
  `Papers.«arxiv-2201.10676».moMajorantSum_div_le_sSup_moG`,
  `Papers.«arxiv-2201.10676».moG_four_mul_eq_one_le`:
  Section 2 envelope `G(w)` and weighted/supremum bounds `\eqref{Sbound2}`, `\eqref{Sbound3}`,
  `\eqref{G'}`.
* `Papers.«arxiv-2201.10676».normalizedBound`,
  `Papers.«arxiv-2201.10676».normalizedBoundDeriv`,
  `Papers.«arxiv-2201.10676».hasDerivAt_normalizedBound`,
  `Papers.«arxiv-2201.10676».antitoneOn_normalizedBoundDeriv`,
  `Papers.«arxiv-2201.10676».normalizedBound_le_tangent`,
  `Papers.«arxiv-2201.10676».normalizedBound_mono_c`,
  `Papers.«arxiv-2201.10676».moG_eq_normalizedBound`,
  `Papers.«arxiv-2201.10676».moG_le_normalizedBound`,
  `Papers.«arxiv-2201.10676».moFunctional_le_add_normalizedBound`:
  concave scale-normalized envelope `B(φ)` and master tangent-certification bridge.
* `Papers.«arxiv-2201.10676».monotoneOn_moG_of_le`,
  `Papers.«arxiv-2201.10676».moG_le_of_le`,
  `Papers.«arxiv-2201.10676».eq_CGG_half_via_section2`:
  Section 2 Case 1 (`β ≥ α`) and `\eqref{CGG.5}`.
* `Papers.«arxiv-2201.10676».strictAntiOn_mul_moGDeriv`,
  `Papers.«arxiv-2201.10676».erratum_G_deriv_not_antitoneOn`,
  `Papers.«arxiv-2201.10676».moGDeriv_at_right_neg`,
  `Papers.«arxiv-2201.10676».moG_le_at_critical_point`,
  `Papers.«arxiv-2201.10676».criticalPoint_sinc_iff`,
  `Papers.«arxiv-2201.10676».criticalExponent_sinc_iff`,
  `Papers.«arxiv-2201.10676».existsUnique_criticalExponent`,
  `Papers.«arxiv-2201.10676».existsUnique_moG_critical_point`,
  `Papers.«arxiv-2201.10676».moFunctional_le_at_criticalExponent`:
  Section 2 Case 2 (`β < α`), line 165 counterexample, and `\eqref{w0}`, `\eqref{phi0}`,
  `\eqref{Sbound4}`.
* `Papers.«arxiv-2201.10676».moS1_le_section3`,
  `Papers.«arxiv-2201.10676».moMajorantSum_le_section3`,
  `Papers.«arxiv-2201.10676».abs_CGG_section3_bound`,
  `Papers.«arxiv-2201.10676».eq_CGG_half_via_section3`:
  Section 3 Conrey–Ghosh–Gonek bounds (`\eqref{CGGS1bound}`–`\eqref{CGGresult}`).

## Source correspondence

* `main.tex`:
  - `\label{Sbound2}`, `\label{G(x)}`, `\label{Sbound3}`, `\label{G'}` (lines 148–157).
  - Case 1 & `\label{CGG.5}` (lines 90, 159–162).
  - Case 2, `\label{w0}`, `\label{phi0}`, `\label{Sbound4}` (lines 164–171).
  - Section 3 (`\label{CGGS1bound}`, `\label{CGGbound}`, `\label{CGGresult}`, lines 175–186).

## Formalization notes

* `main.tex:165`: claims `w G'(w)` decreasing implies `G'(w)` decreases; false once `G'(w) < 0`,
  refuted in `erratum_G_deriv_not_antitoneOn` and bypassed in Case 2 via
  `strictAntiOn_mul_moGDeriv`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2201_10676

private lemma beta_pos_of_four_mul {α β : ℝ} (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β) : 0 < β := by
  by_contra hβ
  push Not at hβ
  have hle : 4 * α * β ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg zero_le_four hα) hβ
  linarith

/-! ### 1. Envelope Function `G(w)` and Weighted Majorant Bounds (`\eqref{Sbound2}`–`\eqref{G'}`) -/

/-- The Montgomery–Odlyzko envelope function
$G(w) = \frac{2 \beta c \log w}{\log T} +
  \frac{2\alpha}{\pi}\mathrm{Si}\!\left(\frac{\pi c \log(y/w)}{\log T}\right)$. -/
noncomputable def moG (c α β T y w : ℝ) : ℝ :=
  2 * β * c * Real.log w / Real.log T +
    (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log (y / w) / Real.log T)

/-- Defining equation for `moG`. -/
lemma moG_def (c α β T y w : ℝ) :
    moG c α β T y w =
      2 * β * c * Real.log w / Real.log T +
        (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log (y / w) / Real.log T) :=
  rfl

/-- Right-endpoint evaluation `moG c α β T y y = 2 * β * c * log y / log T` when `0 < y`. -/
@[simp, grind =]
lemma moG_self (c α β T : ℝ) {y : ℝ} (hy : 0 < y) :
    moG c α β T y y = 2 * β * c * Real.log y / Real.log T := by
  simp [moG_def, div_self hy.ne']

/-- Explicit derivative of the envelope `moG`:
$G'(w) = \frac{2c}{w \log T}\left(\beta - \alpha\,\mathrm{sinc}\!\left(
  \frac{\pi c \log(y/w)}{\log T}\right)\right)$. -/
noncomputable def moGDeriv (c α β T y w : ℝ) : ℝ :=
  (2 * c / (w * Real.log T)) *
    (β - α * Real.sinc (Real.pi * c * Real.log (y / w) / Real.log T))

/-- Defining equation for `moGDeriv`. -/
lemma moGDeriv_def (c α β T y w : ℝ) :
    moGDeriv c α β T y w =
      (2 * c / (w * Real.log T)) *
        (β - α * Real.sinc (Real.pi * c * Real.log (y / w) / Real.log T)) :=
  rfl

private lemma continuousOn_log_div_arg {c T y : ℝ} (hy : 0 < y) :
    ContinuousOn (fun w : ℝ ↦ Real.pi * c * Real.log (y / w) / Real.log T) (Set.Ioi 0) := by
  have hq : ContinuousOn (fun w : ℝ ↦ y / w) (Set.Ioi 0) :=
    continuousOn_const.div continuousOn_id fun _ hw ↦ (Set.mem_Ioi.mp hw).ne'
  have hl : ContinuousOn (fun w : ℝ ↦ Real.log (y / w)) (Set.Ioi 0) :=
    Real.continuousOn_log.comp hq fun w hw ↦ (div_pos hy (Set.mem_Ioi.mp hw)).ne'
  exact (continuousOn_const.mul hl).div_const _

/-- Continuity of `w ↦ moG c α β T y w` on `(0, ∞)` whenever `0 < y`. -/
theorem continuousOn_moG (c α β T : ℝ) {y : ℝ} (hy : 0 < y) :
    ContinuousOn (moG c α β T y) (Set.Ioi 0) := by
  have h1 : ContinuousOn (fun w : ℝ ↦ 2 * β * c * Real.log w / Real.log T) (Set.Ioi 0) :=
    (continuousOn_const.mul (Real.continuousOn_log.mono fun _ hw ↦
      (Set.mem_Ioi.mp hw).ne')).div_const _
  have h2 : ContinuousOn (fun w : ℝ ↦
      (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log (y / w) / Real.log T))
      (Set.Ioi 0) :=
    continuousOn_const.mul (Real.continuous_sineIntegral.comp_continuousOn
      (continuousOn_log_div_arg hy))
  exact (h1.add h2).congr fun _ _ ↦ by rw [moG_def]; rfl

/-- Differentiability of `w ↦ moG c α β T y w` on `(0, ∞)` with derivative `moGDeriv` when
`1 < T` and `0 < y`. -/
theorem hasDerivAt_moG (c α β : ℝ) {T y w : ℝ} (hT : 1 < T) (hy : 0 < y) (hw : 0 < w) :
    HasDerivAt (moG c α β T y) (moGDeriv c α β T y w) w := by
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hw0 : w ≠ 0 := hw.ne'
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * β * c * Real.log t / Real.log T)
      (2 * β * c / (w * Real.log T)) w := by
    have h := ((Real.hasDerivAt_log hw0).const_mul (2 * β * c)).div_const (Real.log T)
    refine h.congr_deriv ?_
    field_simp [hw0, hlogT]
  have hd_div : HasDerivAt (fun t : ℝ ↦ y / t) (-y / w ^ 2) w := by
    simpa only [div_eq_mul_inv] using ((hasDerivAt_inv hw0).const_mul y).congr_deriv (by ring)
  have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (y / t)) (-(1 / w)) w := by
    refine (hd_div.log (div_pos hy hw).ne').congr_deriv ?_
    field_simp [hy.ne', hw0]
  have hd_arg : HasDerivAt (fun t : ℝ ↦ Real.pi * c * Real.log (y / t) / Real.log T)
      (-(Real.pi * c / (w * Real.log T))) w := by
    have h := (hd_log.const_mul (Real.pi * c)).div_const (Real.log T)
    refine h.congr_deriv ?_
    field_simp [hw0, hlogT]
  have hd2 : HasDerivAt (fun t : ℝ ↦
      (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log (y / t) / Real.log T))
      (-(2 * α * c / (w * Real.log T)) *
        Real.sinc (Real.pi * c * Real.log (y / w) / Real.log T)) w := by
    have h := ((Real.hasDerivAt_sineIntegral _).comp w hd_arg).const_mul (2 * α / Real.pi)
    refine h.congr_deriv ?_
    field_simp [Real.pi_ne_zero, hw0, hlogT]
  refine (hd1.add hd2).congr_deriv ?_
  rw [moGDeriv_def]
  ring

/-- Weighted AM-GM majorant bound: for `0 ≤ c`, `c * (1 - δ) ≤ 1`, `0 ≤ α`, `1 ≤ 4 * α * β`,
`1 < T`, `0 ≤ δ ≤ 1`, and any `b : ℕ → ℂ`, `moMajorantSum c T δ b` is bounded by the
`‖b k‖^2 / k` weighted sum of `moG` plus an explicit `O_{c, α}(1 / log T)` remainder. -/
theorem moMajorantSum_le_weighted_moG {c α β T δ : ℝ} (hc : 0 ≤ c) (hcδ : c * (1 - δ) ≤ 1)
    (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (b : ℕ → ℂ) :
    moMajorantSum c T δ b ≤
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        (‖b k‖ ^ 2 / (k : ℝ)) *
          (moG c α β T (moCutoff T δ) k +
            α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hyT : moCutoff T δ ≤ T := moCutoff_le hT.le hδ0
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hsplit := moMajorantSum_le_add hα h4 c T δ b
  rw [moS1_eq_sum_moH hc hT hδ1 hcδ b] at hsplit
  have hS1_bd :
      α * ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * moH c T (moCutoff T δ / (k : ℝ)) ≤
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) *
            (α * ((2 / Real.pi) *
                Real.sineIntegral (Real.pi * c * Real.log (moCutoff T δ / k) / Real.log T)) +
              α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hky : (k : ℝ) ≤ moCutoff T δ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
    have hyk1 : 1 ≤ moCutoff T δ / (k : ℝ) := (one_le_div (by linarith)).mpr hky
    have hykT : moCutoff T δ / (k : ℝ) ≤ T := (div_le_self (by linarith) hk1).trans hyT
    have hH := abs_moH_sub_sineIntegral_le_of_le c hT hyk1 hykT
    rw [abs_of_nonneg hc] at hH
    have hH_ub : moH c T (moCutoff T δ / (k : ℝ)) ≤
        (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log (moCutoff T δ / k) / Real.log T) +
          (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by
      linarith [(abs_le.mp hH).2]
    have hw_nn : 0 ≤ ‖b k‖ ^ 2 / (k : ℝ) := div_nonneg (sq_nonneg _) (by positivity)
    calc
      α * ((‖b k‖ ^ 2 / (k : ℝ)) * moH c T (moCutoff T δ / (k : ℝ)))
          = (‖b k‖ ^ 2 / (k : ℝ)) * (α * moH c T (moCutoff T δ / (k : ℝ))) := by ring
      _ ≤ (‖b k‖ ^ 2 / (k : ℝ)) *
            (α * ((2 / Real.pi) *
                Real.sineIntegral (Real.pi * c * Real.log (moCutoff T δ / k) / Real.log T) +
              (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T)) := by
            gcongr
      _ = (‖b k‖ ^ 2 / (k : ℝ)) *
            (α * ((2 / Real.pi) *
                Real.sineIntegral (Real.pi * c * Real.log (moCutoff T δ / k) / Real.log T)) +
              α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T) := by ring
  have hβ_pos : 0 < β := beta_pos_of_four_mul hα h4
  have hS2_bd :
      β * moS2 c T δ b ≤
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * (2 * β * c * Real.log (k : ℝ) / Real.log T) := by
    calc
      β * moS2 c T δ b
          ≤ β * ((2 * c / Real.log T) *
              ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖b k‖ ^ 2 / (k : ℝ)) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left (moS2_le hc hT hδ1 b) hβ_pos.le
      _ = ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
            (‖b k‖ ^ 2 / (k : ℝ)) * (2 * β * c * Real.log (k : ℝ) / Real.log T) := by
          rw [← mul_assoc, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
  calc
    moMajorantSum c T δ b
        ≤ α * ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
              (‖b k‖ ^ 2 / (k : ℝ)) * moH c T (moCutoff T δ / (k : ℝ)) +
            β * moS2 c T δ b := hsplit
    _ ≤ (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
            (‖b k‖ ^ 2 / (k : ℝ)) *
              (α * ((2 / Real.pi) *
                  Real.sineIntegral (Real.pi * c * Real.log (moCutoff T δ / k) / Real.log T)) +
                α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T)) +
          (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
            (‖b k‖ ^ 2 / (k : ℝ)) * (2 * β * c * Real.log (k : ℝ) / Real.log T)) :=
          add_le_add hS1_bd hS2_bd
    _ = ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) *
            (moG c α β T (moCutoff T δ) k +
              α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [moG_def]
          ring

/-- Existence of a maximizer of `moG` on the compact interval `[1, y]` for `1 ≤ y`. -/
theorem exists_isMaxOn_moG (c α β T : ℝ) {y : ℝ} (hy : 1 ≤ y) :
    ∃ w₀ ∈ Set.Icc 1 y, IsMaxOn (moG c α β T y) (Set.Icc 1 y) w₀ :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hy)
    ((continuousOn_moG c α β T (zero_lt_one.trans_le hy)).mono fun _ hw ↦
      Set.mem_Ioi.mpr (zero_lt_one.trans_le hw.1))

/-- Ratio bound on `moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a` against any
pointwise upper bound `M` on `moG` over `[1, moCutoff T δ]`. -/
theorem moMajorantSum_div_le_of_moG_le {c α β T δ M : ℝ} (hc : 0 ≤ c) (hcδ : c * (1 - δ) ≤ 1)
    (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a)
    (hM : ∀ w ∈ Set.Icc 1 (moCutoff T δ), moG c α β T (moCutoff T δ) w ≤ M) :
    moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a ≤
      M + α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  set E : ℝ := α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T
  have hS := moMajorantSum_le_weighted_moG hc hcδ hα h4 hT hδ0 hδ1 (moWeightSeq a)
  have hS_le : moMajorantSum c T δ (moWeightSeq a) ≤ moDenominator T δ a * (M + E) := by
    calc
      moMajorantSum c T δ (moWeightSeq a)
          ≤ ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
              (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * (moG c α β T (moCutoff T δ) k + E) := hS
      _ ≤ ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * (M + E) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
            have hky : (k : ℝ) ≤ moCutoff T δ :=
              (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
            have hw_nn : 0 ≤ ‖moWeightSeq a k‖ ^ 2 / (k : ℝ) :=
              div_nonneg (sq_nonneg _) (by positivity)
            exact mul_le_mul_of_nonneg_left (add_le_add (hM k ⟨hk1, hky⟩) le_rfl) hw_nn
      _ = moDenominator T δ a * (M + E) := by
            rw [← Finset.sum_mul, moDenominator_eq_weight]
  exact (div_le_iff₀ hdenom).mpr (by linarith)

/-- Supremum envelope bound on `moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a`
over `[1, moCutoff T δ]`. -/
theorem moMajorantSum_div_le_sSup_moG {c α β T δ : ℝ} (hc : 0 ≤ c) (hcδ : c * (1 - δ) ≤ 1)
    (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a) :
    moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a ≤
      sSup (moG c α β T (moCutoff T δ) '' Set.Icc 1 (moCutoff T δ)) +
        α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hbdd : BddAbove (moG c α β T (moCutoff T δ) '' Set.Icc 1 (moCutoff T δ)) :=
    (isCompact_Icc.image_of_continuousOn
      ((continuousOn_moG c α β T (zero_lt_one.trans_le hy1)).mono fun _ hw ↦
        Set.mem_Ioi.mpr (zero_lt_one.trans_le hw.1))).bddAbove
  exact moMajorantSum_div_le_of_moG_le hc hcδ hα h4 hT hδ0 hδ1 a hdenom fun w hw ↦
    le_csSup hbdd ⟨w, hw, rfl⟩

/-- Monotonicity of `moG` in `(α, β)` on `[1, moCutoff T δ]` showing that minimal envelopes are
attained along `4 * α * β = 1`. -/
theorem moG_four_mul_eq_one_le {c α β T δ w : ℝ} (hc : 0 ≤ c) (hα : 0 < α)
    (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hw : w ∈ Set.Icc 1 (moCutoff T δ)) :
    moG c α (1 / (4 * α)) T (moCutoff T δ) w ≤ moG c α β T (moCutoff T δ) w := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hlogw : 0 ≤ Real.log w := Real.log_nonneg hw.1
  have hβ_le : 1 / (4 * α) ≤ β := (div_le_iff₀ (by positivity : 0 < 4 * α)).mpr (by linarith)
  rw [moG_def, moG_def]
  gcongr

/-! ### 2. Scale-Normalized Envelope `normalizedBound` and Concavity -/

/-- Scale-normalized Montgomery–Odlyzko envelope
$B(\varphi) = 2\beta c(1 - \varphi) + \frac{2\alpha}{\pi}\mathrm{Si}(\pi c \varphi)$
corresponding to $G(T^{1 - \varphi})$ at $\delta = 0$. -/
noncomputable def normalizedBound (c α β φ : ℝ) : ℝ :=
  2 * β * c * (1 - φ) + (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * φ)

/-- Defining equation for `normalizedBound`. -/
lemma normalizedBound_def (c α β φ : ℝ) :
    normalizedBound c α β φ =
      2 * β * c * (1 - φ) + (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * φ) :=
  rfl

/-- Derivative of `φ ↦ normalizedBound c α β φ`:
$B'(\varphi) = 2c(\alpha\,\mathrm{sinc}(\pi c \varphi) - \beta)$. -/
noncomputable def normalizedBoundDeriv (c α β φ : ℝ) : ℝ :=
  2 * c * (α * Real.sinc (Real.pi * c * φ) - β)

/-- Defining equation for `normalizedBoundDeriv`. -/
lemma normalizedBoundDeriv_def (c α β φ : ℝ) :
    normalizedBoundDeriv c α β φ = 2 * c * (α * Real.sinc (Real.pi * c * φ) - β) :=
  rfl

/-- `normalizedBound c α β` is differentiable everywhere with derivative `normalizedBoundDeriv`. -/
theorem hasDerivAt_normalizedBound (c α β φ : ℝ) :
    HasDerivAt (normalizedBound c α β) (normalizedBoundDeriv c α β φ) φ := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * β * c * (1 - t)) (-(2 * β * c)) φ := by
    have h := ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_id φ)).const_mul (2 * β * c)
    refine h.congr_deriv ?_
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (2 * α / Real.pi) * Real.sineIntegral (Real.pi * c * t))
      (2 * α * c * Real.sinc (Real.pi * c * φ)) φ := by
    have harg : HasDerivAt (fun t : ℝ ↦ Real.pi * c * t) (Real.pi * c) φ := by
      simpa using (hasDerivAt_id φ).const_mul (Real.pi * c)
    have h := ((Real.hasDerivAt_sineIntegral _).comp φ harg).const_mul (2 * α / Real.pi)
    refine h.congr_deriv ?_
    field_simp [Real.pi_ne_zero]
  refine (hd1.add hd2).congr_deriv ?_
  rw [normalizedBoundDeriv_def]
  ring

/-- `normalizedBoundDeriv c α β` is antitone on `[0, 1]` whenever `0 ≤ c ≤ 1` and `0 ≤ α`
(hence `normalizedBound` is concave on `[0, 1]`). -/
theorem antitoneOn_normalizedBoundDeriv {c α : ℝ} (β : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hα : 0 ≤ α) :
    AntitoneOn (normalizedBoundDeriv c α β) (Set.Icc 0 1) := by
  intro φ₁ hφ₁ φ₂ hφ₂ hle
  have ha1 : Real.pi * c * φ₁ ∈ Set.Icc 0 Real.pi := by
    refine ⟨mul_nonneg (mul_nonneg Real.pi_pos.le hc0) hφ₁.1, ?_⟩
    calc Real.pi * c * φ₁ = Real.pi * (c * φ₁) := mul_assoc _ _ _
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left hφ₁.1 hc1).trans hφ₁.2) Real.pi_pos.le
      _ = Real.pi := mul_one _
  have ha2 : Real.pi * c * φ₂ ∈ Set.Icc 0 Real.pi := by
    refine ⟨mul_nonneg (mul_nonneg Real.pi_pos.le hc0) hφ₂.1, ?_⟩
    calc Real.pi * c * φ₂ = Real.pi * (c * φ₂) := mul_assoc _ _ _
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left hφ₂.1 hc1).trans hφ₂.2) Real.pi_pos.le
      _ = Real.pi := mul_one _
  have hsinc : Real.sinc (Real.pi * c * φ₂) ≤ Real.sinc (Real.pi * c * φ₁) :=
    Real.antitoneOn_sinc_Icc ha1 ha2 (by gcongr)
  rw [normalizedBoundDeriv_def, normalizedBoundDeriv_def]
  gcongr

/-- Global tangent upper bound from concavity of `normalizedBound` on `[0, 1]`: for any anchor
`t ∈ [0, 1]` and any `φ ∈ [0, 1]`,
$B(\varphi) \le B(t) + B'(t)(\varphi - t)$. -/
theorem normalizedBound_le_tangent {c α β t φ : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hα : 0 ≤ α)
    (ht : t ∈ Set.Icc (0 : ℝ) 1) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    normalizedBound c α β φ ≤
      normalizedBound c α β t + normalizedBoundDeriv c α β t * (φ - t) := by
  have hanti := antitoneOn_normalizedBoundDeriv β hc0 hc1 hα
  rcases lt_trichotomy φ t with hlt | rfl | hgt
  · have hmvt := exists_hasDerivAt_eq_slope (normalizedBound c α β) (normalizedBoundDeriv c α β) hlt
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_normalizedBound c α β x).continuousAt).continuousOn
      fun x _ ↦ hasDerivAt_normalizedBound c α β x
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hφ.1.trans hξ.1.le, hξ.2.le.trans ht.2⟩
    have hd : normalizedBoundDeriv c α β t ≤ normalizedBoundDeriv c α β ξ :=
      hanti hξ_mem ht hξ.2.le
    have hpos : 0 < t - φ := sub_pos.mpr hlt
    have heq : normalizedBound c α β t - normalizedBound c α β φ =
        normalizedBoundDeriv c α β ξ * (t - φ) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    nlinarith
  · simp
  · have hmvt := exists_hasDerivAt_eq_slope (normalizedBound c α β) (normalizedBoundDeriv c α β) hgt
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_normalizedBound c α β x).continuousAt).continuousOn
      fun x _ ↦ hasDerivAt_normalizedBound c α β x
    rcases hmvt with ⟨ξ, hξ, hslope⟩
    have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.trans hξ.1.le, hξ.2.le.trans hφ.2⟩
    have hd : normalizedBoundDeriv c α β ξ ≤ normalizedBoundDeriv c α β t :=
      hanti ht hξ_mem hξ.1.le
    have hpos : 0 < φ - t := sub_pos.mpr hgt
    have heq : normalizedBound c α β φ - normalizedBound c α β t =
        normalizedBoundDeriv c α β ξ * (φ - t) := by
      rw [hslope, div_mul_cancel₀ _ hpos.ne']
    nlinarith

/-- Monotonicity of `normalizedBound` in `c ∈ [0, 1]` for `0 ≤ α`, `0 ≤ β`, and `φ ∈ [0, 1]`. -/
theorem normalizedBound_mono_c {c₁ c₂ α β φ : ℝ} (hc₁ : 0 ≤ c₁) (hcc : c₁ ≤ c₂) (hc₂ : c₂ ≤ 1)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hφ : φ ∈ Set.Icc (0 : ℝ) 1) :
    normalizedBound c₁ α β φ ≤ normalizedBound c₂ α β φ := by
  have h1 : 2 * β * c₁ * (1 - φ) ≤ 2 * β * c₂ * (1 - φ) := by
    have h1φ : 0 ≤ 1 - φ := sub_nonneg.mpr hφ.2
    gcongr
  have hSi : Real.sineIntegral (Real.pi * c₁ * φ) ≤ Real.sineIntegral (Real.pi * c₂ * φ) := by
    have ha1 : 0 ≤ Real.pi * c₁ * φ := mul_nonneg (mul_nonneg Real.pi_pos.le hc₁) hφ.1
    have ha2 : Real.pi * c₂ * φ ≤ Real.pi := by
      calc Real.pi * c₂ * φ = Real.pi * (c₂ * φ) := mul_assoc _ _ _
        _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left
            ((mul_le_of_le_one_left hφ.1 hc₂).trans hφ.2) Real.pi_pos.le
        _ = Real.pi := mul_one _
    have hle : Real.pi * c₁ * φ ≤ Real.pi * c₂ * φ := by gcongr; exact hφ.1
    have hmono : MonotoneOn Real.sineIntegral (Set.Icc 0 Real.pi) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) Real.continuous_sineIntegral.continuousOn
        (fun x _ ↦ (Real.hasDerivAt_sineIntegral x).differentiableAt.differentiableWithinAt)
        fun x hx ↦ by
          rw [interior_Icc] at hx
          rw [(Real.hasDerivAt_sineIntegral x).deriv]
          exact Real.sinc_nonneg_of_abs_le_pi (by rw [abs_of_pos hx.1]; exact hx.2.le)
    exact hmono ⟨ha1, hle.trans ha2⟩ ⟨ha1.trans hle, ha2⟩ hle
  rw [normalizedBound_def, normalizedBound_def]
  gcongr

/-- Exact relation between `moG` and `normalizedBound`: for `1 < T`, `0 < w`, and
`φ = log(y / w) / log T` with `y = moCutoff T δ`,
`moG c α β T y w = normalizedBound c α β φ - 2 * β * c * δ`. -/
theorem moG_eq_normalizedBound (c α β : ℝ) {T δ w : ℝ} (hT : 1 < T) (hw : 0 < w) :
    moG c α β T (moCutoff T δ) w =
      normalizedBound c α β (Real.log (moCutoff T δ / w) / Real.log T) - 2 * β * c * δ := by
  have hy0 : 0 < moCutoff T δ := Real.rpow_pos_of_pos (zero_lt_one.trans hT) _
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hlog_div : Real.log (moCutoff T δ / w) = (1 - δ) * Real.log T - Real.log w := by
    rw [Real.log_div hy0.ne' hw.ne', log_moCutoff (zero_lt_one.trans hT)]
  have harg : Real.pi * c * (Real.log (moCutoff T δ / w) / Real.log T) =
      Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T := by ring
  rw [moG_def, normalizedBound_def, harg]
  have hlin : 2 * β * c * Real.log w / Real.log T =
      2 * β * c * (1 - Real.log (moCutoff T δ / w) / Real.log T) - 2 * β * c * δ := by
    rw [hlog_div]
    field_simp [hlogT]
    ring
  linarith

/-- For `0 ≤ c`, `0 ≤ β`, `1 < T`, `0 ≤ δ ≤ 1`, and `w ∈ [1, moCutoff T δ]`,
`φ = log(moCutoff T δ / w) / log T` lies in `[0, 1]` and
`moG c α β T (moCutoff T δ) w ≤ normalizedBound c α β φ`. -/
theorem moG_le_normalizedBound {c α β T δ w : ℝ} (hc : 0 ≤ c) (hβ : 0 ≤ β) (hT : 1 < T)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hw : w ∈ Set.Icc 1 (moCutoff T δ)) :
    Real.log (moCutoff T δ / w) / Real.log T ∈ Set.Icc (0 : ℝ) 1 ∧
      moG c α β T (moCutoff T δ) w ≤
        normalizedBound c α β (Real.log (moCutoff T δ / w) / Real.log T) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hw0 : 0 < w := zero_lt_one.trans_le hw.1
  have hyT : moCutoff T δ ≤ T := moCutoff_le hT.le hδ0
  have hdiv_ge : 1 ≤ moCutoff T δ / w := (one_le_div hw0).mpr hw.2
  have hdiv_le : moCutoff T δ / w ≤ T := (div_le_self (by linarith) hw.1).trans hyT
  have hφ0 : 0 ≤ Real.log (moCutoff T δ / w) / Real.log T :=
    div_nonneg (Real.log_nonneg hdiv_ge) hlogT.le
  have hφ1 : Real.log (moCutoff T δ / w) / Real.log T ≤ 1 :=
    (div_le_one hlogT).mpr (Real.log_le_log (zero_lt_one.trans_le hdiv_ge) hdiv_le)
  have hpen : 0 ≤ 2 * β * c * δ := by positivity
  refine ⟨⟨hφ0, hφ1⟩, ?_⟩
  rw [moG_eq_normalizedBound c α β hT hw0]
  exact sub_le_self _ hpen

/-- Master bridge from any uniform bound `c + normalizedBound c α β φ ≤ B` on `[0, 1]` to
`moFunctional c T δ a ≤ B + O_{c, α}(1 / log T)`. -/
theorem moFunctional_le_add_normalizedBound {c α β T δ B : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a)
    (hB : ∀ φ ∈ Set.Icc (0 : ℝ) 1, c + normalizedBound c α β φ ≤ B) :
    moFunctional c T δ a ≤
      B + α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by
  have hβ_nn : 0 ≤ β := (beta_pos_of_four_mul hα h4).le
  have hcδ : c * (1 - δ) ≤ 1 := by
    have h1δ : 1 - δ ≤ 1 := by linarith
    calc c * (1 - δ) ≤ 1 * 1 := mul_le_mul hc1 h1δ (sub_nonneg.mpr hδ1) zero_le_one
      _ = 1 := one_mul 1
  have hG : ∀ w ∈ Set.Icc 1 (moCutoff T δ), moG c α β T (moCutoff T δ) w ≤ B - c := by
    intro w hw
    obtain ⟨hφ, hle⟩ := moG_le_normalizedBound hc0 hβ_nn hT hδ0 hδ1 hw
    exact hle.trans (le_sub_iff_add_le'.mpr (hB _ hφ))
  have hS := moMajorantSum_div_le_of_moG_le hc0 hcδ hα h4 hT hδ0 hδ1 a hdenom hG
  have hh := moFunctional_le_add_moMajorantSum_div c T δ a hdenom
  calc
    moFunctional c T δ a
        ≤ c + moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a := hh
    _ ≤ c + ((B - c) +
          α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T) :=
          add_le_add le_rfl hS
    _ = B + α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by ring

/-! ### 3. Section 2 Case 1 (`β ≥ α` and `\eqref{CGG.5}`) -/

/-- Monotonicity in the `α ≤ β` regime: whenever `0 ≤ c`, `0 ≤ α ≤ β`, `1 < T`, and `δ ≤ 1`,
`moG c α β T (moCutoff T δ)` is monotone increasing on `[1, moCutoff T δ]`. -/
theorem monotoneOn_moG_of_le {c α β T δ : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hαβ : α ≤ β)
    (hT : 1 < T) (hδ1 : δ ≤ 1) :
    MonotoneOn (moG c α β T (moCutoff T δ)) (Set.Icc 1 (moCutoff T δ)) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le hy1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  refine monotoneOn_of_deriv_nonneg (convex_Icc 1 (moCutoff T δ))
    ((continuousOn_moG c α β T hy0).mono fun _ hw ↦ Set.mem_Ioi.mpr (zero_lt_one.trans_le hw.1))
    (fun _ hw ↦ (hasDerivAt_moG c α β hT hy0
      (zero_lt_one.trans_le (interior_subset hw).1)).differentiableAt.differentiableWithinAt)
    fun w hw ↦ ?_
  have hw_pos : 0 < w := zero_lt_one.trans_le (interior_subset hw).1
  rw [(hasDerivAt_moG c α β hT hy0 hw_pos).deriv, moGDeriv_def]
  have hsinc : Real.sinc (Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T) ≤ 1 :=
    Real.sinc_le_one _
  have h1 : α * Real.sinc (Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T) ≤ α :=
    mul_le_of_le_one_right hα hsinc
  exact mul_nonneg (div_nonneg (by positivity) (mul_pos hw_pos hlogT).le) (by linarith)

/-- Endpoint envelope bound for `α ≤ β`: for `0 ≤ c`, `0 ≤ α ≤ β`, `1 < T`, `δ ≤ 1`, and
`w ∈ [1, moCutoff T δ]`, `moG c α β T (moCutoff T δ) w ≤ 2 * β * c * (1 - δ)`. -/
theorem moG_le_of_le {c α β T δ w : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (hαβ : α ≤ β) (hT : 1 < T)
    (hδ1 : δ ≤ 1) (hw : w ∈ Set.Icc 1 (moCutoff T δ)) :
    moG c α β T (moCutoff T δ) w ≤ 2 * β * c * (1 - δ) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le hy1
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hm := monotoneOn_moG_of_le hc hα hαβ hT hδ1 hw ⟨hy1, le_rfl⟩ hw.2
  rw [moG_self c α β T hy0, log_moCutoff (zero_lt_one.trans hT)] at hm
  have heq : 2 * β * c * ((1 - δ) * Real.log T) / Real.log T = 2 * β * c * (1 - δ) := by
    field_simp [hlogT]
  linarith

/-- Conrey–Ghosh–Gonek barrier via the balanced envelope (`α = β = 1/2`): if `0 ≤ c < 1/2`, then
for sufficiently large `T` (depending only on `c`), `moFunctional c T δ a < 1` uniformly over all
`δ ∈ [0, 1]` and all sequences `a` with positive denominator. -/
theorem eq_CGG_half_via_section2 {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ T₀ ≥ (2 : ℝ), ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ T ≥ T₀, ∀ a : ℕ → ℂ,
      0 < moDenominator T δ a → moFunctional c T δ a < 1 := by
  set E : ℝ := (1 / 2) * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3)
  have hE : 0 ≤ E := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hgap : 0 < 1 - 2 * c := by linarith
  refine ⟨max 2 (Real.exp ((E + 1) / (1 - 2 * c))), le_max_left _ _,
    fun δ hδ T hT a hdenom ↦ ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hlogT_ge : (E + 1) / (1 - 2 * c) ≤ Real.log T := by
    calc (E + 1) / (1 - 2 * c)
        = Real.log (Real.exp ((E + 1) / (1 - 2 * c))) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hE_lt : E / Real.log T < 1 - 2 * c := by
    rw [div_lt_iff₀ hlogT]
    have hmul : E + 1 ≤ (1 - 2 * c) * Real.log T :=
      ((div_le_iff₀ hgap).mp hlogT_ge).trans_eq (mul_comm _ _)
    linarith
  have hc1 : c ≤ 1 := by linarith
  have hcδ : c * (1 - δ) ≤ 1 := by
    have : 1 - δ ≤ 1 := by linarith [hδ.1]
    calc c * (1 - δ) ≤ 1 * 1 := mul_le_mul hc1 this (sub_nonneg.mpr hδ.2) zero_le_one
      _ = 1 := one_mul 1
  have hS := moMajorantSum_div_le_of_moG_le hc0 hcδ (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 4 * (1 / 2) * (1 / 2)) hT1 hδ.1 hδ.2 a hdenom
    fun w hw ↦ by
      have h1 := moG_le_of_le hc0 (by norm_num : (0 : ℝ) ≤ 1 / 2) le_rfl hT1 hδ.2 hw
      have h2 : 2 * (1 / 2 : ℝ) * c * (1 - δ) ≤ c := by nlinarith [hδ.1]
      exact h1.trans h2
  have hh := moFunctional_le_add_moMajorantSum_div c T δ a hdenom
  change moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a ≤ c + E / Real.log T at hS
  linarith

/-! ### 4. Section 2 Case 2 (Critical Point `\eqref{w0}`, `\eqref{phi0}`, `\eqref{Sbound4}`) -/

/-- Monotonicity of the logarithmic weight `w * moGDeriv`: whenever `0 < c`, `0 < α`, `1 < T`,
`δ ≤ 1`, and `c * (1 - δ) ≤ 1`, `w ↦ w * moGDeriv c α β T (moCutoff T δ) w` is strictly
antitone on `[1, moCutoff T δ]`. -/
theorem strictAntiOn_mul_moGDeriv {c α β T δ : ℝ} (hc : 0 < c) (hα : 0 < α) (hT : 1 < T)
    (hδ1 : δ ≤ 1) (hcδ : c * (1 - δ) ≤ 1) :
    StrictAntiOn (fun w : ℝ ↦ w * moGDeriv c α β T (moCutoff T δ) w)
      (Set.Icc 1 (moCutoff T δ)) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le hy1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hmem_arg : ∀ w ∈ Set.Icc 1 (moCutoff T δ),
      Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T ∈ Set.Icc 0 Real.pi := by
    intro w hw
    have hw0 : 0 < w := zero_lt_one.trans_le hw.1
    have h1 : 0 ≤ Real.log (moCutoff T δ / w) := Real.log_nonneg ((one_le_div hw0).mpr hw.2)
    have h2 : Real.log (moCutoff T δ / w) ≤ (1 - δ) * Real.log T := by
      rw [← log_moCutoff (zero_lt_one.trans hT)]
      exact Real.log_le_log (div_pos hy0 hw0) (div_le_self hy0.le hw.1)
    refine ⟨by positivity [Real.pi_pos], ?_⟩
    rw [div_le_iff₀ hlogT]
    calc Real.pi * c * Real.log (moCutoff T δ / w)
        ≤ Real.pi * c * ((1 - δ) * Real.log T) := by gcongr
      _ = Real.pi * (c * (1 - δ)) * Real.log T := by ring
      _ ≤ Real.pi * 1 * Real.log T := by gcongr
      _ = Real.pi * Real.log T := by ring
  intro w₁ hw₁ w₂ hw₂ hlt
  have hw₁0 : 0 < w₁ := zero_lt_one.trans_le hw₁.1
  have hw₂0 : 0 < w₂ := zero_lt_one.trans_le hw₂.1
  have harg_lt :
      Real.pi * c * Real.log (moCutoff T δ / w₂) / Real.log T <
        Real.pi * c * Real.log (moCutoff T δ / w₁) / Real.log T := by
    have hdiv : moCutoff T δ / w₂ < moCutoff T δ / w₁ := div_lt_div_of_pos_left hy0 hw₁0 hlt
    have hlog_lt : Real.log (moCutoff T δ / w₂) < Real.log (moCutoff T δ / w₁) :=
      Real.log_lt_log (div_pos hy0 hw₂0) hdiv
    gcongr
  have hsinc := Real.strictAntiOn_sinc_Icc (hmem_arg w₂ hw₂) (hmem_arg w₁ hw₁) harg_lt
  have hrew : ∀ w > 0, w * moGDeriv c α β T (moCutoff T δ) w =
      (2 * c / Real.log T) *
        (β - α * Real.sinc (Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T)) :=
    fun w hw ↦ by rw [moGDeriv_def]; field_simp [hw.ne', hlogT.ne']
  dsimp only
  rw [hrew w₁ hw₁0, hrew w₂ hw₂0]
  exact mul_lt_mul_of_pos_left (by nlinarith) (div_pos (by positivity) hlogT)

/-- Counterexample showing that even under `0 < c < 1`, `0 < β < α`, `4 * α * β = 1`, `2 ≤ T`,
`0 < δ < 1`, and `0 < moGDeriv c α β T (moCutoff T δ) 1`, the decreasing property of `w * G'(w)`
does **not** imply that `moGDeriv` is antitone on `[1, moCutoff T δ]`: near the right endpoint
where `G'(w) < 0`, dividing by `w` can make `G'(w)` increase. Witness:
`c = 2/3, α = 5/8, β = 2/5, T = 16, δ = 1/4` (`y = 8`), `w₁ = 4 < 8 = w₂`. -/
theorem erratum_G_deriv_not_antitoneOn :
    ¬ ∀ (c α β T δ : ℝ), 0 < c → c < 1 → 0 < β → β < α → 4 * α * β = 1 →
      2 ≤ T → 0 < δ → δ < 1 → 0 < moGDeriv c α β T (moCutoff T δ) 1 →
      AntitoneOn (moGDeriv c α β T (moCutoff T δ)) (Set.Icc 1 (moCutoff T δ)) := by
  intro hclaim
  have hy_eq : moCutoff 16 (1 / 4) = 8 := by
    rw [moCutoff_def]
    have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
    rw [h16, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hg1 : 0 < moGDeriv (2 / 3) (5 / 8) (2 / 5) 16 (moCutoff 16 (1 / 4)) 1 := by
    rw [moGDeriv_def, hy_eq, div_one]
    have harg : Real.pi * (2 / 3) * Real.log 8 / Real.log 16 = Real.pi / 2 := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      rw [h8, h16, Real.log_pow, Real.log_pow]
      push_cast
      field_simp [hlog2]
      ring
    rw [harg, Real.sinc_pi_div_two]
    have hpi : 3.14 < Real.pi := Real.pi_gt_d2
    have hfac : 0 < 2 * (2 / 3 : ℝ) / (1 * Real.log 16) := by positivity
    have hpos : 0 < (2 / 5 : ℝ) - (5 / 8) * (2 / Real.pi) := by
      have : (5 / 8 : ℝ) * (2 / Real.pi) < 2 / 5 := by
        rw [mul_div_assoc', div_lt_iff₀ Real.pi_pos]
        linarith
      linarith
    exact mul_pos hfac hpos
  have hanti := hclaim (2 / 3) (5 / 8) (2 / 5) 16 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hg1
  have hle : moGDeriv (2 / 3) (5 / 8) (2 / 5) 16 (moCutoff 16 (1 / 4)) 8 ≤
      moGDeriv (2 / 3) (5 / 8) (2 / 5) 16 (moCutoff 16 (1 / 4)) 4 :=
    hanti ⟨by norm_num, by rw [hy_eq]; norm_num⟩ ⟨by norm_num, by rw [hy_eq]⟩ (by norm_num)
  have hlt : moGDeriv (2 / 3) (5 / 8) (2 / 5) 16 (moCutoff 16 (1 / 4)) 4 <
      moGDeriv (2 / 3) (5 / 8) (2 / 5) 16 (moCutoff 16 (1 / 4)) 8 := by
    rw [moGDeriv_def, moGDeriv_def, hy_eq]
    have harg4 : Real.pi * (2 / 3) * Real.log (8 / 4) / Real.log 16 = Real.pi / 6 := by
      have h84 : (8 : ℝ) / 4 = 2 := by norm_num
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      rw [h84, h16, Real.log_pow]
      push_cast
      field_simp [hlog2]
      ring
    have harg8 : Real.pi * (2 / 3) * Real.log (8 / 8) / Real.log 16 = 0 := by simp
    have hsinc6 : Real.sinc (Real.pi / 6) = 3 / Real.pi := by
      have hne : Real.pi / 6 ≠ 0 := by positivity [Real.pi_pos]
      rw [Real.sinc_of_ne_zero hne, Real.sin_pi_div_six]
      field_simp [Real.pi_ne_zero]
      ring
    rw [harg4, harg8, hsinc6, Real.sinc_zero, mul_one]
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hnum : (1 / 3 : ℝ) * (2 / 5 - 5 / 8 * (3 / Real.pi)) < (1 / 6) * (2 / 5 - 5 / 8) := by
      have hsub : 41 / 240 < 5 / (8 * Real.pi) := by
        rw [lt_div_iff₀ (by positivity [Real.pi_pos])]
        linarith
      rw [show (1 / 3 : ℝ) * (2 / 5 - 5 / 8 * (3 / Real.pi)) = 2 / 15 - 5 / (8 * Real.pi) by ring]
      linarith
    have hdiv : ((1 / 3 : ℝ) * (2 / 5 - 5 / 8 * (3 / Real.pi))) / Real.log 16 <
        ((1 / 6) * (2 / 5 - 5 / 8)) / Real.log 16 :=
      div_lt_div_of_pos_right hnum hlog16
    have heq4 : 2 * (2 / 3 : ℝ) / (4 * Real.log 16) * (2 / 5 - 5 / 8 * (3 / Real.pi)) =
        ((1 / 3 : ℝ) * (2 / 5 - 5 / 8 * (3 / Real.pi))) / Real.log 16 := by ring
    have heq8 : 2 * (2 / 3 : ℝ) / (8 * Real.log 16) * (2 / 5 - 5 / 8) =
        ((1 / 6) * (2 / 5 - 5 / 8)) / Real.log 16 := by ring
    linarith
  linarith

/-- Right-endpoint derivative sign for `β < α`: when `0 < c`, `β < α`, `1 < T`, and `δ ≤ 1`,
`moGDeriv c α β T (moCutoff T δ) (moCutoff T δ) < 0`. -/
theorem moGDeriv_at_right_neg {c α β T δ : ℝ} (hc : 0 < c) (hβα : β < α) (hT : 1 < T)
    (hδ1 : δ ≤ 1) :
    moGDeriv c α β T (moCutoff T δ) (moCutoff T δ) < 0 := by
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le (one_le_moCutoff hT.le hδ1)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [moGDeriv_def, div_self hy0.ne', Real.log_one, mul_zero, zero_div, Real.sinc_zero, mul_one]
  exact mul_neg_of_pos_of_neg (div_pos (by positivity) (mul_pos hy0 hlogT)) (by linarith)

/-- Global maximum of `moG` at a critical point: because `w ↦ w * moGDeriv` is strictly antitone
on `[1, y]`, any critical point `w₀ ∈ [1, y]` is unique and maximizes `moG` globally over
`[1, y]`. -/
theorem moG_le_at_critical_point {c α β T δ w₀ w : ℝ} (hc : 0 < c) (hα : 0 < α) (hT : 1 < T)
    (hδ1 : δ ≤ 1) (hcδ : c * (1 - δ) ≤ 1) (hw₀ : w₀ ∈ Set.Icc 1 (moCutoff T δ))
    (hcrit : moGDeriv c α β T (moCutoff T δ) w₀ = 0) (hw : w ∈ Set.Icc 1 (moCutoff T δ)) :
    moG c α β T (moCutoff T δ) w ≤ moG c α β T (moCutoff T δ) w₀ := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le hy1
  have hanti := strictAntiOn_mul_moGDeriv hc hα hT hδ1 hcδ (β := β)
  have hprod0 : w₀ * moGDeriv c α β T (moCutoff T δ) w₀ = 0 := by rw [hcrit, mul_zero]
  rcases le_total w w₀ with hle | hge
  · have hmono : MonotoneOn (moG c α β T (moCutoff T δ)) (Set.Icc 1 w₀) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 1 w₀)
        ((continuousOn_moG c α β T hy0).mono fun _ hx ↦
          Set.mem_Ioi.mpr (zero_lt_one.trans_le hx.1))
        (fun t ht ↦ (hasDerivAt_moG c α β hT hy0
          (zero_lt_one.trans_le (interior_subset ht).1)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht_mem := interior_subset ht
          have ht0 : 0 < t := zero_lt_one.trans_le ht_mem.1
          rw [(hasDerivAt_moG c α β hT hy0 ht0).deriv]
          rcases eq_or_lt_of_le ht_mem.2 with rfl | ht_lt
          · exact hcrit.ge
          · have hlt := hanti ⟨ht_mem.1, ht_mem.2.trans hw₀.2⟩ hw₀ ht_lt
            have hpos : 0 < t * moGDeriv c α β T (moCutoff T δ) t := by linarith
            exact ((mul_pos_iff_of_pos_left ht0).mp hpos).le
    exact hmono ⟨hw.1, hle⟩ ⟨hw₀.1, le_rfl⟩ hle
  · have hdec : AntitoneOn (moG c α β T (moCutoff T δ)) (Set.Icc w₀ (moCutoff T δ)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc w₀ (moCutoff T δ))
        ((continuousOn_moG c α β T hy0).mono fun _ hx ↦
          Set.mem_Ioi.mpr (zero_lt_one.trans_le (hw₀.1.trans hx.1)))
        (fun t ht ↦ by
          have hd := hasDerivAt_moG c α β hT hy0
            (zero_lt_one.trans_le (hw₀.1.trans (interior_subset ht).1))
          exact hd.differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          have ht_mem := interior_subset ht
          have ht1 : 1 ≤ t := hw₀.1.trans ht_mem.1
          have ht0 : 0 < t := zero_lt_one.trans_le ht1
          rw [(hasDerivAt_moG c α β hT hy0 ht0).deriv]
          rcases eq_or_lt_of_le ht_mem.1 with rfl | ht_gt
          · exact hcrit.le
          · have hlt := hanti hw₀ ⟨ht1, ht_mem.2⟩ ht_gt
            have hneg : t * moGDeriv c α β T (moCutoff T δ) t < 0 := by linarith
            exact (mul_neg_iff.mp hneg).elim (fun h ↦ h.2.le) (fun h ↦ absurd ht0 h.1.not_gt)
    exact hdec ⟨le_rfl, hw₀.2⟩ ⟨hge, hw.2⟩ hge

/-- Critical-point sinc characterization: for `0 < c`, `0 < α`, `1 < T`, and `0 < w₀`,
`moGDeriv c α β T y w₀ = 0` iff `Real.sinc (π c log(y / w₀) / log T) = β / α`. -/
theorem criticalPoint_sinc_iff {c α β T y w₀ : ℝ} (hc : 0 < c) (hα : 0 < α) (hT : 1 < T)
    (hw₀ : 0 < w₀) :
    moGDeriv c α β T y w₀ = 0 ↔
      Real.sinc (Real.pi * c * Real.log (y / w₀) / Real.log T) = β / α := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hfac : 2 * c / (w₀ * Real.log T) ≠ 0 := (div_pos (by positivity) (mul_pos hw₀ hlogT)).ne'
  rw [moGDeriv_def, mul_eq_zero, or_iff_right hfac, sub_eq_zero]
  exact ⟨fun h ↦ (eq_div_iff hα.ne').mpr (by linarith), fun h ↦ by
    have := (eq_div_iff hα.ne').mp h; linarith⟩

/-- Critical-exponent sinc characterization: if `4 * α * β = 1` (`0 < α`) and
`w₀ = moCutoff T δ / T ^ φ₀`, then
`moGDeriv c α β T (moCutoff T δ) w₀ = 0 ↔ sinc (π c φ₀) = 4 β^2`. -/
theorem criticalExponent_sinc_iff {c α β T δ φ₀ : ℝ} (hc : 0 < c) (hα : 0 < α)
    (h4 : 4 * α * β = 1) (hT : 1 < T) :
    moGDeriv c α β T (moCutoff T δ) (moCutoff T δ / T ^ φ₀) = 0 ↔
      Real.sinc (Real.pi * c * φ₀) = 4 * β ^ 2 := by
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hy0 : 0 < moCutoff T δ := Real.rpow_pos_of_pos hT0 _
  have hpow0 : 0 < T ^ φ₀ := Real.rpow_pos_of_pos hT0 _
  have hw0 : 0 < moCutoff T δ / T ^ φ₀ := div_pos hy0 hpow0
  have hdiv : moCutoff T δ / (moCutoff T δ / T ^ φ₀) = T ^ φ₀ := by field_simp [hy0.ne', hpow0.ne']
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have harg : Real.pi * c * Real.log (moCutoff T δ / (moCutoff T δ / T ^ φ₀)) / Real.log T =
      Real.pi * c * φ₀ := by
    rw [hdiv, Real.log_rpow hT0]
    field_simp [hlogT]
  have hbal : β / α = 4 * β ^ 2 := by
    have hα_eq : α = 1 / (4 * β) := by
      have hβ0 : β ≠ 0 := fun h ↦ by simp [h] at h4
      field_simp [hβ0]
      linarith
    rw [hα_eq]
    field_simp
  rw [criticalPoint_sinc_iff hc hα hT hw0, harg, hbal]

/-- Existence and uniqueness of the critical exponent `φ₀ ∈ (0, 1 - δ)` solving
`Real.sinc (Real.pi * c * φ₀) = β / α` under `0 < c ≤ 1`, `0 < α`, `β < α`, `0 ≤ δ < 1`, and
`Real.sinc (Real.pi * c * (1 - δ)) < β / α`. -/
theorem existsUnique_criticalExponent {c α β δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hα : 0 < α)
    (hβα : β < α) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hleft : Real.sinc (Real.pi * c * (1 - δ)) < β / α) :
    ∃! φ₀, φ₀ ∈ Set.Ioo 0 (1 - δ) ∧ Real.sinc (Real.pi * c * φ₀) = β / α := by
  have hcont : Continuous fun φ : ℝ ↦ Real.sinc (Real.pi * c * φ) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  have hmem :
      β / α ∈ Set.Icc (Real.sinc (Real.pi * c * (1 - δ))) (Real.sinc (Real.pi * c * 0)) := by
    rw [mul_zero, Real.sinc_zero]
    exact ⟨hleft.le, ((div_lt_one hα).mpr hβα).le⟩
  obtain ⟨φ₀, hφ₀_cc, hφ₀_eq⟩ :=
    intermediate_value_Icc' (sub_nonneg.mpr hδ1.le) hcont.continuousOn hmem
  have hφ₀_ne0 : φ₀ ≠ 0 := by
    rintro rfl
    simp only [mul_zero, Real.sinc_zero] at hφ₀_eq
    linarith [(div_lt_one hα).mpr hβα]
  have hφ₀_ne1 : φ₀ ≠ 1 - δ := by
    rintro rfl
    linarith
  have hφ₀_oo : φ₀ ∈ Set.Ioo 0 (1 - δ) :=
    ⟨lt_of_le_of_ne hφ₀_cc.1 (Ne.symm hφ₀_ne0), lt_of_le_of_ne hφ₀_cc.2 hφ₀_ne1⟩
  refine ⟨φ₀, ⟨hφ₀_oo, hφ₀_eq⟩, fun φ ⟨hφ_oo, hφ_eq⟩ ↦ ?_⟩
  have harg : Real.sinc (Real.pi * c * φ) = Real.sinc (Real.pi * c * φ₀) := by linarith
  have hinj := Real.strictAntiOn_sinc_Icc.injOn
  have hm_mem : ∀ u ∈ Set.Ioo 0 (1 - δ), Real.pi * c * u ∈ Set.Icc 0 Real.pi := fun u hu ↦ by
    refine ⟨mul_nonneg (mul_nonneg Real.pi_pos.le hc0.le) hu.1.le, ?_⟩
    have hu1 : u ≤ 1 := by linarith [hu.2]
    calc Real.pi * c * u = Real.pi * (c * u) := mul_assoc _ _ _
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left hu.1.le hc1).trans hu1) Real.pi_pos.le
      _ = Real.pi := mul_one _
  have heq := hinj (hm_mem φ hφ_oo) (hm_mem φ₀ hφ₀_oo) harg
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hc0.ne') heq

/-- Existence and uniqueness of the critical point `w₀ ∈ (1, moCutoff T δ)` under `0 < c ≤ 1`,
`0 < α`, `β < α`, `1 < T`, `0 ≤ δ < 1`, and `0 < moGDeriv c α β T (moCutoff T δ) 1`. -/
theorem existsUnique_moG_critical_point {c α β T δ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hα : 0 < α) (hβα : β < α) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ < 1)
    (hleft : 0 < moGDeriv c α β T (moCutoff T δ) 1) :
    ∃! w₀, w₀ ∈ Set.Ioo 1 (moCutoff T δ) ∧ moGDeriv c α β T (moCutoff T δ) w₀ = 0 := by
  have hy1 : 1 < moCutoff T δ := one_lt_moCutoff hT hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans hy1
  have hcδ : c * (1 - δ) ≤ 1 := by
    have : 1 - δ ≤ 1 := by linarith
    calc c * (1 - δ) ≤ 1 * 1 := mul_le_mul hc1 this (sub_nonneg.mpr hδ1.le) zero_le_one
      _ = 1 := one_mul 1
  have hanti := strictAntiOn_mul_moGDeriv hc0 hα hT hδ1.le hcδ (β := β)
  have hcont_g : ContinuousOn (moGDeriv c α β T (moCutoff T δ)) (Set.Icc 1 (moCutoff T δ)) := by
    have hpref : ContinuousOn (fun w : ℝ ↦ 2 * c / (w * Real.log T)) (Set.Icc 1 (moCutoff T δ)) :=
      continuousOn_const.div (continuousOn_id.mul continuousOn_const) fun w hw ↦
        (mul_pos (zero_lt_one.trans_le hw.1) (Real.log_pos hT)).ne'
    have harg :
        ContinuousOn (fun w : ℝ ↦ Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T)
          (Set.Icc 1 (moCutoff T δ)) :=
      (continuousOn_log_div_arg (c := c) (T := T) hy0).mono fun _ hw ↦
        Set.mem_Ioi.mpr (zero_lt_one.trans_le hw.1)
    have hfac : ContinuousOn (fun w : ℝ ↦ β - α *
        Real.sinc (Real.pi * c * Real.log (moCutoff T δ / w) / Real.log T))
        (Set.Icc 1 (moCutoff T δ)) :=
      continuousOn_const.sub (continuousOn_const.mul (Real.continuous_sinc.comp_continuousOn harg))
    exact (hpref.mul hfac).congr fun _ _ ↦ by rw [moGDeriv_def]; rfl
  have hcont_f : ContinuousOn (fun w : ℝ ↦ w * moGDeriv c α β T (moCutoff T δ) w)
      (Set.Icc 1 (moCutoff T δ)) :=
    continuousOn_id.mul hcont_g
  have hright := moGDeriv_at_right_neg hc0 hβα hT hδ1.le
  have hmem : (0 : ℝ) ∈ Set.Icc (moCutoff T δ * moGDeriv c α β T (moCutoff T δ) (moCutoff T δ))
      (1 * moGDeriv c α β T (moCutoff T δ) 1) :=
    ⟨(mul_neg_of_pos_of_neg hy0 hright).le, by linarith⟩
  obtain ⟨w₀, hw₀_cc, hw₀_eq⟩ := intermediate_value_Icc' hy1.le hcont_f hmem
  have hw₀_pos : 0 < w₀ := zero_lt_one.trans_le hw₀_cc.1
  have hcrit : moGDeriv c α β T (moCutoff T δ) w₀ = 0 :=
    (mul_eq_zero.mp hw₀_eq).resolve_left hw₀_pos.ne'
  have hw₀_ne1 : w₀ ≠ 1 := fun h ↦ by subst h; linarith
  have hw₀_ney : w₀ ≠ moCutoff T δ := fun h ↦ by rw [h] at hcrit; linarith
  refine ⟨w₀, ⟨⟨lt_of_le_of_ne hw₀_cc.1 (Ne.symm hw₀_ne1),
    lt_of_le_of_ne hw₀_cc.2 hw₀_ney⟩, hcrit⟩, fun w ⟨hw_oo, hw_crit⟩ ↦ ?_⟩
  have hweq : w * moGDeriv c α β T (moCutoff T δ) w =
      w₀ * moGDeriv c α β T (moCutoff T δ) w₀ := by rw [hw_crit, hcrit, mul_zero, mul_zero]
  exact hanti.injOn ⟨hw_oo.1.le, hw_oo.2.le⟩ hw₀_cc hweq

/-- Critical-exponent envelope bound: at a critical exponent `φ₀ ∈ [0, 1]` satisfying
`Real.sinc (Real.pi * c * φ₀) = β / α`, `normalizedBound c α β` attains its global maximum over
`[0, 1]`, yielding `moFunctional c T δ a ≤ c + normalizedBound c α β φ₀ + O_{c, α}(1 / log T)`. -/
theorem moFunctional_le_at_criticalExponent {c α β T δ φ₀ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hα : 0 < α) (h4 : 1 ≤ 4 * α * β) (hT : 1 < T) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hφ₀ : φ₀ ∈ Set.Icc (0 : ℝ) 1) (hsinc : Real.sinc (Real.pi * c * φ₀) = β / α)
    (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a) :
    moFunctional c T δ a ≤
      c + normalizedBound c α β φ₀ +
        α * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T := by
  have hd0 : normalizedBoundDeriv c α β φ₀ = 0 := by
    rw [normalizedBoundDeriv_def, hsinc, mul_div_cancel₀ _ hα.ne', sub_self, mul_zero]
  refine moFunctional_le_add_normalizedBound hc0.le hc1 hα.le h4 hT hδ0 hδ1 a hdenom
    fun φ hφ ↦ ?_
  have htan := normalizedBound_le_tangent (β := β) hc0.le hc1 hα.le hφ₀ hφ
  rw [hd0, zero_mul, add_zero] at htan
  linarith

/-! ### 5. Section 3 Comparison with Conrey–Ghosh–Gonek (`\eqref{CGGS1bound}`–`\eqref{CGGresult}`)
-/

/-- Direct `|g|`-supremum bound for `moS1`: for all `c : ℝ`, `1 < T`, `δ ≤ 1`, and `b : ℕ → ℂ`,
$S_1 \le \frac{2|c|}{\log T} \sum_{k \le y} \frac{|b_k|^2}{k}(\log(y/k) + \log 4 + 4)$. -/
theorem moS1_le_section3 (c : ℝ) {T δ : ℝ} (hT : 1 < T) (hδ1 : δ ≤ 1) (b : ℕ → ℂ) :
    moS1 c T δ b ≤
      (2 * |c| / Real.log T) *
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4)) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [moS1_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
  have hky : (k : ℝ) ≤ moCutoff T δ :=
    (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
  have hyk1 : 1 ≤ moCutoff T δ / (k : ℝ) := (one_le_div (by linarith)).mpr hky
  have hinner :
      (∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))) ≤
        (‖b k‖ ^ 2 / (k : ℝ)) * (2 * |c| / Real.log T) *
          vonMangoldtRecipSum (moCutoff T δ / (k : ℝ)) := by
    rw [vonMangoldtRecipSum_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hlam : 0 ≤ Λ n / (n : ℝ) :=
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
    have hcoef : 0 ≤ (‖b k‖ ^ 2 / (k : ℝ)) * (Λ n / (n : ℝ)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) hlam
    calc
      (‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))
          = |gKernel c T n| * ((‖b k‖ ^ 2 / (k : ℝ)) * (Λ n / (n : ℝ))) := by ring
      _ ≤ (2 * |c| / Real.log T) * ((‖b k‖ ^ 2 / (k : ℝ)) * (Λ n / (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (abs_gKernel_le c hT n) hcoef
      _ = (‖b k‖ ^ 2 / (k : ℝ)) * (2 * |c| / Real.log T) * (Λ n / (n : ℝ)) := by ring
  have hL_ub : vonMangoldtRecipSum (moCutoff T δ / (k : ℝ)) ≤
      Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4) := by
    linarith [(abs_le.mp (abs_vonMangoldtRecipSum_sub_log_le hyk1)).2]
  have hwt_nn : 0 ≤ (‖b k‖ ^ 2 / (k : ℝ)) * (2 * |c| / Real.log T) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) (by positivity)
  calc
    ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
        (‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))
        ≤ (‖b k‖ ^ 2 / (k : ℝ)) * (2 * |c| / Real.log T) *
            vonMangoldtRecipSum (moCutoff T δ / (k : ℝ)) := hinner
    _ ≤ (‖b k‖ ^ 2 / (k : ℝ)) * (2 * |c| / Real.log T) *
          (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4)) :=
          mul_le_mul_of_nonneg_left hL_ub hwt_nn
    _ = (2 * |c| / Real.log T) *
          ((‖b k‖ ^ 2 / (k : ℝ)) * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4))) := by
          ring

/-- Weighted logarithmic majorant bound: for `0 ≤ c`, `0 ≤ α`, `1 ≤ 4 * α * β`, `1 < T`, and
`δ ≤ 1`,
$S \le \frac{2c}{\log T} \sum_{k \le y} \frac{|b_k|^2}{k}
  (\alpha \log(y/k) + \beta \log k + \alpha(\log 4 + 4))$. -/
theorem moMajorantSum_le_section3 {c α β T δ : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β)
    (hT : 1 < T) (hδ1 : δ ≤ 1) (b : ℕ → ℂ) :
    moMajorantSum c T δ b ≤
      (2 * c / Real.log T) *
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) *
            (α * Real.log (moCutoff T δ / (k : ℝ)) + β * Real.log (k : ℝ) +
              α * (Real.log 4 + 4)) := by
  have hβ_pos : 0 < β := beta_pos_of_four_mul hα h4
  have h1 := moS1_le_section3 c hT hδ1 b
  rw [abs_of_nonneg hc] at h1
  have h2 := moS2_le hc hT hδ1 b
  have hsplit := moMajorantSum_le_add hα h4 c T δ b
  have hS1 : α * moS1 c T δ b ≤
      (2 * c / Real.log T) *
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) *
            (α * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4))) := by
    calc
      α * moS1 c T δ b
          ≤ α * ((2 * c / Real.log T) *
              ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
                (‖b k‖ ^ 2 / (k : ℝ)) * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4))) :=
            mul_le_mul_of_nonneg_left h1 hα
      _ = (2 * c / Real.log T) *
            ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
              (‖b k‖ ^ 2 / (k : ℝ)) *
                (α * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4))) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hS2 : β * moS2 c T δ b ≤
      (2 * c / Real.log T) *
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * (β * Real.log (k : ℝ)) := by
    calc
      β * moS2 c T δ b
          ≤ β * ((2 * c / Real.log T) *
              ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖b k‖ ^ 2 / (k : ℝ)) * Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left h2 hβ_pos.le
      _ = (2 * c / Real.log T) *
            ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
              (‖b k‖ ^ 2 / (k : ℝ)) * (β * Real.log (k : ℝ)) := by
          rw [mul_left_comm, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    moMajorantSum c T δ b ≤ α * moS1 c T δ b + β * moS2 c T δ b := hsplit
    _ ≤ (2 * c / Real.log T) *
          (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
            (‖b k‖ ^ 2 / (k : ℝ)) *
              (α * (Real.log (moCutoff T δ / (k : ℝ)) + (Real.log 4 + 4)))) +
          (2 * c / Real.log T) *
            (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
              (‖b k‖ ^ 2 / (k : ℝ)) * (β * Real.log (k : ℝ))) := add_le_add hS1 hS2
    _ = (2 * c / Real.log T) *
          ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
            (‖b k‖ ^ 2 / (k : ℝ)) *
              (α * Real.log (moCutoff T δ / (k : ℝ)) + β * Real.log (k : ℝ) +
                α * (Real.log 4 + 4)) := by
          rw [← mul_add, ← Finset.sum_add_distrib]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Balanced logarithmic bound via `α = β = 1/2`: maximizing
$f(u) = \alpha \log(y/u) + \beta \log u \le \max(\alpha, \beta)\log y$ on `[1, y]` yields
`moFunctional c T δ a ≤ 2 * c - c * δ + c * (log 4 + 4) / log T`. -/
theorem abs_CGG_section3_bound {c T δ : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hδ1 : δ ≤ 1) (a : ℕ → ℂ)
    (hdenom : 0 < moDenominator T δ a) :
    moFunctional c T δ a ≤ 2 * c - c * δ + c * (Real.log 4 + 4) / Real.log T := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le hy1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hS := moMajorantSum_le_section3 hc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 : ℝ) ≤ 4 * (1 / 2) * (1 / 2)) hT hδ1 (moWeightSeq a)
  have hpt : ∀ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
      (1 / 2 : ℝ) * Real.log (moCutoff T δ / (k : ℝ)) + (1 / 2 : ℝ) * Real.log (k : ℝ) +
          (1 / 2 : ℝ) * (Real.log 4 + 4) =
        ((1 - δ) * Real.log T + (Real.log 4 + 4)) / 2 := fun k hk ↦ by
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
    rw [Real.log_div hy0.ne' hk0, log_moCutoff (zero_lt_one.trans hT)]
    ring
  have hS_le : moMajorantSum c T δ (moWeightSeq a) ≤
      moDenominator T δ a * (c * (1 - δ) + c * (Real.log 4 + 4) / Real.log T) := by
    calc
      moMajorantSum c T δ (moWeightSeq a)
          ≤ (2 * c / Real.log T) *
              ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
                (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) *
                  (((1 - δ) * Real.log T + (Real.log 4 + 4)) / 2) := by
            refine hS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
              (by positivity))
            rw [hpt k hk]
      _ = moDenominator T δ a * (c * (1 - δ) + c * (Real.log 4 + 4) / Real.log T) := by
            rw [← Finset.sum_mul, ← moDenominator_eq_weight]
            field_simp [hlogT.ne']
  have hdiv : moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a ≤
      c * (1 - δ) + c * (Real.log 4 + 4) / Real.log T := (div_le_iff₀ hdenom).mpr (by linarith)
  have hh := moFunctional_le_add_moMajorantSum_div c T δ a hdenom
  linarith

/-- Conrey–Ghosh–Gonek barrier via the balanced logarithmic bound: for `0 ≤ c < 1/2`,
`moFunctional c T δ a < 1` for all sufficiently large `T ≥ T₀(c) ≥ 2`, all `δ ∈ [0, 1]`, and all
sequences `a` with positive denominator. -/
theorem eq_CGG_half_via_section3 {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 1 / 2) :
    ∃ T₀ ≥ (2 : ℝ), ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ T ≥ T₀, ∀ a : ℕ → ℂ,
      0 < moDenominator T δ a → moFunctional c T δ a < 1 := by
  have hgap : 0 < 1 - 2 * c := by linarith
  have hC : 0 ≤ c * (Real.log 4 + 4) := by
    positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨max 2 (Real.exp ((c * (Real.log 4 + 4) + 1) / (1 - 2 * c))), le_max_left _ _,
    fun δ hδ T hT a hdenom ↦ ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hlogT_ge : (c * (Real.log 4 + 4) + 1) / (1 - 2 * c) ≤ Real.log T := by
    calc (c * (Real.log 4 + 4) + 1) / (1 - 2 * c)
        = Real.log (Real.exp ((c * (Real.log 4 + 4) + 1) / (1 - 2 * c))) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have herr : c * (Real.log 4 + 4) / Real.log T < 1 - 2 * c := by
    rw [div_lt_iff₀ hlogT]
    have hmul : c * (Real.log 4 + 4) + 1 ≤ (1 - 2 * c) * Real.log T :=
      ((div_le_iff₀ hgap).mp hlogT_ge).trans_eq (mul_comm _ _)
    linarith
  have hbd := abs_CGG_section3_bound hc0 hT1 hδ.2 a hdenom
  have hcδ : 0 ≤ c * δ := mul_nonneg hc0 hδ.1
  linarith

end Papers.arxiv_2201_10676

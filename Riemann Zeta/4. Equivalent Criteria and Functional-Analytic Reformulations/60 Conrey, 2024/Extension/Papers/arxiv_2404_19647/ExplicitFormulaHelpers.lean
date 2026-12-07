module

public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2404_19647.Defs
public import Papers.arxiv_2404_19647.MellinLemmas
public import Papers.arxiv_2404_19647.ZetaKernel

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import PaperLib.NumberTheory.LSeries.Classical
import PaperLib.NumberTheory.RiemannHypothesis.Littlewood
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.NumberTheory.LSeries.RiemannZeta

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Conrey, "Character Sums and the
   Riemann Hypothesis", arXiv:2404.19647, https://arxiv.org/abs/2404.19647. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Explicit Formula Helpers for `arXiv:2404.19647`

Supporting analytic, Mellin, and functional-equation infrastructure for Theorem 2 of Brian
Conrey's paper *"Character Sums and the Riemann Hypothesis"* (`arXiv:2404.19647`, compiled
lines 1–598):

- `riemannZeta_half_im_and_lt_zero`, `riemannZeta_half_ne_zero`,
  `neg_four_pi_div_three_zeta_half_pos`: `ζ(1/2)` is real and strictly negative.
- `conreyF_div_pi_eq_verticalIntegral`: vertical Mellin integral representation of `f(x) / π` on
  `0 < c < 1/2`.
- `cosDivNegOne`, `conreyZetaIntegrandStrip`, `analyticAt_conreyZetaIntegrandStrip_of_strip`:
  desingularized meromorphic integrand on `-2 < Re s < 1` analytic at `s = 0` and `s = -1`.
- `conreyZetaIntegrandStrip_neg_eq`, `verticalIntegral_conreyZetaIntegrandStrip_neg_three_halves`:
  functional-equation identity (`L310`) and `Re s = 3/2` Bochner evaluation via
  `lemma_two_bochner` at `a = 5/2`.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L94, L294: `riemannZeta_half_im_and_lt_zero`, `neg_four_pi_div_three_zeta_half_pos`.
- L290: `conreyF_div_pi_eq_verticalIntegral`.
- L292: `cosDivNegOne`, `conreyZetaIntegrandStrip`,
  `analyticAt_conreyZetaIntegrandStrip_of_strip`.
- L309–314: `conreyZetaIntegrandStrip_neg_eq`,
  `verticalIntegral_conreyZetaIntegrandStrip_neg_three_halves`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Complex Filter MeasureTheory Real Set
open scoped ComplexOrder LSeries.notation Topology

/-! ### 1. Value and sign of `riemannZeta (1 / 2)` (`L94`, `L294`) -/

/-- The Riemann zeta function at `1 / 2` is real and strictly negative. -/
theorem riemannZeta_half_im_and_lt_zero :
    (riemannZeta (1 / 2)).im = 0 ∧ (riemannZeta (1 / 2)).re < 0 := by
  have h : riemannZeta ((1 / 2 : ℝ) : ℂ) < 0 :=
    TauCeti.riemannZeta_lt_zero (σ := 1 / 2) (by norm_num) (by norm_num)
  rw [Complex.lt_def, Complex.zero_re, Complex.zero_im] at h
  push_cast at h
  exact ⟨h.2, h.1⟩

/-- The Riemann zeta function does not vanish at `1 / 2`. -/
theorem riemannZeta_half_ne_zero : riemannZeta (1 / 2) ≠ 0 := fun h ↦ by
  have hlt := riemannZeta_half_im_and_lt_zero.2
  rw [h, Complex.zero_re] at hlt
  exact lt_irrefl 0 hlt

/-- Positivity of the constant `-4π / (3 ζ(1/2))` appearing in `eqn:ineq`. -/
theorem neg_four_pi_div_three_zeta_half_pos :
    0 < -(4 * Real.pi / (3 * (riemannZeta (1 / 2)).re)) := by
  have hlt : (riemannZeta (1 / 2)).re < 0 := riemannZeta_half_im_and_lt_zero.2
  have hneg : 4 * Real.pi / (3 * (riemannZeta (1 / 2)).re) < 0 :=
    div_neg_of_pos_of_neg (by positivity) (by linarith)
  exact neg_pos.mpr hneg

/-! ### 2. Vertical integral representation of `conreyF x / π` (`L290`) -/

private lemma conreyZetaIntegrand_div_pi_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    conreyZetaIntegrand s / (Real.pi : ℂ) =
      conreyXKern s * riemannZeta (2 * s + 2) / riemannZeta (s + 1) := by
  rw [conreyZetaIntegrand_eq hs0 hs1]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

private lemma liouville_term_mul_lemma_one {x : ℝ} (hx : 0 < x) {c : ℝ}
    (n : ℕ) (t : ℝ) :
    (if n = 0 then (0 : ℂ) else
        ((liouville n : ℂ) / (n : ℂ) ^ 2) *
          (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) =
      (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
        LSeries.term ↗liouville (((c : ℂ) + (t : ℂ) * Complex.I) + 1) n *
        (x : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), LSeries.term_of_ne_zero hn]
    conv_rhs => rw [div_eq_mul_inv, ← Complex.cpow_neg]
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow : (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - s) = (n : ℂ) ^ (1 - s) * (x : ℂ) ^ (1 - s) := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le]
      simp
    have hns : (n : ℂ) ^ (-(s + 1)) = (n : ℂ) ^ (-2 : ℂ) * (n : ℂ) ^ (1 - s) := by
      rw [← Complex.cpow_add _ _ hnC]
      congr 1
      ring
    have hn2 : (n : ℂ) ^ (-2 : ℂ) = ((n : ℂ) ^ 2)⁻¹ := by
      rw [show (-2 : ℂ) = -((2 : ℕ) : ℂ) by norm_num, Complex.cpow_neg, Complex.cpow_natCast]
    rw [hpow, hns, hn2]
    ring

/-- Vertical integrability of `conreyZetaIntegrand s / π * x ^ (1 - s)` on `0 < c < 1 / 2`. -/
theorem verticalIntegrable_conreyZetaIntegrand_div_pi {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2)
    (hx : 0 < x) :
    Complex.VerticalIntegrable
      (fun s ↦ conreyZetaIntegrand s / (Real.pi : ℂ) * (x : ℂ) ^ (1 - s)) c := by
  have hk := verticalIntegrable_conreyXKern hc0 hc1
  have h1c : 1 < (c + 1 : ℝ) := by linarith
  have hs_ne0 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun t h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  have hs_ne1 : ∀ t : ℝ, (c : ℂ) + (t : ℂ) * Complex.I ≠ 1 := fun t h ↦ by
    have hre := congrArg Complex.re h
    simp at hre
    linarith
  obtain ⟨C₁, _, hinv⟩ :=
    RiemannZeta.exists_norm_inv_riemannZeta_vertical_le_of_one_lt (σ := c + 1) h1c
  have hcont : Continuous (fun t : ℝ ↦
      conreyZetaIntegrand ((c : ℂ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) *
        (x : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have han : AnalyticAt ℂ conreyZetaIntegrand s := by
      refine analyticAt_conreyZetaIntegrand (by simp [s]; linarith) ?_ ?_
      · intro h
        have hre := congrArg Complex.re h
        simp [s] at hre
        linarith
      · intro h
        rw [RiemannZeta.riemannZeta₁_eq_zero_iff (fun h1 ↦ by
          have hre := congrArg Complex.re h1
          simp [s] at hre
          linarith)] at h
        exact riemannZeta_ne_zero_of_one_lt_re (by simp [s]; linarith) h
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) s :=
      (differentiableAt_const (x : ℂ)).cpow (differentiableAt_const 1 |>.sub differentiableAt_id)
        (Or.inl (by simp [hx]))
    have hline : Continuous (fun u : ℝ ↦ (c : ℂ) + (u : ℂ) * Complex.I) := by continuity
    exact ContinuousAt.comp
      (g := fun z : ℂ ↦ conreyZetaIntegrand z / (Real.pi : ℂ) * (x : ℂ) ^ (1 - z))
      ((han.continuousAt.div_const _).mul hpow.continuousAt) hline.continuousAt
  have hζ2_bd : ∀ t : ℝ, ‖riemannZeta (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2)‖ ≤
      (riemannZeta (2 * c + 2 : ℝ)).re := fun t ↦ by
    have hre_gt : 1 < (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2).re := by simp; linarith
    have hser := LSeries_one_eq_riemannZeta hre_gt
    have hsum := LSeriesSummable_one_iff.mpr hre_gt
    calc ‖riemannZeta (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2)‖
        = ‖∑' n : ℕ, LSeries.term 1 (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2) n‖ := by
          rw [← hser, LSeries]
      _ ≤ ∑' n : ℕ, ‖LSeries.term 1 (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2) n‖ :=
          norm_tsum_le_tsum_norm hsum.norm
      _ = ∑' n : ℕ, (LSeries.term 1 ((2 * c + 2 : ℝ) : ℂ) n).re := by
          refine tsum_congr fun n ↦ ?_
          rcases eq_or_ne n 0 with rfl | hn
          · simp
          · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, Pi.one_apply, one_div,
              norm_inv, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
              show (2 * ((c : ℂ) + (t : ℂ) * Complex.I) + 2).re = 2 * c + 2 by simp,
              ← Complex.ofReal_natCast,
              ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div]
      _ = (riemannZeta (2 * c + 2 : ℝ)).re := by
          have hre_gt' : 1 < ((2 * c + 2 : ℝ) : ℂ).re := by simp; linarith
          have hsum' := LSeriesSummable_one_iff.mpr hre_gt'
          rw [← LSeries_one_eq_riemannZeta hre_gt', LSeries, Complex.re_tsum hsum']
  let M : ℝ := (riemannZeta (2 * c + 2 : ℝ)).re * C₁ * x ^ (1 - c)
  refine (hk.norm.const_mul M).mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
  dsimp only
  rw [conreyZetaIntegrand_div_pi_eq (hs_ne0 t) (hs_ne1 t), norm_mul, norm_div, norm_mul]
  have h1 : ‖riemannZeta (2 * s + 2)‖ ≤ (riemannZeta (2 * c + 2 : ℝ)).re := hζ2_bd t
  have hζ2_nn : 0 ≤ (riemannZeta (2 * c + 2 : ℝ)).re := (norm_nonneg _).trans (hζ2_bd 0)
  have h2 : ‖riemannZeta (s + 1)‖⁻¹ ≤ C₁ := by
    have hinv_eq := hinv t
    rw [norm_inv] at hinv_eq
    simpa [s, add_comm, add_left_comm, add_assoc] using hinv_eq
  have hpow : ‖(x : ℂ) ^ (1 - s)‖ = x ^ (1 - c) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]
    simp [s]
  rw [hpow, div_eq_mul_inv]
  have hM : ‖conreyXKern s‖ * ‖riemannZeta (2 * s + 2)‖ * ‖riemannZeta (s + 1)‖⁻¹ * x ^ (1 - c) ≤
      ‖conreyXKern s‖ * (riemannZeta (2 * c + 2 : ℝ)).re * C₁ * x ^ (1 - c) := by
    gcongr
  exact hM.trans_eq (by dsimp [M]; ring)

/-- Vertical Mellin integral representation of `conreyF x / π` (`L290`) for `0 < c < 1 / 2` and
`x > 0`. -/
theorem conreyF_div_pi_eq_verticalIntegral {c x : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) (hx : 0 < x) :
    ((conreyF x / Real.pi : ℝ) : ℂ) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (conreyZetaIntegrand ((c : ℂ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) *
          (x : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := by
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0 else
      ((liouville n : ℂ) / (n : ℂ) ^ 2) *
        (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
          (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have h1 := (lemma_one_bochner hc0 hc1 (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
        hx)).1
      have h1' : Integrable (fun t : ℝ ↦
          (conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
          volume := h1.mul_const Complex.I
      have hF_eq : F n = fun t : ℝ ↦ ((liouville n : ℂ) / (n : ℂ) ^ 2) *
          ((conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
            (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
        ext t; simp [F, hn, mul_assoc]
      rw [hF_eq]
      exact h1'.const_mul _
  have hkern_int := verticalIntegrable_conreyXKern hc0 hc1
  have hnorm_bound : ∀ n : ℕ, ∫ t : ℝ, ‖F n t‖ ≤
      ((n : ℝ) ^ (-(1 + c)) * x ^ (1 - c)) *
        ∫ t : ℝ, ‖conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I)‖ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, ↓reduceIte, norm_zero, integral_zero]; positivity
    · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hnorm_eq : ∀ t : ℝ, ‖F n t‖ =
          ((n : ℝ) ^ (-(1 + c)) * x ^ (1 - c)) *
            ‖conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I)‖ := fun t ↦ by
        simp only [F, ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), norm_mul, norm_div,
          Complex.norm_I, mul_one, norm_pow, Complex.norm_natCast]
        have hlam : ‖(liouville n : ℂ)‖ = 1 := by
          rw [liouville_apply hn]; simp
        have hpow : ‖(((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))‖ =
            (n : ℝ) ^ (1 - c) * x ^ (1 - c) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hn0 hx), Real.mul_rpow hn0.le hx.le]
          simp
        rw [hlam, one_div, hpow]
        have hn_eq : (n : ℝ) ^ (-2 : ℝ) * (n : ℝ) ^ (1 - c) = (n : ℝ) ^ (-(1 + c)) := by
          rw [← Real.rpow_add hn0]; congr 1; ring
        rw [show ((n : ℝ) ^ 2)⁻¹ = (n : ℝ) ^ (-2 : ℝ) by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn0.le, Real.rpow_natCast]]
        linear_combination (x ^ (1 - c) * ‖conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I)‖) * hn_eq
      simp_rw [hnorm_eq, integral_const_mul]
      exact le_rfl
  have hsum_int : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hpow_sum : Summable fun n : ℕ ↦ (n : ℝ) ^ (-(1 + c)) :=
      Real.summable_nat_rpow.mpr (by linarith)
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      hnorm_bound ?_
    exact (hpow_sum.mul_right (x ^ (1 - c))).mul_right _
  have htsum_eq : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    integral_tsum_of_summable_integral_norm hF_int hsum_int
  have hpointwise : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      (conreyZetaIntegrand ((c : ℂ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) *
        (x : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := fun t ↦ by
    set s : ℂ := (c : ℂ) + (t : ℂ) * Complex.I
    have hs0 : s ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [s] at hre; linarith
    have hs1 : s ≠ 1 := fun h ↦ by have hre := congrArg Complex.re h; simp [s] at hre; linarith
    have hs_re : 1 < (s + 1).re := by simp [s]; linarith
    have hL := ArithmeticFunction.LSeries_liouville hs_re
    have h2s : 2 * (s + 1) = 2 * s + 2 := by ring
    have hF_eq : ∀ n : ℕ, F n t =
        (conreyXKern s * (x : ℂ) ^ (1 - s) * Complex.I) * LSeries.term ↗liouville (s + 1) n :=
      fun n ↦ by dsimp only [F, s]; rw [liouville_term_mul_lemma_one hx n t]; ring
    simp_rw [hF_eq, tsum_mul_left]
    rw [show (∑' n : ℕ, LSeries.term ↗liouville (s + 1) n) = LSeries ↗liouville (s + 1) from rfl,
      hL, h2s, conreyZetaIntegrand_div_pi_eq hs0 hs1]
    ring
  have hleft_sum : ∑' n : ℕ, ((2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, F n t) =
      ((conreyF x / Real.pi : ℝ) : ℂ) := by
    have hterm_val : ∀ n : ℕ, (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, F n t =
        ((conreyFTerm x n / Real.pi : ℝ) : ℂ) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F]
      · have hb := (lemma_one_bochner hc0 hc1
          (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx)).2
        have hF_eq : F n = fun t : ℝ ↦ ((liouville n : ℂ) / (n : ℂ) ^ 2) *
            ((conreyXKern ((c : ℂ) + (t : ℂ) * Complex.I) *
              (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((c : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
          ext t; simp [F, hn, mul_assoc]
        have hsin_ring : Real.sin (2 * Real.pi * (n : ℝ) * x) =
            Real.sin (2 * Real.pi * ((n : ℝ) * x)) := by
          congr 1; ring
        rw [hF_eq, integral_const_mul, mul_left_comm, hb, conreyFTerm_apply hn, hsin_ring]
        push_cast
        ring
    simp_rw [hterm_val]
    have hsum_F := hasSum_conreyF x
    have hsum_div : HasSum (fun n : ℕ ↦ ((conreyFTerm x n / Real.pi : ℝ) : ℂ))
        ((conreyF x / Real.pi : ℝ) : ℂ) := by
      have hreal : HasSum (fun n : ℕ ↦ conreyFTerm x n / Real.pi) (conreyF x / Real.pi) :=
        hsum_F.div_const Real.pi
      exact Complex.hasSum_ofReal.mpr hreal
    exact hsum_div.tsum_eq
  rw [← hleft_sum, tsum_mul_left, htsum_eq]
  simp_rw [hpointwise]

/-! ### 3. Desingularized strip integrand `conreyZetaIntegrandStrip` (`L292`) -/

/-- Removable-singularity cosine kernel `cos(π s / 2) / (s + 1)` (`π / 2` at `s = -1`). -/
noncomputable def cosDivNegOne (s : ℂ) : ℂ :=
  dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) (-1) s

/-- Definitional formula for `cosDivNegOne`. -/
theorem cosDivNegOne_def :
    cosDivNegOne = fun s ↦ dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) (-1) s := by
  rfl

/-- Away from `s = -1`, `cosDivNegOne s = cos(π s / 2) / (s + 1)`. -/
theorem cosDivNegOne_eq_div {s : ℂ} (hs : s ≠ -1) :
    cosDivNegOne s = Complex.cos ((Real.pi : ℂ) * s / 2) / (s + 1) := by
  rw [cosDivNegOne, dslope_of_ne _ hs, slope_def_field,
    show (Real.pi : ℂ) * (-1) / 2 = -((Real.pi : ℂ) / 2) by ring,
    Complex.cos_neg, Complex.cos_pi_div_two, sub_zero, sub_neg_eq_add]

/-- At `s = -1`, `cosDivNegOne (-1) = π / 2`. -/
@[simp]
theorem cosDivNegOne_neg_one : cosDivNegOne (-1) = (Real.pi : ℂ) / 2 := by
  rw [cosDivNegOne, dslope_same]
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2))
      (-Complex.sin ((Real.pi : ℂ) * (-1) / 2) * ((Real.pi : ℂ) / 2)) (-1) := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) (-1) := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (-1 : ℂ)).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
    exact hlin.ccos
  rw [hd.deriv, show (Real.pi : ℂ) * (-1) / 2 = -((Real.pi : ℂ) / 2) by ring,
    Complex.sin_neg, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_pi_div_two]
  push_cast
  ring

/-- `cosDivNegOne` is entire. -/
theorem analyticAt_cosDivNegOne (s : ℂ) : AnalyticAt ℂ cosDivNegOne s := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) :=
      fun z ↦ (((differentiableAt_const (Real.pi : ℂ)).mul differentiableAt_id).div_const 2).ccos
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  exact han.dslope (-1)

/-- Desingularized strip integrand for `conreyXKern s * ζ(2s + 2) / ζ(s + 1)` on
`-2 < Re s < 1`: using `Γ(s + 2)`, `cosDivNegOne s`, and `riemannZeta₁ (s + 1)` cancels both
`s = 0` and `s = -1` so the integrand is holomorphic everywhere on `-2 < Re s < 1` except at
`s = -1/2` and `s = ρ - 1` (`ζ(ρ) = 0`). -/
noncomputable def conreyZetaIntegrandStrip (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 2) *
    cosDivNegOne s * riemannZeta (2 * s + 2) /
    ((1 - s) * riemannZeta₁ (s + 1))

/-- Definitional formula for `conreyZetaIntegrandStrip`. -/
theorem conreyZetaIntegrandStrip_def :
    conreyZetaIntegrandStrip = fun s ↦
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 2) *
        cosDivNegOne s * riemannZeta (2 * s + 2) /
        ((1 - s) * riemannZeta₁ (s + 1)) := by
  rfl

/-- Away from `{0, -1, 1}`, `conreyZetaIntegrandStrip s` equals
`conreyXKern s * ζ(2s + 2) / ζ(s + 1)`. -/
theorem conreyZetaIntegrandStrip_eq {s : ℂ} (hs0 : s ≠ 0) (hs_neg1 : s ≠ -1) (hs1 : s ≠ 1) :
    conreyZetaIntegrandStrip s =
      conreyXKern s * riemannZeta (2 * s + 2) / riemannZeta (s + 1) := by
  have hs1' : s + 1 ≠ 0 := fun h ↦ hs_neg1 (by linear_combination h)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  have hG : Complex.Gamma (s + 2) = (s + 1) * (s * Complex.Gamma s) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1',
      Complex.Gamma_add_one s hs0]
  have hz : riemannZeta₁ (s + 1) = s * riemannZeta (s + 1) := by
    have h := riemannZeta_eq_inv_sub_mul (s := s + 1) (fun h1 ↦ hs0 (add_eq_right.mp h1))
    rw [add_sub_cancel_right] at h
    rw [h, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  rw [conreyZetaIntegrandStrip, cosDivNegOne_eq_div hs_neg1, hG, hz, conreyXKern_eq_div hs1,
    conreyX_one_sub]
  by_cases hζ : riemannZeta (s + 1) = 0
  · simp [hζ]
  · field_simp [hs0, hs1', h1s, hζ]

/-- On `Re s > -1` away from `s = 1`, `conreyZetaIntegrandStrip s = conreyZetaIntegrand s / π`
(including at `s = 0`). -/
theorem conreyZetaIntegrandStrip_eq_conreyZetaIntegrand_div_pi {s : ℂ} (hs_re : -1 < s.re)
    (hs1 : s ≠ 1) :
    conreyZetaIntegrandStrip s = conreyZetaIntegrand s / (Real.pi : ℂ) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [conreyZetaIntegrandStrip_def, conreyZetaIntegrand_def]
    dsimp only
    rw [cosDivNegOne_eq_div (by norm_num), cosDivOneSub_eq_div (by norm_num)]
    simp only [neg_zero, Complex.cpow_zero, zero_add, Complex.Gamma_one,
      mul_zero, zero_div, Complex.cos_zero, sub_zero, riemannZeta₁_one]
    rw [show (2 : ℂ) = 1 + 1 by norm_num, Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one,
      mul_one]
    field_simp [hpi]
  · have hs_neg1 : s ≠ -1 := fun h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
      linarith
    rw [conreyZetaIntegrandStrip_eq hs0 hs_neg1 hs1, conreyZetaIntegrand_div_pi_eq hs0 hs1]

/-- Analyticity of `conreyZetaIntegrandStrip` at every point in `-2 < Re s` away from `s = 1`,
`s = -1/2`, and zeros of `riemannZeta₁ (s + 1)`. -/
theorem analyticAt_conreyZetaIntegrandStrip {s : ℂ} (hs_re : -2 < s.re) (hs1 : s ≠ 1)
    (hs_half : s ≠ -(1 / 2 : ℂ)) (hs_zeta : riemannZeta₁ (s + 1) ≠ 0) :
    AnalyticAt ℂ conreyZetaIntegrandStrip s := by
  have hs_ne : s + 1 / 2 ≠ 0 := fun h ↦ hs_half (by linear_combination h)
  let r : ℝ := min ((s.re + 2) / 2) (‖s + 1 / 2‖ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (div_pos (norm_pos_iff.mpr hs_ne) zero_lt_two)
  let U : Set ℂ := Metric.ball s r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs_mem : s ∈ U := Metric.mem_ball_self hr_pos
  have hpi_pow : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) := fun z ↦
      (differentiableAt_const (2 : ℂ)).mul
        ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow differentiableAt_id.neg
          (Or.inl (by simp [Real.pi_pos])))
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 2)) s := by
    have hGdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 2)) U := by
      intro z hz
      have hz_re : -2 < z.re := by
        have hd : ‖z - s‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hr1 : r ≤ (s.re + 2) / 2 := min_le_left _ _
        have hre := (Complex.abs_re_le_norm (z - s)).trans_lt (hd.trans_le hr1)
        rw [sub_re, abs_lt] at hre
        linarith
      have hne : ∀ m : ℕ, z + 2 ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [add_re, re_ofNat, neg_re, natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact ((Complex.differentiableAt_Gamma (z + 2) hne).comp z
        (differentiableAt_id.add_const 2)).differentiableWithinAt
    exact (hGdiff.analyticOnNhd hU_open) s hs_mem
  have hz2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2)) s := by
    have hzdiff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2)) U := by
      intro z hz
      have hz_ne : 2 * z + 2 ≠ 1 := by
        intro heq
        have hzh : z = -(1 / 2 : ℂ) := by linear_combination heq / 2
        have hd : ‖z - s‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hr2 : r ≤ ‖s + 1 / 2‖ / 2 := min_le_right _ _
        have hnorm : ‖z - s‖ = ‖s + 1 / 2‖ := by
          rw [hzh, show -(1 / 2 : ℂ) - s = -(s + 1 / 2) by ring, norm_neg]
        linarith [norm_nonneg (s + 1 / 2)]
      exact ((differentiableAt_riemannZeta hz_ne).comp z
        (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).add_const
          2)).differentiableWithinAt
    exact (hzdiff.analyticOnNhd hU_open) s hs_mem
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦
      2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma (z + 2) *
        cosDivNegOne z * riemannZeta (2 * z + 2)) s :=
    (((hpi_pow.mul hG).mul (analyticAt_cosDivNegOne s)).mul hz2)
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) * riemannZeta₁ (z + 1)) s :=
    (analyticAt_const.sub analyticAt_id).mul
      (((differentiable_riemannZeta₁.comp
        (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd isOpen_univ) s
        (Set.mem_univ s))
  have hden_ne : (1 - s) * riemannZeta₁ (s + 1) ≠ 0 :=
    mul_ne_zero (sub_ne_zero.mpr hs1.symm) hs_zeta
  exact hnum.div hden hden_ne

/-- On the open strip `-2 < Re s < 1`, `conreyZetaIntegrandStrip` is analytic at `s` whenever
`s ≠ -1/2` and `riemannZeta (s + 1) ≠ 0` (including at `s = 0` and `s = -1`). -/
theorem analyticAt_conreyZetaIntegrandStrip_of_strip {s : ℂ} (hlo : -2 < s.re) (hhi : s.re < 1)
    (hs_half : s ≠ -(1 / 2 : ℂ)) (hs_zeta : riemannZeta (s + 1) ≠ 0) :
    AnalyticAt ℂ conreyZetaIntegrandStrip s := by
  have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hhi; norm_num at hhi
  refine analyticAt_conreyZetaIntegrandStrip hlo hs1 hs_half ?_
  by_cases hs0 : s = 0
  · subst hs0; norm_num
  · intro h
    rw [RiemannZeta.riemannZeta₁_eq_zero_iff (fun h1 ↦ hs0 (add_eq_right.mp h1))] at h
    exact hs_zeta h

/-! ### 4. Functional-equation simplification (`L310`) and `Re s = 3/2` Mellin evaluation
(`L312–314`) -/

/-- Functional-equation simplification (`L310`) on `Re s > 1`, `s ∉ ℤ`:
`conreyZetaIntegrandStrip (-s) * x^(1+s)` expressed via `Γ(s - 1/2)/Γ(s + 2)` and `ζ(2s-1)/ζ(s)`. -/
theorem conreyZetaIntegrandStrip_neg_eq {s : ℂ} (hs : 1 < s.re) (hs_int : ∀ k : ℤ, s ≠ k)
    {x : ℝ} :
    conreyZetaIntegrandStrip (-s) * (x : ℂ) ^ (1 - (-s)) =
      -(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
        (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
        (riemannZeta (2 * s - 1) / riemannZeta s) * (x : ℂ) ^ (1 + s) := by
  have hs0 : -s ≠ 0 := fun h ↦ hs_int 0 (by linear_combination -h)
  have hs_neg1 : -s ≠ -1 := fun h ↦ hs_int 1 (by linear_combination -h)
  have hs1 : -s ≠ 1 := fun h ↦ hs_int (-1) (by linear_combination -h)
  have h1s_ne : 1 + s ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hs_neg_nat : ∀ n : ℕ, s ≠ -n := fun n h ↦ hs_int (-n) (by simpa using h)
  have hs_ne1 : s ≠ 1 := fun h ↦ hs_int 1 (by simpa using h)
  have hw_neg_nat : ∀ n : ℕ, 2 * s - 1 ≠ -n := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re, neg_re,
      natCast_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hw_ne1 : 2 * s - 1 ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre; linarith
  have hζ_s_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    apply hs_int k
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (by linear_combination hk)
  have hcos_ne : Complex.cos ((Real.pi : ℂ) * s / 2) ≠ 0 := by
    intro hcos
    apply hsin_ne
    have h2 := Complex.sin_two_mul ((Real.pi : ℂ) * s / 2)
    rw [show 2 * ((Real.pi : ℂ) * s / 2) = (Real.pi : ℂ) * s by ring] at h2
    rw [h2, hcos, mul_zero]
  have hGs_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by linarith)
  have hG1s_ne : Complex.Gamma (1 + s) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have h2pis_ne : (2 * (Real.pi : ℂ)) ^ (-s) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl h2pi_ne)
  have h2_pow_ne : (2 : ℂ) ^ (2 * s) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl h2_ne)
  have hsqrt_pi_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hfe1 := riemannZeta_one_sub hs_neg_nat hs_ne1
  have hfe2 := riemannZeta_one_sub hw_neg_nat hw_ne1
  rw [show 1 - (2 * s - 1) = 2 - 2 * s by ring] at hfe2
  have hcos2 : Complex.cos ((Real.pi : ℂ) * (2 * s - 1) / 2) =
      Complex.sin ((Real.pi : ℂ) * s) := by
    rw [show (Real.pi : ℂ) * (2 * s - 1) / 2 = -((Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s) by ring,
      Complex.cos_neg, Complex.cos_pi_div_two_sub]
  rw [hcos2] at hfe2
  have hcos_neg : Complex.cos ((Real.pi : ℂ) * (-s) / 2) =
      Complex.cos ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (-s) / 2 = -((Real.pi : ℂ) * s / 2) by ring, Complex.cos_neg]
  have hrefl : Complex.Gamma (-s) * Complex.sin ((Real.pi : ℂ) * s) =
      -(Real.pi : ℂ) / Complex.Gamma (1 + s) := by
    have hr := Complex.Gamma_mul_Gamma_one_sub (-s)
    rw [sub_neg_eq_add, show (Real.pi : ℂ) * (-s) = -((Real.pi : ℂ) * s) by ring,
      Complex.sin_neg, div_neg] at hr
    have hmul := congrArg (· * Complex.sin ((Real.pi : ℂ) * s)) hr
    rw [neg_mul, div_mul_cancel₀ _ hsin_ne] at hmul
    rw [eq_div_iff hG1s_ne]
    linear_combination hmul
  have hdup : Complex.Gamma (2 * s - 1) =
      Complex.Gamma (s - 1 / 2) * Complex.Gamma s /
        ((2 : ℂ) ^ (2 - 2 * s) * (Real.sqrt Real.pi : ℂ)) := by
    have hd := Complex.Gamma_mul_Gamma_add_half (s - 1 / 2)
    rw [show s - 1 / 2 + 1 / 2 = s by ring, show 2 * (s - 1 / 2) = 2 * s - 1 by ring,
      show 1 - (2 * s - 1) = 2 - 2 * s by ring] at hd
    rw [eq_div_iff (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl h2_ne)) hsqrt_pi_ne)]
    linear_combination hd.symm
  have hGs2 : Complex.Gamma (s + 2) = (1 + s) * Complex.Gamma (1 + s) := by
    rw [show s + 2 = (1 + s) + 1 by ring, Complex.Gamma_add_one (1 + s) h1s_ne]
  have h2_exp : (2 : ℂ) ^ (2 - 2 * s) = 4 * ((2 : ℂ) ^ (2 * s))⁻¹ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ h2_ne, Complex.cpow_neg]
    norm_num
  have hpow_comb : (2 * (Real.pi : ℂ)) ^ s * (2 * (Real.pi : ℂ)) ^ (-(2 * s - 1)) =
      2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) := by
    calc (2 * (Real.pi : ℂ)) ^ s * (2 * (Real.pi : ℂ)) ^ (-(2 * s - 1))
        = (2 * (Real.pi : ℂ)) ^ (s + -(2 * s - 1)) := (Complex.cpow_add _ _ h2pi_ne).symm
      _ = (2 * (Real.pi : ℂ)) ^ ((1 : ℂ) + (-s)) := by congr 1; ring
      _ = (2 * (Real.pi : ℂ)) ^ (1 : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) :=
          Complex.cpow_add _ _ h2pi_ne
      _ = 2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s) := by rw [Complex.cpow_one]
  have hpi_pow : (Real.pi : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [show (3 / 2 : ℂ) = 1 + (1 / 2 : ℂ) by norm_num, Complex.cpow_add _ _ hpi_ne,
      Complex.cpow_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  have hsq : (Real.sqrt Real.pi : ℂ) ^ 2 = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt Real.pi_pos.le]
  rw [conreyZetaIntegrandStrip_eq hs0 hs_neg1 hs1, conreyXKern_eq_div hs1, conreyX_one_sub,
    show 1 - (-s) = 1 + s by ring, neg_neg, show 2 * (-s) + 2 = 2 - 2 * s by ring,
    show -s + 1 = 1 - s by ring, hcos_neg, hfe1, hfe2]
  have hratio : 2 * (2 * (Real.pi : ℂ)) ^ s * Complex.Gamma (-s) *
      Complex.cos ((Real.pi : ℂ) * s / 2) / (1 + s) *
      (2 * (2 * (Real.pi : ℂ)) ^ (-(2 * s - 1)) * Complex.Gamma (2 * s - 1) *
        Complex.sin ((Real.pi : ℂ) * s) * riemannZeta (2 * s - 1)) /
      (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s) =
      -(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
        (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
        (riemannZeta (2 * s - 1) / riemannZeta s) := by
    calc 2 * (2 * (Real.pi : ℂ)) ^ s * Complex.Gamma (-s) *
          Complex.cos ((Real.pi : ℂ) * s / 2) / (1 + s) *
          (2 * (2 * (Real.pi : ℂ)) ^ (-(2 * s - 1)) * Complex.Gamma (2 * s - 1) *
            Complex.sin ((Real.pi : ℂ) * s) * riemannZeta (2 * s - 1)) /
          (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s)
        = (4 * ((2 * (Real.pi : ℂ)) ^ s * (2 * (Real.pi : ℂ)) ^ (-(2 * s - 1))) *
            (Complex.Gamma (-s) * Complex.sin ((Real.pi : ℂ) * s)) *
            Complex.Gamma (2 * s - 1) * Complex.cos ((Real.pi : ℂ) * s / 2) *
            riemannZeta (2 * s - 1)) /
          ((1 + s) * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s)) := by
            field_simp [h1s_ne, h2pis_ne, hGs_ne, hcos_ne, hζ_s_ne]
            ring
      _ = (4 * (2 * (Real.pi : ℂ) * (2 * (Real.pi : ℂ)) ^ (-s)) *
            (-(Real.pi : ℂ) / Complex.Gamma (1 + s)) *
            (Complex.Gamma (s - 1 / 2) * Complex.Gamma s /
              (4 * ((2 : ℂ) ^ (2 * s))⁻¹ * (Real.sqrt Real.pi : ℂ))) *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta (2 * s - 1)) /
          ((1 + s) * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) * riemannZeta s)) := by
            rw [hpow_comb, hrefl, hdup, h2_exp]
      _ = -(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
            (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
            (riemannZeta (2 * s - 1) / riemannZeta s) := by
            rw [hGs2, hpi_pow]
            field_simp [h1s_ne, hG1s_ne, h2_pow_ne, hsqrt_pi_ne, h2pis_ne, hGs_ne, hcos_ne,
              hζ_s_ne]
            rw [hsq]
            ring
  rw [hratio]

private lemma Gamma_five_halves :
    Complex.Gamma (5 / 2 : ℂ) = 3 / 4 * (Real.sqrt Real.pi : ℂ) := by
  have h1 : Complex.Gamma (5 / 2 : ℂ) = (3 / 2 : ℂ) * Complex.Gamma (3 / 2 : ℂ) := by
    rw [show (5 / 2 : ℂ) = (3 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (3 / 2 : ℂ) (by norm_num)]
  have h2 : Complex.Gamma (3 / 2 : ℂ) = (1 / 2 : ℂ) * Complex.Gamma (1 / 2 : ℂ) := by
    rw [show (3 / 2 : ℂ) = (1 / 2 : ℂ) + 1 by norm_num,
      Complex.Gamma_add_one (1 / 2 : ℂ) (by norm_num)]
  have hhalf : Complex.Gamma (1 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) := by
    rw [Complex.Gamma_one_half_eq, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  rw [h1, h2, hhalf]
  ring

private lemma ellArithmetic_term_re_three_halves {x : ℝ} (hx : 0 < x) (n : ℕ) (t : ℝ) :
    (-(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * ((3 / 2 : ℝ) + (t : ℂ) * Complex.I)) *
      (Complex.Gamma (((3 / 2 : ℝ) + (t : ℂ) * Complex.I) - 1 / 2) /
        Complex.Gamma (((3 / 2 : ℝ) + (t : ℂ) * Complex.I) + 2)) *
      LSeries.term ↗ellArithmetic ((3 / 2 : ℝ) + (t : ℂ) * Complex.I) n *
      (x : ℂ) ^ (1 + ((3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I =
      -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
        ((Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2) *
          (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * Complex.I
    set u : ℂ := (1 : ℂ) + (t : ℂ) * Complex.I
    have hs_u : s - 1 / 2 = u := by dsimp [s, u]; push_cast; ring
    have hs_u2 : s + 2 = u + 5 / 2 := by dsimp [s, u]; push_cast; ring
    have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hsqrt_n : (Real.sqrt n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hn0)
    have hsqrt_pi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hpi_pow : (Real.pi : ℂ) ^ (3 / 2 : ℂ) = (Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) := by
      rw [show (3 / 2 : ℂ) = 1 + (1 / 2 : ℂ) by norm_num, Complex.cpow_add _ _ hpi_ne,
        Complex.cpow_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
    have h2s : (2 : ℂ) ^ (2 * s) = (4 : ℂ) ^ s := by
      have h4 : (4 : ℂ) = ((2 : ℝ) ^ (2 : ℝ) : ℝ) := by norm_num
      rw [h4, ← Complex.cpow_mul_ofReal_nonneg zero_le_two 2 s]
      simp
    have hpow_comb : (4 : ℂ) ^ s * (n : ℂ) ^ (-s) * (x : ℂ) ^ (1 + s) =
        (2 : ℂ) * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (Real.sqrt n : ℂ) *
          (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-u) := by
      have h4x_pos : 0 < 4 * x := by positivity
      have hratio : (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-u) =
          (n : ℂ) ^ (-u) * (4 : ℂ) ^ u * (x : ℂ) ^ u := by
        rw [div_eq_mul_inv, Complex.ofReal_mul, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg hn0.le (inv_nonneg.mpr h4x_pos.le),
          Complex.ofReal_inv, Complex.inv_cpow_eq_ite,
          ite_eq_right (fun h ↦ by
            rw [Complex.arg_ofReal_of_nonneg h4x_pos.le] at h
            exact absurd h Real.pi_ne_zero.symm),
          ← Complex.cpow_neg, neg_neg, Complex.cpow_neg, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg (by norm_num) hx.le]
        push_cast; ring
      have hsu : s = u + 1 / 2 := by dsimp [s, u]; push_cast; ring
      have hn_half : (n : ℂ) ^ (-(1 / 2 : ℂ)) = (Real.sqrt n : ℂ)⁻¹ := by
        rw [Complex.cpow_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le, ← Real.sqrt_eq_rpow]
      have hx_half : (x : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt x : ℂ) := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          ← Complex.ofReal_cpow hx.le, ← Real.sqrt_eq_rpow]
      have hx_32 : (x : ℂ) * (Real.sqrt x : ℂ) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow,
          ← Real.rpow_one_add' hx.le (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)]
        norm_num
      have h4_half : (4 : ℂ) ^ (1 / 2 : ℂ) = 2 := by
        rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
          show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by norm_num),
          ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two,
          Complex.ofReal_ofNat]
      rw [hratio, hsu, Complex.cpow_add _ _ (by norm_num), Complex.cpow_add _ _ hxC,
        Complex.cpow_add u (1 / 2) hxC, Complex.cpow_one, neg_add,
        Complex.cpow_add _ _ hnC, h4_half, hn_half, hx_half]
      calc (4 : ℂ) ^ u * 2 * ((n : ℂ) ^ (-u) * (Real.sqrt n : ℂ)⁻¹) *
            ((x : ℂ) * ((x : ℂ) ^ u * (Real.sqrt x : ℂ)))
          = 2 * ((x : ℂ) * (Real.sqrt x : ℂ)) / (Real.sqrt n : ℂ) *
              ((n : ℂ) ^ (-u) * (4 : ℂ) ^ u * (x : ℂ) ^ u) := by ring
        _ = 2 * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (Real.sqrt n : ℂ) *
              ((n : ℂ) ^ (-u) * (4 : ℂ) ^ u * (x : ℂ) ^ u) := by rw [hx_32]
    rw [hs_u, hs_u2, LSeries.term_of_ne_zero hn, div_eq_mul_inv (ellArithmetic n : ℂ),
      ← Complex.cpow_neg, h2s, hpi_pow]
    calc (-(Real.pi * (Real.sqrt Real.pi : ℂ)) * (4 : ℂ) ^ s *
          (Complex.Gamma u / Complex.Gamma (u + 5 / 2)) *
          ((ellArithmetic n : ℂ) * (n : ℂ) ^ (-s)) * (x : ℂ) ^ (1 + s)) * Complex.I
        = -(Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) * (ellArithmetic n : ℂ) *
            ((4 : ℂ) ^ s * (n : ℂ) ^ (-s) * (x : ℂ) ^ (1 + s)) *
            (Complex.Gamma u / Complex.Gamma (u + 5 / 2)) * Complex.I := by ring
      _ = -(Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) * (ellArithmetic n : ℂ) *
            (2 * ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) / (Real.sqrt n : ℂ) *
              (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-u)) *
            (Complex.Gamma u / Complex.Gamma (u + 5 / 2)) * Complex.I := by rw [hpow_comb]
      _ = -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
            ((Complex.Gamma u * Complex.Gamma (5 / 2) / Complex.Gamma (u + 5 / 2) *
              (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-u)) * Complex.I) := by
            rw [Gamma_five_halves]
            push_cast
            field_simp [hsqrt_pi, hsqrt_n]
            ring

/-- Evaluation of the vertical integral of `conreyZetaIntegrandStrip z * x^(1-z)` along
`Re z = -3 / 2` via `L310` and `lemma_two_bochner` at `a = 5 / 2` (`L312–314`). -/
theorem verticalIntegral_conreyZetaIntegrandStrip_neg_three_halves {x : ℝ} (hx : 0 < x) :
    Complex.VerticalIntegrable
        (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (-3 / 2) ∧
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I =
        -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
            ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
              (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have hGamma_int := (lemma_two_bochner (a := (5 / 2 : ℂ)) (c := 1) (x := 1)
    (by norm_num) (by norm_num) one_pos).1
  have hGamma_int' : Integrable (fun t : ℝ ↦
      Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
        Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)) volume := by
    refine hGamma_int.congr (.of_forall fun t ↦ ?_)
    simp
  let F : ℕ → ℝ → ℂ := fun n t ↦
    -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
      ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
      ((Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
        Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2) *
        (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I)
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, Nat.cast_zero, Real.sqrt_zero, div_zero, Complex.ofReal_zero, mul_zero,
        zero_mul]
      exact integrable_zero ℝ ℂ volume
    · have hb := (lemma_two_bochner (a := (5 / 2 : ℂ)) (c := 1) (x := (n : ℝ) / (4 * x))
        (by norm_num) (by norm_num) (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          (by positivity))).1
      have hF_eq : F n = fun t : ℝ ↦
          (-((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ)) *
          ((Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
            Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2) *
            (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
        ext t; simp [F]
      rw [hF_eq]
      exact (hb.mul_const Complex.I).const_mul _
  let C_x : ℝ := (8 * Real.pi / 3 * x ^ (3 / 2 : ℝ)) * (4 * x)
  have hnorm_bound : ∀ n : ℕ, ∀ t : ℝ, ‖F n t‖ ≤
      C_x * ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ *
        ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ := fun n t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, Nat.cast_zero, Real.sqrt_zero, div_zero, Complex.ofReal_zero,
        mul_zero, zero_mul, norm_zero]
      positivity
    · have hn0 : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hn4x : 0 < (n : ℝ) / (4 * x) := div_pos hn0 (by positivity)
      have hpow : ‖(((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))‖ =
          4 * x / (n : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hn4x,
          show (-((1 : ℂ) + (t : ℂ) * Complex.I)).re = -1 by simp,
          Real.rpow_neg_one, inv_div]
      have hLnorm : ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ =
          |(ellArithmetic n : ℝ)| / (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [LSeries.term_of_ne_zero hn, norm_div,
          Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.norm_intCast,
          show (3 / 2 : ℂ).re = 3 / 2 by norm_num]
      have hden : Real.sqrt n * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        conv_rhs => rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num]
        rw [Real.rpow_add hn0, Real.rpow_one]
      have hFn : ‖F n t‖ = C_x * ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ *
          ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
            Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ := by
        simp only [F, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_I, mul_one, hpow]
        rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (Real.sqrt_pos.mpr hn0),
          abs_of_pos (by positivity : 0 < 8 * Real.pi / 3),
          abs_of_pos (Real.rpow_pos_of_pos hx (3 / 2)), hLnorm]
        dsimp [C_x]
        rw [← hden]
        ring
      exact hFn.le
  have hL_sum := (LSeriesSummable_ellArithmetic (s := (3 / 2 : ℂ)) (by norm_num)).norm
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖ := by
    have hint_norm : Integrable (fun t : ℝ ↦
        ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
          Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖) volume := hGamma_int'.norm
    let I_G : ℝ := ∫ t : ℝ,
      ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
        Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((hL_sum.mul_left C_x).mul_right I_G)
    calc ∫ t : ℝ, ‖F n t‖
        ≤ ∫ t : ℝ, C_x * ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ *
            ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
              Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ :=
          integral_mono (hF_int n).norm (hint_norm.const_mul _) (fun t ↦ hnorm_bound n t)
      _ = C_x * ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ * I_G :=
          integral_const_mul _ _
  have htsum_eq : ∑' n : ℕ, ∫ t : ℝ, F n t = ∫ t : ℝ, ∑' n : ℕ, F n t :=
    integral_tsum_of_summable_integral_norm hF_int hnorm_sum
  have hpointwise : ∀ t : ℝ, (∑' n : ℕ, F n t) =
      (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I))) * Complex.I := fun t ↦ by
    set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * Complex.I
    have hs_re : 1 < s.re := by simp [s]; norm_num
    have hs_int : ∀ k : ℤ, s ≠ k := fun k h ↦ by
      have hs_re' : s.re = 3 / 2 := by
        simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero]
      have hre := congrArg Complex.re h
      rw [hs_re', Complex.intCast_re] at hre
      have h2k : (2 : ℝ) * (k : ℝ) = 3 := by linarith
      have hkZ : (2 : ℤ) * k = 3 := by exact_mod_cast h2k
      omega
    have hneg_eq : ((-3 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -s := by
      dsimp [s]; push_cast; ring
    rw [hneg_eq, conreyZetaIntegrandStrip_neg_eq hs_re hs_int]
    have hF_eq : ∀ n : ℕ, F n t =
        (-(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
          (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
          (x : ℂ) ^ (1 + s) * Complex.I) * LSeries.term ↗ellArithmetic s n := fun n ↦ by
      calc F n t
          = -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
              ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
              ((Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
                Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2) *
                (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) *
                Complex.I) := by dsimp only [F]
        _ = (-(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
              (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
              LSeries.term ↗ellArithmetic s n * (x : ℂ) ^ (1 + s)) * Complex.I :=
            (ellArithmetic_term_re_three_halves hx n t).symm
        _ = (-(Real.pi : ℂ) ^ (3 / 2 : ℂ) * (2 : ℂ) ^ (2 * s) *
              (Complex.Gamma (s - 1 / 2) / Complex.Gamma (s + 2)) *
              (x : ℂ) ^ (1 + s) * Complex.I) * LSeries.term ↗ellArithmetic s n := by ring
    simp_rw [hF_eq, tsum_mul_left]
    rw [show (∑' n : ℕ, LSeries.term ↗ellArithmetic s n) = LSeries ↗ellArithmetic s from rfl,
      LSeries_ellArithmetic hs_re]
    ring
  have hcont_neg : Continuous (fun t : ℝ ↦
      conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    set z : ℂ := (-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I
    have hz_ne_half : z ≠ -(1 / 2 : ℂ) := fun h ↦ by
      have hre := congrArg Complex.re h
      simp [z] at hre; norm_num at hre
    have hz_zeta : riemannZeta (z + 1) ≠ 0 := by
      refine RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero ?_ ?_
      · simp [z]; norm_num
      · simp [z]; norm_num
    have han := analyticAt_conreyZetaIntegrandStrip_of_strip
      (by simp [z]; norm_num) (by simp [z]; norm_num) hz_ne_half hz_zeta
    have hpow : DifferentiableAt ℂ (fun w : ℂ ↦ (x : ℂ) ^ (1 - w)) z :=
      (differentiableAt_const (x : ℂ)).cpow (differentiableAt_const 1 |>.sub differentiableAt_id)
        (Or.inl (by simp [hx]))
    have hline : Continuous (fun u : ℝ ↦ (-3 / 2 : ℝ) + ((-u : ℝ) : ℂ) * Complex.I) := by
      continuity
    exact ContinuousAt.comp
      (g := fun w : ℂ ↦ conreyZetaIntegrandStrip w * (x : ℂ) ^ (1 - w))
      (han.continuousAt.mul hpow.continuousAt) hline.continuousAt
  have hint_neg : Integrable (fun t : ℝ ↦
      (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I))) * Complex.I) volume := by
    have hbd : ∀ t : ℝ, ‖(conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I))) * Complex.I‖ ≤
        (C_x * ∑' n : ℕ, ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖) *
          ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
            Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ := fun t ↦ by
      rw [← hpointwise t]
      have hsum_F : Summable (fun n : ℕ ↦ F n t) :=
        Summable.of_norm_bounded
          ((hL_sum.mul_left C_x).mul_right
            ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
              Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖)
          fun n ↦ hnorm_bound n t
      calc ‖∑' n : ℕ, F n t‖
          ≤ ∑' n : ℕ, ‖F n t‖ := norm_tsum_le_tsum_norm hsum_F.norm
        _ ≤ ∑' n : ℕ, C_x * ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖ *
            ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
              Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ :=
          Summable.tsum_le_tsum (fun n ↦ hnorm_bound n t) hsum_F.norm
            ((hL_sum.mul_left C_x).mul_right _)
        _ = (C_x * ∑' n : ℕ, ‖LSeries.term ↗ellArithmetic (3 / 2 : ℂ) n‖) *
            ‖Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
              Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2)‖ := by
          rw [tsum_mul_right, tsum_mul_left]
    exact (hGamma_int'.norm.const_mul _).mono' (hcont_neg.mul continuous_const).aestronglyMeasurable
      (.of_forall hbd)
  have hint_pos : Complex.VerticalIntegrable
      (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (-3 / 2) := by
    have hI := (hint_neg.mul_const (-Complex.I)).comp_neg
    refine hI.congr (.of_forall fun t ↦ ?_)
    dsimp only
    rw [neg_neg, mul_assoc, show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I,
      neg_neg], mul_one]
  refine ⟨hint_pos, ?_⟩
  have hcomp_neg : ∫ t : ℝ, (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I =
      ∫ t : ℝ, (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I))) * Complex.I := by
    rw [← MeasureTheory.integral_neg_eq_self]
  have hsum_terms : ∀ n : ℕ, (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, F n t =
      -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
        (if (n : ℝ) / (4 * x) < 1 then ((1 - (n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (3 / 2 : ℂ)
          else 0) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have hb := (lemma_two_bochner (a := (5 / 2 : ℂ)) (c := 1) (x := (n : ℝ) / (4 * x))
        (by norm_num) (by norm_num) (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
          (by positivity))).2
      have hF_eq : F n = fun t : ℝ ↦
          (-((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
            ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ)) *
          ((Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I) * Complex.Gamma (5 / 2) /
            Complex.Gamma ((1 : ℂ) + (t : ℂ) * Complex.I + 5 / 2) *
            (((n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (-((1 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
        ext t; simp [F]
      rw [hF_eq, integral_const_mul, mul_left_comm,
        show (1 : ℂ) = ((1 : ℝ) : ℂ) from rfl, hb, show (5 / 2 : ℂ) - 1 = 3 / 2 by norm_num]
  have hfin : ∑' n : ℕ, ((2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, F n t) =
      -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
          ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
            (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    simp_rw [hsum_terms, mul_assoc]
    let term : ℕ → ℂ := fun n ↦
      ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
        (if (n : ℝ) / (4 * x) < 1 then ((1 - (n : ℝ) / (4 * x) : ℝ) : ℂ) ^ (3 / 2 : ℂ) else 0)
    have hsupp : ∀ n ∉ Finset.Icc 1 ⌊4 * x⌋₊, term n = 0 := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [term]
      · have hgt : ⌊4 * x⌋₊ < n := by omega
        have h4x : 4 * x < (n : ℝ) := (Nat.lt_of_floor_lt hgt)
        have hge : ¬ (n : ℝ) / (4 * x) < 1 := not_lt.mpr ((one_le_div (by positivity)).mpr h4x.le)
        simp [term, hge]
    have hmatch : ∀ n ∈ Finset.Icc 1 ⌊4 * x⌋₊, term n =
        ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
          (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := fun n hn ↦ by
      rw [Finset.mem_Icc] at hn
      have hnle : (n : ℝ) ≤ 4 * x := by
        calc (n : ℝ) ≤ (⌊4 * x⌋₊ : ℝ) := by exact_mod_cast hn.2
          _ ≤ 4 * x := Nat.floor_le (by positivity)
      rcases lt_or_eq_of_le hnle with hlt | heq
      · have hlt1 : (n : ℝ) / (4 * x) < 1 := (div_lt_one (by positivity)).mpr hlt
        dsimp only [term]
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hlt1).elim),
          show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num,
          Complex.ofReal_cpow (by linarith : 0 ≤ 1 - (n : ℝ) / (4 * x))]
      · have h1 : (n : ℝ) / (4 * x) = 1 := (div_eq_one_iff_eq (by positivity)).mpr heq
        dsimp only [term]
        rw [h1, ite_eq_right_iff.mpr (fun h ↦ (lt_irrefl (1 : ℝ) h).elim), sub_self,
          Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0), Complex.ofReal_zero, mul_zero]
    have htsum_fin : (∑' n : ℕ, -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) * term n) =
        -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
          ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
            ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
              (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [tsum_mul_left, tsum_eq_sum hsupp, Finset.sum_congr rfl hmatch]
    exact htsum_fin
  rw [hcomp_neg]
  simp_rw [← hpointwise]
  rw [← htsum_eq, ← tsum_mul_left, hfin]

end Papers.arxiv_2404_19647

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

public import Papers.arxiv_2201_10676.EnvelopeBounds

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2201_10676.TaylorBounds

/-!
# Numerical Certification and Main Theorem (`arXiv:2201.10676`)

This module formalizes the explicit numerical certification of the Montgomery–Odlyzko envelope at
$c_0 = 0.5042$, $\beta_0 = 0.476$, and $\alpha_0 = 1 / (4 \beta_0)$, proves existence and
uniqueness of the critical exponent $\varphi_0 \in (0.48025375, 0.48025376)$, certifies the global
tangent bound $c + B(\varphi) \le 0.99999351$ for all $c \in [0, c_0]$ and $\varphi \in [0, 1]$,
and establishes the main theorem `moFunctional c T δ a < 1` for all $c < 0.5042$ together with a
joint intended-domain witness on a non-constant complex sequence.

## Main declarations

* `Papers.«arxiv-2201.10676».c0Cert`,
  `Papers.«arxiv-2201.10676».beta0Cert`,
  `Papers.«arxiv-2201.10676».alpha0Cert`,
  `Papers.«arxiv-2201.10676».phi0Anchor`:
  certified numerical parameters and rational critical-exponent anchor (`main.tex:172`).
* `Papers.«arxiv-2201.10676».existsUnique_phi0Cert`:
  existence and uniqueness of the certified critical exponent
  $\varphi_0 \in (0.48025375, 0.48025376)$ solving `\eqref{phi0}`.
* `Papers.«arxiv-2201.10676».c0Cert_add_normalizedBound_add_abs_deriv_le`,
  `Papers.«arxiv-2201.10676».c0Cert_add_normalizedBound_le`,
  `Papers.«arxiv-2201.10676».add_normalizedBound_le_of_nonneg_of_le`:
  explicit Taylor-certified tangent and global envelope bounds $\le 0.99999351$.
* `Papers.«arxiv-2201.10676».gKernel_neg`,
  `Papers.«arxiv-2201.10676».moMajorantSum_neg`,
  `Papers.«arxiv-2201.10676».moFunctional_lt_one_of_nonneg_of_le`,
  `Papers.«arxiv-2201.10676».moFunctional_lt_one_of_lt`:
  sign-reversal symmetry, uniform bound on $[0, 0.5042]$, and `\label{duck}` (`main.tex:94-96`).
* `Papers.«arxiv-2201.10676».thm_duck_intended_domain_witness`:
  joint intended-domain witness on `a_k = k^{-1/2} e^{i k}` at $c = 0.504$, $\delta = 1/10$.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{gully}`, `\label{duck}`, lines 80–97): `moFunctional_lt_one_of_lt`,
    `thm_duck_intended_domain_witness`.
  - Section 2 (Case 2 numerical certification, lines 150–174): `c0Cert`, `beta0Cert`,
    `alpha0Cert`, `phi0Anchor`, `existsUnique_phi0Cert`,
    `c0Cert_add_normalizedBound_add_abs_deriv_le`, `c0Cert_add_normalizedBound_le`,
    `add_normalizedBound_le_of_nonneg_of_le`, `moFunctional_lt_one_of_nonneg_of_le`.

## Formalization notes

None in the statements and proofs in this module; see `AbelSummation.lean` and
`EnvelopeBounds.lean` for the source discrepancies at `main.tex:137` and `main.tex:165`.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2201_10676

/-! ### 1. Certified Numerical Parameters (`main.tex:172`) -/

/-- Certified cutoff parameter $c_0 = 0.5042$. -/
noncomputable def c0Cert : ℝ := 5042 / 10000

/-- Defining equation for `c0Cert`. -/
lemma c0Cert_def : c0Cert = 5042 / 10000 := rfl

/-- Certified AM-GM parameter $\beta_0 = 0.476$. -/
noncomputable def beta0Cert : ℝ := 476 / 1000

/-- Defining equation for `beta0Cert`. -/
lemma beta0Cert_def : beta0Cert = 476 / 1000 := rfl

/-- Certified conjugate AM-GM parameter $\alpha_0 = 1 / (4 \beta_0)$. -/
noncomputable def alpha0Cert : ℝ := 1 / (4 * beta0Cert)

/-- Defining equation for `alpha0Cert`. -/
lemma alpha0Cert_def : alpha0Cert = 1 / (4 * beta0Cert) := rfl

/-- Rational anchor $\varphi_{\mathrm{anchor}} = 0.48025376$ bracketing the critical exponent
$\varphi_0 = 0.48025375569\ldots$. -/
noncomputable def phi0Anchor : ℝ := 48025376 / 100000000

/-- Defining equation for `phi0Anchor`. -/
lemma phi0Anchor_def : phi0Anchor = 48025376 / 100000000 := rfl

/-! ### 2. Critical Exponent Certification (`main.tex:172`) -/

private lemma pi_gt_cert : (314159265358 / 100000000000 : ℝ) < Real.pi := by
  linarith [Real.pi_gt_d20]

private lemma pi_lt_cert : Real.pi < (314159265359 / 100000000000 : ℝ) := by
  linarith [Real.pi_lt_d20]

private lemma monotoneOn_sineIntegral_Icc :
    MonotoneOn Real.sineIntegral (Set.Icc 0 Real.pi) :=
  monotoneOn_of_deriv_nonneg (convex_Icc 0 Real.pi) Real.continuous_sineIntegral.continuousOn
    (fun x _ ↦ (Real.hasDerivAt_sineIntegral x).differentiableAt.differentiableWithinAt)
    fun x hx ↦ by
      rw [interior_Icc] at hx
      rw [(Real.hasDerivAt_sineIntegral x).deriv]
      exact Real.sinc_nonneg_of_abs_le_pi (by rw [abs_of_pos hx.1]; exact hx.2.le)

private lemma sinc_lower_cert {φ : ℝ} (hφ : 0 < φ)
    (hbd : (314159265359 / 100000000000 : ℝ) * c0Cert * φ ≤ 314159265358 / 100000000000) :
    sinTaylor 8 ((314159265359 / 100000000000 : ℝ) * c0Cert * φ) /
        ((314159265359 / 100000000000 : ℝ) * c0Cert * φ) ≤
      Real.sinc (Real.pi * c0Cert * φ) := by
  have hc0 : 0 < c0Cert := by rw [c0Cert_def]; norm_num
  set xHi : ℝ := (314159265359 / 100000000000 : ℝ) * c0Cert * φ
  have hx_pos : 0 < xHi := by positivity
  have hx_lt : Real.pi * c0Cert * φ < xHi :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right pi_lt_cert hc0) hφ
  have hx_le_pi : xHi ≤ Real.pi := hbd.trans pi_gt_cert.le
  have hsinc : Real.sinc xHi < Real.sinc (Real.pi * c0Cert * φ) :=
    Real.strictAntiOn_sinc_Icc ⟨by positivity [Real.pi_pos], hx_lt.le.trans hx_le_pi⟩
      ⟨hx_pos.le, hx_le_pi⟩ hx_lt
  have hsin : sinTaylor 8 xHi ≤ Real.sin xHi := sinTaylor_le_sin_of_even (m := 3) hx_pos.le
  have hdiv : sinTaylor 8 xHi / xHi ≤ Real.sinc xHi := by
    rw [Real.sinc_of_ne_zero hx_pos.ne']
    exact div_le_div_of_nonneg_right hsin hx_pos.le
  exact hdiv.trans hsinc.le

private lemma sinc_upper_cert {φ : ℝ} (hφ : 0 < φ)
    (hbd : (314159265359 / 100000000000 : ℝ) * c0Cert * φ ≤ 314159265358 / 100000000000) :
    Real.sinc (Real.pi * c0Cert * φ) ≤
      sinTaylor 7 ((314159265358 / 100000000000 : ℝ) * c0Cert * φ) /
        ((314159265358 / 100000000000 : ℝ) * c0Cert * φ) := by
  have hc0 : 0 < c0Cert := by rw [c0Cert_def]; norm_num
  set xLo : ℝ := (314159265358 / 100000000000 : ℝ) * c0Cert * φ
  have hx_pos : 0 < xLo := by positivity
  have hx_gt : xLo < Real.pi * c0Cert * φ :=
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right pi_gt_cert hc0) hφ
  have hx_le_pi : Real.pi * c0Cert * φ ≤ Real.pi := by
    have h1 : Real.pi * c0Cert * φ ≤ (314159265359 / 100000000000 : ℝ) * c0Cert * φ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lt_cert.le hc0.le) hφ.le
    exact h1.trans (hbd.trans pi_gt_cert.le)
  have hsinc : Real.sinc (Real.pi * c0Cert * φ) < Real.sinc xLo :=
    Real.strictAntiOn_sinc_Icc ⟨hx_pos.le, hx_gt.le.trans hx_le_pi⟩
      ⟨by positivity [Real.pi_pos], hx_le_pi⟩ hx_gt
  have hsin : Real.sin xLo ≤ sinTaylor 7 xLo := sin_le_sinTaylor_of_odd (m := 3) hx_pos.le
  have hdiv : Real.sinc xLo ≤ sinTaylor 7 xLo / xLo := by
    rw [Real.sinc_of_ne_zero hx_pos.ne']
    exact div_le_div_of_nonneg_right hsin hx_pos.le
  exact hsinc.le.trans hdiv

private lemma sinc_phi0Anchor_lt :
    Real.sinc (Real.pi * c0Cert * phi0Anchor) < 4 * beta0Cert ^ 2 := by
  have hphi_pos : 0 < phi0Anchor := by rw [phi0Anchor_def]; norm_num
  have hbd : (314159265359 / 100000000000 : ℝ) * c0Cert * phi0Anchor ≤
      314159265358 / 100000000000 := by
    rw [c0Cert_def, phi0Anchor_def]; norm_num
  have h1 := sinc_upper_cert hphi_pos hbd
  have h2 : sinTaylor 7 ((314159265358 / 100000000000 : ℝ) * c0Cert * phi0Anchor) /
      ((314159265358 / 100000000000 : ℝ) * c0Cert * phi0Anchor) < 4 * beta0Cert ^ 2 := by
    rw [sinTaylor_def, c0Cert_def, beta0Cert_def, phi0Anchor_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  exact h1.trans_lt h2

/-- Existence and uniqueness of the certified critical exponent
$\varphi_0 \in (0.48025375, 0.48025376)$ solving $\mathrm{sinc}(\pi c_0 \varphi_0) = 4 \beta_0^2$
at $c_0 = 0.5042$ and $\beta_0 = 0.476$. -/
theorem existsUnique_phi0Cert :
    ∃! φ₀, φ₀ ∈ Set.Ioo (48025375 / 100000000 : ℝ) (48025376 / 100000000) ∧
      Real.sinc (Real.pi * c0Cert * φ₀) = 4 * beta0Cert ^ 2 := by
  let φL : ℝ := 48025375 / 100000000
  let φR : ℝ := 48025376 / 100000000
  have hleft : 4 * beta0Cert ^ 2 < Real.sinc (Real.pi * c0Cert * φL) := by
    have hbd : (314159265359 / 100000000000 : ℝ) * c0Cert * φL ≤
        314159265358 / 100000000000 := by
      rw [c0Cert_def]; norm_num [φL]
    have h1 := sinc_lower_cert (φ := φL) (by norm_num [φL]) hbd
    have h2 : 4 * beta0Cert ^ 2 <
        sinTaylor 8 ((314159265359 / 100000000000 : ℝ) * c0Cert * φL) /
          ((314159265359 / 100000000000 : ℝ) * c0Cert * φL) := by
      rw [sinTaylor_def, c0Cert_def, beta0Cert_def]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [φL]
    exact h2.trans_le h1
  have hright : Real.sinc (Real.pi * c0Cert * φR) < 4 * beta0Cert ^ 2 := by
    simpa only [φR, ← phi0Anchor_def] using sinc_phi0Anchor_lt
  have hcont : Continuous fun φ : ℝ ↦ Real.sinc (Real.pi * c0Cert * φ) :=
    Real.continuous_sinc.comp (continuous_const.mul continuous_id)
  have hmem : 4 * beta0Cert ^ 2 ∈
      Set.Icc (Real.sinc (Real.pi * c0Cert * φR)) (Real.sinc (Real.pi * c0Cert * φL)) :=
    ⟨hright.le, hleft.le⟩
  obtain ⟨φ₀, hφ₀_cc, hφ₀_eq⟩ :=
    intermediate_value_Icc' (by norm_num [φL, φR] : φL ≤ φR) hcont.continuousOn hmem
  have hφ₀_neL : φ₀ ≠ φL := by
    rintro rfl
    linarith
  have hφ₀_neR : φ₀ ≠ φR := by
    rintro rfl
    linarith
  have hφ₀_oo : φ₀ ∈ Set.Ioo φL φR :=
    ⟨lt_of_le_of_ne hφ₀_cc.1 (Ne.symm hφ₀_neL), lt_of_le_of_ne hφ₀_cc.2 hφ₀_neR⟩
  refine ⟨φ₀, ⟨hφ₀_oo, hφ₀_eq⟩, fun φ ⟨hφ_oo, hφ_eq⟩ ↦ ?_⟩
  have hc0_pos : 0 < c0Cert := by rw [c0Cert_def]; norm_num
  have hc0_le1 : c0Cert ≤ 1 := by rw [c0Cert_def]; norm_num
  have harg_mem : ∀ u ∈ Set.Ioo φL φR, Real.pi * c0Cert * u ∈ Set.Icc 0 Real.pi := fun u hu ↦ by
    have hu0 : 0 ≤ u := le_trans (by norm_num [φL]) hu.1.le
    have hu1 : u ≤ 1 := hu.2.le.trans (by norm_num [φR])
    refine ⟨mul_nonneg (mul_nonneg Real.pi_pos.le hc0_pos.le) hu0, ?_⟩
    calc
      Real.pi * c0Cert * u = Real.pi * (c0Cert * u) := mul_assoc _ _ _
      _ ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_left hu0 hc0_le1).trans hu1) Real.pi_pos.le
      _ = Real.pi := mul_one _
  have heq := Real.strictAntiOn_sinc_Icc.injOn (harg_mem φ hφ_oo) (harg_mem φ₀ hφ₀_oo)
    (hφ_eq.trans hφ₀_eq.symm)
  exact mul_left_cancel₀ (mul_ne_zero Real.pi_ne_zero hc0_pos.ne') heq

/-! ### 3. Envelope Certification (`main.tex:172`) -/

/-- Taylor-certified upper bound at `phi0Anchor` including the derivative error margin:
$c_0 + B(\varphi_{\mathrm{anchor}}) + |B'(\varphi_{\mathrm{anchor}})| \le 0.99999351$. -/
theorem c0Cert_add_normalizedBound_add_abs_deriv_le :
    c0Cert + normalizedBound c0Cert alpha0Cert beta0Cert phi0Anchor +
        |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| ≤
      99999351 / 100000000 := by
  have hc0_pos : 0 < c0Cert := by rw [c0Cert_def]; norm_num
  have hα0_pos : 0 < alpha0Cert := by rw [alpha0Cert_def, beta0Cert_def]; norm_num
  have hphi_pos : 0 < phi0Anchor := by rw [phi0Anchor_def]; norm_num
  have hbd : (314159265359 / 100000000000 : ℝ) * c0Cert * phi0Anchor ≤
      314159265358 / 100000000000 := by
    rw [c0Cert_def, phi0Anchor_def]; norm_num
  set xHi : ℝ := (314159265359 / 100000000000 : ℝ) * c0Cert * phi0Anchor
  have hx_arg_le : Real.pi * c0Cert * phi0Anchor ≤ xHi :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi_lt_cert.le hc0_pos.le) hphi_pos.le
  have hxHi_le_pi : xHi ≤ Real.pi := hbd.trans pi_gt_cert.le
  have hSi_nn : 0 ≤ Real.sineIntegral (Real.pi * c0Cert * phi0Anchor) := by
    simpa only [Real.sineIntegral_zero] using
      monotoneOn_sineIntegral_Icc ⟨le_rfl, Real.pi_pos.le⟩
        ⟨by positivity [Real.pi_pos], hx_arg_le.trans hxHi_le_pi⟩ (by positivity [Real.pi_pos])
  have hSi_ub : Real.sineIntegral (Real.pi * c0Cert * phi0Anchor) ≤ sineIntegralTaylor 9 xHi := by
    have hmono := monotoneOn_sineIntegral_Icc
      ⟨by positivity [Real.pi_pos], hx_arg_le.trans hxHi_le_pi⟩
      ⟨by positivity, hxHi_le_pi⟩ hx_arg_le
    exact hmono.trans (sineIntegral_le_sineIntegralTaylor (m := 4) (by positivity))
  have hcoef_ub : 2 * alpha0Cert / Real.pi ≤
      2 * alpha0Cert / (314159265358 / 100000000000 : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (by norm_num) pi_gt_cert.le
  have hB_ub : normalizedBound c0Cert alpha0Cert beta0Cert phi0Anchor ≤
      2 * beta0Cert * c0Cert * (1 - phi0Anchor) +
        (2 * alpha0Cert / (314159265358 / 100000000000 : ℝ)) * sineIntegralTaylor 9 xHi := by
    rw [normalizedBound_def]
    have hmul := mul_le_mul hcoef_ub hSi_ub hSi_nn (by positivity)
    linarith
  have hd_neg : normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor < 0 := by
    rw [normalizedBoundDeriv_def]
    have hbal : alpha0Cert * (4 * beta0Cert ^ 2) = beta0Cert := by
      rw [alpha0Cert_def, beta0Cert_def]; norm_num
    have hs := sinc_phi0Anchor_lt
    have hsub : alpha0Cert * Real.sinc (Real.pi * c0Cert * phi0Anchor) - beta0Cert < 0 := by
      nlinarith
    exact mul_neg_of_pos_of_neg (by positivity) hsub
  have hd_ub : |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| ≤
      2 * c0Cert * (beta0Cert - alpha0Cert * (sinTaylor 8 xHi / xHi)) := by
    rw [abs_of_neg hd_neg, normalizedBoundDeriv_def]
    have hsinc_lb := sinc_lower_cert hphi_pos hbd
    have hneg_eq : -(2 * c0Cert * (alpha0Cert * Real.sinc (Real.pi * c0Cert * phi0Anchor) -
        beta0Cert)) =
        2 * c0Cert * (beta0Cert - alpha0Cert * Real.sinc (Real.pi * c0Cert * phi0Anchor)) := by
      ring
    rw [hneg_eq]
    gcongr
  have hnum : c0Cert + (2 * beta0Cert * c0Cert * (1 - phi0Anchor) +
      (2 * alpha0Cert / (314159265358 / 100000000000 : ℝ)) * sineIntegralTaylor 9 xHi) +
      2 * c0Cert * (beta0Cert - alpha0Cert * (sinTaylor 8 xHi / xHi)) ≤
      99999351 / 100000000 := by
    rw [sinTaylor_def, sineIntegralTaylor_def]
    dsimp only [xHi]
    rw [alpha0Cert_def, c0Cert_def, beta0Cert_def, phi0Anchor_def]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num
  linarith

/-- Global envelope certification at $c_0 = 0.5042$:
$c_0 + B(c_0, \alpha_0, \beta_0, \varphi) \le 0.99999351$ for all $\varphi \in [0, 1]$. -/
theorem c0Cert_add_normalizedBound_le :
    ∀ φ ∈ Set.Icc (0 : ℝ) 1,
      c0Cert + normalizedBound c0Cert alpha0Cert beta0Cert φ ≤ 99999351 / 100000000 := by
  intro φ hφ
  have hc0 : 0 ≤ c0Cert := by rw [c0Cert_def]; norm_num
  have hc1 : c0Cert ≤ 1 := by rw [c0Cert_def]; norm_num
  have hα0 : 0 ≤ alpha0Cert := by rw [alpha0Cert_def, beta0Cert_def]; norm_num
  have hanc : phi0Anchor ∈ Set.Icc (0 : ℝ) 1 := by rw [phi0Anchor_def]; constructor <;> norm_num
  have htan := normalizedBound_le_tangent (β := beta0Cert) hc0 hc1 hα0 hanc hφ
  have hdiff : |φ - phi0Anchor| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hφ.1, hφ.2, hanc.1, hanc.2]
  have hlin : normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor * (φ - phi0Anchor) ≤
      |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| := by
    calc
      normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor * (φ - phi0Anchor)
          ≤ |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor * (φ - phi0Anchor)| :=
            le_abs_self _
      _ = |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| * |φ - phi0Anchor| :=
            abs_mul _ _
      _ ≤ |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| * 1 :=
            mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      _ = |normalizedBoundDeriv c0Cert alpha0Cert beta0Cert phi0Anchor| := mul_one _
  linarith [c0Cert_add_normalizedBound_add_abs_deriv_le]

/-- Monotone extension of the global envelope certification to all $c \in [0, c_0]$:
$c + B(c, \alpha_0, \beta_0, \varphi) \le 0.99999351$ for all $\varphi \in [0, 1]$. -/
theorem add_normalizedBound_le_of_nonneg_of_le {c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ c0Cert) :
    ∀ φ ∈ Set.Icc (0 : ℝ) 1,
      c + normalizedBound c alpha0Cert beta0Cert φ ≤ 99999351 / 100000000 := by
  intro φ hφ
  have hc0_le1 : c0Cert ≤ 1 := by rw [c0Cert_def]; norm_num
  have hα0 : 0 ≤ alpha0Cert := by rw [alpha0Cert_def, beta0Cert_def]; norm_num
  have hβ0 : 0 ≤ beta0Cert := by rw [beta0Cert_def]; norm_num
  have hmono := normalizedBound_mono_c hc0 hc hc0_le1 hα0 hβ0 hφ
  linarith [c0Cert_add_normalizedBound_le φ hφ]

/-! ### 4. Main Theorems and Joint Intended-Domain Witness (`main.tex:94-96`) -/

/-- Symmetry of `gKernel` under sign reversal of $c$. -/
@[simp, grind =]
lemma gKernel_neg (c T u : ℝ) : gKernel (-c) T u = -gKernel c T u := by
  simp [gKernel_def, Real.sinc_neg, neg_div, mul_neg, neg_mul]

/-- Symmetry of `moMajorantSum` under sign reversal of $c$. -/
@[simp, grind =]
lemma moMajorantSum_neg (c T δ : ℝ) (b : ℕ → ℂ) :
    moMajorantSum (-c) T δ b = moMajorantSum c T δ b := by
  simp [moMajorantSum_def, gKernel_neg]

/-- Uniform bound on $[0, 0.5042]$: there exists $T_0 \ge 2$ such that for every
$c \in [0, c_0]$, $\delta \in [0, 1]$, $T \ge T_0$, and sequence $a : \mathbb{N} \to \mathbb{C}$
with positive denominator $\sum_{k \le T^{1 - \delta}} |a_k|^2 > 0$, we have
`moFunctional c T δ a < 1`. -/
theorem moFunctional_lt_one_of_nonneg_of_le :
    ∃ T₀ ≥ (2 : ℝ), ∀ c ∈ Set.Icc (0 : ℝ) c0Cert, ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ T ≥ T₀,
      ∀ a : ℕ → ℂ, 0 < moDenominator T δ a → moFunctional c T δ a < 1 := by
  have hc0_nn : 0 ≤ c0Cert := by rw [c0Cert_def]; norm_num
  have hc0_le1 : c0Cert ≤ 1 := by rw [c0Cert_def]; norm_num
  have hα0_nn : 0 ≤ alpha0Cert := by rw [alpha0Cert_def, beta0Cert_def]; norm_num
  have h4 : 1 ≤ 4 * alpha0Cert * beta0Cert := by rw [alpha0Cert_def, beta0Cert_def]; norm_num
  set E₀ : ℝ := alpha0Cert * (Real.log 4 + 4) * (2 * c0Cert + Real.pi ^ 2 * c0Cert ^ 3 / 3)
  set gap : ℝ := 1 - 99999351 / 100000000
  have hgap : 0 < gap := by norm_num [gap]
  refine ⟨max 2 (Real.exp ((E₀ + 1) / gap)), le_max_left _ _,
    fun c hc δ hδ T hT a hdenom ↦ ?_⟩
  have hc1 : c ≤ 1 := hc.2.trans hc0_le1
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT1
  have hlogT_ge : (E₀ + 1) / gap ≤ Real.log T := by
    calc
      (E₀ + 1) / gap = Real.log (Real.exp ((E₀ + 1) / gap)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hE₀_lt : E₀ / Real.log T < gap := by
    rw [div_lt_iff₀ hlogT]
    have hmul : E₀ + 1 ≤ gap * Real.log T :=
      ((div_le_iff₀ hgap).mp hlogT_ge).trans_eq (mul_comm _ _)
    linarith
  have hc_err : 2 * c + Real.pi ^ 2 * c ^ 3 / 3 ≤ 2 * c0Cert + Real.pi ^ 2 * c0Cert ^ 3 / 3 := by
    have hpow : c ^ 3 ≤ c0Cert ^ 3 := pow_le_pow_left₀ hc.1 hc.2 3
    gcongr
    exact hc.2
  have hrem_le :
      alpha0Cert * (Real.log 4 + 4) * (2 * c + Real.pi ^ 2 * c ^ 3 / 3) / Real.log T ≤
        E₀ / Real.log T := by
    have hlog4 : 0 ≤ Real.log 4 + 4 := by
      linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hc_err (mul_nonneg hα0_nn hlog4)) hlogT.le
  have hmain := moFunctional_le_add_normalizedBound hc.1 hc1 hα0_nn h4 hT1 hδ.1 hδ.2 a hdenom
    (add_normalizedBound_le_of_nonneg_of_le hc.1 hc.2)
  linarith

/-- Main theorem: if $c < 0.5042$, then for all sufficiently large $T \ge T_0(c) \ge 2$,
every $\delta \in [0, 1]$, and every sequence $a : \mathbb{N} \to \mathbb{C}$ with positive
denominator $\sum_{k \le T^{1 - \delta}} |a_k|^2 > 0$, we have `moFunctional c T δ a < 1`. -/
theorem moFunctional_lt_one_of_lt {c : ℝ} (hc : c < 5042 / 10000) :
    ∃ T₀ ≥ (2 : ℝ), ∀ δ ∈ Set.Icc (0 : ℝ) 1, ∀ T ≥ T₀, ∀ a : ℕ → ℂ,
      0 < moDenominator T δ a → moFunctional c T δ a < 1 := by
  by_cases hc0 : 0 ≤ c
  · obtain ⟨T₀, hT₀, hmain⟩ := moFunctional_lt_one_of_nonneg_of_le
    exact ⟨T₀, hT₀, fun δ hδ T hT a hdenom ↦
      hmain c ⟨hc0, hc.le.trans_eq c0Cert_def.symm⟩ δ hδ T hT a hdenom⟩
  · have hc_neg : c < 0 := lt_of_not_ge hc0
    set C : ℝ := -c
    have hC : 0 < C := neg_pos.mpr hc_neg
    refine ⟨max 2 (Real.exp (C * (Real.log 4 + 4) + 1)), le_max_left _ _,
      fun δ hδ T hT a hdenom ↦ ?_⟩
    have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
    have hT1 : 1 < T := by linarith
    have hlogT : 0 < Real.log T := Real.log_pos hT1
    have hlogT_ge : C * (Real.log 4 + 4) + 1 ≤ Real.log T := by
      calc
        C * (Real.log 4 + 4) + 1 = Real.log (Real.exp (C * (Real.log 4 + 4) + 1)) :=
          (Real.log_exp _).symm
        _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
    have herr_lt : C * (Real.log 4 + 4) / Real.log T < 1 :=
      (div_lt_one hlogT).mpr (by linarith)
    have hy0 : 0 < moCutoff T δ := zero_lt_one.trans_le (one_le_moCutoff hT1.le hδ.2)
    have hS := moMajorantSum_le_section3 hC.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 : ℝ) ≤ 4 * (1 / 2) * (1 / 2)) hT1 hδ.2 (moWeightSeq a)
    have hpt : ∀ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        (1 / 2 : ℝ) * Real.log (moCutoff T δ / (k : ℝ)) + (1 / 2 : ℝ) * Real.log (k : ℝ) +
            (1 / 2 : ℝ) * (Real.log 4 + 4) =
          ((1 - δ) * Real.log T + (Real.log 4 + 4)) / 2 := fun k hk ↦ by
      have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1).ne'
      rw [Real.log_div hy0.ne' hk0, log_moCutoff (zero_lt_one.trans hT1)]
      ring
    have hS_le : moMajorantSum C T δ (moWeightSeq a) ≤
        moDenominator T δ a * (C * (1 - δ) + C * (Real.log 4 + 4) / Real.log T) := by
      calc
        moMajorantSum C T δ (moWeightSeq a)
            ≤ (2 * C / Real.log T) *
                ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
                  (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) *
                    (((1 - δ) * Real.log T + (Real.log 4 + 4)) / 2) := by
              refine hS.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_)
                (by positivity))
              rw [hpt k hk]
        _ = moDenominator T δ a * (C * (1 - δ) + C * (Real.log 4 + 4) / Real.log T) := by
              rw [← Finset.sum_mul, ← moDenominator_eq_weight]
              field_simp [hlogT.ne']
    have hdiv : moMajorantSum C T δ (moWeightSeq a) / moDenominator T δ a ≤
        C * (1 - δ) + C * (Real.log 4 + 4) / Real.log T := (div_le_iff₀ hdenom).mpr (by linarith)
    have hh := moFunctional_le_add_moMajorantSum_div c T δ a hdenom
    have hneg_sum : moMajorantSum c T δ (moWeightSeq a) = moMajorantSum C T δ (moWeightSeq a) := by
      simpa only [C, neg_neg] using (moMajorantSum_neg c T δ (moWeightSeq a)).symm
    rw [hneg_sum] at hh
    have hCδ : 0 ≤ C * δ := mul_nonneg hC.le hδ.1
    have hc_eq : c = -C := by simp [C]
    linarith

/-- Joint intended-domain non-vacuity witness for `moFunctional_lt_one_of_lt`: at
$c = 0.504 \in (1/2, 0.5042)$, $\delta = 1/10 \in (0, 1)$, and the non-constant oscillatory
sequence $a_k = k^{-1/2} e^{i k}$, for all sufficiently large $T \ge T_0 \ge 2$ both
`0 < moDenominator T (1 / 10) a` and `moFunctional (504 / 1000) T (1 / 10) a < 1` hold. -/
theorem thm_duck_intended_domain_witness :
    ∃ T₀ ≥ (2 : ℝ), ∀ T ≥ T₀,
      0 < moDenominator T (1 / 10)
          (fun k : ℕ ↦ ((1 / √(k : ℝ) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * Complex.I)) ∧
        moFunctional (504 / 1000) T (1 / 10)
          (fun k : ℕ ↦ ((1 / √(k : ℝ) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * Complex.I)) < 1 := by
  obtain ⟨T₀, hT₀, hmain⟩ :=
    moFunctional_lt_one_of_lt (by norm_num : (504 / 1000 : ℝ) < 5042 / 10000)
  let a : ℕ → ℂ := fun k ↦ ((1 / √(k : ℝ) : ℝ) : ℂ) * Complex.exp ((k : ℂ) * Complex.I)
  refine ⟨T₀, hT₀, fun T hT ↦ ?_⟩
  have hT1 : 1 ≤ T := by linarith
  have hy1 : 1 ≤ moCutoff T (1 / 10) := one_le_moCutoff hT1 (by norm_num)
  have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊moCutoff T (1 / 10)⌋₊ :=
    Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by exact_mod_cast hy1)⟩
  have ha1 : ‖a 1‖ ^ 2 = 1 := by
    have hnorm : ‖a 1‖ = 1 := by
      simp only [a, Nat.cast_one, Real.sqrt_one, div_one, Complex.ofReal_one, one_mul,
        Complex.norm_exp, Complex.I_re, Real.exp_zero]
    rw [hnorm, one_pow]
  have hdenom : 0 < moDenominator T (1 / 10) a := by
    rw [moDenominator_def]
    have hge := Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖a k‖) h1_mem
    linarith [ha1]
  exact ⟨hdenom, hmain (1 / 10) (by constructor <;> norm_num) T hT a hdenom⟩

end Papers.arxiv_2201_10676

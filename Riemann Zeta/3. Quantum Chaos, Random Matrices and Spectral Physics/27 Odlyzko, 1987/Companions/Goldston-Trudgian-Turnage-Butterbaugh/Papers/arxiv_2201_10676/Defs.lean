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

public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Sum
import Mathlib.NumberTheory.Chebyshev

/-!
# Foundations for the Montgomery–Odlyzko Method (`arXiv:2201.10676`)

This module defines the fundamental kernel, functional, auxiliary sums, and elementary bounds
from Sections 1–2 of Goldston, Trudgian, and Turnage-Butterbaugh, *On the Montgomery–Odlyzko
method regarding gaps between zeros of the zeta-function* (`arXiv:2201.10676`), over canonical
Mathlib types (`ℂ`, `ℝ`, `ArithmeticFunction.vonMangoldt`, `Real.sinc`, `Finset.Icc`).

## Main declarations

* `Papers.«arxiv-2201.10676».gKernel`,
  `Papers.«arxiv-2201.10676».gKernelDeriv`:
  the continuous extension $g(u) = \frac{2c}{\log T}\mathrm{sinc}\!\left(\frac{\pi c \log u}
  {\log T}\right)$ of $\frac{2\sin(\pi c \log u / \log T)}{\pi \log u}$ (`\eqref{gdef}`),
  its pointwise upper bound `\eqref{gbound}`, positivity, and derivative formula/bounds.
* `Papers.«arxiv-2201.10676».moCutoff`,
  `Papers.«arxiv-2201.10676».moDenominator`,
  `Papers.«arxiv-2201.10676».moFunctional`:
  the cutoff $y = T^{1 - \delta}$, $\ell^2$ denominator $\sum_{k \le y} |a_k|^2$, and the
  Montgomery–Odlyzko functional $h(c)$ (`\eqref{gully}`), together with raw-formula equivalence
  `moFunctional_eq_raw`.
* `Papers.«arxiv-2201.10676».moWeightSeq`,
  `Papers.«arxiv-2201.10676».moMajorantSum`,
  `Papers.«arxiv-2201.10676».moS1`,
  `Papers.«arxiv-2201.10676».moS2`,
  `Papers.«arxiv-2201.10676».moH`:
  the weighted sequence $b_k = a_k \sqrt{k}$, majorant sum $S$ (`\eqref{h}`), splitting $S_1, S_2$
  (`\eqref{1ststep}`), inner prime-power sum $H(x)$ (`\eqref{H(x)}`), and divisor-inversion estimate
  `\eqref{S2estimate}`.
* `Papers.«arxiv-2201.10676».vonMangoldtRecipSum`:
  Chebyshev's reciprocal von Mangoldt sum $L(x) = \sum_{n \le x} \Lambda(n) / n$ with the
  explicit elementary estimate $|L(x) - \log x| \le \log 4 + 4$ for $x \ge 1$ (`\eqref{L(x)}`).
* `Papers.«arxiv-2201.10676».sum_Icc_mul_le_comm_divisors`:
  exact finite-sum reindexing $\sum_{k \le y} \sum_{n \le y/k} F(kn, n) =
  \sum_{m \le y} \sum_{n \mid m} F(m, n)$ for $y \ge 0$.

## Source correspondence

* `main.tex`:
  - Section 1 (`\label{gully}`, `\label{gdef}`, lines 81–88 and 89 `y = T^{1-\delta}`): `gKernel`,
    `gKernel_eq_raw`, `moCutoff`, `moDenominator`, `moFunctional`, `moFunctional_eq_raw` (the
    external `[MO]` conditional implication at line 89 linking `h(c)` to `μ` under RH and `λ`
    is background literature not proved in `main.tex`).
  - Section 2 (`\label{h}`, `\label{1ststep}`, `\label{gbound}`, `\label{H(x)}`, `\label{L(x)}`,
    line 135, `\label{S2estimate}`, lines 110–146): `moWeightSeq`, `moMajorantSum`,
    `moFunctional_le_add_moMajorantSum_div`, `moS1`, `moS2`, `moMajorantSum_le_add`,
    `gKernel_le`, `abs_gKernel_le`, `abs_gKernelDeriv_le_cube`, `moH`, `moS1_eq_sum_moH`,
    `vonMangoldtRecipSum`, `abs_vonMangoldtRecipSum_sub_log_le`, `moS2_le`.

## Formalization notes

None in the definitions and bounds in this file; see `README.md#formalization-notes` for
discrepancies in later analytic deductions.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2201_10676

/-! ### 1. Kernel `g(u)` and its derivative bounds (`\eqref{gdef}`, `\eqref{gbound}`) -/

/-- Continuous extension of the Montgomery–Odlyzko kernel
$g(u) = \frac{2c}{\log T}\mathrm{sinc}\!\left(\frac{\pi c \log u}{\log T}\right)$
to $u = 1$, agreeing with $\frac{2\sin(\pi c \log u / \log T)}{\pi \log u}$ for $u > 0, u \ne 1$
and $T > 0, T \ne 1$. -/
noncomputable def gKernel (c T u : ℝ) : ℝ :=
  (2 * c / Real.log T) * Real.sinc (Real.pi * c * Real.log u / Real.log T)

/-- Defining equation for `gKernel`. -/
lemma gKernel_def (c T u : ℝ) :
    gKernel c T u =
      (2 * c / Real.log T) * Real.sinc (Real.pi * c * Real.log u / Real.log T) :=
  rfl

/-- At `u = 1`, the continuous extension `gKernel c T 1` equals `2 * c / Real.log T`. -/
@[simp, grind =]
lemma gKernel_one (c T : ℝ) : gKernel c T 1 = 2 * c / Real.log T := by
  simp [gKernel_def]

/-- For `c = 0`, `gKernel 0 T u = 0`. -/
@[simp, grind =]
lemma gKernel_zero (T u : ℝ) : gKernel 0 T u = 0 := by
  simp [gKernel_def]

/-- Sine-quotient formula for `gKernel c T u` away from `u = 1` when `0 < T`, `T ≠ 1`,
`0 < u`, and `u ≠ 1`. -/
theorem gKernel_eq_raw {c T u : ℝ} (hT0 : 0 < T) (hT1 : T ≠ 1) (hu0 : 0 < u) (hu1 : u ≠ 1) :
    gKernel c T u =
      2 * Real.sin (Real.pi * c * Real.log u / Real.log T) / (Real.pi * Real.log u) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hlogT : Real.log T ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hT0 hT1
    have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu0 hu1
    have harg : Real.pi * c * Real.log u / Real.log T ≠ 0 :=
      div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hlogu) hlogT
    rw [gKernel_def, Real.sinc_of_ne_zero harg]
    field_simp [hlogT, hlogu, hc]

/-- Pointwise bound `|gKernel c T u| ≤ 2 * |c| / Real.log T` for all `c : ℝ`, `1 < T`,
and `u : ℝ`. -/
theorem abs_gKernel_le (c : ℝ) {T : ℝ} (hT : 1 < T) (u : ℝ) :
    |gKernel c T u| ≤ 2 * |c| / Real.log T := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [gKernel_def, abs_mul, abs_div, abs_of_pos hlogT, abs_mul, abs_two]
  calc
    2 * |c| / Real.log T * |Real.sinc (Real.pi * c * Real.log u / Real.log T)|
        ≤ 2 * |c| / Real.log T * 1 := by
          gcongr
          exact Real.abs_sinc_le_one _
    _ = 2 * |c| / Real.log T := mul_one _

/-- Pointwise upper bound `gKernel c T u ≤ 2 * c / Real.log T` for `0 ≤ c` and `1 < T`. -/
theorem gKernel_le {c T : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (u : ℝ) :
    gKernel c T u ≤ 2 * c / Real.log T := by
  calc
    gKernel c T u ≤ |gKernel c T u| := le_abs_self _
    _ ≤ 2 * |c| / Real.log T := abs_gKernel_le c hT u
    _ = 2 * c / Real.log T := by rw [abs_of_nonneg hc]

/-- Positivity of `gKernel` whenever `0 < c`, `1 < T`, `1 ≤ u`, and `c * Real.log u < Real.log T`.
This covers both `1 ≤ u ≤ T` for `0 < c < 1` and `1 ≤ u ≤ T ^ (1 - δ)` for `0 < δ` and
`0 < c ≤ 1`. -/
theorem gKernel_pos {c T u : ℝ} (hc : 0 < c) (hT : 1 < T) (hu : 1 ≤ u)
    (harg : c * Real.log u < Real.log T) : 0 < gKernel c T u := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [gKernel_def]
  refine mul_pos (div_pos (by positivity) hlogT) (Real.sinc_pos ?_)
  rw [abs_of_nonneg (by positivity), div_lt_iff₀ hlogT]
  nlinarith [Real.pi_pos]

/-- Nonnegativity of `gKernel` whenever `0 ≤ c`, `1 < T`, `1 ≤ u`, and
`c * Real.log u ≤ Real.log T`. -/
theorem gKernel_nonneg {c T u : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hu : 1 ≤ u)
    (harg : c * Real.log u ≤ Real.log T) : 0 ≤ gKernel c T u := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
  rw [gKernel_def]
  refine mul_nonneg (div_nonneg (by positivity) hlogT.le) (Real.sinc_nonneg_of_abs_le_pi ?_)
  rw [abs_of_nonneg (by positivity), div_le_iff₀ hlogT]
  nlinarith [Real.pi_pos]

/-- Continuity of `u ↦ gKernel c T u` on `(0, ∞)`. -/
theorem continuousOn_gKernel (c T : ℝ) : ContinuousOn (gKernel c T) (Set.Ioi 0) := by
  refine continuousOn_const.mul (Real.continuous_sinc.comp_continuousOn ?_)
  exact (continuousOn_const.mul (Real.continuousOn_log.mono fun u hu ↦
    ne_of_gt (Set.mem_Ioi.mp hu))).div_const _

private lemma hasDerivAt_sinc_zero : HasDerivAt Real.sinc 0 0 := by
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hmin : 0 < min (Real.pi / 2) (2 * ε) := lt_min Real.pi_div_two_pos (by linarith)
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hmin] with x hx
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hx
  have hxpi : |x| < Real.pi / 2 := hx.trans_le (min_le_left _ _)
  have hxε : |x| < 2 * ε := hx.trans_le (min_le_right _ _)
  have hcos : Real.cos x ≤ Real.sinc x := Real.cos_le_sinc hxpi
  have hsinc1 : Real.sinc x ≤ 1 := Real.sinc_le_one x
  have h1cos : 1 - Real.cos x ≤ x ^ 2 / 2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := x)]
  simp only [Real.sinc_zero, sub_zero, smul_zero, Real.norm_eq_abs]
  calc
    |Real.sinc x - 1| = 1 - Real.sinc x := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hsinc1)]
    _ ≤ 1 - Real.cos x := by linarith
    _ ≤ x ^ 2 / 2 := h1cos
    _ = |x| / 2 * |x| := by rw [← sq_abs]; ring
    _ ≤ ε * |x| := by gcongr; linarith

private lemma hasDerivAt_sinc_all (x : ℝ) :
    HasDerivAt Real.sinc (if x = 0 then 0 else (x * Real.cos x - Real.sin x) / x ^ 2) x := by
  by_cases hx : x = 0
  · subst hx; simpa using hasDerivAt_sinc_zero
  · simpa [hx] using Real.hasDerivAt_sinc_of_ne_zero hx

private lemma abs_mul_cos_sub_sin_le_nonneg {y : ℝ} (hy : 0 ≤ y) :
    |y * Real.cos y - Real.sin y| ≤ y ^ 3 / 3 := by
  have hd : ∀ t : ℝ, HasDerivAt (fun u ↦ Real.sin u - u * Real.cos u) (t * Real.sin t) t :=
    fun t ↦
      ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t))).congr_deriv
        (by simp only [id_eq]; ring)
  have hmono1 : MonotoneOn (fun u ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      have h' : HasDerivAt (fun u ↦ u ^ 3 / 3 - (Real.sin u - u * Real.cos u))
          (t ^ 2 - t * Real.sin t) t :=
        (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)).sub (hd t)
      rw [h'.deriv]
      nlinarith [Real.sin_le ht0]
  have hmono2 : MonotoneOn (fun u ↦ u ^ 3 / 3 + (Real.sin u - u * Real.cos u)) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      have h' : HasDerivAt (fun u ↦ u ^ 3 / 3 + (Real.sin u - u * Real.cos u))
          (t ^ 2 + t * Real.sin t) t :=
        (((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)).add (hd t)
      rw [h'.deriv]
      have hsin : -t ≤ Real.sin t := by
        linarith [(abs_le.mp (Real.abs_sin_le_abs (x := t))).1, abs_of_nonneg ht0]
      nlinarith
  have hv1 := hmono1 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  have hv2 := hmono2 (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hy hy
  simp only [zero_pow (by norm_num : 3 ≠ 0), zero_div, Real.sin_zero, zero_mul, sub_zero,
    add_zero] at hv1 hv2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma abs_mul_cos_sub_sin_le (y : ℝ) : |y * Real.cos y - Real.sin y| ≤ |y| ^ 3 / 3 := by
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact abs_mul_cos_sub_sin_le_nonneg hy
  · have h : |(-y) * Real.cos (-y) - Real.sin (-y)| ≤ (-y) ^ 3 / 3 :=
      abs_mul_cos_sub_sin_le_nonneg (neg_nonneg.mpr hy)
    rw [Real.cos_neg, Real.sin_neg] at h
    rw [abs_of_nonpos hy]
    rwa [show -y * Real.cos y - -Real.sin y = -(y * Real.cos y - Real.sin y) by ring, abs_neg] at h

/-- Explicit derivative of `u ↦ gKernel c T u` for `u > 0`, vanishing at `u = 1`. -/
noncomputable def gKernelDeriv (c T u : ℝ) : ℝ :=
  if u = 1 then 0 else
    (2 * c / Real.log T) *
      (((Real.pi * c * Real.log u / Real.log T) *
          Real.cos (Real.pi * c * Real.log u / Real.log T) -
          Real.sin (Real.pi * c * Real.log u / Real.log T)) /
        (Real.pi * c * Real.log u / Real.log T) ^ 2) *
      (Real.pi * c / (u * Real.log T))

/-- Defining equation for `gKernelDeriv`. -/
lemma gKernelDeriv_def (c T u : ℝ) :
    gKernelDeriv c T u =
      if u = 1 then 0 else
        (2 * c / Real.log T) *
          (((Real.pi * c * Real.log u / Real.log T) *
              Real.cos (Real.pi * c * Real.log u / Real.log T) -
              Real.sin (Real.pi * c * Real.log u / Real.log T)) /
            (Real.pi * c * Real.log u / Real.log T) ^ 2) *
          (Real.pi * c / (u * Real.log T)) :=
  rfl

/-- At `u = 1`, `gKernelDeriv c T 1 = 0`. -/
@[simp, grind =]
lemma gKernelDeriv_one (c T : ℝ) : gKernelDeriv c T 1 = 0 := by
  simp [gKernelDeriv_def]

/-- For `c = 0`, `gKernelDeriv 0 T u = 0`. -/
@[simp, grind =]
lemma gKernelDeriv_zero (T u : ℝ) : gKernelDeriv 0 T u = 0 := by
  simp [gKernelDeriv_def]

/-- For `u > 0`, `u ≠ 1`, `1 < T`, and `c ≠ 0`, `gKernelDeriv` equals the unsimplified
sine-cosine quotient formula. -/
theorem gKernelDeriv_eq_raw {c T u : ℝ} (hc : c ≠ 0) (hT : 1 < T) (hu0 : 0 < u) (hu1 : u ≠ 1) :
    gKernelDeriv c T u =
      (2 / Real.pi) *
        ((Real.cos (Real.pi * c * Real.log u / Real.log T) *
            (Real.pi * c * Real.log u / Real.log T) -
            Real.sin (Real.pi * c * Real.log u / Real.log T)) /
          (u * Real.log u ^ 2)) := by
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu0 hu1
  have hu : u ≠ 0 := hu0.ne'
  rw [gKernelDeriv_def, ite_eq_right hu1]
  field_simp [hc, hlogT, hlogu, hu]

/-- `u ↦ gKernel c T u` has derivative `gKernelDeriv c T u` at every `u > 0` when `1 < T`. -/
theorem hasDerivAt_gKernel (c : ℝ) {T u : ℝ} (hT : 1 < T) (hu : 0 < u) :
    HasDerivAt (gKernel c T) (gKernelDeriv c T u) u := by
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  by_cases hc : c = 0
  · subst hc
    rw [gKernelDeriv_zero]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp)
  · have harg : HasDerivAt (fun v : ℝ ↦ Real.pi * c * Real.log v / Real.log T)
        (Real.pi * c / (u * Real.log T)) u := by
      have hl := ((Real.hasDerivAt_log hu.ne').const_mul (Real.pi * c)).div_const (Real.log T)
      refine hl.congr_deriv ?_
      field_simp [hu.ne', hlogT]
    have hs := ((hasDerivAt_sinc_all _).comp u harg).const_mul (2 * c / Real.log T)
    refine hs.congr_deriv ?_
    by_cases hu1 : u = 1
    · subst hu1; simp [gKernelDeriv_def]
    · have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
      have hne : Real.pi * c * Real.log u / Real.log T ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hlogu) hlogT
      rw [gKernelDeriv_def, ite_eq_right hu1, ite_eq_right hne]
      ring

/-- Cubic bound on `|gKernelDeriv c T u|` for all `c : ℝ`, `1 < T`, and `0 < u`:
$|g'(u)| \le \frac{2 \pi^2 |c|^3}{3} \frac{|\log u|}{u (\log T)^3}$. -/
theorem abs_gKernelDeriv_le_cube (c : ℝ) {T u : ℝ} (hT : 1 < T) (hu : 0 < u) :
    |gKernelDeriv c T u| ≤
      (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * |Real.log u| / (u * Real.log T ^ 3) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  by_cases hc : c = 0
  · subst hc; simp [gKernelDeriv_def]
  · by_cases hu1 : u = 1
    · subst hu1; simp [gKernelDeriv_def]
    · have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
      set x : ℝ := Real.pi * c * Real.log u / Real.log T
      have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hlogu) hlogT.ne'
      have hxabs : |x| = Real.pi * |c| * |Real.log u| / Real.log T := by
        simp only [x, abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hlogT]
      have hdiv_x : |((Real.pi * c * Real.log u / Real.log T) *
            Real.cos (Real.pi * c * Real.log u / Real.log T) -
            Real.sin (Real.pi * c * Real.log u / Real.log T)) /
            (Real.pi * c * Real.log u / Real.log T) ^ 2| =
          |x * Real.cos x - Real.sin x| / |x| ^ 2 :=
        by rw [abs_div, abs_pow]
      rw [gKernelDeriv_def, ite_eq_right hu1, abs_mul, abs_mul, hdiv_x]
      calc
        |2 * c / Real.log T| * (|x * Real.cos x - Real.sin x| / |x| ^ 2) *
            |Real.pi * c / (u * Real.log T)|
            ≤ |2 * c / Real.log T| * ((|x| ^ 3 / 3) / |x| ^ 2) *
                |Real.pi * c / (u * Real.log T)| := by
              gcongr
              exact abs_mul_cos_sub_sin_le x
        _ = (2 * |c| / Real.log T) * (|x| / 3) * (Real.pi * |c| / (u * Real.log T)) := by
              have hxpos : 0 < |x| := abs_pos.mpr hx0
              have hxdiv : (|x| ^ 3 / 3) / |x| ^ 2 = |x| / 3 := by field_simp [hxpos.ne']
              have hA : |2 * c / Real.log T| = 2 * |c| / Real.log T := by
                simp [abs_div, abs_mul, abs_of_pos hlogT]
              have hB : |Real.pi * c / (u * Real.log T)| = Real.pi * |c| / (u * Real.log T) := by
                simp [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hu, abs_of_pos hlogT]
              rw [hxdiv, hA, hB]
        _ = (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * |Real.log u| / (u * Real.log T ^ 3) := by
              rw [hxabs]
              field_simp [hu.ne', hlogT.ne']

/-- Global $O(c^2 / (u \log^2 T))$ derivative bound on `|gKernelDeriv c T u|` valid for all
`c : ℝ`, `1 < T`, and `0 < u`. -/
theorem abs_gKernelDeriv_le (c : ℝ) {T u : ℝ} (hT : 1 < T) (hu : 0 < u) :
    |gKernelDeriv c T u| ≤ 2 * Real.pi * c ^ 2 / (u * Real.log T ^ 2) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  by_cases hc : c = 0
  · subst hc; simp [gKernelDeriv_def]
  · by_cases hu1 : u = 1
    · subst hu1
      simp only [gKernelDeriv_one, abs_zero]
      positivity [Real.pi_pos]
    · have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu hu1
      set x : ℝ := Real.pi * c * Real.log u / Real.log T
      have hx0 : x ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hlogu) hlogT.ne'
      have hsinc_d : |x * Real.cos x - Real.sin x| / |x| ^ 2 ≤ 1 := by
        rcases le_or_gt |x| 3 with hx3 | hx3
        · have hxpos : 0 < |x| := abs_pos.mpr hx0
          calc
            |x * Real.cos x - Real.sin x| / |x| ^ 2 ≤ (|x| ^ 3 / 3) / |x| ^ 2 := by
              gcongr; exact abs_mul_cos_sub_sin_le x
            _ = |x| / 3 := by field_simp [hxpos.ne']
            _ ≤ 1 := by linarith
        · have htri : |x * Real.cos x - Real.sin x| ≤ 2 * |x| := by
            calc
              |x * Real.cos x - Real.sin x| ≤ |x * Real.cos x| + |Real.sin x| := abs_sub _ _
              _ = |x| * |Real.cos x| + |Real.sin x| := by rw [abs_mul]
              _ ≤ |x| * 1 + 1 := add_le_add
                  (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one x) (abs_nonneg x))
                  (Real.abs_sin_le_one x)
              _ ≤ 2 * |x| := by linarith
          calc
            |x * Real.cos x - Real.sin x| / |x| ^ 2 ≤ (2 * |x|) / |x| ^ 2 := by gcongr
            _ = 2 / |x| := by field_simp [hx0]
            _ ≤ 1 := by rw [div_le_one (abs_pos.mpr hx0)]; linarith
      have hdiv_x : |((Real.pi * c * Real.log u / Real.log T) *
            Real.cos (Real.pi * c * Real.log u / Real.log T) -
            Real.sin (Real.pi * c * Real.log u / Real.log T)) /
            (Real.pi * c * Real.log u / Real.log T) ^ 2| =
          |x * Real.cos x - Real.sin x| / |x| ^ 2 :=
        by rw [abs_div, abs_pow]
      rw [gKernelDeriv_def, ite_eq_right hu1, abs_mul, abs_mul, hdiv_x]
      calc
        |2 * c / Real.log T| * (|x * Real.cos x - Real.sin x| / |x| ^ 2) *
            |Real.pi * c / (u * Real.log T)|
            ≤ |2 * c / Real.log T| * 1 * |Real.pi * c / (u * Real.log T)| := by gcongr
        _ = (2 * |c| / Real.log T) * (Real.pi * |c| / (u * Real.log T)) := by
              have hA : |2 * c / Real.log T| = 2 * |c| / Real.log T := by
                simp [abs_div, abs_mul, abs_of_pos hlogT]
              have hB : |Real.pi * c / (u * Real.log T)| = Real.pi * |c| / (u * Real.log T) := by
                simp [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hu, abs_of_pos hlogT]
              rw [mul_one, hA, hB]
        _ = 2 * Real.pi * c ^ 2 / (u * Real.log T ^ 2) := by
              rw [show c ^ 2 = |c| ^ 2 by rw [sq_abs]]
              field_simp [hu.ne', hlogT.ne']

/-- Continuity of `gKernelDeriv c T` on `(0, ∞)` when `1 < T`. -/
theorem continuousOn_gKernelDeriv (c : ℝ) {T : ℝ} (hT : 1 < T) :
    ContinuousOn (gKernelDeriv c T) (Set.Ioi 0) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  by_cases hc : c = 0
  · refine (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi 0)).congr
      fun u _ ↦ ?_
    simp [hc]
  · intro u hu
    have hu0 : 0 < u := Set.mem_Ioi.mp hu
    by_cases hu1 : u = 1
    · subst hu1
      have hdom : Tendsto (fun v : ℝ ↦
          (2 * (2 * Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T ^ 3) * |Real.log v|)
          (𝓝 (1 : ℝ)) (𝓝 0) := by
        have hcont : ContinuousAt (fun v : ℝ ↦
            (2 * (2 * Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T ^ 3) * |Real.log v|) 1 :=
          continuousAt_const.mul ((Real.continuousAt_log one_ne_zero).abs)
        simpa [Real.log_one] using hcont.tendsto
      have htend : Tendsto (gKernelDeriv c T) (𝓝 (1 : ℝ)) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ hdom
        filter_upwards [Ioo_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)
          (by norm_num : (1 : ℝ) < 2)] with v hv
        have hv0 : 0 < v := by linarith [hv.1]
        have hinv : v⁻¹ ≤ 2 := by rw [inv_le_comm₀ hv0 zero_lt_two]; linarith [hv.1]
        have hcube := abs_gKernelDeriv_le_cube c hT hv0
        rw [Real.norm_eq_abs]
        calc
          |gKernelDeriv c T v|
              ≤ (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * |Real.log v| / (v * Real.log T ^ 3) := hcube
          _ = ((2 * Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T ^ 3) * v⁻¹ * |Real.log v| := by
              ring
          _ ≤ ((2 * Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T ^ 3) * 2 * |Real.log v| := by
              gcongr
          _ = (2 * (2 * Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T ^ 3) * |Real.log v| := by ring
      rw [ContinuousWithinAt, gKernelDeriv_one]
      exact htend.mono_left nhdsWithin_le_nhds
    · have hc_at : ContinuousAt (fun v : ℝ ↦
          (2 * c / Real.log T) *
            (((Real.pi * c * Real.log v / Real.log T) *
                Real.cos (Real.pi * c * Real.log v / Real.log T) -
                Real.sin (Real.pi * c * Real.log v / Real.log T)) /
              (Real.pi * c * Real.log v / Real.log T) ^ 2) *
            (Real.pi * c / (v * Real.log T))) u := by
        have hlogu : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu0 hu1
        have harg : Real.pi * c * Real.log u / Real.log T ≠ 0 :=
          div_ne_zero (mul_ne_zero (mul_ne_zero Real.pi_ne_zero hc) hlogu) hlogT.ne'
        have hden1 : (Real.pi * c * Real.log u / Real.log T) ^ 2 ≠ 0 := pow_ne_zero 2 harg
        have hden2 : u * Real.log T ≠ 0 := mul_ne_zero hu0.ne' hlogT.ne'
        have hu_ne : u ≠ 0 := hu0.ne'
        fun_prop (disch := assumption)
      have hev : (fun v : ℝ ↦
          (2 * c / Real.log T) *
            (((Real.pi * c * Real.log v / Real.log T) *
                Real.cos (Real.pi * c * Real.log v / Real.log T) -
                Real.sin (Real.pi * c * Real.log v / Real.log T)) /
              (Real.pi * c * Real.log v / Real.log T) ^ 2) *
            (Real.pi * c / (v * Real.log T))) =ᶠ[𝓝 u] gKernelDeriv c T := by
        filter_upwards [eventually_ne_nhds hu1] with v hv1
        rw [gKernelDeriv_def, ite_eq_right hv1]
      exact ((hc_at.congr hev).continuousWithinAt)

/-! ### 2. Hyperbolic summation reindexing and cutoff (`y = T^{1 - δ}`, `\eqref{gully}`) -/

/-- Exact divisor-inversion reindexing for `0 ≤ y`:
$\sum_{k \le y} \sum_{n \le y/k} F(kn, n) = \sum_{m \le y} \sum_{n \mid m} F(m, n)$. -/
theorem sum_Icc_mul_le_comm_divisors {y : ℝ} (hy : 0 ≤ y) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊, F (k * n) n) =
      ∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ m.divisors, F m n := by
  have hL :
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊, F (k * n) n) =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).sigma (fun k ↦ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊),
          F (p.1 * p.2) p.2 :=
    Finset.sum_sigma' (Finset.Icc 1 ⌊y⌋₊) (fun k ↦ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊)
      (fun k n ↦ F (k * n) n)
  have hR :
      (∑ m ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ m.divisors, F m n) =
        ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).sigma Nat.divisors, F q.1 q.2 :=
    Finset.sum_sigma' (Finset.Icc 1 ⌊y⌋₊) Nat.divisors F
  rw [hL, hR]
  refine Finset.sum_bij' (fun p _ ↦ ⟨p.1 * p.2, p.2⟩) (fun q _ ↦ ⟨q.1 / q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hk1, hkN⟩, ⟨hn1, hn_fl⟩⟩
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkn_le_y : ((k * n : ℕ) : ℝ) ≤ y := by
      have hn_real : (n : ℝ) ≤ y / (k : ℝ) :=
        (Nat.le_floor_iff (div_nonneg hy hk0.le)).mp hn_fl
      have hmul : (n : ℝ) * (k : ℝ) ≤ y := (le_div_iff₀ hk0).mp hn_real
      push_cast
      linarith
    exact ⟨⟨Nat.mul_pos hk1 hn1, Nat.le_floor hkn_le_y⟩,
      ⟨dvd_mul_left n k, mul_ne_zero (by omega) (by omega)⟩⟩
  · rintro ⟨m, n⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hm1, hmN⟩, ⟨hdvd, hm0⟩⟩
    have hn1 : 1 ≤ n := Nat.pos_of_dvd_of_pos hdvd hm1
    have hmn1 : 1 ≤ m / n := Nat.div_pos (Nat.le_of_dvd hm1 hdvd) hn1
    have hmnN : m / n ≤ ⌊y⌋₊ := (Nat.div_le_self m n).trans hmN
    have hq0 : 0 < ((m / n : ℕ) : ℝ) := Nat.cast_pos.mpr hmn1
    have hmul_eq : (m / n) * n = m := Nat.div_mul_cancel hdvd
    have hn_le : (n : ℝ) ≤ y / ((m / n : ℕ) : ℝ) := by
      rw [le_div_iff₀ hq0]
      calc
        (n : ℝ) * ((m / n : ℕ) : ℝ) = (m : ℝ) := by
          norm_cast; rw [mul_comm, hmul_eq]
        _ ≤ (⌊y⌋₊ : ℝ) := Nat.cast_le.mpr hmN
        _ ≤ y := Nat.floor_le hy
    exact ⟨⟨hmn1, hmnN⟩, ⟨hn1, Nat.le_floor hn_le⟩⟩
  · rintro ⟨k, n⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    ext <;> dsimp
    · exact Nat.mul_div_cancel k hp.2.1
    · rfl
  · rintro ⟨m, n⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq
    ext <;> dsimp
    · exact Nat.div_mul_cancel hq.2.1
    · rfl
  · intro _ _; rfl

/-- Product-filter reformulation of `∑_{k ≤ y} ∑_{n ≤ y/k} F k n` for `0 ≤ y`. -/
theorem sum_Icc_mul_le_eq_filter {y : ℝ} (hy : 0 ≤ y) (F : ℕ → ℕ → ℝ) :
    (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊, F k n) =
      ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊ ×ˢ Finset.Icc 1 ⌊y⌋₊).filter (fun p ↦ p.1 * p.2 ≤ ⌊y⌋₊),
        F p.1 p.2 := by
  have hL :
      (∑ k ∈ Finset.Icc 1 ⌊y⌋₊, ∑ n ∈ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊, F k n) =
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).sigma (fun k ↦ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊),
          F p.1 p.2 :=
    Finset.sum_sigma' (Finset.Icc 1 ⌊y⌋₊) (fun k ↦ Finset.Icc 1 ⌊y / (k : ℝ)⌋₊) F
  rw [hL]
  refine Finset.sum_bij' (fun p _ ↦ (p.1, p.2)) (fun q _ ↦ ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨k, n⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    rcases hp with ⟨⟨hk1, hkN⟩, ⟨hn1, hn_fl⟩⟩
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hn_real : (n : ℝ) ≤ y / (k : ℝ) := (Nat.le_floor_iff (div_nonneg hy hk0.le)).mp hn_fl
    have hkn_le_y : ((k * n : ℕ) : ℝ) ≤ y := by
      have hmul : (n : ℝ) * (k : ℝ) ≤ y := (le_div_iff₀ hk0).mp hn_real
      push_cast
      linarith
    have hknN : k * n ≤ ⌊y⌋₊ := Nat.le_floor hkn_le_y
    have hnN : n ≤ ⌊y⌋₊ := (Nat.le_mul_of_pos_left n hk1).trans hknN
    exact ⟨⟨⟨hk1, hkN⟩, ⟨hn1, hnN⟩⟩, hknN⟩
  · rintro ⟨k, n⟩ hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_sigma] at hq ⊢
    rcases hq with ⟨⟨⟨hk1, hkN⟩, ⟨hn1, _⟩⟩, hknN⟩
    have hk0 : 0 < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hkn_le_y : ((k * n : ℕ) : ℝ) ≤ y := (Nat.cast_le.mpr hknN).trans (Nat.floor_le hy)
    push_cast at hkn_le_y
    have hn_le : (n : ℝ) ≤ y / (k : ℝ) := by
      rw [le_div_iff₀ hk0]
      linarith
    exact ⟨⟨hk1, hkN⟩, ⟨hn1, Nat.le_floor hn_le⟩⟩
  · intro _ _; rfl
  · intro _ _; rfl
  · intro _ _; rfl

/-- The Montgomery–Odlyzko truncation parameter `y = T ^ (1 - δ)`. -/
noncomputable def moCutoff (T δ : ℝ) : ℝ :=
  T ^ (1 - δ)

/-- Defining equation for `moCutoff`. -/
lemma moCutoff_def (T δ : ℝ) : moCutoff T δ = T ^ (1 - δ) :=
  rfl

/-- At `δ = 0`, `moCutoff T 0 = T`. -/
@[simp, grind =]
lemma moCutoff_zero (T : ℝ) : moCutoff T 0 = T := by
  simp [moCutoff_def]

/-- For `1 ≤ T` and `δ ≤ 1`, `1 ≤ moCutoff T δ`. -/
theorem one_le_moCutoff {T δ : ℝ} (hT : 1 ≤ T) (hδ : δ ≤ 1) : 1 ≤ moCutoff T δ :=
  Real.one_le_rpow hT (sub_nonneg.mpr hδ)

/-- For `1 < T` and `δ < 1`, `1 < moCutoff T δ`. -/
theorem one_lt_moCutoff {T δ : ℝ} (hT : 1 < T) (hδ : δ < 1) : 1 < moCutoff T δ :=
  Real.one_lt_rpow hT (sub_pos.mpr hδ)

/-- For `1 ≤ T` and `0 ≤ δ`, `moCutoff T δ ≤ T`. -/
theorem moCutoff_le {T δ : ℝ} (hT : 1 ≤ T) (hδ : 0 ≤ δ) : moCutoff T δ ≤ T := by
  simpa [moCutoff_def] using Real.rpow_le_rpow_of_exponent_le hT (by linarith : 1 - δ ≤ 1)

/-- Logarithm of the cutoff: `Real.log (moCutoff T δ) = (1 - δ) * Real.log T` for `0 < T`. -/
lemma log_moCutoff {T : ℝ} (hT : 0 < T) (δ : ℝ) :
    Real.log (moCutoff T δ) = (1 - δ) * Real.log T := by
  rw [moCutoff_def, Real.log_rpow hT]

/-- Normalization denominator $\sum_{k \le y} |a_k|^2$ in the Montgomery–Odlyzko functional. -/
noncomputable def moDenominator (T δ : ℝ) (a : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ‖a k‖ ^ 2

/-- Defining equation for `moDenominator`. -/
lemma moDenominator_def (T δ : ℝ) (a : ℕ → ℂ) :
    moDenominator T δ a = ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ‖a k‖ ^ 2 :=
  rfl

/-- `moDenominator` is always nonnegative. -/
theorem moDenominator_nonneg (T δ : ℝ) (a : ℕ → ℂ) : 0 ≤ moDenominator T δ a :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The Montgomery–Odlyzko functional $h(c)$ for cutoff $y = T^{1 - \delta}$ and complex sequence
`a`. Callers should guard against denominator vanishing with `0 < moDenominator T δ a`. -/
noncomputable def moFunctional (c T δ : ℝ) (a : ℕ → ℂ) : ℝ :=
  c - (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
      (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) /
    moDenominator T δ a

/-- Defining equation for `moFunctional`. -/
lemma moFunctional_def (c T δ : ℝ) (a : ℕ → ℂ) :
    moFunctional c T δ a =
      c - (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) /
        moDenominator T δ a :=
  rfl

/-- Equivalence between `moFunctional` and the unextended hyperbolic sine-quotient formula
for all `1 < T` (since the `n = 1` summand vanishes via `Λ 1 = 0`). -/
theorem moFunctional_eq_raw {c T : ℝ} (hT : 1 < T) (δ : ℝ) (a : ℕ → ℂ) :
    moFunctional c T δ a =
      c - (∑ p ∈ (Finset.Icc 1 ⌊moCutoff T δ⌋₊ ×ˢ Finset.Icc 1 ⌊moCutoff T δ⌋₊).filter
            (fun p ↦ p.1 * p.2 ≤ ⌊moCutoff T δ⌋₊),
          (a p.1 * starRingEnd ℂ (a (p.1 * p.2))).re *
            (2 * Real.sin (Real.pi * c * Real.log p.2 / Real.log T) / (Real.pi * Real.log p.2)) *
            (Λ p.2 / √(p.2 : ℝ))) /
        moDenominator T δ a := by
  have hy0 : 0 ≤ moCutoff T δ := Real.rpow_nonneg (zero_le_one.trans hT.le) _
  have hsum :
      (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) =
      ∑ p ∈ (Finset.Icc 1 ⌊moCutoff T δ⌋₊ ×ˢ Finset.Icc 1 ⌊moCutoff T δ⌋₊).filter
            (fun p ↦ p.1 * p.2 ≤ ⌊moCutoff T δ⌋₊),
          (a p.1 * starRingEnd ℂ (a (p.1 * p.2))).re *
            (2 * Real.sin (Real.pi * c * Real.log p.2 / Real.log T) / (Real.pi * Real.log p.2)) *
            (Λ p.2 / √(p.2 : ℝ)) := by
    rw [sum_Icc_mul_le_eq_filter hy0 (fun k n ↦
      (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ)))]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    rcases eq_or_lt_of_le hp.1.2.1 with hp1 | hp1
    · rw [← hp1]
      simp [ArithmeticFunction.vonMangoldt_apply_one]
    · have hp_gt : (1 : ℝ) < (p.2 : ℝ) := by exact_mod_cast hp1
      rw [gKernel_eq_raw (zero_lt_one.trans hT) hT.ne' (zero_lt_one.trans hp_gt) hp_gt.ne']
  rw [moFunctional_def, hsum]

/-- Weighted sequence $b_k = a_k \sqrt{k}$ inverting $a_k = b_k k^{-1/2}$. -/
noncomputable def moWeightSeq (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  a k * (√(k : ℝ) : ℂ)

/-- Defining equation for `moWeightSeq`. -/
lemma moWeightSeq_def (a : ℕ → ℂ) (k : ℕ) : moWeightSeq a k = a k * (√(k : ℝ) : ℂ) :=
  rfl

/-- Norm identity `‖moWeightSeq a k‖ = ‖a k‖ * √(k : ℝ)`. -/
@[simp, grind =]
lemma norm_moWeightSeq (a : ℕ → ℂ) (k : ℕ) : ‖moWeightSeq a k‖ = ‖a k‖ * √(k : ℝ) := by
  rw [moWeightSeq_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Denominator identity `moDenominator T δ a = ∑ k ∈ Icc 1 ⌊y⌋₊, ‖moWeightSeq a k‖ ^ 2 / k`. -/
theorem moDenominator_eq_weight (T δ : ℝ) (a : ℕ → ℂ) :
    moDenominator T δ a =
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ‖moWeightSeq a k‖ ^ 2 / (k : ℝ) := by
  rw [moDenominator_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  rw [norm_moWeightSeq, mul_pow, Real.sq_sqrt hkpos.le, mul_div_cancel_right₀ _ hkpos.ne']

/-- Majorant sum $S = \sum_{kn \le y} \frac{|b_k| |b_{kn}| |g(n)| \Lambda(n)}{kn}$. -/
noncomputable def moMajorantSum (c T δ : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
      (‖b k‖ * ‖b (k * n)‖ * |gKernel c T n| * Λ n) / ((k : ℝ) * n)

/-- Defining equation for `moMajorantSum`. -/
lemma moMajorantSum_def (c T δ : ℝ) (b : ℕ → ℂ) :
    moMajorantSum c T δ b =
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖b k‖ * ‖b (k * n)‖ * |gKernel c T n| * Λ n) / ((k : ℝ) * n) :=
  rfl

/-- `moMajorantSum` is always nonnegative. -/
theorem moMajorantSum_nonneg (c T δ : ℝ) (b : ℕ → ℂ) : 0 ≤ moMajorantSum c T δ b := by
  refine Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun n _ ↦ ?_
  have hlam : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  positivity

/-- Hence `|moMajorantSum c T δ b| = moMajorantSum c T δ b`. -/
@[simp, grind =]
theorem abs_moMajorantSum (c T δ : ℝ) (b : ℕ → ℂ) :
    |moMajorantSum c T δ b| = moMajorantSum c T δ b :=
  abs_of_nonneg (moMajorantSum_nonneg c T δ b)

/-- Upper triangle-inequality bound: for `0 < moDenominator T δ a`,
$h(c) \le c + \frac{S}{\sum_{k \le y} |a_k|^2}$. -/
theorem moFunctional_le_add_moMajorantSum_div (c T δ : ℝ) (a : ℕ → ℂ)
    (hdenom : 0 < moDenominator T δ a) :
    moFunctional c T δ a ≤
      c + moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a := by
  have hnum :
      -(∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) ≤
      moMajorantSum c T δ (moWeightSeq a) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlam : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hre : -((a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) ≤
        ‖a k‖ * ‖a (k * n)‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
      calc
        -((a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ)))
            ≤ |(a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))| :=
              neg_le_abs _
        _ = |(a k * starRingEnd ℂ (a (k * n))).re| * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
              rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam (Real.sqrt_nonneg _))]
        _ ≤ ‖a k * starRingEnd ℂ (a (k * n))‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
              gcongr
              exact Complex.abs_re_le_norm _
        _ = ‖a k‖ * ‖a (k * n)‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
              rw [norm_mul, Complex.norm_conj]
    have heq :
        (‖moWeightSeq a k‖ * ‖moWeightSeq a (k * n)‖ * |gKernel c T n| * Λ n) / ((k : ℝ) * n) =
        ‖a k‖ * ‖a (k * n)‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
      rw [norm_moWeightSeq, norm_moWeightSeq, Nat.cast_mul, Real.sqrt_mul hkpos.le]
      have hsqk : √(k : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hkpos).ne'
      have hsqn : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hnpos).ne'
      have hkn0 : (k : ℝ) * (n : ℝ) ≠ 0 := mul_ne_zero hkpos.ne' hnpos.ne'
      field_simp [hsqk, hsqn, hkn0]
      rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hnpos.le]
      ring
    exact hre.trans_eq heq.symm
  rw [moFunctional_def, sub_eq_add_neg, ← neg_div]
  exact add_le_add_right (div_le_div_of_nonneg_right hnum hdenom.le) c

/-- First AM-GM sum $S_1 = \sum_{kn \le y} \frac{|b_k|^2}{k} |g(n)| \frac{\Lambda(n)}{n}$. -/
noncomputable def moS1 (c T δ : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
      (‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))

/-- Defining equation for `moS1`. -/
lemma moS1_def (c T δ : ℝ) (b : ℕ → ℂ) :
    moS1 c T δ b =
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ)) :=
  rfl

/-- Second AM-GM sum $S_2 = \sum_{kn \le y} \frac{|b_{kn}|^2}{kn} |g(n)| \Lambda(n)$. -/
noncomputable def moS2 (c T δ : ℝ) (b : ℕ → ℂ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
    ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
      (‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * |gKernel c T n| * Λ n

/-- Defining equation for `moS2`. -/
lemma moS2_def (c T δ : ℝ) (b : ℕ → ℂ) :
    moS2 c T δ b =
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * |gKernel c T n| * Λ n :=
  rfl

/-- Weighted AM-GM split: for `0 ≤ α` and `1 ≤ 4 * α * β` (whence automatically `0 < β`),
`moMajorantSum c T δ b ≤ α * moS1 c T δ b + β * moS2 c T δ b`. -/
theorem moMajorantSum_le_add {α β : ℝ} (hα : 0 ≤ α) (h4 : 1 ≤ 4 * α * β)
    (c T δ : ℝ) (b : ℕ → ℂ) :
    moMajorantSum c T δ b ≤ α * moS1 c T δ b + β * moS2 c T δ b := by
  have amgm (x y : ℝ) : x * y ≤ α * x ^ 2 + β * y ^ 2 := by
    have hsq : 0 ≤ 4 * α * (α * x ^ 2 + β * y ^ 2 - x * y) := by
      have hid : 4 * α * (α * x ^ 2 + β * y ^ 2 - x * y) =
          (2 * α * x - y) ^ 2 + (4 * α * β - 1) * y ^ 2 := by ring
      rw [hid]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by linarith) (sq_nonneg _))
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · linarith
    · linarith [(mul_nonneg_iff_of_pos_left (by positivity : 0 < 4 * α)).mp hsq]
  rw [moMajorantSum_def, moS1_def, moS2_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
  have hwt : 0 ≤ |gKernel c T n| * Λ n / ((k : ℝ) * n) :=
    div_nonneg (mul_nonneg (abs_nonneg _) ArithmeticFunction.vonMangoldt_nonneg) (by positivity)
  have h1 : ‖b k‖ * ‖b (k * n)‖ ≤ α * ‖b k‖ ^ 2 + β * ‖b (k * n)‖ ^ 2 := amgm _ _
  calc
    (‖b k‖ * ‖b (k * n)‖ * |gKernel c T n| * Λ n) / ((k : ℝ) * n)
        = (‖b k‖ * ‖b (k * n)‖) * (|gKernel c T n| * Λ n / ((k : ℝ) * n)) := by ring
    _ ≤ (α * ‖b k‖ ^ 2 + β * ‖b (k * n)‖ ^ 2) * (|gKernel c T n| * Λ n / ((k : ℝ) * n)) :=
        mul_le_mul_of_nonneg_right h1 hwt
    _ = α * ((‖b k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))) +
          β * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * |gKernel c T n| * Λ n) := by
        field_simp [hkpos.ne', hnpos.ne']

/-! ### 3. Inner sum `H(x)`, `S₁` identity, and `S₂` bound (`\eqref{H(x)}`, `\eqref{S2estimate}`) -/

/-- Inner prime-power sum $H(x) = \sum_{n \le x} g(n) \frac{\Lambda(n)}{n}$. -/
noncomputable def moH (c T x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gKernel c T n * (Λ n / (n : ℝ))

/-- Defining equation for `moH`. -/
lemma moH_def (c T x : ℝ) :
    moH c T x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gKernel c T n * (Λ n / (n : ℝ)) :=
  rfl

/-- `moH c T x = 0` for `x < 1`. -/
@[simp, grind =]
lemma moH_of_lt_one (c T : ℝ) {x : ℝ} (hx : x < 1) : moH c T x = 0 := by
  simp [moH_def, Nat.floor_eq_zero.mpr hx]

/-- Factorization of `moS1`: whenever `0 ≤ c`, `1 < T`, `δ ≤ 1`, and `c * (1 - δ) ≤ 1`
(in particular for `0 ≤ c ≤ 1` and `0 ≤ δ ≤ 1`), `gKernel c T n ≥ 0` on `1 ≤ n ≤ y`, so
`moS1 c T δ b = ∑ k ∈ Icc 1 ⌊y⌋₊, (‖b k‖ ^ 2 / k) * moH c T (y / k)`. -/
theorem moS1_eq_sum_moH {c T δ : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hδ1 : δ ≤ 1)
    (hcδ : c * (1 - δ) ≤ 1) (b : ℕ → ℂ) :
    moS1 c T δ b =
      ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊,
        (‖b k‖ ^ 2 / (k : ℝ)) * moH c T (moCutoff T δ / (k : ℝ)) := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hlogT : 0 < Real.log T := Real.log_pos hT
  rw [moS1_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
  rw [moH_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ (n : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
  have hn_le : (n : ℝ) ≤ moCutoff T δ := by
    have hk_pos : 0 < (k : ℝ) := by linarith
    have hfl : (n : ℝ) ≤ moCutoff T δ / (k : ℝ) :=
      (Nat.le_floor_iff (div_nonneg (by linarith) hk_pos.le)).mp (Finset.mem_Icc.mp hn).2
    exact hfl.trans (div_le_self (by linarith) hk1)
  have hlog_n : c * Real.log (n : ℝ) ≤ Real.log T := by
    calc
      c * Real.log (n : ℝ) ≤ c * Real.log (moCutoff T δ) := by
        gcongr
      _ = c * (1 - δ) * Real.log T := by rw [log_moCutoff (zero_lt_one.trans hT), mul_assoc]
      _ ≤ 1 * Real.log T := by gcongr
      _ = Real.log T := one_mul _
  rw [abs_of_nonneg (gKernel_nonneg hc hT hn1 hlog_n)]
  ring

/-- Upper bound on `moS2`: for `0 ≤ c`, `1 < T`, and `δ ≤ 1`,
$S_2 \le \frac{2c}{\log T} \sum_{k \le y} \frac{|b_k|^2}{k} \log k$. -/
theorem moS2_le {c T δ : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hδ1 : δ ≤ 1) (b : ℕ → ℂ) :
    moS2 c T δ b ≤
      (2 * c / Real.log T) *
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖b k‖ ^ 2 / (k : ℝ)) * Real.log (k : ℝ) := by
  have hy0 : 0 ≤ moCutoff T δ := zero_le_one.trans (one_le_moCutoff hT.le hδ1)
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hg : ∀ k n : ℕ, (‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * |gKernel c T n| * Λ n ≤
      (2 * c / Real.log T) * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n) := by
    intro k n
    have hnn : 0 ≤ (‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n :=
      mul_nonneg (div_nonneg (sq_nonneg _) (by positivity)) ArithmeticFunction.vonMangoldt_nonneg
    calc
      (‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * |gKernel c T n| * Λ n
          = |gKernel c T n| * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n) := by ring
      _ ≤ (2 * |c| / Real.log T) * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n) :=
          mul_le_mul_of_nonneg_right (abs_gKernel_le c hT n) hnn
      _ = (2 * c / Real.log T) * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n) := by
          rw [abs_of_nonneg hc]
  calc
    moS2 c T δ b
        ≤ ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
            (2 * c / Real.log T) * ((‖b (k * n)‖ ^ 2 / ((k : ℝ) * n)) * Λ n) := by
          rw [moS2_def]
          exact Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun n _ ↦ hg k n
    _ = (2 * c / Real.log T) *
          ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
            (‖b (k * n)‖ ^ 2 / (((k * n : ℕ) : ℝ))) * Λ n := by
          simp_rw [← Finset.mul_sum, Nat.cast_mul]
    _ = (2 * c / Real.log T) *
          ∑ m ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ∑ n ∈ m.divisors,
            (‖b m‖ ^ 2 / (m : ℝ)) * Λ n := by
          congr 1
          exact sum_Icc_mul_le_comm_divisors hy0
            (fun m n ↦ (‖b m‖ ^ 2 / (m : ℝ)) * Λ n)
    _ = (2 * c / Real.log T) *
          ∑ m ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖b m‖ ^ 2 / (m : ℝ)) * Real.log (m : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum]

/-! ### 4. Chebyshev's reciprocal sum `L(x)` (`\eqref{L(x)}`) -/

/-- Chebyshev's reciprocal von Mangoldt sum $L(x) = \sum_{n \le x} \frac{\Lambda(n)}{n}$. -/
noncomputable def vonMangoldtRecipSum (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ)

/-- Defining equation for `vonMangoldtRecipSum`. -/
lemma vonMangoldtRecipSum_def (x : ℝ) :
    vonMangoldtRecipSum x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Λ n / (n : ℝ) :=
  rfl

/-- `vonMangoldtRecipSum x = 0` for `x < 2` (since `Λ 1 = 0`). -/
@[simp, grind =]
lemma vonMangoldtRecipSum_of_lt_two {x : ℝ} (hx : x < 2) : vonMangoldtRecipSum x = 0 := by
  rw [vonMangoldtRecipSum_def]
  refine Finset.sum_eq_zero fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  by_cases hx0 : 0 ≤ x
  · have hn2 : n < 2 :=
      (Finset.mem_Icc.mp hn).2.trans_lt ((Nat.floor_lt hx0).mpr (by exact_mod_cast hx))
    have hn_eq : n = 1 := by omega
    subst hn_eq
    simp [ArithmeticFunction.vonMangoldt_apply_one]
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_of_nonpos (le_of_not_ge hx0)
    have hle := (Finset.mem_Icc.mp hn).2
    omega

/-- Monotonicity of `vonMangoldtRecipSum`. -/
theorem monotone_vonMangoldtRecipSum : Monotone vonMangoldtRecipSum := fun _ _ hxy ↦ by
  rw [vonMangoldtRecipSum_def, vonMangoldtRecipSum_def]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.floor_mono hxy))
    fun _ _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- Nonnegativity of `vonMangoldtRecipSum`. -/
theorem vonMangoldtRecipSum_nonneg (x : ℝ) : 0 ≤ vonMangoldtRecipSum x :=
  Finset.sum_nonneg fun _ _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)

/-- Equivalence with `Ioc 0 ⌊x⌋₊` indexing. -/
lemma vonMangoldtRecipSum_eq_Ioc (x : ℝ) :
    vonMangoldtRecipSum x = ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, Λ n / (n : ℝ) := by
  rw [vonMangoldtRecipSum_def, show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]

/-- Elementary Chebyshev estimate: for all `1 ≤ x`, $|L(x) - \log x| \le \log 4 + 4$. -/
theorem abs_vonMangoldtRecipSum_sub_log_le {x : ℝ} (hx : 1 ≤ x) :
    |vonMangoldtRecipSum x - Real.log x| ≤ Real.log 4 + 4 := by
  have hlog4_ge : 1 ≤ Real.log 4 := by
    have h3 : (3 : ℝ) ≤ 4 := by norm_num
    have hexp : Real.exp 1 ≤ 3 := by
      have h := Real.exp_one_lt_d9
      linarith
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) (hexp.trans h3)
  rcases lt_or_ge x 2 with hx2 | hx2
  · rw [vonMangoldtRecipSum_of_lt_two hx2, zero_sub, abs_neg,
      abs_of_nonneg (Real.log_nonneg hx)]
    have hlog2 : Real.log 2 ≤ 1 := by
      have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc
        Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h
        _ = 1 := Real.log_exp 1
    linarith [Real.log_le_log (by linarith) hx2.le]
  · let N : ℕ := ⌊x⌋₊
    have hx0 : 0 ≤ x := by linarith
    have hN2 : 2 ≤ N := Nat.le_floor hx2
    have hN1 : 1 ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hN0 : 0 < (N : ℝ) := by linarith
    have hNx : (N : ℝ) ≤ x := Nat.floor_le hx0
    have hxN1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcheb : (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) =
        ∑ d ∈ Finset.Ioc 0 N, Λ d * ((N / d : ℕ) : ℝ) := by
      have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum Λ N
      rwa [ArithmeticFunction.vonMangoldt_mul_zeta] at h
    have hlower_N : (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) ≤
        (N : ℝ) * ∑ d ∈ Finset.Ioc 0 N, Λ d / (d : ℝ) := by
      rw [hcheb, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hd).1
      have hdiv : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) :=
        (le_div_iff₀ hd0).mpr (by exact_mod_cast Nat.div_mul_le_self N d)
      calc
        Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
        _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
    have hupper_N : (N : ℝ) * (∑ d ∈ Finset.Ioc 0 N, Λ d / (d : ℝ)) ≤
        (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) + Chebyshev.psi (N : ℝ) := by
      have hpsi : Chebyshev.psi (N : ℝ) = ∑ d ∈ Finset.Ioc 0 N, Λ d := by
        rw [Chebyshev.psi, Nat.floor_natCast]
      rw [hcheb, hpsi, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun d hd ↦ ?_
      have hd_nat : 0 < d := (Finset.mem_Ioc.mp hd).1
      have hd0 : 0 < (d : ℝ) := by exact_mod_cast hd_nat
      have hdiv : (N : ℝ) / (d : ℝ) ≤ ((N / d : ℕ) : ℝ) + 1 := by
        rw [div_le_iff₀ hd0]
        have hle : (N : ℝ) ≤ (d : ℝ) * (((N / d : ℕ) : ℝ) + 1) := by
          exact_mod_cast (Nat.lt_mul_div_succ N hd_nat).le
        linarith
      calc
        (N : ℝ) * (Λ d / (d : ℝ)) = Λ d * ((N : ℝ) / (d : ℝ)) := by ring
        _ ≤ Λ d * (((N / d : ℕ) : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hdiv ArithmeticFunction.vonMangoldt_nonneg
        _ = Λ d * ((N / d : ℕ) : ℝ) + Λ d := by ring
    have hvon_lo : Real.log (N : ℝ) - 1 ≤ vonMangoldtRecipSum x := by
      rw [vonMangoldtRecipSum_eq_Ioc, ← mul_le_mul_iff_right₀ hN0]
      nlinarith [Real.le_sum_log_nat N, hlower_N]
    have hvon_hi : vonMangoldtRecipSum x ≤ Real.log (N : ℝ) + Real.log 4 + 4 := by
      have hsum_up : (∑ n ∈ Finset.Ioc 0 N, Real.log (n : ℝ)) ≤ (N : ℝ) * Real.log (N : ℝ) := by
        simpa using Real.sum_log_le' hN1
      rw [vonMangoldtRecipSum_eq_Ioc, ← mul_le_mul_iff_right₀ hN0]
      nlinarith [hsum_up, Chebyshev.psi_le_const_mul_self hN0.le, hupper_N]
    have hlogNx_le : Real.log (N : ℝ) ≤ Real.log x := Real.log_le_log hN0 hNx
    have hlogx_sub : Real.log x - Real.log (N : ℝ) ≤ 1 / 2 := by
      calc
        Real.log x - Real.log (N : ℝ) = Real.log (x / (N : ℝ)) :=
          (Real.log_div (by linarith) hN0.ne').symm
        _ ≤ x / (N : ℝ) - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN0)
        _ ≤ 1 / (N : ℝ) := by
          rw [div_sub_one hN0.ne', div_le_div_iff_of_pos_right hN0]; linarith
        _ ≤ 1 / 2 := by gcongr; exact_mod_cast hN2
    rw [abs_le]
    constructor <;> linarith

end Papers.arxiv_2201_10676

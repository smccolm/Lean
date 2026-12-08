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
import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2201_10676.TaylorBounds

/-!
# Conrey–Ghosh–Gonek Large-Gap Lower Bounds (`arXiv:2201.10676`)

Formalizes the Conrey–Ghosh–Gonek large-gap asymptotic lower bounds on `moFunctional`
(`main.tex:98–107`), the global $\pi / 2$ bound giving $c > 2 + \sqrt{3}$ (`3.74`), and the
rigorous threshold certifications at $c \ge 5.5603$ (`6.2`) and $c \ge 3.6748$ (with truncated
$< 1$ witnesses at $5.5602$ and $3.6747$).

## Main declarations

* `Papers.«arxiv-2201.10676».sub_moMajorantSum_div_le_moFunctional`:
  lower-bound analogue of `\eqref{h}`.
* `Papers.«arxiv-2201.10676».cggAbsSincIntegral`,
  `Papers.«arxiv-2201.10676».cggAbsSincIntegral_eq`,
  `Papers.«arxiv-2201.10676».cggAbsSincIntegral_pos`,
  `Papers.«arxiv-2201.10676».moFunctional_ge_cgg_abs_sinc`:
  first CGG bound (`main.tex:100`) with explicit $O_c(1 / \log T)$ error via piecewise Abel
  summation.
* `Papers.«arxiv-2201.10676».cggSincSqIntegral`,
  `Papers.«arxiv-2201.10676».cggSincSqIntegral_eq_sin_div_sq`,
  `Papers.«arxiv-2201.10676».cggSincSqIntegral_pos`,
  `Papers.«arxiv-2201.10676».moFunctional_ge_cgg_sinc_sq`:
  second CGG bound (`main.tex:104`) with explicit $O_c(1 / \sqrt{\log T})$ error via
  Cauchy–Schwarz.
* `Papers.«arxiv-2201.10676».integral_sinc_sq_eq_sineIntegral_sub`,
  `Papers.«arxiv-2201.10676».integral_sinc_sq_le_pi_div_two`,
  `Papers.«arxiv-2201.10676».cggSincSqIntegral_le_pi_div_two`,
  `Papers.«arxiv-2201.10676».cgg_sinc_sq_rhs_gt_one_of_gt_two_add_sqrt_three`,
  `Papers.«arxiv-2201.10676».cgg_sinc_sq_rhs_gt_one_of_ge_374`:
  antiderivative of `Real.sinc ^ 2`, $\pi / 2$ bound, and $2 + \sqrt{3}$ (`3.74`) threshold.
* `Papers.«arxiv-2201.10676».cggMargin1`,
  `Papers.«arxiv-2201.10676».cggMargin2`,
  `Papers.«arxiv-2201.10676».strictMonoOn_cggMargin1`,
  `Papers.«arxiv-2201.10676».strictMonoOn_cggMargin2`,
  `Papers.«arxiv-2201.10676».cgg_abs_sinc_rhs_gt_one`,
  `Papers.«arxiv-2201.10676».cgg_abs_sinc_rhs_gt_one_of_ge_62`,
  `Papers.«arxiv-2201.10676».cgg_abs_sinc_rhs_lt_one_at_55602`,
  `Papers.«arxiv-2201.10676».cgg_sinc_sq_rhs_gt_one`,
  `Papers.«arxiv-2201.10676».cgg_sinc_sq_rhs_lt_one_at_36747`,
  `Papers.«arxiv-2201.10676».moFunctional_gt_one_of_cgg_abs_sinc`,
  `Papers.«arxiv-2201.10676».moFunctional_gt_one_of_cgg_sinc_sq`,
  `Papers.«arxiv-2201.10676».moFunctional_gt_one_witness_four`:
  margin monotonicity on $[2, \infty)$, threshold certifications, truncated witnesses, and
  asymptotic `1 < moFunctional c T δ a` theorems with non-vacuity witness at `c = 4`, `δ = 1/10`.

## Source correspondence

* `main.tex` (Section 1, lines 98–107): `\label{h}` lower analogue,
  displays at lines 100 and 104 (formalized with explicit $O_c(1 / \log T)$ and
  $O_c(1 / \sqrt{\log T})$ remainders in `moFunctional_ge_cgg_abs_sinc` and
  `moFunctional_ge_cgg_sinc_sq`), and large-gap thresholds `6.2`, `3.74`, `5.5602...`,
  `3.6747...`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2201_10676

/-! ### 1. Lower-Bound Analogue of `\eqref{h}` -/

/-- Lower-bound triangle inequality for `moFunctional`: for `0 < moDenominator T δ a`,
$c - \frac{S}{\sum_{k \le y} |a_k|^2} \le h(c)$. -/
theorem sub_moMajorantSum_div_le_moFunctional (c T δ : ℝ) (a : ℕ → ℂ)
    (hdenom : 0 < moDenominator T δ a) :
    c - moMajorantSum c T δ (moWeightSeq a) / moDenominator T δ a ≤ moFunctional c T δ a := by
  have hnum : (∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
        (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))) ≤
      moMajorantSum c T δ (moWeightSeq a) := by
    rw [moMajorantSum_def]
    refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum fun n hn ↦ ?_
    have hkpos : 0 < (k : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hk).1
    have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    have hlam : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
    have hre : (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ)) ≤
        ‖a k‖ * ‖a (k * n)‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
      calc (a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))
          ≤ |(a k * starRingEnd ℂ (a (k * n))).re * gKernel c T n * (Λ n / √(n : ℝ))| :=
            le_abs_self _
        _ = |(a k * starRingEnd ℂ (a (k * n))).re| * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam (Real.sqrt_nonneg _))]
        _ ≤ ‖a k * starRingEnd ℂ (a (k * n))‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
            gcongr; exact Complex.abs_re_le_norm _
        _ = ‖a k‖ * ‖a (k * n)‖ * |gKernel c T n| * (Λ n / √(n : ℝ)) := by
            rw [norm_mul, Complex.norm_conj]
    refine hre.trans_eq ?_
    rw [norm_moWeightSeq, norm_moWeightSeq, Nat.cast_mul, Real.sqrt_mul hkpos.le]
    field_simp [(Real.sqrt_pos.mpr hkpos).ne', (Real.sqrt_pos.mpr hnpos).ne',
      mul_ne_zero hkpos.ne' hnpos.ne']
    rw [Real.sq_sqrt hkpos.le, Real.sq_sqrt hnpos.le]; ring
  rw [moFunctional_def]; exact sub_le_sub_left (div_le_div_of_nonneg_right hnum hdenom.le) c

/-! ### 2. First CGG Bound via Piecewise Abel Summation (`main.tex:100`) -/

/-- The integral $\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv$ appearing in the first
Conrey–Ghosh–Gonek large-gap lower bound. -/
noncomputable def cggAbsSincIntegral (c : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..1, |Real.sin (Real.pi * c * v)| / v

/-- Defining equation for `cggAbsSincIntegral`. -/
lemma cggAbsSincIntegral_def (c : ℝ) :
    cggAbsSincIntegral c = ∫ v in (0 : ℝ)..1, |Real.sin (Real.pi * c * v)| / v := rfl

/-- At `c = 0`, `cggAbsSincIntegral 0 = 0`. -/
@[simp, grind =]
lemma cggAbsSincIntegral_zero : cggAbsSincIntegral 0 = 0 := by simp [cggAbsSincIntegral_def]

/-- Change-of-variables identity: for `0 ≤ c`,
$\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv = \int_0^{\pi c} |\mathrm{sinc}(u)|\,du$. -/
theorem cggAbsSincIntegral_eq {c : ℝ} (hc : 0 ≤ c) :
    cggAbsSincIntegral c = ∫ u in (0 : ℝ)..(Real.pi * c), |Real.sinc u| := by
  rcases hc.eq_or_lt with rfl | hc0
  · simp
  · have hpc : 0 < Real.pi * c := mul_pos Real.pi_pos hc0
    have hcongr : cggAbsSincIntegral c =
        ∫ v in (0 : ℝ)..1, (Real.pi * c) * |Real.sinc (Real.pi * c * v)| := by
      rw [cggAbsSincIntegral_def]
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun v hv ↦ ?_)
      rw [Set.uIoc_of_le zero_le_one] at hv
      have harg0 : Real.pi * c * v ≠ 0 := mul_ne_zero hpc.ne' hv.1.ne'
      have hsin : Real.sin (Real.pi * c * v) =
          (Real.pi * c * v) * Real.sinc (Real.pi * c * v) := by
        rw [Real.sinc_of_ne_zero harg0, mul_div_cancel₀ _ harg0]
      rw [hsin, abs_mul, abs_of_pos (mul_pos hpc hv.1)]; field_simp [hv.1.ne']
    rw [hcongr, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 1)
      (fun u : ℝ ↦ |Real.sinc u|) hpc.ne'
    simp only [mul_zero, mul_one, smul_eq_mul] at hsub
    rw [hsub, ← mul_assoc, mul_inv_cancel₀ hpc.ne', one_mul]

/-- Positivity of `cggAbsSincIntegral c` for `0 < c`. -/
theorem cggAbsSincIntegral_pos {c : ℝ} (hc : 0 < c) : 0 < cggAbsSincIntegral c := by
  rw [cggAbsSincIntegral_eq hc.le]
  exact intervalIntegral.integral_pos (mul_pos Real.pi_pos hc)
    (continuous_abs.comp Real.continuous_sinc).continuousOn (fun _ _ ↦ abs_nonneg _)
    ⟨0, Set.left_mem_Icc.mpr (mul_pos Real.pi_pos hc).le, by simp⟩

private lemma hasDerivAt_log_arg {c T u : ℝ} (hT : 1 < T) (hu : 0 < u) :
    HasDerivAt (fun v : ℝ ↦ Real.pi * c * Real.log v / Real.log T)
      (Real.pi * c / (u * Real.log T)) u :=
  (((Real.hasDerivAt_log hu.ne').const_mul (Real.pi * c)).div_const _).congr_deriv
    (by field_simp [hu.ne', (Real.log_pos hT).ne'])

private lemma integral_sinc_comp_log_div_le {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_nn : ∀ t, 0 ≤ f t) {c T x : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hx : 1 ≤ x) (hxT : x ≤ T) :
    ∫ u in (1 : ℝ)..x, ((2 * c / Real.log T) * f (Real.pi * c * Real.log u / Real.log T)) / u ≤
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi * c), f s := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, f s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (f t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt
  have harg_cont : ContinuousOn (fun u : ℝ ↦ Real.pi * c * Real.log u / Real.log T)
      (Set.Icc 1 x) := (continuousOn_const.mul (Real.continuousOn_log.mono
        fun u (hu : u ∈ Set.Icc (1 : ℝ) x) ↦ (zero_lt_one.trans_le hu.1).ne')).div_const _
  have hint : IntervalIntegrable
      (fun u : ℝ ↦ ((2 * c / Real.log T) * f (Real.pi * c * Real.log u / Real.log T)) / u)
      volume 1 x :=
    ((continuousOn_const.mul (hf_cont.comp_continuousOn harg_cont)).div continuousOn_id
      fun u (hu : u ∈ Set.Icc (1 : ℝ) x) ↦
        (zero_lt_one.trans_le hu.1).ne').intervalIntegrable_of_Icc hx
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ (2 / Real.pi) * F (Real.pi * c * Real.log u / Real.log T)) (a := 1) (b := x)
    (fun u hu ↦ by
      rw [Set.uIcc_of_le hx] at hu; have hu0 : 0 < u := zero_lt_one.trans_le hu.1
      exact (((hF_deriv _).comp u (hasDerivAt_log_arg hT hu0)).const_mul _).congr_deriv
        (by field_simp [Real.pi_ne_zero, hlogT.ne', hu0.ne'])) hint
  have heval : (∫ u in (1 : ℝ)..x,
        ((2 * c / Real.log T) * f (Real.pi * c * Real.log u / Real.log T)) / u) =
      (2 / Real.pi) * ∫ s in (0 : ℝ)..(Real.pi * c * Real.log x / Real.log T), f s := by
    simpa [F, Real.log_one] using hftc
  rw [heval]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_interval le_rfl
    (by positivity [Real.pi_pos, Real.log_nonneg hx]) ((div_le_iff₀ hlogT).mpr
      (mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hx) hxT)
        (mul_nonneg Real.pi_pos.le hc))) (ae_of_all _ hf_nn) (hf_cont.intervalIntegrable _ _))
    (by positivity [Real.pi_pos])

private lemma integral_abs_gKernel_div_le {c T x : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hx : 1 ≤ x)
    (hxT : x ≤ T) :
    ∫ u in (1 : ℝ)..x, |gKernel c T u| / u ≤ (2 / Real.pi) * cggAbsSincIntegral c := by
  have heq : (fun u : ℝ ↦ |gKernel c T u| / u) = fun u : ℝ ↦
      ((2 * c / Real.log T) * |Real.sinc (Real.pi * c * Real.log u / Real.log T)|) / u := by
    funext u
    rw [gKernel_def, abs_mul, abs_of_nonneg (div_nonneg (by linarith) (Real.log_pos hT).le)]
  rw [heq, cggAbsSincIntegral_eq hc]
  exact integral_sinc_comp_log_div_le (continuous_abs.comp Real.continuous_sinc)
    (fun _ ↦ abs_nonneg _) hc hT hx hxT

private lemma abs_sinc_eq_neg_one_pow_mul_sinc {k : ℕ} {θ : ℝ}
    (hlo : (k : ℝ) * Real.pi ≤ θ) (hhi : θ ≤ ((k + 1 : ℕ) : ℝ) * Real.pi) :
    |Real.sinc θ| = (-1 : ℝ) ^ k * Real.sinc θ := by
  have hpow : ((-1 : ℝ) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hsin_nn : 0 ≤ (-1 : ℝ) ^ k * Real.sin θ := by
    rw [show θ = (θ - (k : ℝ) * Real.pi) + (k : ℝ) * Real.pi by ring, Real.sin_add_nat_mul_pi,
      ← mul_assoc, ← sq, hpow, one_mul]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hlo) (by push_cast at hhi; linarith)
  have h_abs : |Real.sin θ| = (-1 : ℝ) ^ k * Real.sin θ := by
    rw [← abs_of_nonneg hsin_nn, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  by_cases h0 : θ = 0
  · subst h0
    obtain rfl : k = 0 := by
      by_contra hk
      linarith [mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)) Real.pi_pos]
    simp
  · have hθ0 : 0 < θ := lt_of_le_of_ne
      ((mul_nonneg (Nat.cast_nonneg _) Real.pi_pos.le).trans hlo) (Ne.symm h0)
    rw [Real.sinc_of_ne_zero hθ0.ne', abs_div, abs_of_pos hθ0, h_abs, mul_div_assoc]

private lemma sum_Ioc_sub_sum_Ioc {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc 0 b, f n) - ∑ n ∈ Finset.Ioc 0 a, f n = ∑ n ∈ Finset.Ioc a b, f n := by
  rw [← show Finset.Ioc 0 b \ Finset.Ioc 0 a = Finset.Ioc a b by
    ext n; simp only [Finset.mem_sdiff, Finset.mem_Ioc]; omega,
    Finset.sum_sdiff_eq_sub (Finset.Ioc_subset_Ioc_right hab)]

private lemma integral_abs_gKernelDeriv_le {c T x : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hx : 1 ≤ x)
    (hxT : x ≤ T) :
    (∫ u in (1 : ℝ)..x, |gKernelDeriv c T u|) ≤ 2 * Real.pi * c ^ 2 / Real.log T := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ |gKernelDeriv c T t|) volume 1 x :=
    ((continuous_abs.comp_continuousOn (continuousOn_gKernelDeriv c hT)).mono
      fun t (ht : t ∈ Set.Icc (1 : ℝ) x) ↦
        Set.mem_Ioi.mpr (zero_lt_one.trans_le ht.1)).intervalIntegrable_of_Icc hx
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ (2 * Real.pi * c ^ 2 / Real.log T ^ 2) * t⁻¹)
      volume 1 x :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc (1 : ℝ) x) ↦
      (zero_lt_one.trans_le ht.1).ne')).intervalIntegrable_of_Icc hx
  have hm := intervalIntegral.integral_mono_on hx hi1 hi2 fun t ht ↦ by
    have ht0 : 0 < t := zero_lt_one.trans_le ht.1
    exact (abs_gKernelDeriv_le c hT ht0).trans_eq (by field_simp [ht0.ne', hlogT.ne'])
  have hval : (∫ t in (1 : ℝ)..x, (2 * Real.pi * c ^ 2 / Real.log T ^ 2) * t⁻¹) =
      (2 * Real.pi * c ^ 2 / Real.log T ^ 2) * Real.log x := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith), div_one]
  calc (∫ u in (1 : ℝ)..x, |gKernelDeriv c T u|)
      ≤ (2 * Real.pi * c ^ 2 / Real.log T ^ 2) * Real.log x := hm.trans_eq hval
    _ ≤ (2 * Real.pi * c ^ 2 / Real.log T ^ 2) * Real.log T :=
        mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hx) hxT)
          (by positivity [Real.pi_pos, hc])
    _ = 2 * Real.pi * c ^ 2 / Real.log T := by field_simp [hlogT.ne']

private lemma abs_sum_Ioc_abs_gKernel_step {c T x : ℝ} (hc : 0 < c) (hT : 1 < T) (hx : 1 ≤ x)
    (k : ℕ) :
    let w : ℕ → ℝ := fun j ↦ min x (T ^ ((j : ℝ) / c))
    |∑ n ∈ Finset.Ioc ⌊w k⌋₊ ⌊w (k + 1)⌋₊, |gKernel c T n| * (Λ n / (n : ℝ)) -
        ∫ u in (w k)..(w (k + 1)), |gKernel c T u| / u| ≤
      (Real.log 4 + 4) *
        (4 * c / Real.log T + ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u|) := by
  intro w
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := zero_lt_one.trans hT
  have hw_ge1 : ∀ j, 1 ≤ w j := fun j ↦
    le_min hx (Real.one_le_rpow hT.le (div_nonneg (Nat.cast_nonneg _) hc.le))
  have hw_mono : w k ≤ w (k + 1) := min_le_min le_rfl
    (Real.rpow_le_rpow_of_exponent_le hT.le (by gcongr; norm_num))
  have hC : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  rcases le_or_gt x (T ^ ((k : ℝ) / c)) with hle | hlt
  · have hwk : w k = x := min_eq_left hle
    have hwk1 : w (k + 1) = x := min_eq_left (hle.trans
      (Real.rpow_le_rpow_of_exponent_le hT.le (by gcongr; norm_num)))
    rw [hwk, hwk1]
    simp only [Finset.Ioc_self, Finset.sum_empty, intervalIntegral.integral_same, sub_self,
      abs_zero, add_zero]; positivity
  · have hwk : w k = T ^ ((k : ℝ) / c) := min_eq_right hlt.le
    have hsign : ∀ u ∈ Set.Icc (w k) (w (k + 1)),
        |gKernel c T u| = (-1 : ℝ) ^ k * gKernel c T u := fun u hu ↦ by
      have hu_pos : 0 < u := zero_lt_one.trans_le ((hw_ge1 k).trans hu.1)
      have hlo_log : ((k : ℝ) / c) * Real.log T ≤ Real.log u := by
        simpa only [Real.log_rpow hT0] using
          Real.log_le_log (Real.rpow_pos_of_pos hT0 _) (hwk ▸ hu.1)
      have hhi_log : Real.log u ≤ (((k + 1 : ℕ) : ℝ) / c) * Real.log T := by
        simpa only [Real.log_rpow hT0] using
          Real.log_le_log hu_pos (hu.2.trans (min_le_right _ _))
      have hlo_θ : (k : ℝ) * Real.pi ≤ Real.pi * c * Real.log u / Real.log T := by
        rw [le_div_iff₀ hlogT]
        exact (by field_simp [hc.ne'] : (k : ℝ) * Real.pi * Real.log T =
          Real.pi * c * (((k : ℝ) / c) * Real.log T)).trans_le (by gcongr)
      have hhi_θ : Real.pi * c * Real.log u / Real.log T ≤ ((k + 1 : ℕ) : ℝ) * Real.pi := by
        rw [div_le_iff₀ hlogT]
        exact (by gcongr : Real.pi * c * Real.log u ≤
          Real.pi * c * ((((k + 1 : ℕ) : ℝ) / c) * Real.log T)).trans_eq (by field_simp [hc.ne'])
      rw [gKernel_def, abs_mul, abs_of_pos (div_pos (by positivity) hlogT),
        abs_sinc_eq_neg_one_pow_mul_sinc hlo_θ hhi_θ]; ring
    have hsum_eq : (∑ n ∈ Finset.Ioc ⌊w k⌋₊ ⌊w (k + 1)⌋₊, |gKernel c T n| * (Λ n / (n : ℝ))) =
        ∑ n ∈ Finset.Ioc ⌊w k⌋₊ ⌊w (k + 1)⌋₊, ((-1 : ℝ) ^ k * gKernel c T n) * (Λ n / (n : ℝ)) :=
      Finset.sum_congr rfl fun n hn ↦ by
        have h2 : ((⌊w k⌋₊ + 1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1
        push_cast at h2
        exact congrArg (· * _) (hsign n ⟨by linarith [Nat.lt_floor_add_one (w k)],
          (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans
            (Nat.floor_le (zero_le_one.trans (hw_ge1 (k + 1))))⟩)
    have hint_eq : (∫ u in (w k)..(w (k + 1)), |gKernel c T u| / u) =
        ∫ u in (w k)..(w (k + 1)), ((-1 : ℝ) ^ k * gKernel c T u) / u :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [Set.uIcc_of_le hw_mono] at hu; rw [hsign u hu]
    have habel := abs_sum_Ioc_mul_vonMangoldt_div_sub_integral_le (hw_ge1 k) hw_mono
      (f := fun u : ℝ ↦ (-1 : ℝ) ^ k * gKernel c T u)
      (f' := fun u : ℝ ↦ (-1 : ℝ) ^ k * gKernelDeriv c T u)
      (fun t ht ↦ (hasDerivAt_gKernel c hT
        (zero_lt_one.trans_le ((hw_ge1 k).trans ht.1))).const_mul _)
      (continuousOn_const.mul ((continuousOn_gKernelDeriv c hT).mono fun t
        (ht : t ∈ Set.Icc (w k) (w (k + 1))) ↦
        Set.mem_Ioi.mpr (zero_lt_one.trans_le ((hw_ge1 k).trans ht.1))))
    rw [hsum_eq, hint_eq]
    refine habel.trans (mul_le_mul_of_nonneg_left ?_ hC)
    have hbd : ∀ u, |(-1 : ℝ) ^ k * gKernel c T u| ≤ 2 * c / Real.log T := fun u ↦ by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      simpa [abs_of_nonneg hc.le] using abs_gKernel_le c hT u
    have h3 : (∫ t in (w k)..(w (k + 1)), |(-1 : ℝ) ^ k * gKernelDeriv c T t|) =
        ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u| :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h3]
    have h1 := hbd (w (k + 1)); have h2 := hbd (w k)
    calc |(-1 : ℝ) ^ k * gKernel c T (w (k + 1))| + |(-1 : ℝ) ^ k * gKernel c T (w k)| +
          ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u|
        ≤ 2 * c / Real.log T + 2 * c / Real.log T +
            ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u| := by gcongr
      _ = 4 * c / Real.log T + ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u| := by ring

private lemma abs_sum_Icc_abs_gKernel_mul_vonMangoldt_div_sub_integral_le {c T x : ℝ}
    (hc : 0 < c) (hT : 1 < T) (hx : 1 ≤ x) (hxT : x ≤ T) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |gKernel c T n| * (Λ n / (n : ℝ)) -
        ∫ u in (1 : ℝ)..x, |gKernel c T u| / u| ≤
      (Real.log 4 + 4) * (4 * c * (c + 1) + 2 * Real.pi * c ^ 2) / Real.log T := by
  let N : ℕ := Nat.ceil c
  let w : ℕ → ℝ := fun k ↦ min x (T ^ ((k : ℝ) / c))
  have hw0 : w 0 = 1 := by simp [w, zero_div, Real.rpow_zero, hx]
  have hwN : w N = x := min_eq_left (hxT.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hT.le
      ((one_le_div hc).mpr (Nat.le_ceil c))))
  have hw_ge1 : ∀ k, 1 ≤ w k := fun k ↦
    le_min hx (Real.one_le_rpow hT.le (div_nonneg (Nat.cast_nonneg _) hc.le))
  have hw_mono : ∀ k, w k ≤ w (k + 1) := fun k ↦
    min_le_min le_rfl (Real.rpow_le_rpow_of_exponent_le hT.le (by gcongr; norm_num))
  let P : ℕ → ℝ := fun m ↦ ∑ n ∈ Finset.Ioc 0 m, |gKernel c T n| * (Λ n / (n : ℝ))
  have hP1 : P ⌊w 0⌋₊ = 0 := by
    have hIoc1 : Finset.Ioc 0 ⌊w 0⌋₊ = {1} := by rw [hw0, Nat.floor_one]; rfl
    simp [P, hIoc1, ArithmeticFunction.vonMangoldt_apply_one]
  have hsum_tel : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |gKernel c T n| * (Λ n / (n : ℝ))) =
      ∑ k ∈ Finset.range N, (P ⌊w (k + 1)⌋₊ - P ⌊w k⌋₊) := by
    rw [Finset.sum_range_sub (fun k ↦ P ⌊w k⌋₊) N, hP1, sub_zero, hwN,
      show (1 : ℕ) = 0 + 1 from rfl, Finset.Icc_add_one_left_eq_Ioc]
  have hint_tel : (∫ u in (1 : ℝ)..x, |gKernel c T u| / u) =
      ∑ k ∈ Finset.range N, ∫ u in (w k)..(w (k + 1)), |gKernel c T u| / u := by
    rw [← hw0, ← hwN]
    refine (intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_).symm
    exact (((continuous_abs.comp_continuousOn (continuousOn_gKernel c T)).div continuousOn_id
      fun _ ht ↦ (Set.mem_Ioi.mp ht).ne').mono fun t ht ↦ by
        rw [Set.uIcc_of_le (hw_mono k)] at ht
        exact Set.mem_Ioi.mpr (zero_lt_one.trans_le ((hw_ge1 k).trans ht.1))).intervalIntegrable
  have hint_deriv_tel : (∑ k ∈ Finset.range N, ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u|) =
      ∫ u in (1 : ℝ)..x, |gKernelDeriv c T u| := by
    rw [← hw0, ← hwN]
    refine intervalIntegral.sum_integral_adjacent_intervals fun k _ ↦ ?_
    exact ((continuous_abs.comp_continuousOn (continuousOn_gKernelDeriv c hT)).mono fun t ht ↦ by
      rw [Set.uIcc_of_le (hw_mono k)] at ht
      exact Set.mem_Ioi.mpr (zero_lt_one.trans_le ((hw_ge1 k).trans ht.1))).intervalIntegrable
  have hC : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hN_lt : (N : ℝ) < c + 1 := Nat.ceil_lt_add_one hc.le
  have hderiv_int := integral_abs_gKernelDeriv_le hc.le hT hx hxT
  have hlogT : 0 < Real.log T := Real.log_pos hT
  calc |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, |gKernel c T n| * (Λ n / (n : ℝ)) -
        ∫ u in (1 : ℝ)..x, |gKernel c T u| / u|
      = |∑ k ∈ Finset.range N, ((P ⌊w (k + 1)⌋₊ - P ⌊w k⌋₊) -
          ∫ u in (w k)..(w (k + 1)), |gKernel c T u| / u)| := by
        rw [hsum_tel, hint_tel, ← Finset.sum_sub_distrib]
    _ ≤ ∑ k ∈ Finset.range N, |(P ⌊w (k + 1)⌋₊ - P ⌊w k⌋₊) -
          ∫ u in (w k)..(w (k + 1)), |gKernel c T u| / u| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (Real.log 4 + 4) *
          (4 * c / Real.log T + ∫ u in (w k)..(w (k + 1)), |gKernelDeriv c T u|) :=
        Finset.sum_le_sum fun k _ ↦ by
          rw [sum_Ioc_sub_sum_Ioc (Nat.floor_mono (hw_mono k))]
          exact abs_sum_Ioc_abs_gKernel_step hc hT hx k
    _ = (Real.log 4 + 4) * ((N : ℝ) * (4 * c / Real.log T) +
          ∫ u in (1 : ℝ)..x, |gKernelDeriv c T u|) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul, hint_deriv_tel]
    _ ≤ (Real.log 4 + 4) * ((c + 1) * (4 * c / Real.log T) +
          2 * Real.pi * c ^ 2 / Real.log T) := by gcongr
    _ = (Real.log 4 + 4) * (4 * c * (c + 1) + 2 * Real.pi * c ^ 2) / Real.log T := by ring

/-- First Conrey–Ghosh–Gonek asymptotic lower bound on `moFunctional`:
$h(c) \ge c - 2\left(\frac{c}{\pi}\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv\right)^{1/2} -
  O_c\!\left(\frac{1}{\log T}\right)$ for `0 < c`, `1 < T`, `0 ≤ δ ≤ 1`, and
`0 < moDenominator T δ a`. -/
theorem moFunctional_ge_cgg_abs_sinc {c T δ : ℝ} (hc : 0 < c) (hT : 1 < T) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a) :
    c - 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) -
        Real.sqrt (Real.pi * c / (4 * cggAbsSincIntegral c)) *
          ((Real.log 4 + 4) * (4 * c * (c + 1) + 2 * Real.pi * c ^ 2)) / Real.log T ≤
      moFunctional c T δ a := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hyT : moCutoff T δ ≤ T := moCutoff_le hT.le hδ0
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hI_pos : 0 < cggAbsSincIntegral c := cggAbsSincIntegral_pos hc
  let A : ℝ := (2 / Real.pi) * cggAbsSincIntegral c; let B : ℝ := 2 * c
  have hA_pos : 0 < A := by positivity [Real.pi_pos]
  have hB_pos : 0 < B := by positivity
  let α : ℝ := Real.sqrt (B / (4 * A)); let β : ℝ := Real.sqrt (A / (4 * B))
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have h4 : 1 ≤ 4 * α * β := by
    have hmul : α * β = 1 / 4 := by
      dsimp [α, β]; rw [← Real.sqrt_mul (by positivity)]
      rw [show B / (4 * A) * (A / (4 * B)) = (1 / 4) ^ 2 by field_simp [hA_pos.ne', hB_pos.ne'],
        Real.sqrt_sq (by norm_num)]
    linarith
  let E₁ : ℝ := (Real.log 4 + 4) * (4 * c * (c + 1) + 2 * Real.pi * c ^ 2)
  have hS1 : moS1 c T δ (moWeightSeq a) ≤ (A + E₁ / Real.log T) * moDenominator T δ a := by
    rw [moS1_def, moDenominator_eq_weight, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hky : (k : ℝ) ≤ moCutoff T δ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
    have hyk1 : 1 ≤ moCutoff T δ / (k : ℝ) := (one_le_div (by linarith)).mpr hky
    have hykT : moCutoff T δ / (k : ℝ) ≤ T := (div_le_self (by linarith) hk1).trans hyT
    have h_in : (∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
        |gKernel c T n| * (Λ n / (n : ℝ))) ≤ A + E₁ / Real.log T := by
      linarith [(abs_le.mp (abs_sum_Icc_abs_gKernel_mul_vonMangoldt_div_sub_integral_le hc hT
        hyk1 hykT)).2, integral_abs_gKernel_div_le hc.le hT hyk1 hykT]
    have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * |gKernel c T n| * (Λ n / (n : ℝ))) =
        (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) *
          ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊, |gKernel c T n| * (Λ n / (n : ℝ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq, mul_comm]
    exact mul_le_mul_of_nonneg_right h_in (div_nonneg (sq_nonneg _) (by positivity))
  have hS2 : moS2 c T δ (moWeightSeq a) ≤ B * moDenominator T δ a := by
    refine (moS2_le hc.le hT hδ1 (moWeightSeq a)).trans ?_
    rw [moDenominator_eq_weight, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hkT : (k : ℝ) ≤ T :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))).trans hyT
    calc (2 * c / Real.log T) * ((‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * Real.log (k : ℝ))
        = (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * (2 * c * (Real.log (k : ℝ) / Real.log T)) := by ring
      _ ≤ (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) * (2 * c * 1) := by
          gcongr; exact (div_le_one hlogT).mpr (Real.log_le_log (by linarith) hkT)
      _ = B * (‖moWeightSeq a k‖ ^ 2 / (k : ℝ)) := by dsimp [B]; ring
  have hmain : α * A + β * B = 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) := by
    have hαA : α * A = Real.sqrt (A * B) / 2 := by
      dsimp [α]; nth_rw 2 [← Real.sqrt_sq hA_pos.le]; rw [← Real.sqrt_mul (by positivity)]
      rw [show B / (4 * A) * A ^ 2 = (A * B) / 4 by field_simp [hA_pos.ne'],
        Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hβB : β * B = Real.sqrt (A * B) / 2 := by
      dsimp [β]; nth_rw 2 [← Real.sqrt_sq hB_pos.le]; rw [← Real.sqrt_mul (by positivity)]
      rw [show A / (4 * B) * B ^ 2 = (A * B) / 4 by field_simp [hB_pos.ne'],
        Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hAB : Real.sqrt (A * B) = 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) := by
      rw [show A * B = 4 * ((c / Real.pi) * cggAbsSincIntegral c) by dsimp [A, B]; ring,
        Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith
  have hα_eq : α = Real.sqrt (Real.pi * c / (4 * cggAbsSincIntegral c)) := by
    dsimp [α, A, B]; congr 1; field_simp [Real.pi_ne_zero, hI_pos.ne']
  have hS_bd : moMajorantSum c T δ (moWeightSeq a) ≤
      (2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) + α * E₁ / Real.log T) *
        moDenominator T δ a := by
    have hβ_nn : 0 ≤ β := Real.sqrt_nonneg _
    calc moMajorantSum c T δ (moWeightSeq a)
        ≤ α * moS1 c T δ (moWeightSeq a) + β * moS2 c T δ (moWeightSeq a) :=
          moMajorantSum_le_add hα_pos.le h4 c T δ (moWeightSeq a)
      _ ≤ α * ((A + E₁ / Real.log T) * moDenominator T δ a) + β * (B * moDenominator T δ a) := by
          gcongr
      _ = (2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) + α * E₁ / Real.log T) *
            moDenominator T δ a := by rw [← hmain]; ring
  have hdiv := (div_le_iff₀ hdenom).mpr hS_bd
  have hh := sub_moMajorantSum_div_le_moFunctional c T δ a hdenom
  rw [← hα_eq]; linarith

/-! ### 3. Second CGG Bound via Cauchy–Schwarz (`main.tex:104`) -/

/-- The squared-sinc integral $\int_0^{\pi c} \mathrm{sinc}(v)^2\,dv$ appearing in the second
Conrey–Ghosh–Gonek large-gap lower bound. -/
noncomputable def cggSincSqIntegral (c : ℝ) : ℝ :=
  ∫ v in (0 : ℝ)..(Real.pi * c), Real.sinc v ^ 2

/-- Defining equation for `cggSincSqIntegral`. -/
lemma cggSincSqIntegral_def (c : ℝ) :
    cggSincSqIntegral c = ∫ v in (0 : ℝ)..(Real.pi * c), Real.sinc v ^ 2 := rfl

/-- At `c = 0`, `cggSincSqIntegral 0 = 0`. -/
@[simp, grind =]
lemma cggSincSqIntegral_zero : cggSincSqIntegral 0 = 0 := by simp [cggSincSqIntegral_def]

/-- Raw sine-quotient form $\int_0^{\pi c} \left(\frac{\sin v}{v}\right)^2\,dv$ of
`cggSincSqIntegral c`. -/
theorem cggSincSqIntegral_eq_sin_div_sq (c : ℝ) :
    cggSincSqIntegral c = ∫ v in (0 : ℝ)..(Real.pi * c), (Real.sin v / v) ^ 2 := by
  rw [cggSincSqIntegral_def]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with v hv _
  rw [Real.sinc_of_ne_zero (by simpa using hv)]

/-- Positivity of `cggSincSqIntegral c` for `0 < c`. -/
theorem cggSincSqIntegral_pos {c : ℝ} (hc : 0 < c) : 0 < cggSincSqIntegral c := by
  rw [cggSincSqIntegral_def]
  exact intervalIntegral.integral_pos (mul_pos Real.pi_pos hc)
    (Real.continuous_sinc.pow 2).continuousOn (fun _ _ ↦ sq_nonneg _)
    ⟨0, Set.left_mem_Icc.mpr (mul_pos Real.pi_pos hc).le, by simp⟩

private lemma integral_gKernel_sq_div_le {c T x : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hx : 1 ≤ x)
    (hxT : x ≤ T) :
    ∫ u in (1 : ℝ)..x, gKernel c T u ^ 2 / u ≤
      (4 * c / (Real.pi * Real.log T)) * cggSincSqIntegral c := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have heq : (fun u : ℝ ↦ gKernel c T u ^ 2 / u) = fun u : ℝ ↦ (2 * c / Real.log T) *
      (((2 * c / Real.log T) * Real.sinc (Real.pi * c * Real.log u / Real.log T) ^ 2) / u) := by
    funext u; rw [gKernel_def]; ring
  rw [heq, intervalIntegral.integral_const_mul, cggSincSqIntegral_def]
  exact (mul_le_mul_of_nonneg_left (integral_sinc_comp_log_div_le (f := fun s ↦ Real.sinc s ^ 2)
    (Real.continuous_sinc.pow 2) (fun _ ↦ sq_nonneg _) hc hT hx hxT) (by positivity)).trans_eq
    (by ring)

private lemma sum_Icc_gKernel_sq_mul_vonMangoldt_div_le {c T x : ℝ} (hc : 0 ≤ c) (hT : 1 < T)
    (hx : 1 ≤ x) (hxT : x ≤ T) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gKernel c T n ^ 2 * (Λ n / (n : ℝ))) ≤
      (4 * c / Real.pi) * cggSincSqIntegral c / Real.log T +
        (Real.log 4 + 4) * (8 * c ^ 2 + 8 * Real.pi * c ^ 3) / Real.log T ^ 2 := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hf : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ gKernel c T u ^ 2) (2 * gKernel c T t * gKernelDeriv c T t) t :=
    fun t ht ↦ ((hasDerivAt_gKernel c hT (zero_lt_one.trans_le ht.1)).pow 2).congr_deriv (by ring)
  have hf' : ContinuousOn (fun u : ℝ ↦ 2 * gKernel c T u * gKernelDeriv c T u) (Set.Icc 1 x) :=
    (continuousOn_const.mul ((continuousOn_gKernel c T).mono fun t (ht : t ∈ Set.Icc (1 : ℝ) x) ↦
      Set.mem_Ioi.mpr (zero_lt_one.trans_le ht.1))).mul
      ((continuousOn_gKernelDeriv c hT).mono fun t (ht : t ∈ Set.Icc (1 : ℝ) x) ↦
        Set.mem_Ioi.mpr (zero_lt_one.trans_le ht.1))
  have habel := abs_sum_Ioc_mul_vonMangoldt_div_sub_integral_le le_rfl hx hf hf'
  have hsum_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, gKernel c T n ^ 2 * (Λ n / (n : ℝ))) =
      ∑ n ∈ Finset.Ioc ⌊(1 : ℝ)⌋₊ ⌊x⌋₊, gKernel c T n ^ 2 * (Λ n / (n : ℝ)) := by
    rw [Nat.floor_one, Finset.Icc_eq_cons_Ioc (Nat.le_floor (by simpa using hx)),
      Finset.sum_cons, ArithmeticFunction.vonMangoldt_apply_one, zero_div, mul_zero, zero_add]
  have hfx : |gKernel c T x ^ 2| ≤ 4 * c ^ 2 / Real.log T ^ 2 := by
    rw [abs_pow]; have hg := abs_gKernel_le c hT x; rw [abs_of_nonneg hc] at hg
    exact (pow_le_pow_left₀ (abs_nonneg _) hg 2).trans_eq (by ring)
  have hf1 : |gKernel c T 1 ^ 2| ≤ 4 * c ^ 2 / Real.log T ^ 2 := by
    rw [gKernel_one, abs_pow, abs_of_nonneg (by positivity)]; ring_nf; rfl
  have hderiv_int : (∫ t in (1 : ℝ)..x, |2 * gKernel c T t * gKernelDeriv c T t|) ≤
      8 * Real.pi * c ^ 3 / Real.log T ^ 2 := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ |2 * gKernel c T t * gKernelDeriv c T t|)
        volume 1 x := (continuous_abs.comp_continuousOn hf').intervalIntegrable_of_Icc hx
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * t⁻¹) volume 1 x :=
      (continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc (1 : ℝ) x) ↦
        (zero_lt_one.trans_le ht.1).ne')).intervalIntegrable_of_Icc hx
    have hm := intervalIntegral.integral_mono_on hx hi1 hi2 fun t ht ↦ by
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have hg := abs_gKernel_le c hT t; rw [abs_of_nonneg hc] at hg
        have hg' := abs_gKernelDeriv_le c hT ht0; rw [abs_mul, abs_mul, abs_two]
        calc 2 * |gKernel c T t| * |gKernelDeriv c T t|
            ≤ 2 * (2 * c / Real.log T) * (2 * Real.pi * c ^ 2 / (t * Real.log T ^ 2)) := by gcongr
          _ = (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * t⁻¹ := by
              field_simp [ht0.ne', hlogT.ne']; ring
    have hftc : (∫ t in (1 : ℝ)..x, (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * t⁻¹) =
        (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * Real.log x := by
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (by linarith),
        div_one]
    calc (∫ t in (1 : ℝ)..x, |2 * gKernel c T t * gKernelDeriv c T t|)
        ≤ (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * Real.log x := hm.trans_eq hftc
      _ ≤ (8 * Real.pi * c ^ 3 / Real.log T ^ 3) * Real.log T :=
          mul_le_mul_of_nonneg_left (Real.log_le_log (zero_lt_one.trans_le hx) hxT)
            (by positivity [Real.pi_pos])
      _ = 8 * Real.pi * c ^ 3 / Real.log T ^ 2 := by field_simp [hlogT.ne']
  have hC : 0 ≤ Real.log 4 + 4 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have herr_bd : (Real.log 4 + 4) * (|gKernel c T x ^ 2| + |gKernel c T 1 ^ 2| +
        ∫ t in (1 : ℝ)..x, |2 * gKernel c T t * gKernelDeriv c T t|) ≤
      (Real.log 4 + 4) * (8 * c ^ 2 + 8 * Real.pi * c ^ 3) / Real.log T ^ 2 := by
    calc (Real.log 4 + 4) * (|gKernel c T x ^ 2| + |gKernel c T 1 ^ 2| +
          ∫ t in (1 : ℝ)..x, |2 * gKernel c T t * gKernelDeriv c T t|)
        ≤ (Real.log 4 + 4) * (4 * c ^ 2 / Real.log T ^ 2 + 4 * c ^ 2 / Real.log T ^ 2 +
            8 * Real.pi * c ^ 3 / Real.log T ^ 2) := by gcongr
      _ = _ := by ring
  have h_ub := (integral_gKernel_sq_div_le hc hT hx hxT).trans_eq (by ring :
    (4 * c / (Real.pi * Real.log T)) * cggSincSqIntegral c =
      (4 * c / Real.pi) * cggSincSqIntegral c / Real.log T)
  rw [← hsum_eq] at habel; linarith [(abs_le.mp habel).2]

/-- Second Conrey–Ghosh–Gonek asymptotic lower bound on `moFunctional`:
$h(c) \ge c - 2\left(\frac{c}{\pi}\int_0^{\pi c} \left(\frac{\sin v}{v}\right)^2\,dv\right)^{1/2}
  - O_c\!\left(\frac{1}{\sqrt{\log T}}\right)$ for `0 ≤ c`, `1 < T`, `0 ≤ δ ≤ 1`, and
`0 < moDenominator T δ a`. -/
theorem moFunctional_ge_cgg_sinc_sq {c T δ : ℝ} (hc : 0 ≤ c) (hT : 1 < T) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (a : ℕ → ℂ) (hdenom : 0 < moDenominator T δ a) :
    c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) -
        Real.sqrt ((Real.log 4 + 4) * (8 * c ^ 2 + 8 * Real.pi * c ^ 3)) /
          Real.sqrt (Real.log T) ≤
      moFunctional c T δ a := by
  have hy1 : 1 ≤ moCutoff T δ := one_le_moCutoff hT.le hδ1
  have hyT : moCutoff T δ ≤ T := moCutoff_le hT.le hδ0
  have hlogT : 0 < Real.log T := Real.log_pos hT
  let b : ℕ → ℂ := moWeightSeq a
  let P := (Finset.Icc 1 ⌊moCutoff T δ⌋₊).sigma
    (fun k ↦ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊)
  let f : (k : ℕ) × ℕ → ℝ := fun p ↦
    (‖b p.1‖ / √(p.1 : ℝ)) * |gKernel c T p.2| * √(Λ p.2 / (p.2 : ℝ))
  let g : (k : ℕ) × ℕ → ℝ := fun p ↦
    (‖b (p.1 * p.2)‖ / √((p.1 * p.2 : ℕ) : ℝ)) * √(Λ p.2)
  have hsum_fg : moMajorantSum c T δ b = ∑ p ∈ P, f p * g p := by
    rw [moMajorantSum_def, Finset.sum_sigma']
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp1 : 0 < (p.1 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).1).1
    have hp2 : 0 < (p.2 : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_sigma.mp hp).2).1
    have hlam : 0 ≤ Λ p.2 := ArithmeticFunction.vonMangoldt_nonneg
    dsimp [f, g]; rw [Nat.cast_mul, Real.sqrt_mul hp1.le, Real.sqrt_div hlam]
    field_simp [(Real.sqrt_pos.mpr hp1).ne', (Real.sqrt_pos.mpr hp2).ne', hp1.ne', hp2.ne']
    rw [Real.sq_sqrt hp1.le, Real.sq_sqrt hp2.le, Real.sq_sqrt hlam]; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq P f g; rw [← hsum_fg] at hcs
  let E₂ : ℝ := (Real.log 4 + 4) * (8 * c ^ 2 + 8 * Real.pi * c ^ 3)
  have hE₂_nn : 0 ≤ E₂ := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), Real.pi_pos]
  have hI_nn : 0 ≤ cggSincSqIntegral c := by
    rw [cggSincSqIntegral_def]
    exact intervalIntegral.integral_nonneg (mul_nonneg Real.pi_pos.le hc) fun _ _ ↦ sq_nonneg _
  have hf_sq : (∑ p ∈ P, f p ^ 2) ≤
      ((4 * c / Real.pi) * cggSincSqIntegral c / Real.log T + E₂ / Real.log T ^ 2) *
        moDenominator T δ a := by
    have hrew : (∑ p ∈ P, f p ^ 2) =
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, (‖b k‖ ^ 2 / (k : ℝ)) *
          ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊, gKernel c T n ^ 2 * (Λ n / (n : ℝ)) := by
      dsimp only [P]; simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma' (Finset.Icc 1 ⌊moCutoff T δ⌋₊)
        (fun k ↦ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊)
        (fun k n ↦ (‖b k‖ ^ 2 / (k : ℝ)) * (gKernel c T n ^ 2 * (Λ n / (n : ℝ))))]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [f]; rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq_abs,
        Real.sq_sqrt (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _))]; ring
    rw [hrew, moDenominator_eq_weight, Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hk1 : 1 ≤ (k : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hky : (k : ℝ) ≤ moCutoff T δ :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2).trans (Nat.floor_le (by linarith))
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right
      (sum_Icc_gKernel_sq_mul_vonMangoldt_div_le hc hT ((one_le_div (by linarith)).mpr hky)
        ((div_le_self (by linarith) hk1).trans hyT))
      (div_nonneg (sq_nonneg _) (by positivity))
  have hg_sq : (∑ p ∈ P, g p ^ 2) ≤ Real.log T * moDenominator T δ a := by
    have hrew : (∑ p ∈ P, g p ^ 2) =
        ∑ k ∈ Finset.Icc 1 ⌊moCutoff T δ⌋₊, ∑ n ∈ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊,
          (‖b (k * n)‖ ^ 2 / ((k * n : ℕ) : ℝ)) * Λ n := by
      dsimp only [P]
      rw [Finset.sum_sigma' (Finset.Icc 1 ⌊moCutoff T δ⌋₊)
        (fun k ↦ Finset.Icc 1 ⌊moCutoff T δ / (k : ℝ)⌋₊)
        (fun k n ↦ (‖b (k * n)‖ ^ 2 / ((k * n : ℕ) : ℝ)) * Λ n)]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      dsimp [g]; rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg _),
        Real.sq_sqrt ArithmeticFunction.vonMangoldt_nonneg]
    rw [hrew, sum_Icc_mul_le_comm_divisors (zero_le_one.trans hy1)
      (fun m n ↦ (‖b m‖ ^ 2 / (m : ℝ)) * Λ n), moDenominator_eq_weight, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [← Finset.mul_sum, ArithmeticFunction.vonMangoldt_sum, mul_comm (Real.log T)]
    have hm1 : 1 ≤ (m : ℝ) := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hmT : (m : ℝ) ≤ T :=
      ((Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (by linarith))).trans hyT
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) hmT)
      (div_nonneg (sq_nonneg _) (by positivity))
  have hsq_bd : moMajorantSum c T δ b ^ 2 ≤
      ((4 * c / Real.pi) * cggSincSqIntegral c + E₂ / Real.log T) * moDenominator T δ a ^ 2 := by
    have hg_nn : 0 ≤ ∑ p ∈ P, g p ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ (4 * c / Real.pi) * cggSincSqIntegral c / Real.log T +
        E₂ / Real.log T ^ 2 := by positivity [Real.pi_pos]
    calc moMajorantSum c T δ b ^ 2 ≤ (∑ p ∈ P, f p ^ 2) * (∑ p ∈ P, g p ^ 2) := hcs
      _ ≤ (((4 * c / Real.pi) * cggSincSqIntegral c / Real.log T + E₂ / Real.log T ^ 2) *
            moDenominator T δ a) * (Real.log T * moDenominator T δ a) :=
          mul_le_mul hf_sq hg_sq hg_nn (mul_nonneg hc_nn hdenom.le)
      _ = _ := by field_simp [hlogT.ne']
  have hsqrt_bd : moMajorantSum c T δ b ≤
      Real.sqrt ((4 * c / Real.pi) * cggSincSqIntegral c + E₂ / Real.log T) *
        moDenominator T δ a := by
    have h1 := Real.sqrt_le_sqrt hsq_bd
    rwa [Real.sqrt_sq (moMajorantSum_nonneg _ _ _ _),
      Real.sqrt_mul (by positivity [Real.pi_pos]), Real.sqrt_sq hdenom.le] at h1
  have h_add_sqrt : Real.sqrt ((4 * c / Real.pi) * cggSincSqIntegral c + E₂ / Real.log T) ≤
      2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) +
        Real.sqrt E₂ / Real.sqrt (Real.log T) := by
    have ha_nn : 0 ≤ (4 * c / Real.pi) * cggSincSqIntegral c := by positivity [Real.pi_pos]
    have hb_nn : 0 ≤ E₂ / Real.log T := by positivity
    have hle : Real.sqrt ((4 * c / Real.pi) * cggSincSqIntegral c + E₂ / Real.log T) ≤
        Real.sqrt ((4 * c / Real.pi) * cggSincSqIntegral c) + Real.sqrt (E₂ / Real.log T) := by
      rw [Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt ha_nn, Real.sq_sqrt hb_nn]
      linarith [mul_nonneg (Real.sqrt_nonneg ((4 * c / Real.pi) * cggSincSqIntegral c))
        (Real.sqrt_nonneg (E₂ / Real.log T))]
    refine hle.trans_eq ?_
    rw [show (4 * c / Real.pi) * cggSincSqIntegral c = 4 * ((c / Real.pi) * cggSincSqIntegral c)
        by ring, Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq zero_le_two, Real.sqrt_div hE₂_nn]
  have hdiv := ((div_le_iff₀ hdenom).mpr hsqrt_bd).trans h_add_sqrt
  have hh := sub_moMajorantSum_div_le_moFunctional c T δ a hdenom; linarith

/-! ### 4. Exact `sinc^2` Integral, `π / 2` Bound, and `2 + √3` (`3.74`) Threshold -/

/-- Exact antiderivative evaluation:
$\int_0^X \mathrm{sinc}(v)^2\,dv = \mathrm{Si}(2X) - X\,\mathrm{sinc}(X)^2$ for all
$X \in \mathbb{R}$. -/
theorem integral_sinc_sq_eq_sineIntegral_sub (X : ℝ) :
    ∫ v in (0 : ℝ)..X, Real.sinc v ^ 2 =
      Real.sineIntegral (2 * X) - X * Real.sinc X ^ 2 := by
  let F : ℝ → ℝ := fun t ↦ Real.sineIntegral (2 * t) - t * Real.sinc t ^ 2
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (Real.sinc t ^ 2) t := fun t ↦ by
    have hd1 : HasDerivAt (fun u : ℝ ↦ Real.sineIntegral (2 * u)) (2 * Real.sinc (2 * t)) t :=
      ((Real.hasDerivAt_sineIntegral (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).congr_deriv
        (by simp only [mul_one]; ring)
    by_cases ht : t = 0
    · subst ht
      have hd2 : HasDerivAt (fun u : ℝ ↦ u * Real.sinc u ^ 2) 1 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have hcont : Tendsto (fun u : ℝ ↦ Real.sinc u ^ 2) (𝓝[≠] 0) (𝓝 1) :=
          (by simpa using ((Real.continuous_sinc.fun_pow 2).continuousAt (x := 0)).tendsto :
            Tendsto (fun u : ℝ ↦ Real.sinc u ^ 2) (𝓝 0) (𝓝 1)).mono_left nhdsWithin_le_nhds
        refine hcont.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with u hu
        simp [slope_def_field, Set.mem_compl_singleton_iff.mp hu]
      exact (hd1.sub hd2).congr_deriv (by rw [mul_zero, Real.sinc_zero]; norm_num)
    · have hev : (fun u : ℝ ↦ u * Real.sinc u ^ 2) =ᶠ[𝓝 t] fun u : ℝ ↦ Real.sin u ^ 2 / u := by
        filter_upwards [eventually_ne_nhds ht] with u hu
        rw [Real.sinc_of_ne_zero hu]; field_simp [hu]
      have hd2_raw : HasDerivAt (fun u : ℝ ↦ Real.sin u ^ 2 / u)
          ((2 * Real.sin t * Real.cos t * t - Real.sin t ^ 2) / t ^ 2) t :=
        (((Real.hasDerivAt_sin t).fun_pow 2).fun_div (hasDerivAt_id t) ht).congr_deriv
          (by simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, id_eq, mul_one])
      refine (hd1.sub (hd2_raw.congr_of_eventuallyEq hev)).congr_deriv ?_
      rw [Real.sinc_of_ne_zero (mul_ne_zero two_ne_zero ht), Real.sinc_of_ne_zero ht,
        Real.sin_two_mul]; field_simp [ht]; ring
  simpa [F] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_deriv t)
    ((Real.continuous_sinc.pow 2).intervalIntegrable 0 X)

/-- Global $\pi / 2$ upper bound: for all $X \in \mathbb{R}$,
$\int_0^X \mathrm{sinc}(v)^2\,dv \le \frac{\pi}{2}$. -/
theorem integral_sinc_sq_le_pi_div_two (X : ℝ) :
    ∫ v in (0 : ℝ)..X, Real.sinc v ^ 2 ≤ Real.pi / 2 := by
  let G : ℝ → ℝ := fun t ↦ ∫ v in (0 : ℝ)..t, Real.sinc v ^ 2
  have hmono : Monotone G := fun a b hab ↦ by
    have h1 : IntervalIntegrable (fun v : ℝ ↦ Real.sinc v ^ 2) volume 0 a :=
      (Real.continuous_sinc.pow 2).intervalIntegrable 0 a
    have h2 : IntervalIntegrable (fun v : ℝ ↦ Real.sinc v ^ 2) volume a b :=
      (Real.continuous_sinc.pow 2).intervalIntegrable a b
    have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
    have hnn : 0 ≤ ∫ v in a..b, Real.sinc v ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    dsimp [G]; linarith
  have hlim_si : Tendsto (fun t : ℝ ↦ Real.sineIntegral (2 * t)) atTop (𝓝 (Real.pi / 2)) :=
    Real.tendsto_sineIntegral_atTop.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hlim_rem : Tendsto (fun t : ℝ ↦ t * Real.sinc t ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop tendsto_id :
      Tendsto (fun t : ℝ ↦ (1 : ℝ) / t) atTop (𝓝 0))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.le (sq_nonneg _)),
      Real.sinc_of_ne_zero ht.ne', div_pow]
    have hsin1 : Real.sin t ^ 2 ≤ 1 := by
      linarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
    calc t * (Real.sin t ^ 2 / t ^ 2) = Real.sin t ^ 2 / t := by field_simp [ht.ne']
      _ ≤ 1 / t := div_le_div_of_nonneg_right hsin1 ht.le
  have hlim_G : Tendsto G atTop (𝓝 (Real.pi / 2)) := by
    simpa only [sub_zero] using (hlim_si.sub hlim_rem).congr
      fun t ↦ (integral_sinc_sq_eq_sineIntegral_sub t).symm
  exact ge_of_tendsto hlim_G ((eventually_ge_atTop X).mono fun _ hXY ↦ hmono hXY)

/-- Global $\pi / 2$ upper bound for `cggSincSqIntegral`:
`cggSincSqIntegral c ≤ Real.pi / 2` for all `c : ℝ`. -/
theorem cggSincSqIntegral_le_pi_div_two (c : ℝ) : cggSincSqIntegral c ≤ Real.pi / 2 := by
  rw [cggSincSqIntegral_def]; exact integral_sinc_sq_le_pi_div_two (Real.pi * c)

/-- Squared-sinc lower-bound threshold via the $\pi/2$ bound: if $2 + \sqrt{3} < c$, then
$1 < c - 2\left(\frac{c}{\pi}\int_0^{\pi c} \mathrm{sinc}(v)^2\,dv\right)^{1/2}$. -/
theorem cgg_sinc_sq_rhs_gt_one_of_gt_two_add_sqrt_three {c : ℝ} (hc : 2 + Real.sqrt 3 < c) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) := by
  have hc0 : 0 < c := by linarith [Real.sqrt_nonneg 3]
  have hc1 : 0 < c - 1 := by linarith [Real.sqrt_nonneg 3]
  have hI_le := cggSincSqIntegral_le_pi_div_two c
  have hroot_le : 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) ≤ Real.sqrt (2 * c) := by
    calc 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c)
        ≤ 2 * Real.sqrt ((c / Real.pi) * (Real.pi / 2)) := by gcongr
      _ = 2 * Real.sqrt (c / 2) := by congr 2; field_simp [Real.pi_ne_zero]
      _ = Real.sqrt (4 * (c / 2)) := by
            rw [Real.sqrt_mul zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num,
              Real.sqrt_sq zero_le_two]
      _ = Real.sqrt (2 * c) := by congr 1; ring
  have hsq : 2 * c < (c - 1) ^ 2 := by
    have h1 : Real.sqrt 3 ^ 2 < (c - 2) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg 3]) (by linarith)
    rw [Real.sq_sqrt (by norm_num)] at h1; linarith
  linarith [(Real.sqrt_lt' hc1).mpr hsq]

/-- Decimal squared-sinc lower-bound threshold via the $\pi/2$ bound: for all `c ≥ 374 / 100`,
$1 < c - 2\left(\frac{c}{\pi}\int_0^{\pi c} \mathrm{sinc}(v)^2\,dv\right)^{1/2}$. -/
theorem cgg_sinc_sq_rhs_gt_one_of_ge_374 {c : ℝ} (hc : 374 / 100 ≤ c) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) := by
  have h3 : Real.sqrt 3 < 174 / 100 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact cgg_sinc_sq_rhs_gt_one_of_gt_two_add_sqrt_three (by linarith)

/-! ### 5. Margin Monotonicity and Sharp Threshold Certifications (`5.5603` and `3.6748`) -/

/-- Excess margin $\frac{\pi (c - 1)^2}{4c} - \int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv$ for the
first Conrey–Ghosh–Gonek large-gap lower bound. -/
noncomputable def cggMargin1 (c : ℝ) : ℝ :=
  Real.pi * (c - 1) ^ 2 / (4 * c) - cggAbsSincIntegral c

/-- Defining equation for `cggMargin1`. -/
lemma cggMargin1_def (c : ℝ) :
    cggMargin1 c = Real.pi * (c - 1) ^ 2 / (4 * c) - cggAbsSincIntegral c := rfl

/-- Excess margin $\frac{\pi (c - 1)^2}{4c} - \int_0^{\pi c} \mathrm{sinc}(v)^2\,dv$ for the
second Conrey–Ghosh–Gonek large-gap lower bound. -/
noncomputable def cggMargin2 (c : ℝ) : ℝ :=
  Real.pi * (c - 1) ^ 2 / (4 * c) - cggSincSqIntegral c

/-- Defining equation for `cggMargin2`. -/
lemma cggMargin2_def (c : ℝ) :
    cggMargin2 c = Real.pi * (c - 1) ^ 2 / (4 * c) - cggSincSqIntegral c := rfl

private lemma rhs_gt_one_iff_margin_pos {c I : ℝ} (hc : 1 < c) (hI : 0 ≤ I) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * I) ↔ 0 < Real.pi * (c - 1) ^ 2 / (4 * c) - I := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hsq : (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 = 4 * (c / Real.pi) * I := by
    rw [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])]; ring
  have h4c : 0 < 4 * c := by positivity
  constructor <;> intro h
  · have hpow : (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 < (c - 1) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((c / Real.pi) * I)]) (by linarith)
    rw [hsq] at hpow
    have h1 := (by field_simp [Real.pi_ne_zero] : 4 * c * I = Real.pi * (4 * (c / Real.pi) * I))
      |>.trans_lt (mul_lt_mul_of_pos_left hpow Real.pi_pos)
    linarith [(lt_div_iff₀ h4c).mpr (by linarith : I * (4 * c) < Real.pi * (c - 1) ^ 2)]
  · have h2 := (lt_div_iff₀ h4c).mp (by linarith : I < Real.pi * (c - 1) ^ 2 / (4 * c))
    have h1 : (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 < (c - 1) ^ 2 := by
      rw [hsq, show 4 * (c / Real.pi) * I = (4 * c * I) / Real.pi by ring]
      exact (div_lt_div_of_pos_right (by linarith : 4 * c * I < Real.pi * (c - 1) ^ 2)
        Real.pi_pos).trans_eq (by field_simp [Real.pi_ne_zero])
    by_contra hle; push Not at hle
    have hle' : c - 1 ≤ 2 * Real.sqrt ((c / Real.pi) * I) := by linarith
    exact (sq_le_sq' (by linarith) hle').not_gt h1

private lemma rhs_lt_one_iff_margin_neg {c I : ℝ} (hc : 1 < c) (hI : 0 ≤ I) :
    c - 2 * Real.sqrt ((c / Real.pi) * I) < 1 ↔ Real.pi * (c - 1) ^ 2 / (4 * c) - I < 0 := by
  have hc0 : 0 < c := zero_lt_one.trans hc
  have hsq : (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 = 4 * (c / Real.pi) * I := by
    rw [mul_pow, Real.sq_sqrt (by positivity [Real.pi_pos])]; ring
  have h4c : 0 < 4 * c := by positivity
  constructor <;> intro h
  · have hpow : (c - 1) ^ 2 < (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg ((c / Real.pi) * I)]) (by linarith)
    rw [hsq] at hpow
    have h1 := (mul_lt_mul_of_pos_left hpow Real.pi_pos).trans_eq
      (by field_simp [Real.pi_ne_zero] : Real.pi * (4 * (c / Real.pi) * I) = I * (4 * c))
    linarith [(div_lt_iff₀ h4c).mpr h1]
  · have h2 := (div_lt_iff₀ h4c).mp (by linarith : Real.pi * (c - 1) ^ 2 / (4 * c) < I)
    have h1 : (c - 1) ^ 2 < (2 * Real.sqrt ((c / Real.pi) * I)) ^ 2 := by
      rw [hsq, show (c - 1) ^ 2 = Real.pi * (c - 1) ^ 2 / Real.pi by field_simp [Real.pi_ne_zero]]
      exact (div_lt_div_of_pos_right h2 Real.pi_pos).trans_eq (by ring)
    by_contra hle; push Not at hle
    have hle' : 2 * Real.sqrt ((c / Real.pi) * I) ≤ c - 1 := by linarith
    exact (sq_le_sq' (by linarith [Real.sqrt_nonneg ((c / Real.pi) * I)]) hle').not_gt h1

private lemma hasDerivAt_margin_base {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun x : ℝ ↦ Real.pi * (x - 1) ^ 2 / (4 * x))
      (Real.pi * (1 - 1 / c ^ 2) / 4) c :=
  (((((hasDerivAt_id' c).sub_const 1).fun_pow 2).const_mul Real.pi).fun_div
    (((hasDerivAt_id' c).const_mul 4).congr_deriv (mul_one 4)) (by positivity)).congr_deriv
    (by field_simp [hc.ne']; ring)

/-- `cggMargin1` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_cggMargin1 : StrictMonoOn cggMargin1 (Set.Ici (2 : ℝ)) := by
  let M₁ : ℝ → ℝ := fun c ↦
    Real.pi * (c - 1) ^ 2 / (4 * c) - ∫ u in (0 : ℝ)..(Real.pi * c), |Real.sinc u|
  have hcont_s : Continuous fun u : ℝ ↦ |Real.sinc u| := continuous_abs.comp Real.continuous_sinc
  have hM_deriv : ∀ {c : ℝ}, 0 < c → HasDerivAt M₁
      (Real.pi * (1 - 1 / c ^ 2) / 4 - Real.pi * |Real.sinc (Real.pi * c)|) c := fun {c} hc ↦ by
    have hi : HasDerivAt (fun x : ℝ ↦ ∫ u in (0 : ℝ)..(Real.pi * x), |Real.sinc u|)
        (Real.pi * |Real.sinc (Real.pi * c)|) c :=
      ((intervalIntegral.integral_hasDerivAt_right
        (hcont_s.intervalIntegrable 0 (Real.pi * c))
        (hcont_s.stronglyMeasurableAtFilter volume (𝓝 (Real.pi * c))) hcont_s.continuousAt).comp c
        (((hasDerivAt_id' c).const_mul Real.pi).congr_deriv (by ring))).congr_deriv (by ring)
    exact ((hasDerivAt_margin_base hc).sub hi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  refine (strictMonoOn_of_deriv_pos (convex_Ici 2) (fun c hc ↦
    (hM_deriv (by linarith [Set.mem_Ici.mp hc])).continuousAt.continuousWithinAt) fun c hc ↦ ?_
    ).congr fun c hc ↦ by
      rw [cggMargin1_def, cggAbsSincIntegral_eq (by linarith [Set.mem_Ici.mp hc])]
  have hc2 : 2 < c := by rwa [interior_Ici] at hc
  rw [(hM_deriv (by linarith)).deriv]
  have h2_eq : Real.pi * |Real.sinc (Real.pi * c)| = |Real.sin (Real.pi * c)| / c := by
    rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos (by linarith)).ne', abs_div,
      abs_of_pos (mul_pos Real.pi_pos (by linarith))]; field_simp [Real.pi_ne_zero]
  have h1_lb : 3 * Real.pi / 16 ≤ Real.pi * (1 - 1 / c ^ 2) / 4 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : (4 : ℝ) ≤ c ^ 2)
    nlinarith [Real.pi_pos]
  have h2_ub : |Real.sin (Real.pi * c)| / c ≤ 1 / 2 :=
    (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by linarith)).trans
      (one_div_le_one_div_of_le zero_lt_two hc2.le)
  linarith [Real.pi_gt_d4]

/-- `cggMargin2` is strictly increasing on `[2, ∞)`. -/
theorem strictMonoOn_cggMargin2 : StrictMonoOn cggMargin2 (Set.Ici (2 : ℝ)) := by
  have hcont_s : Continuous fun v : ℝ ↦ Real.sinc v ^ 2 := Real.continuous_sinc.pow 2
  have hM_deriv : ∀ {c : ℝ}, 0 < c → HasDerivAt cggMargin2
      (Real.pi * (1 - 1 / c ^ 2) / 4 - Real.pi * Real.sinc (Real.pi * c) ^ 2) c := fun {c} hc ↦ by
    have hi : HasDerivAt cggSincSqIntegral (Real.pi * Real.sinc (Real.pi * c) ^ 2) c :=
      (((intervalIntegral.integral_hasDerivAt_right
        (hcont_s.intervalIntegrable 0 (Real.pi * c))
        (hcont_s.stronglyMeasurableAtFilter volume (𝓝 (Real.pi * c))) hcont_s.continuousAt).comp c
        (((hasDerivAt_id' c).const_mul Real.pi).congr_deriv (by ring))).congr_deriv (by ring)
        ).congr_of_eventuallyEq
        (Eventually.of_forall fun x ↦ by dsimp [Function.comp_def]; rw [cggSincSqIntegral_def])
    exact ((hasDerivAt_margin_base hc).sub hi).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ (cggMargin2_def _).symm)
  refine strictMonoOn_of_deriv_pos (convex_Ici 2) (fun c hc ↦
    (hM_deriv (by linarith [Set.mem_Ici.mp hc])).continuousAt.continuousWithinAt) fun c hc ↦ ?_
  have hc2 : 2 < c := by rwa [interior_Ici] at hc
  rw [(hM_deriv (by linarith)).deriv]
  have h2_eq : Real.pi * Real.sinc (Real.pi * c) ^ 2 =
      Real.sin (Real.pi * c) ^ 2 / (Real.pi * c ^ 2) := by
    rw [Real.sinc_of_ne_zero (mul_pos Real.pi_pos (by linarith)).ne', div_pow]
    field_simp [Real.pi_ne_zero]
  have h1_lb : 3 * Real.pi / 16 ≤ Real.pi * (1 - 1 / c ^ 2) / 4 := by
    have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (by nlinarith : (4 : ℝ) ≤ c ^ 2)
    nlinarith [Real.pi_pos]
  have hsin1 : Real.sin (Real.pi * c) ^ 2 ≤ 1 := by
    linarith [Real.sin_sq_add_cos_sq (Real.pi * c), sq_nonneg (Real.cos (Real.pi * c))]
  have hsq : 4 * Real.pi ≤ Real.pi * c ^ 2 := by
    linarith [mul_le_mul_of_nonneg_left (by nlinarith : (4 : ℝ) ≤ c ^ 2) Real.pi_pos.le]
  have h2_ub : Real.sin (Real.pi * c) ^ 2 / (Real.pi * c ^ 2) ≤ 1 / 12 :=
    ((div_le_div_of_nonneg_right hsin1 (by positivity [Real.pi_pos])).trans
      (one_div_le_one_div_of_le (by positivity [Real.pi_pos]) hsq)).trans
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Real.pi_gt_d4]))
  linarith [Real.pi_gt_d4]

private lemma alternating_sum_bounds {n : ℕ} (c : ℕ → ℝ) (hc : ∀ k, 0 ≤ c k)
    (p : ℕ → ℕ) {lo x hi : ℝ} (hlo : 0 ≤ lo) (hlx : lo ≤ x) (hxhi : x ≤ hi) :
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (if k % 2 = 0 then lo else hi) ^ p k * c k) ≤
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ p k * c k) ∧
    (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ p k * c k) ≤
      (∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (if k % 2 = 0 then hi else lo) ^ p k * c k) := by
  have hx0 : 0 ≤ x := hlo.trans hlx
  refine ⟨Finset.sum_le_sum fun k _ ↦ ?_, Finset.sum_le_sum fun k _ ↦ ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      simp only [hk, ↓reduceIte, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo hlx _) (hc _)
    · simp only [show ¬(k % 2 = 0) by omega, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hk),
        neg_mul, one_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxhi _) (hc k))
  · rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · obtain ⟨m, rfl⟩ := Nat.dvd_of_mod_eq_zero hk
      simp only [hk, ↓reduceIte, show (-1 : ℝ) ^ (2 * m) = 1 by rw [pow_mul]; norm_num, one_mul]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx0 hxhi _) (hc _)
    · simp only [show ¬(k % 2 = 0) by omega, ↓reduceIte, Odd.neg_one_pow (Nat.odd_iff.mpr hk),
        neg_mul, one_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hlo hlx _) (hc k))

private lemma pi_bounds_d20 :
    ((314159265358979323846 / 10 ^ 20 : ℚ) : ℝ) < Real.pi ∧
      Real.pi < ((314159265358979323847 / 10 ^ 20 : ℚ) : ℝ) := by
  push_cast; exact ⟨by linarith [Real.pi_gt_d20], by linarith [Real.pi_lt_d20]⟩

private lemma mul_pi_bounds {q lo hi : ℚ}
    (hlo : lo ≤ q * (314159265358979323846 / 10 ^ 20))
    (hhi : q * (314159265358979323847 / 10 ^ 20) ≤ hi) (hq : 0 ≤ q) :
    (lo : ℝ) ≤ (q : ℝ) * Real.pi ∧ (q : ℝ) * Real.pi ≤ (hi : ℝ) := by
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_bounds_d20
  have hq_r : (0 : ℝ) ≤ (q : ℝ) := Rat.cast_nonneg.mpr hq
  have h1 := Rat.cast_le (K := ℝ).mpr hlo; have h2 := Rat.cast_le (K := ℝ).mpr hhi
  push_cast at h1 h2 hpi_lo hpi_hi
  exact ⟨h1.trans (mul_le_mul_of_nonneg_left hpi_lo.le hq_r),
    (mul_le_mul_of_nonneg_left hpi_hi.le hq_r).trans h2⟩

private lemma sineIntegral_rat_bounds (m : ℕ) {lo hi sl su : ℚ} {x : ℝ} (hlo_nn : 0 ≤ lo)
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ))
    (hsl : sl ≤ ∑ k ∈ Finset.range (2 * m + 2), (-1 : ℚ) ^ k *
      (if k % 2 = 0 then lo else hi) ^ (2 * k + 1) /
      (((2 * k + 1 : ℕ) : ℚ) * (Nat.factorial (2 * k + 1) : ℚ)))
    (hsu : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ k *
      (if k % 2 = 0 then hi else lo) ^ (2 * k + 1) /
      (((2 * k + 1 : ℕ) : ℚ) * (Nat.factorial (2 * k + 1) : ℚ))) ≤ su) :
    (sl : ℝ) ≤ Real.sineIntegral x ∧ Real.sineIntegral x ≤ (su : ℝ) := by
  have hlo_r : (0 : ℝ) ≤ (lo : ℝ) := Rat.cast_nonneg.mpr hlo_nn
  have hx0 : 0 ≤ x := hlo_r.trans hx.1
  let c : ℕ → ℝ := fun k ↦ 1 / (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ))
  have hb := fun n ↦ alternating_sum_bounds (n := n) c (fun _ ↦ by positivity)
    (fun k ↦ 2 * k + 1) hlo_r hx.1 hx.2
  have hrew : ∀ n, sineIntegralTaylor n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) * c k := fun n ↦ by
    rw [sineIntegralTaylor_def]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  have hsi_lo := sineIntegralTaylor_le_sineIntegral (m := m) hx0
  have hsi_hi := sineIntegral_le_sineIntegralTaylor (m := m) hx0
  rw [hrew] at hsi_lo hsi_hi
  refine ⟨(Rat.cast_le.mpr hsl).trans ((Eq.le ?_).trans ((hb (2 * m + 2)).1.trans hsi_lo)),
    hsi_hi.trans ((hb (2 * m + 1)).2.trans ((Eq.le ?_).trans (Rat.cast_le.mpr hsu)))⟩
  · push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [c, div_eq_mul_inv]
  · push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [c, div_eq_mul_inv]

private lemma sin_rat_bounds (m : ℕ) {lo hi sl su : ℚ} {x : ℝ} (hlo_nn : 0 ≤ lo)
    (hx : (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ))
    (hsl : sl ≤ ∑ k ∈ Finset.range (2 * m + 2), (-1 : ℚ) ^ k *
      (if k % 2 = 0 then lo else hi) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℚ))
    (hsu : (∑ k ∈ Finset.range (2 * m + 1), (-1 : ℚ) ^ k *
      (if k % 2 = 0 then hi else lo) ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℚ)) ≤ su) :
    (sl : ℝ) ≤ Real.sin x ∧ Real.sin x ≤ (su : ℝ) := by
  have hlo_r : (0 : ℝ) ≤ (lo : ℝ) := Rat.cast_nonneg.mpr hlo_nn
  have hx0 : 0 ≤ x := hlo_r.trans hx.1
  let c : ℕ → ℝ := fun k ↦ 1 / (Nat.factorial (2 * k + 1) : ℝ)
  have hb := fun n ↦ alternating_sum_bounds (n := n) c (fun _ ↦ by positivity)
    (fun k ↦ 2 * k + 1) hlo_r hx.1 hx.2
  have hrew : ∀ n, sinTaylor n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) * c k := fun n ↦ by
    rw [sinTaylor_def]; exact Finset.sum_congr rfl fun _ _ ↦ by dsimp [c]; ring
  have hs_lo := sinTaylor_le_sin_of_even (m := m) hx0
  have hs_hi := sin_le_sinTaylor_of_odd (m := m) hx0
  rw [hrew] at hs_lo hs_hi
  refine ⟨(Rat.cast_le.mpr hsl).trans ((Eq.le ?_).trans ((hb (2 * m + 2)).1.trans hs_lo)),
    hs_hi.trans ((hb (2 * m + 1)).2.trans ((Eq.le ?_).trans (Rat.cast_le.mpr hsu)))⟩
  · push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [c, div_eq_mul_inv]
  · push_cast; exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp [c, div_eq_mul_inv]

private lemma integral_abs_sinc_eq_sineIntegral_sub (k : ℕ) {b : ℝ}
    (hlo : (k : ℝ) * Real.pi ≤ b) (hhi : b ≤ ((k + 1 : ℕ) : ℝ) * Real.pi) :
    ∫ v in ((k : ℝ) * Real.pi)..b, |Real.sinc v| =
      (-1 : ℝ) ^ k * (Real.sineIntegral b - Real.sineIntegral ((k : ℝ) * Real.pi)) := by
  have hcongr : ∫ v in ((k : ℝ) * Real.pi)..b, |Real.sinc v| =
      ∫ v in ((k : ℝ) * Real.pi)..b, (-1 : ℝ) ^ k * Real.sinc v :=
    intervalIntegral.integral_congr fun v hv ↦ by
      rw [Set.uIcc_of_le hlo] at hv
      exact abs_sinc_eq_neg_one_pow_mul_sinc hv.1 (hv.2.trans hhi)
  rw [hcongr, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ Real.hasDerivAt_sineIntegral v)
      (Real.continuous_sinc.intervalIntegrable _ _)]

private lemma cggAbsSincIntegral_eq_sineIntegral {c : ℝ} (hc5 : 5 ≤ c) (hc6 : c ≤ 6) :
    cggAbsSincIntegral c = 2 * Real.sineIntegral Real.pi - 2 * Real.sineIntegral (2 * Real.pi) +
      2 * Real.sineIntegral (3 * Real.pi) - 2 * Real.sineIntegral (4 * Real.pi) +
      2 * Real.sineIntegral (5 * Real.pi) - Real.sineIntegral (c * Real.pi) := by
  rw [cggAbsSincIntegral_eq (by linarith), mul_comm Real.pi c]
  have hcont : Continuous fun v : ℝ ↦ |Real.sinc v| := continuous_abs.comp Real.continuous_sinc
  have h5 := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hcont.intervalIntegrable 0 (5 * Real.pi))
    (hcont.intervalIntegrable (5 * Real.pi) (c * Real.pi))).symm
  have hsum : (∫ v in (0 : ℝ)..(5 * Real.pi), |Real.sinc v|) =
      ∑ k ∈ Finset.range 5,
        ∫ v in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sinc v| := by
    simpa using (intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ) * Real.pi) (n := 5)
      (fun _ _ ↦ hcont.intervalIntegrable _ _)).symm
  have hk : ∀ k : ℕ, ∫ v in ((k : ℝ) * Real.pi)..(((k + 1 : ℕ) : ℝ) * Real.pi), |Real.sinc v| =
      (-1 : ℝ) ^ k * (Real.sineIntegral (((k + 1 : ℕ) : ℝ) * Real.pi) -
        Real.sineIntegral ((k : ℝ) * Real.pi)) := fun k ↦
    integral_abs_sinc_eq_sineIntegral_sub k
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ k)) Real.pi_pos.le) le_rfl
  have htail := integral_abs_sinc_eq_sineIntegral_sub 5
    (by push_cast; exact mul_le_mul_of_nonneg_right hc5 Real.pi_pos.le)
    (by push_cast; exact mul_le_mul_of_nonneg_right hc6 Real.pi_pos.le)
  push_cast at htail
  rw [h5, hsum, Finset.sum_congr rfl fun k _ ↦ hk k, htail]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, zero_mul,
    Real.sineIntegral_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
  norm_num; ring

private lemma si_five_sum_bounds :
    let S := 2 * Real.sineIntegral Real.pi - 2 * Real.sineIntegral (2 * Real.pi) +
      2 * Real.sineIntegral (3 * Real.pi) - 2 * Real.sineIntegral (4 * Real.pi) +
      2 * Real.sineIntegral (5 * Real.pi)
    (45007010 / 10000000 : ℝ) ≤ S ∧ S ≤ (45007024 / 10000000 : ℝ) := by
  intro S
  have hb1 := mul_pi_bounds (q := 1) (lo := 3141592653589 / 10 ^ 12)
    (hi := 3141592653590 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  have hb2 := mul_pi_bounds (q := 2) (lo := 6283185307179 / 10 ^ 12)
    (hi := 6283185307180 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  have hb3 := mul_pi_bounds (q := 3) (lo := 9424777960769 / 10 ^ 12)
    (hi := 9424777960770 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  have hb4 := mul_pi_bounds (q := 4) (lo := 12566370614359 / 10 ^ 12)
    (hi := 12566370614360 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  have hb5 := mul_pi_bounds (q := 5) (lo := 15707963267948 / 10 ^ 12)
    (hi := 15707963267949 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hb1 hb2 hb3 hb4 hb5
  rw [one_mul] at hb1
  have h1 := sineIntegral_rat_bounds 6 (lo := 3141592653589 / 10 ^ 12)
    (hi := 3141592653590 / 10 ^ 12) (sl := 18519370 / 10 ^ 7) (su := 18519371 / 10 ^ 7)
    (x := Real.pi) (by norm_num) (by push_cast; exact hb1)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h2 := sineIntegral_rat_bounds 8 (lo := 6283185307179 / 10 ^ 12)
    (hi := 6283185307180 / 10 ^ 12) (sl := 14181515 / 10 ^ 7) (su := 14181516 / 10 ^ 7)
    (x := 2 * Real.pi) (by norm_num) (by push_cast; exact hb2)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h3 := sineIntegral_rat_bounds 10 (lo := 9424777960769 / 10 ^ 12)
    (hi := 9424777960770 / 10 ^ 12) (sl := 16747617 / 10 ^ 7) (su := 16747618 / 10 ^ 7)
    (x := 3 * Real.pi) (by norm_num) (by push_cast; exact hb3)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h4 := sineIntegral_rat_bounds 12 (lo := 12566370614359 / 10 ^ 12)
    (hi := 12566370614360 / 10 ^ 12) (sl := 14921612 / 10 ^ 7) (su := 14921613 / 10 ^ 7)
    (x := 4 * Real.pi) (by norm_num) (by push_cast; exact hb4)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have h5 := sineIntegral_rat_bounds 14 (lo := 15707963267948 / 10 ^ 12)
    (hi := 15707963267949 / 10 ^ 12) (sl := 16339647 / 10 ^ 7) (su := 16339650 / 10 ^ 7)
    (x := 5 * Real.pi) (by norm_num) (by push_cast; exact hb5)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  push_cast at h1 h2 h3 h4 h5; dsimp [S]; exact ⟨by linarith, by linarith⟩

private lemma cggMargin1_at_55603_pos : 0 < cggMargin1 (55603 / 10000) := by
  obtain ⟨hpi_lo, _⟩ := pi_bounds_d20
  obtain ⟨_, hS_hi⟩ := si_five_sum_bounds
  have hcb := mul_pi_bounds (q := 55603 / 10000) (lo := 17468197631755 / 10 ^ 12)
    (hi := 17468197631756 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hcb
  have hsi_c := sineIntegral_rat_bounds 15 (lo := 17468197631755 / 10 ^ 12)
    (hi := 17468197631756 / 10 ^ 12) (sl := 15632428 / 10 ^ 7) (su := 15632440 / 10 ^ 7)
    (x := (55603 / 10000 : ℝ) * Real.pi) (by norm_num) (by push_cast; exact hcb)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hId := cggAbsSincIntegral_eq_sineIntegral (c := 55603 / 10000) (by norm_num) (by norm_num)
  push_cast at hsi_c hpi_lo
  have htarg_lb : (2937504 / 1000000 : ℝ) ≤
      Real.pi * (55603 / 10000 - 1) ^ 2 / (4 * (55603 / 10000)) :=
    (by norm_num : (2937504 / 1000000 : ℝ) ≤
      (314159265358979323846 / 10 ^ 20) * (55603 / 10000 - 1) ^ 2 / (4 * (55603 / 10000))).trans
      (by gcongr)
  rw [cggMargin1_def, hId]; linarith [hsi_c.1, hS_hi]

/-- Positivity of the first Conrey–Ghosh–Gonek excess margin for all `c ≥ 55603 / 10000`. -/
theorem cggMargin1_pos_of_ge {c : ℝ} (hc : 55603 / 10000 ≤ c) : 0 < cggMargin1 c := by
  rcases hc.eq_or_lt with rfl | hlt
  · exact cggMargin1_at_55603_pos
  · exact cggMargin1_at_55603_pos.trans
      (strictMonoOn_cggMargin1 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hlt)

/-- Sharp certification of the first Conrey–Ghosh–Gonek lower bound: for all `c ≥ 55603 / 10000`,
$1 < c - 2\left(\frac{c}{\pi}\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv\right)^{1/2}$. -/
theorem cgg_abs_sinc_rhs_gt_one {c : ℝ} (hc : 55603 / 10000 ≤ c) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) :=
  (rhs_gt_one_iff_margin_pos (by linarith) (cggAbsSincIntegral_pos (by linarith)).le).mpr
    (cggMargin1_pos_of_ge hc)

/-- Conrey–Ghosh–Gonek large-gap threshold at `c ≥ 62 / 10`:
$1 < c - 2\left(\frac{c}{\pi}\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv\right)^{1/2}$. -/
theorem cgg_abs_sinc_rhs_gt_one_of_ge_62 {c : ℝ} (hc : 62 / 10 ≤ c) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) :=
  cgg_abs_sinc_rhs_gt_one (by linarith)

/-- Truncated `< 1` witness for the first Conrey–Ghosh–Gonek lower bound: at `c = 55602 / 10000`,
$c - 2\left(\frac{c}{\pi}\int_0^1 \frac{|\sin(\pi c v)|}{v}\,dv\right)^{1/2} < 1$. -/
theorem cgg_abs_sinc_rhs_lt_one_at_55602 :
    (55602 / 10000 : ℝ) - 2 * Real.sqrt
      (((55602 / 10000 : ℝ) / Real.pi) * cggAbsSincIntegral (55602 / 10000)) < 1 := by
  obtain ⟨_, hpi_hi⟩ := pi_bounds_d20
  obtain ⟨hS_lo, _⟩ := si_five_sum_bounds
  have hcb := mul_pi_bounds (q := 55602 / 10000) (lo := 17467883472489 / 10 ^ 12)
    (hi := 17467883472490 / 10 ^ 12) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hcb
  have hsi_c := sineIntegral_rat_bounds 15 (lo := 17467883472489 / 10 ^ 12)
    (hi := 17467883472490 / 10 ^ 12) (sl := 15632605 / 10 ^ 7) (su := 15632617 / 10 ^ 7)
    (x := (55602 / 10000 : ℝ) * Real.pi) (by norm_num) (by push_cast; exact hcb)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hId := cggAbsSincIntegral_eq_sineIntegral (c := 55602 / 10000) (by norm_num) (by norm_num)
  push_cast at hsi_c hpi_hi
  have htarg_ub : Real.pi * (55602 / 10000 - 1) ^ 2 / (4 * (55602 / 10000)) ≤ 2937429 / 1000000 :=
    (by gcongr : Real.pi * (55602 / 10000 - 1) ^ 2 / (4 * (55602 / 10000)) ≤
      (314159265358979323847 / 10 ^ 20) * (55602 / 10000 - 1) ^ 2 / (4 * (55602 / 10000))).trans
      (by norm_num)
  refine (rhs_lt_one_iff_margin_neg (by norm_num) (cggAbsSincIntegral_pos (by norm_num)).le).mpr ?_
  rw [hId]; linarith [hsi_c.2, hS_lo]

private lemma cggSincSqIntegral_eq_si_sub {c : ℝ} (hc : 3 < c) :
    cggSincSqIntegral c = Real.sineIntegral (2 * c * Real.pi) -
      Real.sin ((c - 3) * Real.pi) ^ 2 / (c * Real.pi) := by
  have hpc : Real.pi * c ≠ 0 := (mul_pos Real.pi_pos (by linarith)).ne'
  rw [cggSincSqIntegral_def, integral_sinc_sq_eq_sineIntegral_sub,
    show 2 * (Real.pi * c) = 2 * c * Real.pi by ring, Real.sinc_of_ne_zero hpc, div_pow,
    show Real.pi * c = (c - 3) * Real.pi + (3 : ℕ) * Real.pi by push_cast; ring,
    Real.sin_add_nat_mul_pi]
  field_simp [hpc]; ring

private lemma cggMargin2_at_36748_pos : 0 < cggMargin2 (36748 / 10000) := by
  obtain ⟨hpi_lo, _⟩ := pi_bounds_d20
  have h2c_b := mul_pi_bounds (q := 2 * (36748 / 10000)) (lo := 2308944936682354 / 10 ^ 14)
    (hi := 2308944936682356 / 10 ^ 14) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h2c_b
  have hsi := sineIntegral_rat_bounds 18 (lo := 2308944936682354 / 10 ^ 14)
    (hi := 2308944936682356 / 10 ^ 14) (sl := 15920844 / 10 ^ 7) (su := 15920891 / 10 ^ 7)
    (x := 2 * (36748 / 10000 : ℝ) * Real.pi) (by norm_num)
    (by push_cast; exact h2c_b)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hw_b := mul_pi_bounds (q := 36748 / 10000 - 3) (lo := 2119946 / 10 ^ 6)
    (hi := 2119947 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hw_b
  have hsin := sin_rat_bounds 3 (lo := 2119946 / 10 ^ 6) (hi := 2119947 / 10 ^ 6)
    (sl := 8529662 / 10 ^ 7) (su := 8529706 / 10 ^ 7)
    (x := ((36748 / 10000 : ℝ) - 3) * Real.pi) (by norm_num)
    (by push_cast; exact hw_b)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hx := mul_pi_bounds (q := 36748 / 10000) (lo := 11544724 / 10 ^ 6)
    (hi := 11544725 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsi hsin hx hpi_lo
  have hsq_div : (8529662 / 10 ^ 7 : ℝ) ^ 2 / (11544725 / 10 ^ 6) ≤
      Real.sin ((36748 / 10000 - 3) * Real.pi) ^ 2 / ((36748 / 10000) * Real.pi) :=
    div_le_div₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hsin.1 2)
      (by linarith [hx.1]) hx.2
  have htarg_lb : (1529110 / 1000000 : ℝ) ≤
      Real.pi * (36748 / 10000 - 1) ^ 2 / (4 * (36748 / 10000)) :=
    (by norm_num : (1529110 / 1000000 : ℝ) ≤
      (314159265358979323846 / 10 ^ 20) * (36748 / 10000 - 1) ^ 2 / (4 * (36748 / 10000))).trans
      (by gcongr)
  rw [cggMargin2_def, cggSincSqIntegral_eq_si_sub (by norm_num)]
  linarith [hsi.2, hsq_div, htarg_lb]

/-- Positivity of the second Conrey–Ghosh–Gonek excess margin for all `c ≥ 36748 / 10000`. -/
theorem cggMargin2_pos_of_ge {c : ℝ} (hc : 36748 / 10000 ≤ c) : 0 < cggMargin2 c := by
  rcases hc.eq_or_lt with rfl | hlt
  · exact cggMargin2_at_36748_pos
  · exact cggMargin2_at_36748_pos.trans
      (strictMonoOn_cggMargin2 (Set.mem_Ici.mpr (by norm_num)) (Set.mem_Ici.mpr (by linarith)) hlt)

/-- Sharp certification of the second Conrey–Ghosh–Gonek lower bound: for all `c ≥ 36748 / 10000`,
$1 < c - 2\left(\frac{c}{\pi}\int_0^{\pi c} \mathrm{sinc}(v)^2\,dv\right)^{1/2}$. -/
theorem cgg_sinc_sq_rhs_gt_one {c : ℝ} (hc : 36748 / 10000 ≤ c) :
    1 < c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) :=
  (rhs_gt_one_iff_margin_pos (by linarith) (cggSincSqIntegral_pos (by linarith)).le).mpr
    (cggMargin2_pos_of_ge hc)

/-- Truncated `< 1` witness for the second Conrey–Ghosh–Gonek lower bound: at `c = 36747 / 10000`,
$c - 2\left(\frac{c}{\pi}\int_0^{\pi c} \mathrm{sinc}(v)^2\,dv\right)^{1/2} < 1$. -/
theorem cgg_sinc_sq_rhs_lt_one_at_36747 :
    (36747 / 10000 : ℝ) - 2 * Real.sqrt
      (((36747 / 10000 : ℝ) / Real.pi) * cggSincSqIntegral (36747 / 10000)) < 1 := by
  obtain ⟨_, hpi_hi⟩ := pi_bounds_d20
  have h2c_b := mul_pi_bounds (q := 2 * (36747 / 10000)) (lo := 2308882104829282 / 10 ^ 14)
    (hi := 2308882104829284 / 10 ^ 14) (by norm_num) (by norm_num) (by norm_num)
  push_cast at h2c_b
  have hsi := sineIntegral_rat_bounds 18 (lo := 2308882104829282 / 10 ^ 14)
    (hi := 2308882104829284 / 10 ^ 14) (sl := 15921086 / 10 ^ 7) (su := 15921134 / 10 ^ 7)
    (x := 2 * (36747 / 10000 : ℝ) * Real.pi) (by norm_num)
    (by push_cast; exact h2c_b)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hw_b := mul_pi_bounds (q := 36747 / 10000 - 3) (lo := 2119632 / 10 ^ 6)
    (hi := 2119633 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hw_b
  have hsin := sin_rat_bounds 3 (lo := 2119632 / 10 ^ 6) (hi := 2119633 / 10 ^ 6)
    (sl := 8531301 / 10 ^ 7) (su := 8531345 / 10 ^ 7)
    (x := ((36747 / 10000 : ℝ) - 3) * Real.pi) (by norm_num)
    (by push_cast; exact hw_b)
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
    (by norm_num [Finset.sum_range_succ, Nat.factorial])
  have hx := mul_pi_bounds (q := 36747 / 10000) (lo := 11544410 / 10 ^ 6)
    (hi := 11544411 / 10 ^ 6) (by norm_num) (by norm_num) (by norm_num)
  push_cast at hsi hsin hx hpi_hi
  have hsq_div : Real.sin ((36747 / 10000 - 3) * Real.pi) ^ 2 / ((36747 / 10000) * Real.pi) ≤
      (8531345 / 10 ^ 7 : ℝ) ^ 2 / (11544410 / 10 ^ 6) :=
    div_le_div₀ (by positivity)
      (pow_le_pow_left₀ (by linarith [hsin.1]) hsin.2 2) (by norm_num) hx.1
  have htarg_ub : Real.pi * (36747 / 10000 - 1) ^ 2 / (4 * (36747 / 10000)) ≤
      1529038 / 1000000 :=
    (by gcongr : Real.pi * (36747 / 10000 - 1) ^ 2 / (4 * (36747 / 10000)) ≤
      (314159265358979323847 / 10 ^ 20) * (36747 / 10000 - 1) ^ 2 / (4 * (36747 / 10000))).trans
      (by norm_num)
  refine (rhs_lt_one_iff_margin_neg (by norm_num) (cggSincSqIntegral_pos (by norm_num)).le).mpr ?_
  rw [cggSincSqIntegral_eq_si_sub (by norm_num)]; linarith [hsi.1, hsq_div, htarg_ub]

/-! ### 6. Asymptotic `1 < h(c)` Theorems and Non-Vacuity Witness -/

/-- Asymptotic `1 < moFunctional c T δ a` from the first Conrey–Ghosh–Gonek lower bound:
for every `c ≥ 55603 / 10000`, there exists `T₀ > 1` such that for all `T ≥ T₀`, `0 ≤ δ ≤ 1`,
and sequences `a` with `0 < moDenominator T δ a`, `1 < moFunctional c T δ a`. -/
theorem moFunctional_gt_one_of_cgg_abs_sinc {c : ℝ} (hc : 55603 / 10000 ≤ c) :
    ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ ⦃T δ : ℝ⦄, T₀ ≤ T → 0 ≤ δ → δ ≤ 1 → ∀ a : ℕ → ℂ,
      0 < moDenominator T δ a → 1 < moFunctional c T δ a := by
  have hgap : 0 < c - 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) - 1 :=
    sub_pos.mpr (cgg_abs_sinc_rhs_gt_one hc)
  let K : ℝ := Real.sqrt (Real.pi * c / (4 * cggAbsSincIntegral c)) *
    ((Real.log 4 + 4) * (4 * c * (c + 1) + 2 * Real.pi * c ^ 2))
  have hK_nn : 0 ≤ K := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), Real.pi_pos]
  let gap : ℝ := c - 2 * Real.sqrt ((c / Real.pi) * cggAbsSincIntegral c) - 1
  refine ⟨max 2 (Real.exp ((K + 1) / gap)), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro T δ hT hδ0 hδ1 a hdenom
  have hT1 : 1 < T := lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans hT)
  have hlogT : (K + 1) / gap ≤ Real.log T := by
    calc (K + 1) / gap = Real.log (Real.exp ((K + 1) / gap)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlog_pos : 0 < Real.log T := Real.log_pos hT1
  have herr : K / Real.log T < gap := by
    rw [div_lt_iff₀ hlog_pos]
    have hmul := (div_le_iff₀ hgap).mp hlogT
    linarith
  linarith [moFunctional_ge_cgg_abs_sinc (by linarith : 0 < c) hT1 hδ0 hδ1 a hdenom]

/-- Asymptotic `1 < moFunctional c T δ a` from the second Conrey–Ghosh–Gonek lower bound:
for every `c ≥ 36748 / 10000`, there exists `T₀ > 1` such that for all `T ≥ T₀`, `0 ≤ δ ≤ 1`,
and sequences `a` with `0 < moDenominator T δ a`, `1 < moFunctional c T δ a`. -/
theorem moFunctional_gt_one_of_cgg_sinc_sq {c : ℝ} (hc : 36748 / 10000 ≤ c) :
    ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ ⦃T δ : ℝ⦄, T₀ ≤ T → 0 ≤ δ → δ ≤ 1 → ∀ a : ℕ → ℂ,
      0 < moDenominator T δ a → 1 < moFunctional c T δ a := by
  have hgap : 0 < c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) - 1 :=
    sub_pos.mpr (cgg_sinc_sq_rhs_gt_one hc)
  let K : ℝ := (Real.log 4 + 4) * (8 * c ^ 2 + 8 * Real.pi * c ^ 3)
  have hK_nn : 0 ≤ K := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4), Real.pi_pos]
  let gap : ℝ := c - 2 * Real.sqrt ((c / Real.pi) * cggSincSqIntegral c) - 1
  refine ⟨max 2 (Real.exp ((K + 1) / gap ^ 2)), lt_of_lt_of_le one_lt_two (le_max_left _ _), ?_⟩
  intro T δ hT hδ0 hδ1 a hdenom
  have hT1 : 1 < T := lt_of_lt_of_le one_lt_two ((le_max_left _ _).trans hT)
  have hlogT : (K + 1) / gap ^ 2 ≤ Real.log T := by
    calc (K + 1) / gap ^ 2 = Real.log (Real.exp ((K + 1) / gap ^ 2)) := (Real.log_exp _).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hT)
  have hlog_pos : 0 < Real.log T := Real.log_pos hT1
  have hsq : K < gap ^ 2 * Real.log T := by
    have hmul := (div_le_iff₀ (sq_pos_of_pos hgap)).mp hlogT
    linarith
  have herr : Real.sqrt K / Real.sqrt (Real.log T) < gap := by
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hlog_pos)]
    have hlt := Real.sqrt_lt_sqrt hK_nn hsq
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hgap.le] at hlt
  linarith [moFunctional_ge_cgg_sinc_sq (by linarith : 0 ≤ c) hT1 hδ0 hδ1 a hdenom]

/-- Joint intended-domain non-vacuity witness at `c = 4`, `δ = 1 / 10` (`1 < moFunctional`). -/
theorem moFunctional_gt_one_witness_four :
    ∃ T₀ : ℝ, 1 < T₀ ∧ ∀ ⦃T : ℝ⦄, T₀ ≤ T →
      1 < moFunctional 4 T (1 / 10) (fun k : ℕ ↦ ((1 / √(k : ℝ) : ℝ) : ℂ)) := by
  obtain ⟨T₀, hT₀, hmain⟩ := moFunctional_gt_one_of_cgg_sinc_sq (c := 4) (by norm_num)
  refine ⟨max T₀ 2, lt_of_lt_of_le hT₀ (le_max_left _ _), fun T hT ↦ ?_⟩
  have hT_ge : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT_ge1 : 1 ≤ T := by linarith [(le_max_right _ _).trans hT]
  have hy_ge1 : 1 ≤ moCutoff T (1 / 10) := by
    rw [moCutoff_def]; exact Real.one_le_rpow hT_ge1 (by norm_num)
  have hdenom : 0 < moDenominator T (1 / 10) (fun k : ℕ ↦ ((1 / √(k : ℝ) : ℝ) : ℂ)) := by
    rw [moDenominator_def]
    have h1_mem : (1 : ℕ) ∈ Finset.Icc 1 ⌊moCutoff T (1 / 10)⌋₊ :=
      Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_floor (by simpa using hy_ge1)⟩
    have hterm1 : (0 : ℝ) < ‖((1 / √((1 : ℕ) : ℝ) : ℝ) : ℂ)‖ ^ 2 := by norm_num
    exact lt_of_lt_of_le hterm1 (Finset.single_le_sum (f := fun k : ℕ ↦
      ‖((1 / √(k : ℝ) : ℝ) : ℂ)‖ ^ 2) (fun _ _ ↦ sq_nonneg _) h1_mem)
  exact hmain hT_ge (by norm_num) (by norm_num) _ hdenom

end Papers.arxiv_2201_10676

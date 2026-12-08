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

public import Papers.arxiv_2201_10676.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.AbelSummation

/-!
# Abel Summation and Section 2 `H(x)` Estimates (`arXiv:2201.10676`)

This module proves the general Abel summation formulas against `vonMangoldtRecipSum`, the exact
integration-by-parts identity `\eqref{S1eq}` for `moH`, the repaired sharp estimate and
`O_c(1 / log T)` reduction to `Real.sineIntegral`, and the formal Lean counterexample to the
line 137 remainder claim (`main.tex:137`).

## Main declarations

* `Papers.«arxiv-2201.10676».sum_Ioc_mul_vonMangoldt_div_eq_abel`,
  `Papers.«arxiv-2201.10676».sum_Ioc_mul_vonMangoldt_div_eq_integral_add_err`,
  `Papers.«arxiv-2201.10676».abs_sum_Ioc_mul_vonMangoldt_div_sub_integral_le`,
  `Papers.«arxiv-2201.10676».sum_Icc_mul_vonMangoldt_div_eq_integral_add_err`:
  general Abel summation formulas and remainder bounds against `vonMangoldtRecipSum`.
* `Papers.«arxiv-2201.10676».moH_eq_integral_add_err`,
  `Papers.«arxiv-2201.10676».abs_moH_sub_integral_le`,
  `Papers.«arxiv-2201.10676».integral_gKernel_div_eq_sineIntegral`,
  `Papers.«arxiv-2201.10676».abs_moH_sub_sineIntegral_le`,
  `Papers.«arxiv-2201.10676».abs_moH_sub_sineIntegral_le_of_le`:
  `\eqref{S1eq}`, its repaired sharp estimate, and reduction to `Real.sineIntegral`.
* `Papers.«arxiv-2201.10676».erratum_H_sub_integral_not_O_log_sq_div_log_cube`:
  formal Lean counterexample to the over-strong remainder claim at `main.tex:137`.

## Source correspondence

* `main.tex`:
  - `\label{S1eq}` (lines 126–141): `moH_eq_integral_add_err`, `abs_moH_sub_integral_le`,
    `integral_gKernel_div_eq_sineIntegral`, `abs_moH_sub_sineIntegral_le`,
    `abs_moH_sub_sineIntegral_le_of_le`.

## Formalization notes

* `main.tex:137`: `H(x) = ∫_1^x g(u)/u du + O(log^2 x / (log T)^3)` drops `O(g(x)) = O(1 / log T)`;
  refuted in `erratum_H_sub_integral_not_O_log_sq_div_log_cube`, repaired in
  `abs_moH_sub_integral_le`.
-/

@[expose] public section

open Filter Finset MeasureTheory Real
open scoped ArithmeticFunction Topology

namespace Papers.arxiv_2201_10676

private lemma intervalIntegrable_mul_vonMangoldtRecipSum {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc u v)) :
    IntervalIntegrable (fun t : ℝ ↦ h t * vonMangoldtRecipSum t) volume u v := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le huv]
  let c : ℕ → ℝ := fun n ↦ Λ n / (n : ℝ)
  have hint := integrableOn_mul_sum_Icc c (m := 0) (zero_le_one.trans hu) hh.integrableOn_Icc
  refine (hint.mono_set Set.Ioc_subset_Icc_self).congr_fun (fun t _ ↦ ?_) measurableSet_Ioc
  dsimp only
  congr 1
  rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, ← vonMangoldtRecipSum_eq_Ioc]
  simp [c]

private lemma intervalIntegrable_mul_vonMangoldtErr {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    {h : ℝ → ℝ} (hh : ContinuousOn h (Set.Icc u v)) :
    IntervalIntegrable (fun t : ℝ ↦ h t * (vonMangoldtRecipSum t - Real.log t)) volume u v := by
  have hL := intervalIntegrable_mul_vonMangoldtRecipSum hu huv hh
  have hlog_c : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le (hu.trans ht.1)).ne'
  have hlog_int : IntervalIntegrable (fun t : ℝ ↦ h t * Real.log t) volume u v :=
    (hh.mul hlog_c).intervalIntegrable_of_Icc huv
  simpa only [mul_sub] using hL.sub hlog_int

/-- Exact Abel summation formula over `(u, v]` for `1 ≤ u ≤ v` against `vonMangoldtRecipSum`. -/
theorem sum_Ioc_mul_vonMangoldt_div_eq_abel {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc u v)) :
    (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f n * (Λ n / (n : ℝ))) =
      f v * vonMangoldtRecipSum v - f u * vonMangoldtRecipSum u -
        ∫ t in u..v, f' t * vonMangoldtRecipSum t := by
  let c : ℕ → ℝ := fun n ↦ Λ n / (n : ℝ)
  have hc_sum : ∀ t : ℝ, ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k = vonMangoldtRecipSum t := fun t ↦ by
    rw [Finset.Icc_eq_cons_Ioc (Nat.zero_le _), Finset.sum_cons, ← vonMangoldtRecipSum_eq_Ioc]
    simp [c]
  have hf_int : IntegrableOn (deriv f) (Set.Icc u v) :=
    hf'.integrableOn_Icc.congr_fun (fun t ht ↦ ((hf t ht).deriv).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul c (zero_le_one.trans hu) huv
    (fun t ht ↦ (hf t ht).differentiableAt) hf_int
  rw [hc_sum v, hc_sum u] at habel
  rw [habel, intervalIntegral.integral_of_le huv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  rw [(hf t ⟨ht.1.le, ht.2⟩).deriv, hc_sum t]

/-- Smooth integration-by-parts Abel summation formula over `(u, v]` (`1 ≤ u ≤ v`), isolating
the Chebyshev remainder `vonMangoldtRecipSum t - Real.log t`. -/
theorem sum_Ioc_mul_vonMangoldt_div_eq_integral_add_err {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc u v)) :
    (∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f n * (Λ n / (n : ℝ))) =
      (∫ t in u..v, f t / t) +
        f v * (vonMangoldtRecipSum v - Real.log v) -
        f u * (vonMangoldtRecipSum u - Real.log u) -
        ∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t) := by
  have hlog_deriv : ∀ t ∈ Set.uIcc u v, HasDerivAt Real.log t⁻¹ t := fun t ht ↦ by
    rw [Set.uIcc_of_le huv] at ht
    exact Real.hasDerivAt_log (zero_lt_one.trans_le (hu.trans ht.1)).ne'
  have hlog_c : ContinuousOn Real.log (Set.Icc u v) :=
    Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le (hu.trans ht.1)).ne'
  have hinv_int : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume u v :=
    (continuousOn_inv₀.mono fun t (ht : t ∈ Set.Icc u v) ↦
      (zero_lt_one.trans_le (hu.trans ht.1)).ne').intervalIntegrable_of_Icc huv
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := f) (v := Real.log) (u' := f') (v' := fun t ↦ t⁻¹)
    (fun t ht ↦ hf t (by rwa [Set.uIcc_of_le huv] at ht))
    hlog_deriv (hf'.intervalIntegrable_of_Icc huv) hinv_int
  have hL_int := intervalIntegrable_mul_vonMangoldtRecipSum hu huv hf'
  have hflog_int : IntervalIntegrable (fun t : ℝ ↦ f' t * Real.log t) volume u v :=
    (hf'.mul hlog_c).intervalIntegrable_of_Icc huv
  have hsplit : (∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)) =
      (∫ t in u..v, f' t * vonMangoldtRecipSum t) - ∫ t in u..v, f' t * Real.log t := by
    rw [← intervalIntegral.integral_sub hL_int hflog_int]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hcomm : (∫ t in u..v, f' t * Real.log t) = ∫ t in u..v, Real.log t * f' t :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hdiv_eq : (∫ t in u..v, f t * t⁻¹) = ∫ t in u..v, f t / t :=
    intervalIntegral.integral_congr fun _ _ ↦ (div_eq_mul_inv _ _).symm
  have habel := sum_Ioc_mul_vonMangoldt_div_eq_abel hu huv hf hf'
  linarith

/-- Uniform Chebyshev remainder bound for Abel summation over `(u, v]` (`1 ≤ u ≤ v`). -/
theorem abs_sum_Ioc_mul_vonMangoldt_div_sub_integral_le {u v : ℝ} (hu : 1 ≤ u) (huv : u ≤ v)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc u v, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc u v)) :
    |∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f n * (Λ n / (n : ℝ)) - ∫ t in u..v, f t / t| ≤
      (Real.log 4 + 4) * (|f v| + |f u| + ∫ t in u..v, |f' t|) := by
  have habel := sum_Ioc_mul_vonMangoldt_div_eq_integral_add_err hu huv hf hf'
  have hE : ∀ t ∈ Set.Icc u v, |vonMangoldtRecipSum t - Real.log t| ≤ Real.log 4 + 4 :=
    fun _ ht ↦ abs_vonMangoldtRecipSum_sub_log_le (hu.trans ht.1)
  have hint_prod := intervalIntegrable_mul_vonMangoldtErr hu huv hf'
  have hint_abs : IntervalIntegrable (fun t : ℝ ↦ (Real.log 4 + 4) * |f' t|) volume u v :=
    (continuousOn_const.mul (continuous_abs.comp_continuousOn hf')).intervalIntegrable_of_Icc huv
  have hint_bd : |∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)| ≤
      (Real.log 4 + 4) * ∫ t in u..v, |f' t| := by
    rw [← Real.norm_eq_abs, ← intervalIntegral.integral_const_mul]
    calc
      ‖∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)‖
          ≤ ∫ t in u..v, ‖f' t * (vonMangoldtRecipSum t - Real.log t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm huv
      _ ≤ ∫ t in u..v, (Real.log 4 + 4) * |f' t| := by
            refine intervalIntegral.integral_mono_on huv hint_prod.norm hint_abs fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.log 4 + 4)]
            exact mul_le_mul_of_nonneg_left (hE t ht) (abs_nonneg _)
  have hv_bd : |f v * (vonMangoldtRecipSum v - Real.log v)| ≤ (Real.log 4 + 4) * |f v| := by
    rw [abs_mul, mul_comm (Real.log 4 + 4)]
    exact mul_le_mul_of_nonneg_left (hE v ⟨huv, le_rfl⟩) (abs_nonneg _)
  have hu_bd : |f u * (vonMangoldtRecipSum u - Real.log u)| ≤ (Real.log 4 + 4) * |f u| := by
    rw [abs_mul, mul_comm (Real.log 4 + 4)]
    exact mul_le_mul_of_nonneg_left (hE u ⟨le_rfl, huv⟩) (abs_nonneg _)
  have hsub : ∑ n ∈ Finset.Ioc ⌊u⌋₊ ⌊v⌋₊, f n * (Λ n / (n : ℝ)) - ∫ t in u..v, f t / t =
      f v * (vonMangoldtRecipSum v - Real.log v) - f u * (vonMangoldtRecipSum u - Real.log u) -
        ∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t) := by
    linarith
  rw [hsub]
  calc
    |f v * (vonMangoldtRecipSum v - Real.log v) - f u * (vonMangoldtRecipSum u - Real.log u) -
        ∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)|
        ≤ |f v * (vonMangoldtRecipSum v - Real.log v) -
            f u * (vonMangoldtRecipSum u - Real.log u)| +
          |∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)| := abs_sub _ _
    _ ≤ |f v * (vonMangoldtRecipSum v - Real.log v)| +
          |f u * (vonMangoldtRecipSum u - Real.log u)| +
          |∫ t in u..v, f' t * (vonMangoldtRecipSum t - Real.log t)| := by
          gcongr; exact abs_sub _ _
    _ ≤ (Real.log 4 + 4) * |f v| + (Real.log 4 + 4) * |f u| +
          (Real.log 4 + 4) * ∫ t in u..v, |f' t| := by gcongr
    _ = (Real.log 4 + 4) * (|f v| + |f u| + ∫ t in u..v, |f' t|) := by ring

/-- Exact `[1, x]` specialization of `sum_Ioc_mul_vonMangoldt_div_eq_integral_add_err` (`1 ≤ x`). -/
theorem sum_Icc_mul_vonMangoldt_div_eq_integral_add_err {x : ℝ} (hx : 1 ≤ x)
    {f f' : ℝ → ℝ} (hf : ∀ t ∈ Set.Icc 1 x, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc 1 x)) :
    (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (Λ n / (n : ℝ))) =
      (∫ t in (1 : ℝ)..x, f t / t) +
        f x * (vonMangoldtRecipSum x - Real.log x) -
        ∫ t in (1 : ℝ)..x, f' t * (vonMangoldtRecipSum t - Real.log t) := by
  have h := sum_Ioc_mul_vonMangoldt_div_eq_integral_add_err le_rfl hx hf hf'
  rw [Nat.floor_one, vonMangoldtRecipSum_of_lt_two one_lt_two, Real.log_one, sub_zero, mul_zero,
    sub_zero] at h
  have hsum : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (Λ n / (n : ℝ))) =
      ∑ n ∈ Finset.Ioc 1 ⌊x⌋₊, f n * (Λ n / (n : ℝ)) := by
    rw [Finset.Icc_eq_cons_Ioc (Nat.le_floor (by simpa using hx)), Finset.sum_cons,
      ArithmeticFunction.vonMangoldt_apply_one, zero_div, mul_zero, zero_add]
  linarith

/-- Integration-by-parts decomposition for `moH c T x` when `1 < T` and `1 ≤ x`, isolating the
boundary term and derivative remainder against `vonMangoldtRecipSum t - Real.log t`. -/
theorem moH_eq_integral_add_err (c : ℝ) {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x) :
    moH c T x =
      (∫ u in (1 : ℝ)..x, gKernel c T u / u) +
        gKernel c T x * (vonMangoldtRecipSum x - Real.log x) -
        ∫ u in (1 : ℝ)..x, gKernelDeriv c T u * (vonMangoldtRecipSum u - Real.log u) := by
  rw [moH_def]
  exact sum_Icc_mul_vonMangoldt_div_eq_integral_add_err hx
    (fun _ ht ↦ hasDerivAt_gKernel c hT (zero_lt_one.trans_le ht.1))
    ((continuousOn_gKernelDeriv c hT).mono fun _ ht ↦ Set.mem_Ioi.mpr (zero_lt_one.trans_le ht.1))

/-- Counterexample showing that `moH (1 / 2) T 2 - ∫ u in 1..2, gKernel (1 / 2) T u / u` cannot
be `O((log 2)^2 / (log T)^3)` as `T → ∞`, because the boundary term `gKernel * O(1)` has
magnitude `Θ(1 / log T)`. -/
theorem erratum_H_sub_integral_not_O_log_sq_div_log_cube :
    ¬ ∃ C : ℝ, ∃ T₀ ≥ (2 : ℝ), ∀ T ≥ T₀,
      |moH (1 / 2) T 2 - ∫ u in (1 : ℝ)..2, gKernel (1 / 2) T u / u| ≤
        C * Real.log 2 ^ 2 / Real.log T ^ 3 := by
  rintro ⟨C, T₀, -, hbound⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log two_pos h
      _ = 1 := Real.log_exp 1
  set K : ℝ := Real.sqrt (max 1 (4 * |C| + 1))
  set T : ℝ := max (max T₀ 16) (Real.exp K)
  have hT_T₀ : T₀ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hT16 : 16 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hT1 : 1 < T := by linarith
  have hlogT_ge_exp : K ≤ Real.log T := by
    calc K = Real.log (Real.exp K) := (Real.log_exp K).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos K) (le_max_right _ _)
  have hlogT_ge_4 : 4 * Real.log 2 ≤ Real.log T := by
    calc 4 * Real.log 2 = Real.log (2 ^ (4 : ℕ)) := by rw [Real.log_pow]; norm_num
      _ = Real.log 16 := by norm_num
      _ ≤ Real.log T := Real.log_le_log (by norm_num) hT16
  have hlogT_pos : 0 < Real.log T := by linarith
  have hmoH_ub : moH (1 / 2) T 2 ≤ (Real.log 2 / 2) / Real.log T := by
    rw [moH_def]
    have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
    rw [hfl, Finset.sum_Icc_succ_top (by norm_num : 1 ≤ 2)]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one,
      ArithmeticFunction.vonMangoldt_apply_one, zero_div, mul_zero, zero_add]
    have hlam2 : Λ 2 = Real.log 2 := ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two
    have hg2 : gKernel (1 / 2) T 2 ≤ 1 / Real.log T := by
      simpa using gKernel_le (by norm_num : (0 : ℝ) ≤ 1 / 2) hT1 (2 : ℝ)
    rw [hlam2, show (2 : ℕ) = (2 : ℝ) by norm_num]
    calc gKernel (1 / 2) T 2 * (Real.log 2 / 2)
        ≤ (1 / Real.log T) * (Real.log 2 / 2) := by gcongr
      _ = (Real.log 2 / 2) / Real.log T := by ring
  have hint_lb : (3 / 4) * Real.log 2 / Real.log T ≤
      ∫ u in (1 : ℝ)..2, gKernel (1 / 2) T u / u := by
    have hcont1 : IntervalIntegrable (fun u : ℝ ↦ (3 / 4 : ℝ) / (u * Real.log T)) volume 1 2 :=
      ((continuousOn_const.div (continuousOn_id.mul continuousOn_const)
        fun _ (hu : _ ∈ Set.Icc (1 : ℝ) 2) ↦
          (mul_pos (zero_lt_one.trans_le hu.1) hlogT_pos).ne').intervalIntegrable_of_Icc
        (by norm_num))
    have hcont2 : IntervalIntegrable (fun u : ℝ ↦ gKernel (1 / 2) T u / u) volume 1 2 :=
      (((continuousOn_gKernel (1 / 2) T).div continuousOn_id fun _ hu ↦
        (Set.mem_Ioi.mp hu).ne').mono fun _ hu ↦
        Set.mem_Ioi.mpr (by linarith [hu.1])).intervalIntegrable_of_Icc (by norm_num)
    have hpt : ∀ u ∈ Set.Icc (1 : ℝ) 2,
        (3 / 4 : ℝ) / (u * Real.log T) ≤ gKernel (1 / 2) T u / u := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      have hlogu_nn : 0 ≤ Real.log u := Real.log_nonneg hu.1
      have hlogu_le : Real.log u ≤ Real.log 2 := Real.log_le_log hu0 hu.2
      set v : ℝ := Real.pi * (1 / 2) * Real.log u / Real.log T
      have hv_nn : 0 ≤ v :=
        div_nonneg (mul_nonneg (by positivity [Real.pi_pos]) hlogu_nn) hlogT_pos.le
      have hv_le : v ≤ 1 / 2 := by
        have hpi : Real.pi < 3.15 := Real.pi_lt_d2
        have h1 : Real.pi * (1 / 2) * Real.log u ≤ (1 / 2) * Real.log T := by
          nlinarith
        exact (div_le_iff₀ hlogT_pos).mpr h1
      have hsinc_lb : 3 / 4 ≤ Real.sinc v := by
        by_cases hv0 : v = 0
        · rw [hv0, Real.sinc_zero]; norm_num
        · have hv_pos : 0 < v := lt_of_le_of_ne hv_nn (Ne.symm hv0)
          rw [Real.sinc_of_ne_zero hv0, le_div_iff₀ hv_pos]
          have hcube := Real.sin_ge_sub_cube hv_nn
          nlinarith [sq_nonneg v]
      rw [gKernel_def]
      calc (3 / 4 : ℝ) / (u * Real.log T)
          = ((2 * (1 / 2) / Real.log T) * (3 / 4)) / u := by ring
        _ ≤ ((2 * (1 / 2) / Real.log T) * Real.sinc v) / u := by gcongr
    have hint_mono :=
      intervalIntegral.integral_mono_on (by norm_num : (1 : ℝ) ≤ 2) hcont1 hcont2 hpt
    have hlog_val : ∫ u in (1 : ℝ)..2, (3 / 4 : ℝ) / (u * Real.log T) =
        (3 / 4) * Real.log 2 / Real.log T := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u : ℝ ↦ ((3 / 4 : ℝ) / Real.log T) * Real.log u)
        (a := 1) (b := 2)
        (fun u hu ↦ by
          rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] at hu
          have hu0 : u ≠ 0 := by linarith [hu.1]
          exact ((Real.hasDerivAt_log hu0).const_mul _).congr_deriv (by ring))
        hcont1
      rw [hftc, Real.log_one, mul_zero, sub_zero]
      ring
    linarith [hlog_val]
  have hdiff_lb : Real.log 2 / 4 / Real.log T ≤
      |moH (1 / 2) T 2 - ∫ u in (1 : ℝ)..2, gKernel (1 / 2) T u / u| := by
    have hdiff_eq : Real.log 2 / 4 / Real.log T =
        (3 / 4) * Real.log 2 / Real.log T - (Real.log 2 / 2) / Real.log T := by ring
    have h1 : Real.log 2 / 4 / Real.log T ≤
        (∫ u in (1 : ℝ)..2, gKernel (1 / 2) T u / u) - moH (1 / 2) T 2 := by linarith
    exact h1.trans ((le_abs_self _).trans (abs_sub_comm _ _).le)
  have hC_lt : C * Real.log 2 ^ 2 / Real.log T ^ 3 < Real.log 2 / 4 / Real.log T := by
    have hK_nn : 0 ≤ Real.sqrt (max 1 (4 * |C| + 1)) := Real.sqrt_nonneg _
    have hlogT_sq : 4 * |C| + 1 ≤ Real.log T ^ 2 := by
      have h1 : K ^ 2 ≤ Real.log T ^ 2 := sq_le_sq.mpr
        (by rw [abs_of_nonneg hK_nn, abs_of_pos hlogT_pos]; exact hlogT_ge_exp)
      have h2 : max 1 (4 * |C| + 1) = K ^ 2 := (Real.sq_sqrt (by positivity)).symm
      linarith [le_max_right (1 : ℝ) (4 * |C| + 1)]
    have hnum : C * Real.log 2 ^ 2 < Real.log 2 / 4 * Real.log T ^ 2 := by
      calc C * Real.log 2 ^ 2 ≤ |C| * Real.log 2 ^ 2 := by gcongr; exact le_abs_self C
        _ ≤ |C| * (Real.log 2 * 1) := by rw [sq]; gcongr
        _ = |C| * Real.log 2 := by ring
        _ < (Real.log 2 / 4) * (4 * |C| + 1) := by nlinarith
        _ ≤ (Real.log 2 / 4) * Real.log T ^ 2 := by gcongr
    rw [div_lt_div_iff₀ (pow_pos hlogT_pos 3) hlogT_pos]
    nlinarith [pow_pos hlogT_pos 1]
  linarith [hbound T hT_T₀]

/-- Sharp explicit error estimate for `moH c T x` relative to `∫ u in 1..x, gKernel c T u / u`
for all `c : ℝ`, `1 < T`, and `1 ≤ x`:
$|H(x) - \int_1^x \frac{g(u)}{u}\,du| \le
  (\log 4 + 4)\left(\frac{2|c|}{\log T} +
    \frac{\pi^2 |c|^3}{3}\frac{(\log x)^2}{(\log T)^3}\right)$. -/
theorem abs_moH_sub_integral_le (c : ℝ) {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x) :
    |moH c T x - ∫ u in (1 : ℝ)..x, gKernel c T u / u| ≤
      (Real.log 4 + 4) *
        (2 * |c| / Real.log T + (Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hx1_err : |gKernel c T x * (vonMangoldtRecipSum x - Real.log x)| ≤
      (Real.log 4 + 4) * (2 * |c| / Real.log T) := by
    rw [abs_mul, mul_comm]
    refine mul_le_mul (abs_vonMangoldtRecipSum_sub_log_le hx) (abs_gKernel_le c hT x)
      (abs_nonneg _) (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have hg'_cont : ContinuousOn (gKernelDeriv c T) (Set.Icc 1 x) :=
    (continuousOn_gKernelDeriv c hT).mono fun _ ht ↦ Set.mem_Ioi.mpr (zero_lt_one.trans_le ht.1)
  have hderiv_int : ∫ t in (1 : ℝ)..x, |gKernelDeriv c T t| ≤
      (Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3 := by
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ |gKernelDeriv c T t|) volume 1 x :=
      (continuous_abs.comp_continuousOn hg'_cont).intervalIntegrable_of_Icc hx
    have hi2 : IntervalIntegrable
        (fun t : ℝ ↦ (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log t / (t * Real.log T ^ 3))
        volume 1 x := by
      have hlog_c : ContinuousOn Real.log (Set.Icc 1 x) :=
        Real.continuousOn_log.mono fun _ ht ↦ (zero_lt_one.trans_le ht.1).ne'
      have hc2 : ContinuousOn
          (fun t : ℝ ↦ (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log t / (t * Real.log T ^ 3))
          (Set.Icc 1 x) :=
        (continuousOn_const.mul hlog_c).div
          (continuousOn_id.mul continuousOn_const) fun _ ht ↦
          (mul_pos (zero_lt_one.trans_le ht.1) (pow_pos hlogT 3)).ne'
      exact hc2.intervalIntegrable_of_Icc hx
    have hpt : ∀ t ∈ Set.Icc (1 : ℝ) x, |gKernelDeriv c T t| ≤
        (2 * Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log t / (t * Real.log T ^ 3) := by
      intro t ht
      have hcube := abs_gKernelDeriv_le_cube c hT (zero_lt_one.trans_le ht.1)
      rwa [abs_of_nonneg (Real.log_nonneg ht.1)] at hcube
    have hm := intervalIntegral.integral_mono_on hx hi1 hi2 hpt
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ (Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log t ^ 2 / Real.log T ^ 3)
      (a := 1) (b := x)
      (fun t ht ↦ by
        rw [Set.uIcc_of_le hx] at ht
        have ht0 : t ≠ 0 := (zero_lt_one.trans_le ht.1).ne'
        have hd := (((Real.hasDerivAt_log ht0).pow 2).const_mul
          (Real.pi ^ 2 * |c| ^ 3 / 3)).div_const (Real.log T ^ 3)
        refine hd.congr_deriv ?_
        simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [ht0, hlogT.ne'])
      hi2
    simpa [Real.log_one] using hm.trans_eq hftc
  have hH_eq := moH_eq_integral_add_err c hT hx
  have hsub : moH c T x - ∫ u in (1 : ℝ)..x, gKernel c T u / u =
      gKernel c T x * (vonMangoldtRecipSum x - Real.log x) -
        ∫ u in (1 : ℝ)..x, gKernelDeriv c T u * (vonMangoldtRecipSum u - Real.log u) := by
    linarith
  have hE : ∀ t ∈ Set.Icc (1 : ℝ) x, |vonMangoldtRecipSum t - Real.log t| ≤ Real.log 4 + 4 :=
    fun _ ht ↦ abs_vonMangoldtRecipSum_sub_log_le ht.1
  have hint_prod := intervalIntegrable_mul_vonMangoldtErr le_rfl hx hg'_cont
  have hint_abs :
      IntervalIntegrable (fun t : ℝ ↦ (Real.log 4 + 4) * |gKernelDeriv c T t|) volume 1 x :=
    (continuousOn_const.mul
      (continuous_abs.comp_continuousOn hg'_cont)).intervalIntegrable_of_Icc hx
  have hint_err : |∫ t in (1 : ℝ)..x, gKernelDeriv c T t * (vonMangoldtRecipSum t - Real.log t)| ≤
      (Real.log 4 + 4) * ((Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) := by
    rw [← Real.norm_eq_abs]
    calc
      ‖∫ t in (1 : ℝ)..x, gKernelDeriv c T t * (vonMangoldtRecipSum t - Real.log t)‖
          ≤ ∫ t in (1 : ℝ)..x, ‖gKernelDeriv c T t * (vonMangoldtRecipSum t - Real.log t)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
      _ ≤ ∫ t in (1 : ℝ)..x, (Real.log 4 + 4) * |gKernelDeriv c T t| := by
            refine intervalIntegral.integral_mono_on hx hint_prod.norm hint_abs fun t ht ↦ ?_
            rw [Real.norm_eq_abs, abs_mul, mul_comm (Real.log 4 + 4)]
            exact mul_le_mul_of_nonneg_left (hE t ht) (abs_nonneg _)
      _ = (Real.log 4 + 4) * ∫ t in (1 : ℝ)..x, |gKernelDeriv c T t| := by
            rw [intervalIntegral.integral_const_mul]
      _ ≤ (Real.log 4 + 4) * ((Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) := by
            gcongr
  rw [hsub]
  calc
    |gKernel c T x * (vonMangoldtRecipSum x - Real.log x) -
        ∫ u in (1 : ℝ)..x, gKernelDeriv c T u * (vonMangoldtRecipSum u - Real.log u)|
        ≤ |gKernel c T x * (vonMangoldtRecipSum x - Real.log x)| +
            |∫ u in (1 : ℝ)..x, gKernelDeriv c T u * (vonMangoldtRecipSum u - Real.log u)| :=
          abs_sub _ _
    _ ≤ (Real.log 4 + 4) * (2 * |c| / Real.log T) +
          (Real.log 4 + 4) * ((Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) :=
          add_le_add hx1_err hint_err
    _ = (Real.log 4 + 4) *
          (2 * |c| / Real.log T +
            (Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) := by
          ring

/-- Change-of-variables identity `∫_1^x g(u)/u du = (2/π) Si(π c log x / log T)` for all
`c : ℝ`, `1 < T`, and `0 < x`. -/
theorem integral_gKernel_div_eq_sineIntegral (c : ℝ) {T x : ℝ} (hT : 1 < T) (hx : 0 < x) :
    ∫ u in (1 : ℝ)..x, gKernel c T u / u =
      (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log x / Real.log T) := by
  have hlogT : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hu_pos : ∀ u ∈ Set.uIcc (1 : ℝ) x, 0 < u := fun _ hu ↦ by
    rcases Set.mem_uIcc.mp hu with h | h <;> linarith [h.1]
  have hint : IntervalIntegrable (fun u : ℝ ↦ gKernel c T u / u) volume 1 x :=
    (((continuousOn_gKernel c T).div continuousOn_id fun _ hu ↦
      (Set.mem_Ioi.mp hu).ne').mono fun u hu ↦ Set.mem_Ioi.mpr (hu_pos u hu)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u : ℝ ↦ (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log u / Real.log T))
    (a := 1) (b := x)
    (fun u hu ↦ by
      have hu0 : u ≠ 0 := (hu_pos u hu).ne'
      have harg : HasDerivAt (fun v : ℝ ↦ Real.pi * c * Real.log v / Real.log T)
          (Real.pi * c / (u * Real.log T)) u := by
        have hl := ((Real.hasDerivAt_log hu0).const_mul (Real.pi * c)).div_const (Real.log T)
        refine hl.congr_deriv ?_
        field_simp [hu0, hlogT]
      have hs := ((Real.hasDerivAt_sineIntegral _).comp u harg).const_mul (2 / Real.pi)
      refine hs.congr_deriv ?_
      rw [gKernel_def]
      field_simp [Real.pi_ne_zero, hlogT, hu0])
    hint
  simpa [Real.log_one, Real.sineIntegral_zero] using hftc

/-- Explicit `Real.sineIntegral` error estimate for `moH c T x` when `1 < T` and `1 ≤ x`. -/
theorem abs_moH_sub_sineIntegral_le (c : ℝ) {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x) :
    |moH c T x - (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log x / Real.log T)| ≤
      (Real.log 4 + 4) *
        (2 * |c| / Real.log T + (Real.pi ^ 2 * |c| ^ 3 / 3) * Real.log x ^ 2 / Real.log T ^ 3) := by
  rw [← integral_gKernel_div_eq_sineIntegral c hT (zero_lt_one.trans_le hx)]
  exact abs_moH_sub_integral_le c hT hx

/-- Uniform `O_c(1 / log T)` bound for `moH c T x` relative to `Real.sineIntegral` on
`1 ≤ x ≤ T` when `1 < T`. -/
theorem abs_moH_sub_sineIntegral_le_of_le (c : ℝ) {T x : ℝ} (hT : 1 < T) (hx : 1 ≤ x)
    (hxT : x ≤ T) :
    |moH c T x - (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log x / Real.log T)| ≤
      (Real.log 4 + 4) * (2 * |c| + Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T := by
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg hx
  have hlogx_le : Real.log x ≤ Real.log T := Real.log_le_log (zero_lt_one.trans_le hx) hxT
  have hsq : Real.log x ^ 2 ≤ Real.log T ^ 2 := by nlinarith
  have hcube_div : Real.log x ^ 2 / Real.log T ^ 3 ≤ 1 / Real.log T := by
    rw [div_le_div_iff₀ (pow_pos hlogT 3) hlogT]
    nlinarith [pow_pos hlogT 1]
  have hbase := abs_moH_sub_sineIntegral_le c hT hx
  have hC : 0 ≤ Real.log 4 + 4 := by
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  calc
    |moH c T x - (2 / Real.pi) * Real.sineIntegral (Real.pi * c * Real.log x / Real.log T)|
        ≤ (Real.log 4 + 4) *
            (2 * |c| / Real.log T +
              (Real.pi ^ 2 * |c| ^ 3 / 3) * (1 / Real.log T)) := by
          refine hbase.trans (mul_le_mul_of_nonneg_left ?_ hC)
          rw [mul_div_assoc (Real.pi ^ 2 * |c| ^ 3 / 3)]
          gcongr
    _ = (Real.log 4 + 4) * (2 * |c| + Real.pi ^ 2 * |c| ^ 3 / 3) / Real.log T := by ring

end Papers.arxiv_2201_10676

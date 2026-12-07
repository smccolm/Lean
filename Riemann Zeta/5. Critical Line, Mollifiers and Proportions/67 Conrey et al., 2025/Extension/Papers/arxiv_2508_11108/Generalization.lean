module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Brian Conrey, David W. Farmer,
   Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh, "Short mollifiers of the
   Riemann zeta-function", arXiv:2508.11108v2, https://arxiv.org/abs/2508.11108v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11108.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# General Mollifiers, Variational Theory, and Optimal Mollifier Integrals

This module formalizes the general mollifier integrals, general variational functional,
Euler–Lagrange equations, global convexity optimality, and optimal mollifier evaluations from
Section 7 ("Generalizations and further questions") of J. B. Conrey, D. W. Farmer, C.-H. Kwan,
Y. Lin, and C. L. Turnage-Butterbaugh, *Short mollifiers of the Riemann zeta-function*
(`arXiv:2508.11108`), covering:

1. **General mollifier integrals and variational parameters**: `BGen`, `CGen`, `c0Gen`, `c1Gen`,
   and `cParamGen` for arbitrary `P ∈ C¹[0, 1]` with `P(0) = 0` and `P(1) = 1`, together with
   positivity on `AdmissibleP` and specialization to Levinson's linear mollifier `P(x) = x`
   (`B = 1/3`, `C = 1`, and `c = -1` at `θ = R⁻¹ √(3/5)`).
2. **General variational functional, on-shell reduction, and global convexity**: `AdmissibleQGen`,
   `AdmissibleSGen`, `KGen` (`\label{eqn:Kfuncgen}`), `kappaGen` (`\label{kappa: general}`),
   equivalence with `cVal` and `kappaVal` under `Q(y) + Q(1 - y) = β`, the on-shell
   integration-by-parts identities `KGen_on_shell_within` and `KGen_on_shell`
   (`\label{eqn: generfinalK}`), second-order perturbation expansion `KGen_add_perturbation`,
   first variation `first_variation_KGen`, Euler–Lagrange ODE equivalence
   `eulerLagrangeGen_iff_ode`, and global minimality `KGen_le_of_eulerLagrange`.
3. **Conrey's optimal mollifier integrals (Question 1)**: `optimalPMollifier r x =
   sinh(r x) / sinh(r)` (`\label{optimalP}`) and exact closed-form evaluations of `B` and `C`.

## Main declarations

* `Papers.«arxiv-2508.11108».BGen`, `Papers.«arxiv-2508.11108».CGen`,
  `Papers.«arxiv-2508.11108».BGen_linearP`, `Papers.«arxiv-2508.11108».CGen_linearP`,
  `Papers.«arxiv-2508.11108».BGen_pos`, `Papers.«arxiv-2508.11108».CGen_pos`,
  `Papers.«arxiv-2508.11108».c0Gen`, `Papers.«arxiv-2508.11108».c1Gen`,
  `Papers.«arxiv-2508.11108».cParamGen`, `Papers.«arxiv-2508.11108».cParamGen_eq`,
  `Papers.«arxiv-2508.11108».cParamGen_lt_quarter`,
  `Papers.«arxiv-2508.11108».c0Gen_c1Gen_linearP`,
  `Papers.«arxiv-2508.11108».cParamGen_linearP_thetaFromR`.
* `Papers.«arxiv-2508.11108».AdmissibleQGen`, `Papers.«arxiv-2508.11108».AdmissibleSGen`,
  `Papers.«arxiv-2508.11108».KGen`, `Papers.«arxiv-2508.11108».kappaGen`,
  `Papers.«arxiv-2508.11108».cVal_eq_of_AdmissibleQGen`,
  `Papers.«arxiv-2508.11108».KGen_on_shell_within`, `Papers.«arxiv-2508.11108».KGen_on_shell`,
  `Papers.«arxiv-2508.11108».KGen_add_perturbation`,
  `Papers.«arxiv-2508.11108».first_variation_KGen`,
  `Papers.«arxiv-2508.11108».eulerLagrangeGen_iff_ode`,
  `Papers.«arxiv-2508.11108».KGen_excess_eq`,
  `Papers.«arxiv-2508.11108».KGen_le_of_eulerLagrange`.
* `Papers.«arxiv-2508.11108».optimalPMollifier`,
  `Papers.«arxiv-2508.11108».admissibleP_optimalPMollifier`,
  `Papers.«arxiv-2508.11108».BGen_optimalPMollifier`,
  `Papers.«arxiv-2508.11108».CGen_optimalPMollifier`.

## Source correspondence

* `1_Latest_9_Aug.tex` (Section 7, L855–951): display L861
  (`BGen`, `CGen`); `\label{eqn:Kfuncgen}` L865, `\label{eqn: geninit}` L869, display L873
  (`AdmissibleQGen`, `AdmissibleSGen`, `KGen`, `c0Gen`, `c1Gen`); `\label{kappa: general}` L877
  (`kappaGen`, `cVal_eq_of_AdmissibleQGen`); `\label{eqn: generfinalK}` L881
  (`KGen_on_shell_within`, `KGen_on_shell`); L894–899, Remark L906 (`cParamGen`, `cParamGen_eq`,
  `BGen_linearP`, `CGen_linearP`, `cParamGen_linearP_thetaFromR`, `KGen_add_perturbation`,
  `first_variation_KGen`, `eulerLagrangeGen_iff_ode`, `KGen_excess_eq`, `KGen_le_of_eulerLagrange`);
  Question 1, `\label{optimalP}` L946, display L950 (`optimalPMollifier`, `BGen_optimalPMollifier`,
  `CGen_optimalPMollifier`).

-/

@[expose] public section

noncomputable section

open Set Real intervalIntegral
open scoped Real

namespace Papers.arxiv_2508_11108

/-! ### Private Interval-Calculus Helpers -/

private lemma hasDerivAt_of_contDiffOn_Ioo {f : ℝ → ℝ} {a b x : ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) (hx : x ∈ Ioo a b) : HasDerivAt f (deriv f x) x :=
  ((hf.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).differentiableAt
    (Icc_mem_nhds hx.1 hx.2)).hasDerivAt

private lemma deriv_eqOn_Ioo_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : EqOn (deriv f) (derivWithin f (Icc a b)) (Ioo a b) :=
  fun x hx ↦ ((hasDerivAt_of_contDiffOn_Ioo hf hx).hasDerivWithinAt.derivWithin
    ((uniqueDiffOn_Icc hab) x (Ioo_subset_Icc_self hx))).symm

private lemma hasDerivAt_deriv_of_contDiffOn_two {f : ℝ → ℝ} {a b t : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (deriv f) (deriv (deriv f) t) t := by
  have h1 : ContDiffOn ℝ 1 (derivWithin f (Icc a b)) (Icc a b) :=
    hf.derivWithin (uniqueDiffOn_Icc hab) (by norm_num)
  have hdiff_w : DifferentiableAt ℝ (derivWithin f (Icc a b)) t :=
    (h1.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt
      (Icc_mem_nhds ht.1 ht.2)
  have hev : derivWithin f (Icc a b) =ᶠ[nhds t] deriv f := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    exact (deriv_eqOn_Ioo_of_contDiffOn hab (hf.of_le (by norm_num)) hs).symm
  exact (hdiff_w.congr_of_eventuallyEq hev.symm).hasDerivAt

private lemma intervalIntegrable_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : IntervalIntegrable f MeasureTheory.volume a b) (hfg : EqOn f g (Ioo a b)) :
    IntervalIntegrable g MeasureTheory.volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le] at hf ⊢
  exact hf.congr_fun hfg measurableSet_Ioo

private lemma integral_congr_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hfg : EqOn f g (Ioo a b)) :
    (∫ x in a..b, f x) = ∫ x in a..b, g x := by
  refine integral_congr_ae ?_; rw [uIoc_of_le hab.le, MeasureTheory.ae_iff]
  have hsub : {x | ¬(x ∈ Ioc a b → f x = g x)} ⊆ {b} := by
    intro x hx; simp only [Set.mem_ofPred_eq, not_imp, mem_Ioc, mem_singleton_iff] at hx ⊢
    by_contra hne; exact hx.2 (hfg ⟨hx.1.1, lt_of_le_of_ne hx.1.2 hne⟩)
  exact MeasureTheory.measure_mono_null hsub (MeasureTheory.measure_singleton b)

private lemma intervalIntegrable_deriv_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : IntervalIntegrable (deriv f) MeasureTheory.volume a b :=
  intervalIntegrable_congr_Ioo hab
    ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).intervalIntegrable_of_Icc hab.le)
    (deriv_eqOn_Ioo_of_contDiffOn hab hf).symm

private lemma intervalIntegrable_mul_deriv_of_contDiffOn {g f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (fun x ↦ g x * deriv f x) MeasureTheory.volume a b :=
  intervalIntegrable_congr_Ioo hab
    ((hg.mul (hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl)).intervalIntegrable_of_Icc
      hab.le)
    (fun x hx ↦ by simp only [Pi.mul_apply]; rw [← deriv_eqOn_Ioo_of_contDiffOn hab hf hx])

private lemma intervalIntegrable_mul_deriv_sq_of_contDiffOn {g f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    IntervalIntegrable (fun x ↦ g x * deriv f x ^ 2) MeasureTheory.volume a b :=
  intervalIntegrable_congr_Ioo hab
    ((hg.mul ((hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab)
      le_rfl).pow 2)).intervalIntegrable_of_Icc hab.le)
    (fun x hx ↦ by
      simp only [Pi.mul_apply, Pi.pow_apply]; rw [← deriv_eqOn_Ioo_of_contDiffOn hab hf hx])

private lemma integral_deriv_eq_sub_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : ∫ x in a..b, deriv f x = f b - f a :=
  integral_eq_sub_of_hasDerivAt_of_le hab.le hf.continuousOn
    (fun _ hx ↦ hasDerivAt_of_contDiffOn_Ioo hf hx) (intervalIntegrable_deriv_of_contDiffOn hab hf)

private lemma integral_mul_deriv_eq_half_sub {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 1 f (Icc a b)) : ∫ x in a..b, f x * deriv f x = (f b ^ 2 - f a ^ 2) / 2 := by
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t ↦ f t ^ 2 / 2) (f x * deriv f x) x := fun x hx ↦ by
    convert ((hasDerivAt_of_contDiffOn_Ioo hf hx).pow 2).div_const 2 using 1; ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hab.le ((hf.continuousOn.pow 2).div_const 2) hd
    (intervalIntegrable_mul_deriv_of_contDiffOn hab hf.continuousOn hf)]
  simp only [Pi.pow_apply]; ring

private lemma integral_cosh_mul_deriv_mul_deriv_eq_neg {R : ℝ} (hR : 0 < R) {S η : ℝ → ℝ}
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hη : ContDiffOn ℝ 1 η (Icc 0 R))
    (hη0 : η 0 = 0) (hηR : η R = 0) :
    ∫ t in (0 : ℝ)..R, (deriv S t * Real.cosh t) * deriv η t =
      -∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t := by
  let u : ℝ → ℝ := fun t ↦ derivWithin S (Icc 0 R) t * Real.cosh t
  let u' : ℝ → ℝ := fun t ↦
    derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
      derivWithin S (Icc 0 R) t * Real.sinh t
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS1' : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
    hS.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
  have hu_cont : ContinuousOn u (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact (hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul
      Real.continuous_cosh.continuousOn
  have hη_uicc : ContinuousOn η (uIcc 0 R) := by rw [uIcc_of_le hR.le]; exact hη.continuousOn
  have hu'_cont : ContinuousOn u' (Icc 0 R) :=
    ((hS1'.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul
      Real.continuous_cosh.continuousOn).add
      ((hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul
        Real.continuous_sinh.continuousOn)
  have hu_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt u (u' t) t := by
    rw [min_eq_left hR.le, max_eq_right hR.le]
    intro t ht
    have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
        (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
      rw [← deriv_eqOn_Ioo_of_contDiffOn hR hS1' ht]
      exact hasDerivAt_of_contDiffOn_Ioo hS1' ht
    exact hd1.mul (Real.hasDerivAt_cosh t)
  have hη_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt η (derivWithin η (Icc 0 R) t) t := by
    rw [min_eq_left hR.le, max_eq_right hR.le]
    intro t ht
    rw [← deriv_eqOn_Ioo_of_contDiffOn hR hη ht]
    exact hasDerivAt_of_contDiffOn_Ioo hη ht
  have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := u) (v := η) hu_cont hη_uicc hu_deriv hη_deriv
    (hu'_cont.intervalIntegrable_of_Icc hR.le)
    ((hη.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).intervalIntegrable_of_Icc hR.le)
  rw [hηR, hη0, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have h_lhs :
      ∫ t in (0 : ℝ)..R, (deriv S t * Real.cosh t) * deriv η t =
        ∫ t in (0 : ℝ)..R, u t * derivWithin η (Icc 0 R) t := by
    refine integral_congr_Ioo hR fun t ht ↦ ?_
    dsimp only [u]
    rw [deriv_eqOn_Ioo_of_contDiffOn hR hS1 ht, deriv_eqOn_Ioo_of_contDiffOn hR hη ht]
  have h_rhs :
      ∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t =
        ∫ t in (0 : ℝ)..R, u' t * η t := by
    refine integral_congr_Ioo hR fun t ht ↦ ?_
    have hev : (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) =ᶠ[nhds t]
        fun s : ℝ ↦ deriv S s * Real.cosh s := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      rw [deriv_eqOn_Ioo_of_contDiffOn hR hS1 hs]
    have hu_t : HasDerivAt u (u' t) t := by
      apply hu_deriv; rw [min_eq_left hR.le, max_eq_right hR.le]; exact ht
    rw [← hev.deriv_eq, hu_t.deriv]
  rw [h_lhs, hibp, h_rhs]

/-! ### 1. General Mollifier Integrals and Variational Parameters -/

/-- Mollifier $L^2$ integral $B := \int_0^1 P(x)^2\,dx$ (Section 7, L861). -/
def BGen (P : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, P x ^ 2

theorem BGen_def (P : ℝ → ℝ) : BGen P = ∫ x in (0 : ℝ)..1, P x ^ 2 := rfl

/-- Mollifier derivative $L^2$ integral $C := \int_0^1 P'(x)^2\,dx$ (Section 7, L861). -/
def CGen (P : ℝ → ℝ) : ℝ := ∫ x in (0 : ℝ)..1, deriv P x ^ 2

theorem CGen_def (P : ℝ → ℝ) : CGen P = ∫ x in (0 : ℝ)..1, deriv P x ^ 2 := rfl

/-- For Levinson's linear mollifier $P(x) = x$, $B = 1 / 3$ (Remark 4, L906). -/
theorem BGen_linearP : BGen (fun x : ℝ ↦ x) = 1 / 3 := by rw [BGen_def, integral_pow]; norm_num

/-- For Levinson's linear mollifier $P(x) = x$, $C = 1$ (Remark 4, L906). -/
theorem CGen_linearP : CGen (fun x : ℝ ↦ x) = 1 := by
  have hd : deriv (fun x : ℝ ↦ x) = fun _ : ℝ ↦ 1 := by ext x; exact deriv_id x
  rw [CGen_def, hd]; simp

/-- Any admissible mollifier weight `P` satisfies `BGen P > 0`. -/
theorem BGen_pos {P : ℝ → ℝ} (hP : AdmissibleP P) : 0 < BGen P := by
  rw [BGen_def]
  refine integral_pos zero_lt_one (hP.1.continuousOn.pow 2) (fun x _ ↦ sq_nonneg (P x))
    ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [hP.2.2]; norm_num

/-- Any admissible mollifier weight `P` satisfies `CGen P > 0`. -/
theorem CGen_pos {P : ℝ → ℝ} (hP : AdmissibleP P) : 0 < CGen P := by
  rw [CGen_def]
  have hd_cont := hP.1.continuousOn_derivWithin (uniqueDiffOn_Icc zero_lt_one) le_rfl
  rw [integral_congr_Ioo zero_lt_one fun x hx ↦
    congrArg (· ^ 2) (deriv_eqOn_Ioo_of_contDiffOn zero_lt_one hP.1 hx)]
  have hex : ∃ x₀ ∈ Icc (0 : ℝ) 1, derivWithin P (Icc 0 1) x₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have h0 : (∫ x in (0 : ℝ)..1, deriv P x) = 0 := by
      rw [integral_congr_Ioo zero_lt_one fun x hx ↦ by
        rw [deriv_eqOn_Ioo_of_contDiffOn zero_lt_one hP.1 hx, hall x (Ioo_subset_Icc_self hx)],
        integral_zero]
    have h1 : (∫ x in (0 : ℝ)..1, deriv P x) = 1 := by
      rw [integral_deriv_eq_sub_of_contDiffOn zero_lt_one hP.1, hP.2.1, hP.2.2, sub_zero]
    linarith
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hex
  exact integral_pos zero_lt_one (hd_cont.pow 2) (fun _ _ ↦ sq_nonneg _)
    ⟨x₀, hx₀, sq_pos_of_ne_zero hx₀_ne⟩

/-- General parameter $c_0(P, R, \theta) := C / \theta - \theta B R^2$ (L873). -/
def c0Gen (P : ℝ → ℝ) (R θ : ℝ) : ℝ := CGen P / θ - θ * BGen P * R ^ 2

theorem c0Gen_def (P : ℝ → ℝ) (R θ : ℝ) : c0Gen P R θ = CGen P / θ - θ * BGen P * R ^ 2 := rfl

/-- General parameter $c_1(P, R, \theta) := 4 \theta B R^2$ (L873). -/
def c1Gen (P : ℝ → ℝ) (R θ : ℝ) : ℝ := 4 * θ * BGen P * R ^ 2

theorem c1Gen_def (P : ℝ → ℝ) (R θ : ℝ) : c1Gen P R θ = 4 * θ * BGen P * R ^ 2 := rfl

/-- General ODE coefficient $c(P, R, \theta) := -c_0(P, R, \theta) / c_1(P, R, \theta)$ (L894). -/
def cParamGen (P : ℝ → ℝ) (R θ : ℝ) : ℝ := -(c0Gen P R θ / c1Gen P R θ)

theorem cParamGen_def (P : ℝ → ℝ) (R θ : ℝ) : cParamGen P R θ = -(c0Gen P R θ / c1Gen P R θ) := rfl

/-- Explicit algebraic form $c = 1/4 - C / (4 B \theta^2 R^2)$ (L894). -/
theorem cParamGen_eq {P : ℝ → ℝ} {R θ : ℝ} (hB : BGen P ≠ 0) (hθ : θ ≠ 0) (hR : R ≠ 0) :
    cParamGen P R θ = 1 / 4 - CGen P / (4 * BGen P * θ ^ 2 * R ^ 2) := by
  rw [cParamGen_def, c0Gen_def, c1Gen_def]; field_simp [hB, hθ, hR]; ring

/-- For admissible `P` and `θ, R ≠ 0`, the general ODE parameter satisfies `c < 1 / 4` (L906). -/
theorem cParamGen_lt_quarter {P : ℝ → ℝ} {R θ : ℝ} (hB : 0 < BGen P) (hC : 0 < CGen P)
    (hθ : θ ≠ 0) (hR : R ≠ 0) : cParamGen P R θ < 1 / 4 := by
  rw [cParamGen_eq hB.ne' hθ hR]
  have hθ2 : 0 < θ ^ 2 := sq_pos_of_ne_zero hθ; have hR2 : 0 < R ^ 2 := sq_pos_of_ne_zero hR
  have hpos : 0 < CGen P / (4 * BGen P * θ ^ 2 * R ^ 2) := by positivity
  linarith

/-- Specialization of `c0Gen` and `c1Gen` to Levinson's linear mollifier `P(x) = x`. -/
theorem c0Gen_c1Gen_linearP (R θ : ℝ) :
    c0Gen (fun x : ℝ ↦ x) R θ = c0Val R θ ∧ c1Gen (fun x : ℝ ↦ x) R θ = c1Val R θ :=
  ⟨by rw [c0Gen_def, BGen_linearP, CGen_linearP, c0Val_def]; ring,
   by rw [c1Gen_def, BGen_linearP, c1Val_def]; ring⟩

/-- For Levinson's linear mollifier `P(x) = x` and the balanced parameter `θ = R⁻¹ √(3/5)`
(`R > 0`), the general ODE coefficient specializes to `c = -1` (Remark 4, L906). -/
theorem cParamGen_linearP_thetaFromR {R : ℝ} (hR : 0 < R) :
    cParamGen (fun x : ℝ ↦ x) R (thetaFromR R) = -1 := by
  obtain ⟨hc0, hc1⟩ := c0Gen_c1Gen_linearP R (thetaFromR R)
  obtain ⟨hv0, hv1⟩ := c0Val_eq_c1Val_of_thetaFromR hR
  have hne : (4 / (5 * thetaFromR R)) ≠ 0 := by
    have hθ := thetaFromR_pos hR
    positivity
  rw [cParamGen_def, hc0, hc1, hv0, hv1, div_self hne]

/-! ### 2. General Variational Functional, `κ` Identity, On-Shell Reduction, and Optimality -/

/-- Admissibility of a generalized linear-combination function `Q : ℝ → ℝ` with reflection sum
`β` (`\label{eqn: geninit}`, L869): `C¹` on `[0, 1]` with `Q(0) = 1` and `Q(y) + Q(1 - y) = β`
for all `y ∈ [0, 1]`. -/
def AdmissibleQGen (β : ℝ) (Q : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, Q y + Q (1 - y) = β

/-- Definitional equivalence for `AdmissibleQGen`. -/
@[simp, grind =]
theorem admissibleQGen_iff (β : ℝ) (Q : ℝ → ℝ) :
    AdmissibleQGen β Q ↔
      ContDiffOn ℝ 1 Q (Icc 0 1) ∧ Q 0 = 1 ∧ ∀ y ∈ Icc (0 : ℝ) 1, Q y + Q (1 - y) = β :=
  Iff.rfl

/-- Any `AdmissibleQGen β` function satisfies `Q(1) = β - 1`. -/
theorem AdmissibleQGen.eval_one {β : ℝ} {Q : ℝ → ℝ} (hQ : AdmissibleQGen β Q) : Q 1 = β - 1 := by
  have h0 := hQ.2.2 0 ⟨le_rfl, zero_le_one⟩
  rw [hQ.2.1, sub_zero] at h0
  linarith

/-- Admissibility of a generalized rescaled function `S : ℝ → ℝ` on `[-R, R]` with reflection sum
`β` (L873): `C¹` on `[-R, R]` with `S(-R) = 1` and `S(t) + S(-t) = β` for all `t ∈ [-R, R]`. -/
def AdmissibleSGen (R β : ℝ) (S : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 S (Icc (-R) R) ∧ S (-R) = 1 ∧ ∀ t ∈ Icc (-R) R, S t + S (-t) = β

/-- Definitional equivalence for `AdmissibleSGen`. -/
@[simp, grind =]
theorem admissibleSGen_iff (R β : ℝ) (S : ℝ → ℝ) :
    AdmissibleSGen R β S ↔
      ContDiffOn ℝ 1 S (Icc (-R) R) ∧ S (-R) = 1 ∧ ∀ t ∈ Icc (-R) R, S t + S (-t) = β :=
  Iff.rfl

/-- Any `AdmissibleSGen R β` function with `0 ≤ R` satisfies `S(R) = β - 1` and `S(0) = β / 2`. -/
theorem AdmissibleSGen.eval_right_and_zero {R β : ℝ} (hR : 0 ≤ R) {S : ℝ → ℝ}
    (hS : AdmissibleSGen R β S) : S R = β - 1 ∧ S 0 = β / 2 := by
  have h1 := hS.2.2 (-R) ⟨le_rfl, by linarith⟩
  rw [hS.2.1, neg_neg] at h1
  have h0 := hS.2.2 0 ⟨by linarith, hR⟩
  rw [neg_zero] at h0
  exact ⟨by linarith, by linarith⟩

/-- General variational functional $K(S)$ on $[0, R]$ (`\label{eqn:Kfuncgen}`, L865). -/
def KGen (P S : ℝ → ℝ) (R θ β : ℝ) : ℝ := ∫ t in (0 : ℝ)..R,
  (Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
    Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2))

theorem KGen_def (P S : ℝ → ℝ) (R θ β : ℝ) : KGen P S R θ β = ∫ t in (0 : ℝ)..R,
    (Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
      Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2)) := rfl

/-- General critical-line zero proportion lower bound $\kappa$ (`\label{kappa: general}`, L877). -/
def kappaGen (P S : ℝ → ℝ) (R θ β : ℝ) : ℝ := 1 - (1 / R) * Real.log
  ((1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
    c1Gen P R θ * (Real.exp R / (2 * R)) * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
    (Real.exp R / (2 * R)) * KGen P S R θ β)

theorem kappaGen_def (P S : ℝ → ℝ) (R θ β : ℝ) : kappaGen P S R θ β = 1 - (1 / R) * Real.log
    ((1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
      c1Gen P R θ * (Real.exp R / (2 * R)) * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
      (Real.exp R / (2 * R)) * KGen P S R θ β) := rfl

/-- **General `c(P, Q, R)` and `κ` reduction identity** (`\label{kappa: general}`, L877, L885–889):
for `AdmissibleP P`, `Q ∈ C¹[0, 1]` with `Q(0) = 1` and `Q(y) + Q(1 - y) = β`, and
`S(t) = Q(t / (2R) + 1/2)` (`R > 0`, `θ > 0`), `cVal P Q R θ` equals the argument of `log` in
`kappaGen P S R θ β`, and `kappaVal P Q R θ = kappaGen P S R θ β`. -/
theorem cVal_eq_of_AdmissibleQGen {P Q : ℝ → ℝ} {R θ β : ℝ} (hP : AdmissibleP P)
    (hQ_cd : ContDiffOn ℝ 1 Q (Icc 0 1)) (hQ0 : Q 0 = 1)
    (hQ_sym : ∀ y ∈ Icc (0 : ℝ) 1, Q y + Q (1 - y) = β) (hR : 0 < R) (hθ : 0 < θ) :
    let S : ℝ → ℝ := fun t ↦ Q (t / (2 * R) + 1 / 2)
    cVal P Q R θ =
      (1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
        c1Gen P R θ * (Real.exp R / (2 * R)) * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
        (Real.exp R / (2 * R)) * KGen P S R θ β ∧
    kappaVal P Q R θ = kappaGen P S R θ β := by
  intro S
  have h2R : 2 * R ≠ 0 := by positivity
  have hQ1 : Q 1 = β - 1 := by
    have h0 := hQ_sym 0 ⟨le_rfl, zero_le_one⟩; rw [hQ0, sub_zero] at h0; linarith
  have hw_cd : ContDiffOn ℝ 1 (weightW R Q) (Icc 0 1) :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffOn.mul hQ_cd
  have hP_int1 : IntervalIntegrable (fun x ↦ P x ^ 2) MeasureTheory.volume 0 1 :=
    (hP.1.continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hP_int2 : IntervalIntegrable (fun x ↦ P x * deriv P x) MeasureTheory.volume 0 1 :=
    intervalIntegrable_mul_deriv_of_contDiffOn zero_lt_one hP.1.continuousOn hP.1
  have hP_int3 : IntervalIntegrable (fun x ↦ deriv P x ^ 2) MeasureTheory.volume 0 1 := by
    simpa using intervalIntegrable_mul_deriv_sq_of_contDiffOn (g := fun _ : ℝ ↦ (1 : ℝ))
      zero_lt_one continuousOn_const hP.1
  have hP_cross : (∫ x in (0 : ℝ)..1, P x * deriv P x) = 1 / 2 := by
    rw [integral_mul_deriv_eq_half_sub zero_lt_one hP.1, hP.2.1, hP.2.2]; norm_num
  have hinner : ∀ y : ℝ,
      (∫ x in (0 : ℝ)..1,
        (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2) =
      CGen P * weightW R Q y ^ 2 + θ * (weightW R Q y * deriv (weightW R Q) y) +
        θ ^ 2 * BGen P * deriv (weightW R Q) y ^ 2 := by
    intro y
    have heq : (fun x ↦ (weightW R Q y * deriv P x + θ * deriv (weightW R Q) y * P x) ^ 2) =
        fun x ↦ weightW R Q y ^ 2 * deriv P x ^ 2 +
          2 * θ * weightW R Q y * deriv (weightW R Q) y * (P x * deriv P x) +
          θ ^ 2 * deriv (weightW R Q) y ^ 2 * P x ^ 2 := by ext x; ring
    rw [heq, integral_add ((hP_int3.const_mul _).add (hP_int2.const_mul _)) (hP_int1.const_mul _),
      integral_add (hP_int3.const_mul _) (hP_int2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hP_cross]
    change weightW R Q y ^ 2 * CGen P +
      2 * θ * weightW R Q y * deriv (weightW R Q) y * (1 / 2) +
      θ ^ 2 * deriv (weightW R Q) y ^ 2 * BGen P = _; ring
  have hw_int1 : IntervalIntegrable (fun y ↦ weightW R Q y ^ 2) MeasureTheory.volume 0 1 :=
    (hw_cd.continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one
  have hw_int2 : IntervalIntegrable (fun y ↦ weightW R Q y * deriv (weightW R Q) y)
      MeasureTheory.volume 0 1 :=
    intervalIntegrable_mul_deriv_of_contDiffOn zero_lt_one hw_cd.continuousOn hw_cd
  have hw_int3 : IntervalIntegrable (fun y ↦ deriv (weightW R Q) y ^ 2)
      MeasureTheory.volume 0 1 := by
    simpa using intervalIntegrable_mul_deriv_sq_of_contDiffOn (g := fun _ : ℝ ↦ (1 : ℝ))
      zero_lt_one continuousOn_const hw_cd
  have hw_cross : (∫ y in (0 : ℝ)..1, weightW R Q y * deriv (weightW R Q) y) =
      (Real.exp (2 * R) * (β - 1) ^ 2 - 1) / 2 := by
    rw [integral_mul_deriv_eq_half_sub zero_lt_one hw_cd]
    simp only [weightW_apply, mul_one, mul_zero, Real.exp_zero, hQ0, hQ1, one_pow]
    rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
  have hcVal1 : cVal P Q R θ = (1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
      ∫ y in (0 : ℝ)..1,
        ((CGen P / θ) * weightW R Q y ^ 2 + θ * BGen P * deriv (weightW R Q) y ^ 2) := by
    simp_rw [cVal_def, hinner]
    rw [integral_add ((hw_int1.const_mul _).add (hw_int2.const_mul _)) (hw_int3.const_mul _),
      integral_add (hw_int1.const_mul _) (hw_int2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, hw_cross,
      integral_add (hw_int1.const_mul _) (hw_int3.const_mul _),
      integral_const_mul, integral_const_mul]
    field_simp [hθ.ne']; ring
  have hS_cd : ContDiffOn ℝ 1 S (Icc (-R) R) := by
    refine hQ_cd.comp ((contDiff_id.div_const (2 * R)).add contDiff_const).contDiffOn ?_
    intro t ⟨ht1, ht2⟩
    have hlo : -1 / 2 ≤ t / (2 * R) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hhi : t / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    exact ⟨by linarith, by linarith⟩
  have hS_deriv : ∀ t ∈ Ioo (-R) R, deriv (weightW R Q) (t / (2 * R) + 1 / 2) =
      Real.exp (R / 2) * Real.exp (t / 2) * (R * S t + 2 * R * deriv S t) := by
    intro t ⟨ht1, ht2⟩
    have hy1 : 0 < t / (2 * R) + 1 / 2 := by
      have : -1 / 2 < t / (2 * R) := (lt_div_iff₀ (by positivity)).mpr (by linarith); linarith
    have hy2 : t / (2 * R) + 1 / 2 < 1 := by
      have : t / (2 * R) < 1 / 2 := (div_lt_iff₀ (by positivity)).mpr (by linarith); linarith
    have hQy := hasDerivAt_of_contDiffOn_Ioo hQ_cd ⟨hy1, hy2⟩
    have hSt : HasDerivAt S (deriv Q (t / (2 * R) + 1 / 2) * (1 / (2 * R))) t :=
      hQy.comp t (by simpa using ((hasDerivAt_id t).div_const (2 * R)).add_const (1 / 2))
    have hdS : deriv Q (t / (2 * R) + 1 / 2) = 2 * R * deriv S t := by
      rw [hSt.deriv]; field_simp [h2R]
    have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (R * y))
        (Real.exp (R * (t / (2 * R) + 1 / 2)) * (R * 1)) (t / (2 * R) + 1 / 2) := by
      simpa using ((hasDerivAt_id (t / (2 * R) + 1 / 2)).const_mul R).exp
    have hwy : HasDerivAt (weightW R Q)
        (Real.exp (R * (t / (2 * R) + 1 / 2)) * (R * 1) * Q (t / (2 * R) + 1 / 2) +
          Real.exp (R * (t / (2 * R) + 1 / 2)) * deriv Q (t / (2 * R) + 1 / 2))
        (t / (2 * R) + 1 / 2) := hexp.mul hQy
    rw [hwy.deriv, hdS,
      show R * (t / (2 * R) + 1 / 2) = R / 2 + t / 2 by field_simp [h2R]; ring, Real.exp_add]
    change Real.exp (R / 2) * Real.exp (t / 2) * (R * 1) * S t + _ = _; ring
  have hJ_sub :
      (∫ y in (0 : ℝ)..1,
        ((CGen P / θ) * weightW R Q y ^ 2 + θ * BGen P * deriv (weightW R Q) y ^ 2)) =
      (Real.exp R / (2 * R)) * ∫ t in (-R)..R, Real.exp t *
        ((CGen P / θ) * S t ^ 2 + θ * BGen P * R ^ 2 * (S t + 2 * deriv S t) ^ 2) := by
    have hmap := mul_integral_comp_mul_add (a := -R) (b := R)
      (f := fun y ↦ (CGen P / θ) * weightW R Q y ^ 2 + θ * BGen P * deriv (weightW R Q) y ^ 2)
      (2 * R)⁻¹ (1 / 2)
    rw [show (2 * R)⁻¹ * -R + 1 / 2 = 0 by field_simp [h2R]; ring,
      show (2 * R)⁻¹ * R + 1 / 2 = 1 by field_simp [h2R]; ring] at hmap
    have hae : (∫ t in (-R)..R,
        ((CGen P / θ) * weightW R Q ((2 * R)⁻¹ * t + 1 / 2) ^ 2 +
          θ * BGen P * deriv (weightW R Q) ((2 * R)⁻¹ * t + 1 / 2) ^ 2)) =
        ∫ t in (-R)..R, Real.exp R * Real.exp t *
          ((CGen P / θ) * S t ^ 2 + θ * BGen P * R ^ 2 * (S t + 2 * deriv S t) ^ 2) := by
      refine integral_congr_Ioo (by linarith) fun t ht ↦ ?_
      rw [show (2 * R)⁻¹ * t + 1 / 2 = t / (2 * R) + 1 / 2 by ring, hS_deriv t ht]
      simp only [weightW_apply]
      have hexp1 : Real.exp (R * (t / (2 * R) + 1 / 2)) ^ 2 = Real.exp R * Real.exp t := by
        rw [← Real.exp_nat_mul,
          show (2 : ℕ) * (R * (t / (2 * R) + 1 / 2)) = R + t by push_cast; field_simp [h2R]; ring,
          Real.exp_add]
      have hexp2 : (Real.exp (R / 2) * Real.exp (t / 2)) ^ 2 = Real.exp R * Real.exp t := by
        rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          show (2 : ℕ) * (R / 2) = R by push_cast; ring,
          show (2 : ℕ) * (t / 2) = t by push_cast; ring]
      change (CGen P / θ) * (Real.exp (R * (t / (2 * R) + 1 / 2)) * S t) ^ 2 + _ = _
      calc (CGen P / θ) * (Real.exp (R * (t / (2 * R) + 1 / 2)) * S t) ^ 2 +
            θ * BGen P *
              (Real.exp (R / 2) * Real.exp (t / 2) * (R * S t + 2 * R * deriv S t)) ^ 2
          = Real.exp (R * (t / (2 * R) + 1 / 2)) ^ 2 * ((CGen P / θ) * S t ^ 2) +
              (Real.exp (R / 2) * Real.exp (t / 2)) ^ 2 *
                (θ * BGen P * R ^ 2 * (S t + 2 * deriv S t) ^ 2) := by ring
        _ = _ := by rw [hexp1, hexp2]; ring
    rw [hae] at hmap; simp_rw [mul_assoc (Real.exp R)] at hmap; rw [integral_const_mul] at hmap
    rw [← mul_inv_cancel_left₀ h2R (∫ y in (0 : ℝ)..1,
      ((CGen P / θ) * weightW R Q y ^ 2 + θ * BGen P * deriv (weightW R Q) y ^ 2)), ← hmap]
    field_simp [hR.ne']
  have hS_int1 : IntervalIntegrable (fun t ↦ Real.exp t * S t ^ 2) MeasureTheory.volume (-R) R :=
    (Real.continuous_exp.continuousOn.mul (hS_cd.continuousOn.pow 2)).intervalIntegrable_of_Icc
      (by linarith)
  have hS_int2 : IntervalIntegrable (fun t ↦ Real.exp t * (S t * deriv S t))
      MeasureTheory.volume (-R) R :=
    intervalIntegrable_congr_Ioo (by linarith) (intervalIntegrable_mul_deriv_of_contDiffOn
      (by linarith) (Real.continuous_exp.continuousOn.mul hS_cd.continuousOn) hS_cd)
      (fun _ _ ↦ by simp only [Pi.mul_apply]; ring)
  have hS_int3 : IntervalIntegrable (fun t ↦ Real.exp t * deriv S t ^ 2)
      MeasureTheory.volume (-R) R :=
    intervalIntegrable_mul_deriv_sq_of_contDiffOn (by linarith)
      Real.continuous_exp.continuousOn hS_cd
  have hint_cross : IntervalIntegrable (fun t ↦ Real.exp t * ((1 / 2) * S t ^ 2 + S t * deriv S t))
      MeasureTheory.volume (-R) R :=
    intervalIntegrable_congr_Ioo (by linarith)
      ((hS_int1.const_mul (1 / 2)).add hS_int2) (fun _ _ ↦ by ring)
  have hint_sym : IntervalIntegrable
      (fun t ↦ Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2))
      MeasureTheory.volume (-R) R :=
    intervalIntegrable_congr_Ioo (by linarith)
      ((hS_int1.const_mul (c0Gen P R θ)).add (hS_int3.const_mul (c1Gen P R θ))) (fun _ _ ↦ by ring)
  have hS_cross : (∫ t in (-R)..R, Real.exp t * ((1 / 2) * S t ^ 2 + S t * deriv S t)) =
      (Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2 := by
    have hd : ∀ t ∈ Ioo (-R) R, HasDerivAt (fun u ↦ Real.exp u * S u ^ 2 / 2)
        (Real.exp t * ((1 / 2) * S t ^ 2 + S t * deriv S t)) t := fun t ht ↦ by
      convert ((Real.hasDerivAt_exp t).mul
        ((hasDerivAt_of_contDiffOn_Ioo hS_cd ht).pow 2)).div_const 2 using 1
      simp only [Pi.pow_apply]; ring
    rw [integral_eq_sub_of_hasDerivAt_of_le (by linarith)
      ((Real.continuous_exp.continuousOn.mul (hS_cd.continuousOn.pow 2)).div_const 2) hd hint_cross]
    simp only [Pi.mul_apply, Pi.pow_apply]
    have hSR : S R = β - 1 := by
      have : R / (2 * R) + 1 / 2 = 1 := by field_simp [h2R]; ring
      simp only [S, this, hQ1]
    have hSnR : S (-R) = 1 := by
      have : -R / (2 * R) + 1 / 2 = 0 := by field_simp [h2R]; ring
      simp only [S, this, hQ0]
    rw [hSR, hSnR]; ring
  have hJ_split :
      (∫ t in (-R)..R, Real.exp t *
        ((CGen P / θ) * S t ^ 2 + θ * BGen P * R ^ 2 * (S t + 2 * deriv S t) ^ 2)) =
      c1Gen P R θ * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
        ∫ t in (-R)..R, Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) := by
    have heq : (fun t ↦ Real.exp t *
        ((CGen P / θ) * S t ^ 2 + θ * BGen P * R ^ 2 * (S t + 2 * deriv S t) ^ 2)) =
        fun t ↦ c1Gen P R θ * (Real.exp t * ((1 / 2) * S t ^ 2 + S t * deriv S t)) +
          Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) := by
      ext t; rw [c0Gen_def, c1Gen_def]; ring
    rw [heq, integral_add (hint_cross.const_mul _) hint_sym, integral_const_mul, hS_cross]
  have hK_sym :
      (∫ t in (-R)..R, Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2)) =
      KGen P S R θ β := by
    have hsub1 : uIcc (-R) 0 ⊆ uIcc (-R) R := by
      rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right hR.le
    have hsub2 : uIcc 0 R ⊆ uIcc (-R) R := by
      rw [uIcc_of_le hR.le, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left (by linarith)
    rw [← integral_add_adjacent_intervals (hint_sym.mono_set hsub1) (hint_sym.mono_set hsub2)]
    have hrefl := integral_comp_neg (a := -R) (b := 0)
      (f := fun t ↦ Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2))
    rw [neg_neg, neg_zero] at hrefl
    have hS_refl : ∀ t ∈ Icc (0 : ℝ) R, S (-t) = β - S t := fun t ⟨ht0, htR⟩ ↦ by
      have hy1 : 0 ≤ t / (2 * R) + 1 / 2 := by
        have : 0 ≤ t / (2 * R) := div_nonneg ht0 (by positivity); linarith
      have hy2 : t / (2 * R) + 1 / 2 ≤ 1 := by
        have : t / (2 * R) ≤ 1 / 2 := (div_le_iff₀ (by positivity)).mpr (by linarith); linarith
      have hsym := hQ_sym (t / (2 * R) + 1 / 2) ⟨hy1, hy2⟩
      rw [show 1 - (t / (2 * R) + 1 / 2) = -t / (2 * R) + 1 / 2 by ring] at hsym
      change S t + S (-t) = β at hsym; linarith
    have hd_refl : ∀ t ∈ Ioo (0 : ℝ) R, deriv S (-t) = deriv S t := fun t ⟨ht0, htR⟩ ↦ by
      have hev : (fun u : ℝ ↦ S (-u)) =ᶠ[nhds t] fun u : ℝ ↦ β - S u := by
        filter_upwards [Ioo_mem_nhds ht0 htR] with u hu; exact hS_refl u ⟨hu.1.le, hu.2.le⟩
      have hd1 : HasDerivAt (fun u : ℝ ↦ S (-u)) (deriv S (-t) * -1) t :=
        (hasDerivAt_of_contDiffOn_Ioo hS_cd ⟨by linarith, by linarith⟩).comp t (hasDerivAt_neg t)
      have hd2 := (hasDerivAt_of_contDiffOn_Ioo hS_cd ⟨by linarith, htR⟩).const_sub β
      linarith [(hd1.congr_of_eventuallyEq hev.symm).unique hd2]
    have hneg_int : (∫ t in (-R)..0, Real.exp t *
        (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2)) =
        ∫ t in (0 : ℝ)..R, Real.exp (-t) *
          (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2) := by
      rw [← hrefl]; refine integral_congr_Ioo (by linarith) fun t ht ↦ ?_
      have hnt : -t ∈ Ioo (0 : ℝ) R := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hs1 := hS_refl (-t) ⟨hnt.1.le, hnt.2.le⟩; have hd1 := hd_refl (-t) hnt
      rw [neg_neg] at hs1 hd1; rw [hs1, hd1, neg_neg]
    have hint_pos : IntervalIntegrable (fun t ↦ Real.exp (-t) *
        (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2))
        MeasureTheory.volume 0 R := by
      have hS_cd0 : ContDiffOn ℝ 1 S (Icc 0 R) := hS_cd.mono (fun _ h ↦ ⟨by linarith [h.1], h.2⟩)
      have h1 : IntervalIntegrable (fun t ↦ Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2))
          MeasureTheory.volume 0 R :=
        ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
          (((continuousOn_const.sub hS_cd0.continuousOn).pow 2).const_mul
            (c0Gen P R θ))).intervalIntegrable_of_Icc hR.le
      have h2 : IntervalIntegrable (fun t ↦ Real.exp (-t) * (c1Gen P R θ * deriv S t ^ 2))
          MeasureTheory.volume 0 R :=
        intervalIntegrable_congr_Ioo hR ((intervalIntegrable_mul_deriv_sq_of_contDiffOn hR
          (Real.continuous_exp.comp continuous_neg).continuousOn hS_cd0).const_mul (c1Gen P R θ))
          (fun _ _ ↦ by simp only [Function.comp_apply]; ring)
      exact intervalIntegrable_congr_Ioo hR (h1.add h2) (fun _ _ ↦ by ring)
    rw [hneg_int, add_comm, ← integral_add (hint_sym.mono_set hsub2) hint_pos, KGen_def]
  have hcVal_eq : cVal P Q R θ =
      (1 + Real.exp (2 * R) * (β - 1) ^ 2) / 2 +
        c1Gen P R θ * (Real.exp R / (2 * R)) * ((Real.exp R * (1 - β) ^ 2 - Real.exp (-R)) / 2) +
        (Real.exp R / (2 * R)) * KGen P S R θ β := by
    rw [hcVal1, hJ_sub, hJ_split, hK_sym]; ring
  exact ⟨hcVal_eq, by rw [kappaVal_def, kappaGen_def, hcVal_eq]; ring⟩

/-- **On-shell simplification of $K(S)$ using one-sided boundary derivatives**
(`\label{eqn: generfinalK}`, L881): if $S \in C^2[0, R]$ solves the general Euler–Lagrange ODE on
$(0, R)$ with $S(0) = \beta / 2$ and $S(R) = \beta - 1$, then
$$K(S) = c_0 \beta^2 (1 - e^{-R}) - c_1 \beta S'_+(0) + 2(\beta - 1) c_1 S'_-(R)\cosh R
  - c_0 \beta \int_0^R e^{-t} S(t)\,dt.$$ -/
theorem KGen_on_shell_within {P S : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hS_cd : ContDiffOn ℝ 2 S (Icc 0 R)) (hS0 : S 0 = β / 2) (hSR : S R = β - 1)
    (hc1 : c1Gen P R θ ≠ 0)
    (hODE : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (deriv S) t + Real.tanh t * deriv S t + cParamGen P R θ * S t =
        cParamGen P R θ * β / (1 + Real.exp (2 * t))) :
    KGen P S R θ β =
      c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) -
        c1Gen P R θ * β * derivWithin S (Icc 0 R) 0 +
        2 * (β - 1) * c1Gen P R θ * derivWithin S (Icc 0 R) R * Real.cosh R -
        c0Gen P R θ * β * ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t := by
  have hc0 : c0Gen P R θ = -c1Gen P R θ * cParamGen P R θ := by
    rw [cParamGen_def]; field_simp [hc1]
  have hS_cd1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS_cd.of_le (by norm_num)
  have hS'_cd : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
    hS_cd.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
  have hS'_cont := hS'_cd.continuousOn
  have hS''_cont := hS'_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl
  have hS'_eq := deriv_eqOn_Ioo_of_contDiffOn hR hS_cd1
  have hS''_eq :
      EqOn (deriv (deriv S)) (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R)) (Ioo 0 R) :=
    fun t ht ↦ by
      have hev : deriv S =ᶠ[nhds t] derivWithin S (Icc 0 R) :=
        Filter.eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2) fun _ hu ↦ hS'_eq hu
      rw [hev.deriv_eq]; exact deriv_eqOn_Ioo_of_contDiffOn hR hS'_cd ht
  have h_ibp :
      (∫ t in (0 : ℝ)..R, S t * (2 * c1Gen P R θ *
        (deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t))) =
      2 * (β - 1) * c1Gen P R θ * derivWithin S (Icc 0 R) R * Real.cosh R -
        c1Gen P R θ * β * derivWithin S (Icc 0 R) 0 -
        ∫ t in (0 : ℝ)..R, 2 * c1Gen P R θ * deriv S t ^ 2 * Real.cosh t := by
    let g : ℝ → ℝ := fun t ↦ 2 * c1Gen P R θ * derivWithin S (Icc 0 R) t * Real.cosh t
    let g' : ℝ → ℝ := fun t ↦ 2 * c1Gen P R θ *
      (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
        derivWithin S (Icc 0 R) t * Real.sinh t)
    have hg_cont : ContinuousOn g (uIcc 0 R) := by
      rw [uIcc_of_le hR.le]
      exact (continuousOn_const.mul hS'_cont).mul Real.continuous_cosh.continuousOn
    have hg'_int : IntervalIntegrable g' MeasureTheory.volume 0 R :=
      (continuousOn_const.mul ((hS''_cont.mul Real.continuous_cosh.continuousOn).add
        (hS'_cont.mul Real.continuous_sinh.continuousOn))).intervalIntegrable_of_Icc hR.le
    have hg_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R), HasDerivAt g (g' t) t := fun t ht ↦ by
      rw [min_eq_left hR.le, max_eq_right hR.le] at ht
      have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
          (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
        rw [← deriv_eqOn_Ioo_of_contDiffOn hR hS'_cd ht]
        exact hasDerivAt_of_contDiffOn_Ioo hS'_cd ht
      convert ((hd1.const_mul (2 * c1Gen P R θ)).mul (Real.hasDerivAt_cosh t)) using 1
      dsimp only [g']; ring
    have hS_deriv : ∀ t ∈ Ioo (min 0 R) (max 0 R),
        HasDerivAt S (derivWithin S (Icc 0 R) t) t := fun t ht ↦ by
      rw [min_eq_left hR.le, max_eq_right hR.le] at ht
      rw [← hS'_eq ht]; exact hasDerivAt_of_contDiffOn_Ioo hS_cd1 ht
    have hibp := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (by rw [uIcc_of_le hR.le]; exact hS_cd1.continuousOn) hg_cont
      hS_deriv hg_deriv (hS'_cont.intervalIntegrable_of_Icc hR.le) hg'_int
    have hlhs : (∫ t in (0 : ℝ)..R, S t * (2 * c1Gen P R θ *
        (deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t))) =
        ∫ t in (0 : ℝ)..R, S t * g' t :=
      integral_congr_Ioo hR fun t ht ↦ by dsimp only [g']; rw [hS''_eq ht, hS'_eq ht]
    have hrhs : (∫ t in (0 : ℝ)..R, derivWithin S (Icc 0 R) t * g t) =
        ∫ t in (0 : ℝ)..R, 2 * c1Gen P R θ * deriv S t ^ 2 * Real.cosh t :=
      integral_congr_Ioo hR fun t ht ↦ by dsimp only [g]; rw [hS'_eq ht]; ring
    rw [hlhs, hibp, hrhs]; dsimp only [g]; rw [hS0, hSR, Real.cosh_zero]; ring
  have h_ode_mul : ∀ t ∈ Ioo (0 : ℝ) R,
      S t * (2 * c1Gen P R θ * (deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t)) =
      2 * c0Gen P R θ * Real.cosh t * S t ^ 2 - c0Gen P R θ * β * (Real.exp (-t) * S t) := by
    intro t ht
    have htanh : Real.tanh t * Real.cosh t = Real.sinh t := by
      rw [Real.tanh_eq_sinh_div_cosh]; field_simp [(Real.cosh_pos t).ne']
    have hcosh_div : Real.cosh t / (1 + Real.exp (2 * t)) = Real.exp (-t) / 2 := by
      rw [Real.cosh_eq, Real.exp_neg,
        show Real.exp (2 * t) = Real.exp t ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
      field_simp [Real.exp_ne_zero t]; ring
    have hlin : deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t =
        -cParamGen P R θ * Real.cosh t * S t +
          cParamGen P R θ * β * (Real.cosh t / (1 + Real.exp (2 * t))) := by
      linear_combination Real.cosh t * hODE t ht - deriv S t * htanh
    rw [hlin, hcosh_div, hc0]; ring
  have hint_S2 : IntervalIntegrable (fun t ↦ 2 * c0Gen P R θ * Real.cosh t * S t ^ 2)
      MeasureTheory.volume 0 R :=
    ((continuousOn_const.mul Real.continuous_cosh.continuousOn).mul
      (hS_cd1.continuousOn.pow 2)).intervalIntegrable_of_Icc hR.le
  have hint_expS : IntervalIntegrable (fun t ↦ Real.exp (-t) * S t) MeasureTheory.volume 0 R :=
    ((Real.continuous_exp.comp continuous_neg).continuousOn.mul
      hS_cd1.continuousOn).intervalIntegrable_of_Icc hR.le
  have hint_dS2 : IntervalIntegrable (fun t ↦ 2 * c1Gen P R θ * deriv S t ^ 2 * Real.cosh t)
      MeasureTheory.volume 0 R :=
    intervalIntegrable_congr_Ioo hR (((continuousOn_const.mul (hS'_cont.pow 2)).mul
      Real.continuous_cosh.continuousOn).intervalIntegrable_of_Icc hR.le)
      (fun t ht ↦ by simp only [Pi.mul_apply, Pi.pow_apply]; rw [← hS'_eq ht])
  have hint_const : IntervalIntegrable (fun t ↦ c0Gen P R θ * β ^ 2 * Real.exp (-t))
      MeasureTheory.volume 0 R :=
    ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 R).const_mul _
  have h_ode_int :
      (∫ t in (0 : ℝ)..R, S t * (2 * c1Gen P R θ *
        (deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t))) =
      (∫ t in (0 : ℝ)..R, 2 * c0Gen P R θ * Real.cosh t * S t ^ 2) -
        c0Gen P R θ * β * ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t := by
    rw [integral_congr_Ioo hR h_ode_mul, integral_sub hint_S2 (hint_expS.const_mul _),
      integral_const_mul]
  have h_exp_int : (∫ t in (0 : ℝ)..R, c0Gen P R θ * β ^ 2 * Real.exp (-t)) =
      c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) := by
    rw [integral_const_mul]
    have hd : ∀ t ∈ uIcc (0 : ℝ) R, HasDerivAt (fun u ↦ -Real.exp (-u)) (Real.exp (-t)) t :=
      fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_neg t).exp
        convert h1.neg using 1; ring
    rw [integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp continuous_neg).intervalIntegrable 0 R)]
    simp only [neg_zero, Real.exp_zero]; ring
  have hK_expand :
      KGen P S R θ β =
        (∫ t in (0 : ℝ)..R, 2 * c0Gen P R θ * Real.cosh t * S t ^ 2) +
          (∫ t in (0 : ℝ)..R, 2 * c1Gen P R θ * deriv S t ^ 2 * Real.cosh t) -
          2 * (c0Gen P R θ * β * ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t) +
          c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) := by
    rw [KGen_def]
    have heq : (fun t ↦
        Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
          Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2)) =
        fun t ↦ ((2 * c0Gen P R θ * Real.cosh t * S t ^ 2 +
            2 * c1Gen P R θ * deriv S t ^ 2 * Real.cosh t) -
          2 * (c0Gen P R θ * β * (Real.exp (-t) * S t))) + c0Gen P R θ * β ^ 2 * Real.exp (-t) := by
      ext t; rw [Real.cosh_eq]; ring
    rw [heq, integral_add ((hint_S2.add hint_dS2).sub (hint_expS.const_mul _ |>.const_mul 2))
      hint_const, integral_sub (hint_S2.add hint_dS2) (hint_expS.const_mul _ |>.const_mul 2),
      integral_add hint_S2 hint_dS2, integral_const_mul, integral_const_mul, h_exp_int]
  linarith

/-- **On-shell simplification of $K(S)$** (`\label{eqn: generfinalK}`, L881): if $S \in C^2[0, R]$
is differentiable at $0$ and $R$ and solves the general Euler–Lagrange ODE on $(0, R)$ with
$S(0) = \beta / 2$ and $S(R) = \beta - 1$, then
$$K(S) = c_0 \beta^2 (1 - e^{-R}) - c_1 \beta S'(0) + 2(\beta - 1) c_1 S'(R)\cosh R
  - c_0 \beta \int_0^R e^{-t} S(t)\,dt.$$ -/
theorem KGen_on_shell {P S : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hS_cd : ContDiffOn ℝ 2 S (Icc 0 R)) (hS0_diff : DifferentiableAt ℝ S 0)
    (hSR_diff : DifferentiableAt ℝ S R) (hS0 : S 0 = β / 2) (hSR : S R = β - 1)
    (hc1 : c1Gen P R θ ≠ 0)
    (hODE : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (deriv S) t + Real.tanh t * deriv S t + cParamGen P R θ * S t =
        cParamGen P R θ * β / (1 + Real.exp (2 * t))) :
    KGen P S R θ β =
      c0Gen P R θ * β ^ 2 * (1 - Real.exp (-R)) - c1Gen P R θ * β * deriv S 0 +
        2 * (β - 1) * c1Gen P R θ * deriv S R * Real.cosh R -
        c0Gen P R θ * β * ∫ t in (0 : ℝ)..R, Real.exp (-t) * S t := by
  have hd0 : derivWithin S (Icc 0 R) 0 = deriv S 0 :=
    hS0_diff.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hR) 0 ⟨le_rfl, hR.le⟩)
  have hdR : derivWithin S (Icc 0 R) R = deriv S R :=
    hSR_diff.hasDerivAt.hasDerivWithinAt.derivWithin ((uniqueDiffOn_Icc hR) R ⟨hR.le, le_rfl⟩)
  rw [KGen_on_shell_within hR hS_cd hS0 hSR hc1 hODE, hd0, hdR]

/-- Exact second-order expansion of `KGen P (S + η) R θ β` around `S` for perturbations `η`
vanishing at `0` and `R` (Section 7, L896–899). -/
theorem KGen_add_perturbation {P S η : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hη : ContDiffOn ℝ 1 η (Icc 0 R))
    (hη0 : η 0 = 0) (hηR : η R = 0) :
    KGen P (fun t : ℝ ↦ S t + η t) R θ β =
      KGen P S R θ β +
        4 * (∫ t in (0 : ℝ)..R,
          (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
            c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * η t) +
        2 * ∫ t in (0 : ℝ)..R,
          Real.cosh t * (c0Gen P R θ * η t ^ 2 + c1Gen P R θ * deriv η t ^ 2) := by
  have hS1 : ContDiffOn ℝ 1 S (Icc 0 R) := hS.of_le (by norm_num)
  have hS_cont : ContinuousOn S (Icc 0 R) := hS1.continuousOn
  have hη_cont : ContinuousOn η (Icc 0 R) := hη.continuousOn
  have hexp_pos_cont : ContinuousOn Real.exp (Icc 0 R) := Real.continuous_exp.continuousOn
  have hexp_neg_cont : ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Icc 0 R) :=
    (Real.continuous_exp.comp continuous_neg).continuousOn
  have hcosh_cont : ContinuousOn Real.cosh (Icc 0 R) := Real.continuous_cosh.continuousOn
  have hS'2_int : IntervalIntegrable (fun t : ℝ ↦ deriv S t ^ 2) MeasureTheory.volume 0 R := by
    simpa using intervalIntegrable_mul_deriv_sq_of_contDiffOn (g := fun _ : ℝ ↦ (1 : ℝ))
      hR continuousOn_const hS1
  have hη'2_int : IntervalIntegrable (fun t : ℝ ↦ deriv η t ^ 2) MeasureTheory.volume 0 R := by
    simpa using intervalIntegrable_mul_deriv_sq_of_contDiffOn (g := fun _ : ℝ ↦ (1 : ℝ))
      hR continuousOn_const hη
  let base : ℝ → ℝ := fun t ↦
    Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
      Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2)
  let lin1 : ℝ → ℝ := fun t ↦
    (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t)) * η t
  let lin2 : ℝ → ℝ := fun t ↦ (deriv S t * Real.cosh t) * deriv η t
  let quad : ℝ → ℝ := fun t ↦
    Real.cosh t * (c0Gen P R θ * η t ^ 2 + c1Gen P R θ * deriv η t ^ 2)
  have hbase_cont :
      ContinuousOn
        (fun t : ℝ ↦
          Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * derivWithin S (Icc 0 R) t ^ 2) +
            Real.exp (-t) *
              (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * derivWithin S (Icc 0 R) t ^ 2))
        (Icc 0 R) :=
    (hexp_pos_cont.mul (((hS_cont.pow 2).const_mul (c0Gen P R θ)).add
      (((hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).pow 2).const_mul
        (c1Gen P R θ)))).add
      (hexp_neg_cont.mul ((((continuousOn_const.sub hS_cont).pow 2).const_mul (c0Gen P R θ)).add
        (((hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).pow 2).const_mul
          (c1Gen P R θ))))
  have hbase_int : IntervalIntegrable base MeasureTheory.volume 0 R :=
    intervalIntegrable_congr_Ioo hR (hbase_cont.intervalIntegrable_of_Icc hR.le)
      (fun t ht ↦ by dsimp only [base]; rw [deriv_eqOn_Ioo_of_contDiffOn hR hS1 ht])
  have hlin1_int : IntervalIntegrable lin1 MeasureTheory.volume 0 R :=
    ((((continuousOn_const.mul hcosh_cont).mul hS_cont).sub
      (continuousOn_const.mul hexp_neg_cont)).mul hη_cont).intervalIntegrable_of_Icc hR.le
  have hlin2_int : IntervalIntegrable lin2 MeasureTheory.volume 0 R :=
    intervalIntegrable_congr_Ioo hR
      (intervalIntegrable_mul_deriv_of_contDiffOn hR
        ((hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul hcosh_cont) hη)
      (fun t ht ↦ by
        simp only [Pi.mul_apply, lin2]
        rw [deriv_eqOn_Ioo_of_contDiffOn hR hS1 ht])
  have hquad_int : IntervalIntegrable quad MeasureTheory.volume 0 R :=
    ((((hη_cont.pow 2).intervalIntegrable_of_Icc hR.le).const_mul (c0Gen P R θ)).add
      (hη'2_int.const_mul (c1Gen P R θ))).continuousOn_mul (by rwa [uIcc_of_le hR.le])
  rw [KGen_def, KGen_def]
  have hcongr :
      ∫ t in (0 : ℝ)..R,
        (Real.exp t *
            (c0Gen P R θ * (S t + η t) ^ 2 + c1Gen P R θ * deriv (fun s : ℝ ↦ S s + η s) t ^ 2) +
          Real.exp (-t) *
            (c0Gen P R θ * (β - (S t + η t)) ^ 2 +
              c1Gen P R θ * deriv (fun s : ℝ ↦ S s + η s) t ^ 2)) =
      ∫ t in (0 : ℝ)..R, (base t + 4 * lin1 t + (4 * c1Gen P R θ) * lin2 t + 2 * quad t) := by
    refine integral_congr_Ioo hR fun t ht ↦ ?_
    have hd : deriv (fun s : ℝ ↦ S s + η s) t = deriv S t + deriv η t :=
      ((hasDerivAt_of_contDiffOn_Ioo hS1 ht).add (hasDerivAt_of_contDiffOn_Ioo hη ht)).deriv
    have hch : Real.exp t + Real.exp (-t) = 2 * Real.cosh t := by rw [Real.cosh_eq]; ring
    dsimp only [base, lin1, lin2, quad]
    rw [hd]
    calc Real.exp t *
            (c0Gen P R θ * (S t + η t) ^ 2 + c1Gen P R θ * (deriv S t + deriv η t) ^ 2) +
          Real.exp (-t) *
            (c0Gen P R θ * (β - (S t + η t)) ^ 2 + c1Gen P R θ * (deriv S t + deriv η t) ^ 2)
        = (Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
            Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2)) +
          (2 * c0Gen P R θ * (Real.exp t + Real.exp (-t)) * S t -
            2 * c0Gen P R θ * β * Real.exp (-t)) * η t +
          2 * (Real.exp t + Real.exp (-t)) * c1Gen P R θ * deriv S t * deriv η t +
          (Real.exp t + Real.exp (-t)) *
            (c0Gen P R θ * η t ^ 2 + c1Gen P R θ * deriv η t ^ 2) := by ring
      _ = (Real.exp t * (c0Gen P R θ * S t ^ 2 + c1Gen P R θ * deriv S t ^ 2) +
            Real.exp (-t) * (c0Gen P R θ * (β - S t) ^ 2 + c1Gen P R θ * deriv S t ^ 2)) +
          4 * ((c0Gen P R θ * Real.cosh t * S t -
            (1 / 2) * c0Gen P R θ * β * Real.exp (-t)) * η t) +
          (4 * c1Gen P R θ) * ((deriv S t * Real.cosh t) * deriv η t) +
          2 * (Real.cosh t * (c0Gen P R θ * η t ^ 2 + c1Gen P R θ * deriv η t ^ 2)) := by
            rw [hch]; ring
  rw [hcongr,
    integral_add
      ((hbase_int.add (hlin1_int.const_mul 4)).add (hlin2_int.const_mul (4 * c1Gen P R θ)))
      (hquad_int.const_mul 2),
    integral_add (hbase_int.add (hlin1_int.const_mul 4)) (hlin2_int.const_mul (4 * c1Gen P R θ)),
    integral_add hbase_int (hlin1_int.const_mul 4),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_cosh_mul_deriv_mul_deriv_eq_neg hR hS hη hη0 hηR]
  have hEL_int :
      4 * (∫ t in (0 : ℝ)..R, lin1 t) +
        (4 * c1Gen P R θ) * -∫ t in (0 : ℝ)..R,
          deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t =
      4 * ∫ t in (0 : ℝ)..R,
        (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
          c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * η t := by
    have hd_int : IntervalIntegrable
        (fun t : ℝ ↦ deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t)
        MeasureTheory.volume 0 R := by
      have hS1' : ContDiffOn ℝ 1 (derivWithin S (Icc 0 R)) (Icc 0 R) :=
        hS.derivWithin (uniqueDiffOn_Icc hR) (by norm_num)
      let u' : ℝ → ℝ := fun t ↦
        derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t * Real.cosh t +
          derivWithin S (Icc 0 R) t * Real.sinh t
      have hu'_cont : ContinuousOn (fun t : ℝ ↦ u' t * η t) (Icc 0 R) :=
        (((hS1'.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul hcosh_cont).add
          ((hS1.continuousOn_derivWithin (uniqueDiffOn_Icc hR) le_rfl).mul
            Real.continuous_sinh.continuousOn)).mul hη_cont
      refine intervalIntegrable_congr_Ioo hR (hu'_cont.intervalIntegrable_of_Icc hR.le) ?_
      intro t ht
      have hev : (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) =ᶠ[nhds t]
          fun s : ℝ ↦ deriv S s * Real.cosh s := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        rw [deriv_eqOn_Ioo_of_contDiffOn hR hS1 hs]
      have hd1 : HasDerivAt (derivWithin S (Icc 0 R))
          (derivWithin (derivWithin S (Icc 0 R)) (Icc 0 R) t) t := by
        rw [← deriv_eqOn_Ioo_of_contDiffOn hR hS1' ht]
        exact hasDerivAt_of_contDiffOn_Ioo hS1' ht
      have hu_eq : deriv (fun s : ℝ ↦ derivWithin S (Icc 0 R) s * Real.cosh s) t = u' t :=
        (hd1.mul (Real.hasDerivAt_cosh t)).deriv
      dsimp only
      rw [← hu_eq, hev.deriv_eq]
    have hneg_c1 :
        (4 * c1Gen P R θ) *
            -∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t =
          -(4 * ∫ t in (0 : ℝ)..R,
            c1Gen P R θ * (deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t)) := by
      rw [integral_const_mul]
      ring
    rw [hneg_c1, ← sub_eq_add_neg, ← mul_sub,
      ← integral_sub hlin1_int (hd_int.const_mul (c1Gen P R θ))]
    congr 1
    refine integral_congr fun t _ ↦ ?_
    dsimp only [lin1]; ring
  set I0 : ℝ := ∫ t in (0 : ℝ)..R, base t
  set Ia : ℝ := ∫ t in (0 : ℝ)..R, lin1 t
  set Ib : ℝ := ∫ t in (0 : ℝ)..R, deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t * η t
  set Id : ℝ := ∫ t in (0 : ℝ)..R, quad t
  calc I0 + 4 * Ia + (4 * c1Gen P R θ) * -Ib + 2 * Id
      = I0 + (4 * Ia + (4 * c1Gen P R θ) * -Ib) + 2 * Id := by ring
    _ = I0 +
          4 * (∫ t in (0 : ℝ)..R,
            (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
              c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * η t) +
          2 * Id := by
        rw [hEL_int]

/-- First variation of `KGen` at `S` along a `C¹` test function `φ` with `φ(0) = φ(R) = 0`
(Section 7, L896–899). -/
theorem first_variation_KGen {P S φ : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hS : ContDiffOn ℝ 2 S (Icc 0 R)) (hφ : ContDiffOn ℝ 1 φ (Icc 0 R))
    (hφ0 : φ 0 = 0) (hφR : φ R = 0) :
    HasDerivAt (fun ε : ℝ ↦ KGen P (fun t : ℝ ↦ S t + ε * φ t) R θ β)
      (4 * ∫ t in (0 : ℝ)..R,
        (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
          c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * φ t) 0 := by
  let I1 : ℝ := ∫ t in (0 : ℝ)..R,
    (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
      c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * φ t
  let I2 : ℝ := ∫ t in (0 : ℝ)..R,
    Real.cosh t * (c0Gen P R θ * φ t ^ 2 + c1Gen P R θ * deriv φ t ^ 2)
  have hpoly : ∀ ε : ℝ,
      KGen P (fun t : ℝ ↦ S t + ε * φ t) R θ β =
        KGen P S R θ β + (4 * I1) * ε + (2 * I2) * ε ^ 2 := by
    intro ε
    have hη : ContDiffOn ℝ 1 (fun t : ℝ ↦ ε * φ t) (Icc 0 R) := contDiffOn_const.mul hφ
    have hK := KGen_add_perturbation (P := P) (θ := θ) (β := β) hR hS hη
      (by simp [hφ0]) (by simp [hφR])
    have hlin :
        ∫ t in (0 : ℝ)..R,
          (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
            c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * (ε * φ t) = ε * I1 := by
      have hrew : ∀ t : ℝ,
          (c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
            c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * (ε * φ t) =
          ε * ((c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
            c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t) * φ t) :=
        fun t ↦ by ring
      simp_rw [hrew]
      exact integral_const_mul ε _
    have hquad :
        ∫ t in (0 : ℝ)..R,
          Real.cosh t *
            (c0Gen P R θ * (ε * φ t) ^ 2 + c1Gen P R θ * deriv (fun s : ℝ ↦ ε * φ s) t ^ 2) =
          ε ^ 2 * I2 := by
      have hcongr :
          ∫ t in (0 : ℝ)..R,
            Real.cosh t *
              (c0Gen P R θ * (ε * φ t) ^ 2 + c1Gen P R θ * deriv (fun s : ℝ ↦ ε * φ s) t ^ 2) =
          ∫ t in (0 : ℝ)..R,
            ε ^ 2 * (Real.cosh t * (c0Gen P R θ * φ t ^ 2 + c1Gen P R θ * deriv φ t ^ 2)) := by
        refine integral_congr_Ioo hR fun t ht ↦ ?_
        rw [((hasDerivAt_of_contDiffOn_Ioo hφ ht).const_mul ε).deriv]
        ring
      rw [hcongr]
      exact integral_const_mul (ε ^ 2) _
    calc KGen P (fun t : ℝ ↦ S t + ε * φ t) R θ β
        = KGen P S R θ β + 4 * (ε * I1) + 2 * (ε ^ 2 * I2) := by
          rw [hK]
          exact congrArg₂ (· + ·)
            (congrArg₂ (· + ·) rfl (congrArg (4 * ·) hlin))
            (congrArg (2 * ·) hquad)
      _ = KGen P S R θ β + (4 * I1) * ε + (2 * I2) * ε ^ 2 := by ring
  rw [funext hpoly]
  have hd : HasDerivAt (fun ε : ℝ ↦ KGen P S R θ β + (4 * I1) * ε + (2 * I2) * ε ^ 2)
      (0 + (4 * I1) * 1 + (2 * I2) * ((2 : ℕ) * (0 : ℝ) ^ (2 - 1))) 0 :=
    ((hasDerivAt_const (0 : ℝ) (KGen P S R θ β)).add
      ((hasDerivAt_id (0 : ℝ)).const_mul (4 * I1))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (2 * I2))
  convert hd using 1
  dsimp only [I1]
  ring

/-- Equivalence between the divergence-form general Euler–Lagrange equation and the expanded
second-order ODE at any point where `S'` is differentiable and `c₁(P, R, θ) ≠ 0`
(Section 7, L896–899). -/
theorem eulerLagrangeGen_iff_ode {P S : ℝ → ℝ} {R θ β t : ℝ} (hc1 : c1Gen P R θ ≠ 0)
    (hS' : DifferentiableAt ℝ (deriv S) t) :
    c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
        c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t = 0 ↔
      deriv (deriv S) t + Real.tanh t * deriv S t + cParamGen P R θ * S t =
        cParamGen P R θ * β / (1 + Real.exp (2 * t)) := by
  have hc0 : c0Gen P R θ = -c1Gen P R θ * cParamGen P R θ := by
    rw [cParamGen_def]; field_simp [hc1]
  have hd : deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t =
      deriv (deriv S) t * Real.cosh t + deriv S t * Real.sinh t :=
    (hS'.hasDerivAt.mul (Real.hasDerivAt_cosh t)).deriv
  have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
  have hexp_ne : 1 + Real.exp (2 * t) ≠ 0 := by positivity
  have hforcing : (1 / 2) * Real.exp (-t) = Real.cosh t * (1 / (1 + Real.exp (2 * t))) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (-t) * (1 + Real.exp (2 * t)) = Real.exp t + Real.exp (-t) := by
      rw [mul_add, mul_one, ← Real.exp_add, show -t + 2 * t = t by ring, add_comm]
    field_simp [hexp_ne]; linarith
  have hfactor :
      c0Gen P R θ * Real.cosh t * S t - (1 / 2) * c0Gen P R θ * β * Real.exp (-t) -
        c1Gen P R θ * deriv (fun s : ℝ ↦ deriv S s * Real.cosh s) t =
      (-c1Gen P R θ * Real.cosh t) *
        (deriv (deriv S) t + Real.tanh t * deriv S t + cParamGen P R θ * S t -
          cParamGen P R θ * β / (1 + Real.exp (2 * t))) := by
    have hterm :
        (1 / 2) * c0Gen P R θ * β * Real.exp (-t) =
          c0Gen P R θ * β * ((1 / 2) * Real.exp (-t)) := by ring
    rw [hterm, hforcing, hc0, hd, Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh_ne, hexp_ne]; ring
  have hpre_ne : -c1Gen P R θ * Real.cosh t ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hc1) hcosh_ne
  rw [hfactor, mul_eq_zero, or_iff_right hpre_ne, sub_eq_zero]

/-- Exact quadratic excess identity for `KGen` around an Euler–Lagrange solution `S_opt` on
`[0, R]` with `S_opt(0) = β / 2` and `S_opt(R) = β - 1` (Section 7, L896–899). -/
theorem KGen_excess_eq {P S_opt S_comp : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hc1 : c1Gen P R θ ≠ 0)
    (hOpt : ContDiffOn ℝ 2 S_opt (Icc 0 R)) (hOpt0 : S_opt 0 = β / 2) (hOptR : S_opt R = β - 1)
    (hODE : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (deriv S_opt) t + Real.tanh t * deriv S_opt t + cParamGen P R θ * S_opt t =
        cParamGen P R θ * β / (1 + Real.exp (2 * t)))
    (hComp : ContDiffOn ℝ 1 S_comp (Icc 0 R)) (hComp0 : S_comp 0 = β / 2)
    (hCompR : S_comp R = β - 1) :
    KGen P S_comp R θ β - KGen P S_opt R θ β =
      2 * ∫ t in (0 : ℝ)..R,
        Real.cosh t *
          (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
            c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2) := by
  let η : ℝ → ℝ := fun t ↦ S_comp t - S_opt t
  have hOpt1 : ContDiffOn ℝ 1 S_opt (Icc 0 R) := hOpt.of_le (by norm_num)
  have hη : ContDiffOn ℝ 1 η (Icc 0 R) := hComp.sub hOpt1
  have hsum : (fun t : ℝ ↦ S_opt t + η t) = S_comp := by ext t; dsimp only [η]; ring
  have hK := KGen_add_perturbation (P := P) (θ := θ) (β := β) hR hOpt hη
    (by simp [η, hComp0, hOpt0]) (by simp [η, hCompR, hOptR])
  rw [hsum] at hK
  calc KGen P S_comp R θ β - KGen P S_opt R θ β
      = (KGen P S_opt R θ β + 4 * 0 +
          2 * ∫ t in (0 : ℝ)..R,
            Real.cosh t *
              (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
                c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2)) -
          KGen P S_opt R θ β := by
        rw [hK]
        refine congrArg (· - KGen P S_opt R θ β)
          (congrArg₂ (· + ·)
            (congrArg₂ (· + ·) rfl (congrArg (4 * ·) ?_))
            (congrArg (2 * ·) ?_))
        · refine (integral_congr_Ioo hR fun t ht ↦ ?_).trans integral_zero
          have hS'_diff : DifferentiableAt ℝ (deriv S_opt) t :=
            (hasDerivAt_deriv_of_contDiffOn_two hR hOpt ht).differentiableAt
          have hEL := (eulerLagrangeGen_iff_ode hc1 hS'_diff).mpr (hODE t ht)
          rw [hEL, zero_mul]
        · refine integral_congr_Ioo hR fun t ht ↦ ?_
          have hd : deriv η t = deriv S_comp t - deriv S_opt t :=
            ((hasDerivAt_of_contDiffOn_Ioo hComp ht).sub
              (hasDerivAt_of_contDiffOn_Ioo hOpt1 ht)).deriv
          dsimp only [η]; rw [hd]
    _ = 2 * ∫ t in (0 : ℝ)..R,
          Real.cosh t *
            (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
              c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2) := by
        ring

private lemma intervalIntegrable_cosh_mul_deriv_sq_sub_quarter {R : ℝ} (hR : 0 < R) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 R)) :
    IntervalIntegrable (fun t ↦ Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2))
      MeasureTheory.volume 0 R := by
  have h1 := intervalIntegrable_mul_deriv_sq_of_contDiffOn hR Real.continuous_cosh.continuousOn hη
  have h2 : IntervalIntegrable (fun t ↦ Real.cosh t * ((1 / 4) * η t ^ 2))
      MeasureTheory.volume 0 R :=
    (Real.continuous_cosh.continuousOn.mul
      ((hη.continuousOn.pow 2).const_mul (1 / 4))).intervalIntegrable_of_Icc hR.le
  refine intervalIntegrable_congr_Ioo hR (h1.sub h2) fun t _ ↦ ?_
  ring

private lemma integral_cosh_mul_deriv_sq_ge_quarter {R : ℝ} (hR : 0 < R) {η : ℝ → ℝ}
    (hη : ContDiffOn ℝ 1 η (Icc 0 R)) (hη0 : η 0 = 0) (hηR : η R = 0) :
    0 ≤ ∫ t in (0 : ℝ)..R, Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2) := by
  let F : ℝ → ℝ := fun s ↦ (1 / 2) * Real.sinh s * η s ^ 2
  let f' : ℝ → ℝ := fun t ↦ (1 / 2) * Real.cosh t * η t ^ 2 + Real.sinh t * η t * deriv η t
  have hF_cont : ContinuousOn F (Icc 0 R) :=
    ((Real.continuous_sinh.continuousOn.const_mul (1 / 2)).mul (hη.continuousOn.pow 2))
  have hF_deriv : ∀ t ∈ Ioo (0 : ℝ) R, HasDerivAt F (f' t) t := fun t ht ↦ by
    have hd : HasDerivAt F
        ((1 / 2) * Real.cosh t * η t ^ 2 +
          (1 / 2) * Real.sinh t * ((2 : ℕ) * η t ^ (2 - 1) * deriv η t)) t :=
      ((Real.hasDerivAt_sinh t).const_mul (1 / 2)).mul
        ((hasDerivAt_of_contDiffOn_Ioo hη ht).pow 2)
    convert hd using 1
    dsimp only [f']
    ring
  have hf'_int1 : IntervalIntegrable (fun t ↦ (1 / 2) * Real.cosh t * η t ^ 2)
      MeasureTheory.volume 0 R :=
    ((Real.continuous_cosh.continuousOn.const_mul (1 / 2)).mul
      (hη.continuousOn.pow 2)).intervalIntegrable_of_Icc hR.le
  have hf'_int2 : IntervalIntegrable (fun t ↦ Real.sinh t * η t * deriv η t)
      MeasureTheory.volume 0 R :=
    intervalIntegrable_mul_deriv_of_contDiffOn hR
      (Real.continuous_sinh.continuousOn.mul hη.continuousOn) hη
  have hf'_int : IntervalIntegrable f' MeasureTheory.volume 0 R := hf'_int1.add hf'_int2
  have hftc : (∫ t in (0 : ℝ)..R, f' t) = 0 := by
    rw [integral_eq_sub_of_hasDerivAt_of_le hR.le hF_cont hF_deriv hf'_int]
    dsimp only [F]
    rw [hη0, hηR]
    ring
  have hg_int := intervalIntegrable_cosh_mul_deriv_sq_sub_quarter hR hη
  have hsum :
      (∫ t in (0 : ℝ)..R, Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2)) =
        ∫ t in (0 : ℝ)..R,
          (Real.cosh t * (deriv η t + (1 / 2) * Real.tanh t * η t) ^ 2 +
            η t ^ 2 / (4 * Real.cosh t)) := by
    calc (∫ t in (0 : ℝ)..R, Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2))
        = (∫ t in (0 : ℝ)..R, Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2)) +
            ∫ t in (0 : ℝ)..R, f' t := by rw [hftc, add_zero]
      _ = ∫ t in (0 : ℝ)..R,
            (Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2) + f' t) :=
          (integral_add hg_int hf'_int).symm
      _ = ∫ t in (0 : ℝ)..R,
            (Real.cosh t * (deriv η t + (1 / 2) * Real.tanh t * η t) ^ 2 +
              η t ^ 2 / (4 * Real.cosh t)) := by
          refine integral_congr fun t _ ↦ ?_
          have hcosh_ne : Real.cosh t ≠ 0 := (Real.cosh_pos t).ne'
          have hcosh_sq : Real.cosh t ^ 2 = Real.sinh t ^ 2 + 1 := Real.cosh_sq t
          dsimp only [f']
          rw [Real.tanh_eq_sinh_div_cosh]
          calc Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2) +
                ((1 / 2) * Real.cosh t * η t ^ 2 + Real.sinh t * η t * deriv η t)
              = Real.cosh t * deriv η t ^ 2 + Real.sinh t * η t * deriv η t +
                  Real.cosh t ^ 2 * η t ^ 2 / (4 * Real.cosh t) := by
                field_simp [hcosh_ne]; ring
            _ = Real.cosh t * deriv η t ^ 2 + Real.sinh t * η t * deriv η t +
                  (Real.sinh t ^ 2 + 1) * η t ^ 2 / (4 * Real.cosh t) := by
                rw [hcosh_sq]
            _ = Real.cosh t * (deriv η t + (1 / 2) * (Real.sinh t / Real.cosh t) * η t) ^ 2 +
                  η t ^ 2 / (4 * Real.cosh t) := by
                field_simp [hcosh_ne]; ring
  rw [hsum]
  refine integral_nonneg hR.le fun t _ ↦ ?_
  have hcosh : 0 < Real.cosh t := Real.cosh_pos t
  positivity

/-- Global minimizer theorem for `KGen` when `c(P, R, θ) < 1 / 4` and `c₁(P, R, θ) > 0`: any `C²`
solution `S_opt` of the general Euler–Lagrange ODE on `(0, R)` with `S_opt(0) = β / 2` and
`S_opt(R) = β - 1` minimizes `KGen` among all `C¹` competitors `S_comp` matching the boundary
values (Section 7, L896–899). -/
theorem KGen_le_of_eulerLagrange {P S_opt S_comp : ℝ → ℝ} {R θ β : ℝ} (hR : 0 < R)
    (hc : cParamGen P R θ < 1 / 4) (hc1 : 0 < c1Gen P R θ)
    (hOpt : ContDiffOn ℝ 2 S_opt (Icc 0 R)) (hOpt0 : S_opt 0 = β / 2) (hOptR : S_opt R = β - 1)
    (hODE : ∀ t ∈ Ioo (0 : ℝ) R,
      deriv (deriv S_opt) t + Real.tanh t * deriv S_opt t + cParamGen P R θ * S_opt t =
        cParamGen P R θ * β / (1 + Real.exp (2 * t)))
    (hComp : ContDiffOn ℝ 1 S_comp (Icc 0 R)) (hComp0 : S_comp 0 = β / 2)
    (hCompR : S_comp R = β - 1) :
    KGen P S_opt R θ β ≤ KGen P S_comp R θ β := by
  have hexcess := KGen_excess_eq hR hc1.ne' hOpt hOpt0 hOptR hODE hComp hComp0 hCompR
  let η : ℝ → ℝ := fun t ↦ S_comp t - S_opt t
  have hOpt1 : ContDiffOn ℝ 1 S_opt (Icc 0 R) := hOpt.of_le (by norm_num)
  have hη : ContDiffOn ℝ 1 η (Icc 0 R) := hComp.sub hOpt1
  have hη0 : η 0 = 0 := by simp [η, hComp0, hOpt0]
  have hηR : η R = 0 := by simp [η, hCompR, hOptR]
  have hc_pos : 0 < c0Gen P R θ + (1 / 4) * c1Gen P R θ := by
    rw [cParamGen_def] at hc
    have h2 : -(c0Gen P R θ / c1Gen P R θ) * c1Gen P R θ < (1 / 4) * c1Gen P R θ :=
      mul_lt_mul_of_pos_right hc hc1
    have h3 : -(c0Gen P R θ / c1Gen P R θ) * c1Gen P R θ = -c0Gen P R θ := by
      field_simp [hc1.ne']
    linarith
  have hint1 : IntervalIntegrable (fun t ↦ Real.cosh t * η t ^ 2) MeasureTheory.volume 0 R :=
    (Real.continuous_cosh.continuousOn.mul (hη.continuousOn.pow 2)).intervalIntegrable_of_Icc hR.le
  have hint2 := intervalIntegrable_cosh_mul_deriv_sq_sub_quarter hR hη
  have hsplit :
      (∫ t in (0 : ℝ)..R,
        Real.cosh t *
          (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
            c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2)) =
      (c0Gen P R θ + (1 / 4) * c1Gen P R θ) *
          (∫ t in (0 : ℝ)..R, Real.cosh t * η t ^ 2) +
        c1Gen P R θ *
          (∫ t in (0 : ℝ)..R, Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2)) := by
    have hcongr :
        (∫ t in (0 : ℝ)..R,
          Real.cosh t *
            (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
              c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2)) =
        ∫ t in (0 : ℝ)..R,
          ((c0Gen P R θ + (1 / 4) * c1Gen P R θ) * (Real.cosh t * η t ^ 2) +
            c1Gen P R θ * (Real.cosh t * (deriv η t ^ 2 - (1 / 4) * η t ^ 2))) := by
      refine integral_congr_Ioo hR fun t ht ↦ ?_
      have hd : deriv η t = deriv S_comp t - deriv S_opt t :=
        ((hasDerivAt_of_contDiffOn_Ioo hComp ht).sub
          (hasDerivAt_of_contDiffOn_Ioo hOpt1 ht)).deriv
      dsimp only [η] at hd ⊢
      rw [hd]
      ring
    rw [hcongr, integral_add (hint1.const_mul _) (hint2.const_mul _),
      integral_const_mul, integral_const_mul]
  have hI1_nonneg : 0 ≤ ∫ t in (0 : ℝ)..R, Real.cosh t * η t ^ 2 :=
    integral_nonneg hR.le fun t _ ↦ mul_nonneg (Real.cosh_pos t).le (sq_nonneg _)
  have hI2_nonneg := integral_cosh_mul_deriv_sq_ge_quarter hR hη hη0 hηR
  have hnonneg :
      0 ≤ 2 * ∫ t in (0 : ℝ)..R,
        Real.cosh t *
          (c0Gen P R θ * (S_comp t - S_opt t) ^ 2 +
            c1Gen P R θ * (deriv S_comp t - deriv S_opt t) ^ 2) := by
    rw [hsplit]
    have hc_nonneg : 0 ≤ c0Gen P R θ + (1 / 4) * c1Gen P R θ := hc_pos.le
    have hc1_nonneg : 0 ≤ c1Gen P R θ := hc1.le
    positivity
  linarith

/-! ### 3. Conrey's Optimal Mollifier Integrals (Question 1) -/

/-- Conrey's optimal mollifier polynomial weight $P_r(x) := \sinh(r x) / \sinh r$
(`\label{optimalP}`, L946). -/
def optimalPMollifier (r x : ℝ) : ℝ := Real.sinh (r * x) / Real.sinh r

theorem optimalPMollifier_def (r : ℝ) :
    optimalPMollifier r = fun x : ℝ ↦ Real.sinh (r * x) / Real.sinh r := rfl

@[simp, grind =]
theorem optimalPMollifier_apply (r x : ℝ) :
    optimalPMollifier r x = Real.sinh (r * x) / Real.sinh r := rfl

/-- For every $r \neq 0$, `optimalPMollifier r` satisfies `AdmissibleP`. -/
theorem admissibleP_optimalPMollifier {r : ℝ} (hr : r ≠ 0) :
    AdmissibleP (optimalPMollifier r) := by
  refine ⟨?_, by simp [optimalPMollifier_apply],
    by simp [optimalPMollifier_apply, div_self (Real.sinh_ne_zero.mpr hr)]⟩
  rw [optimalPMollifier_def]
  exact ((Real.contDiff_sinh.comp (contDiff_const.mul contDiff_id)).div_const _).contDiffOn

private lemma hasDerivAt_sinh_mul (c x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Real.sinh (c * u)) (Real.cosh (c * x) * c) x := by
  simpa [Function.comp_def, mul_one] using
    (Real.hasDerivAt_sinh (c * x)).comp x ((hasDerivAt_id x).const_mul c)

private lemma deriv_optimalPMollifier {r : ℝ} (x : ℝ) :
    deriv (optimalPMollifier r) x = r * Real.cosh (r * x) / Real.sinh r :=
  (((hasDerivAt_sinh_mul r x).div_const (Real.sinh r)).congr_deriv (by ring)).deriv

/-- Closed-form evaluation $B = \frac{\coth r - r\,\mathrm{csch}^2 r}{2r}$ for Conrey's optimal
mollifier $P_r(x) = \sinh(rx) / \sinh r$ (Question 1, L950). -/
theorem BGen_optimalPMollifier {r : ℝ} (hr : r ≠ 0) :
    BGen (optimalPMollifier r) =
      (Real.cosh r / Real.sinh r - r * (Real.sinh r)⁻¹ ^ 2) / (2 * r) := by
  have hsinh : Real.sinh r ≠ 0 := Real.sinh_ne_zero.mpr hr
  rw [BGen_def]
  let F : ℝ → ℝ := fun x ↦ (Real.sinh (2 * r * x) / (4 * r) - x / 2) / Real.sinh r ^ 2
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F (optimalPMollifier r x ^ 2) x := fun x _ ↦ by
    have h2 : HasDerivAt F
        ((Real.cosh (2 * r * x) * (2 * r) / (4 * r) - 1 / 2) / Real.sinh r ^ 2) x :=
      (((hasDerivAt_sinh_mul (2 * r) x).div_const (4 * r)).sub
        ((hasDerivAt_id x).div_const 2)).div_const _
    convert h2 using 1
    have hcosh2 : Real.cosh (2 * r * x) = 1 + 2 * Real.sinh (r * x) ^ 2 := by
      rw [show 2 * r * x = 2 * (r * x) by ring, Real.cosh_two_mul, Real.cosh_sq]; ring
    rw [optimalPMollifier_apply, hcosh2]; field_simp [hr, hsinh]; ring
  have hint : IntervalIntegrable (fun x ↦ optimalPMollifier r x ^ 2) MeasureTheory.volume 0 1 :=
    ((admissibleP_optimalPMollifier hr).1.continuousOn.pow 2).intervalIntegrable_of_Icc zero_le_one
  rw [integral_eq_sub_of_hasDerivAt hd hint]; dsimp only [F]
  rw [mul_one, mul_zero, Real.sinh_zero, Real.sinh_two_mul]; field_simp [hr, hsinh]; ring

/-- Closed-form evaluation $C = \frac{r}{2}\,\mathrm{csch}\,r\,(\cosh r + r\,\mathrm{csch}\,r)$
for Conrey's optimal mollifier $P_r(x) = \sinh(rx) / \sinh r$ (Question 1, L950). -/
theorem CGen_optimalPMollifier {r : ℝ} (hr : r ≠ 0) :
    CGen (optimalPMollifier r) =
      (r / 2) * (Real.sinh r)⁻¹ * (Real.cosh r + r * (Real.sinh r)⁻¹) := by
  have hsinh : Real.sinh r ≠ 0 := Real.sinh_ne_zero.mpr hr
  rw [CGen_def]; simp_rw [deriv_optimalPMollifier]
  let F : ℝ → ℝ := fun x ↦ r ^ 2 * (Real.sinh (2 * r * x) / (4 * r) + x / 2) / Real.sinh r ^ 2
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt F ((r * Real.cosh (r * x) / Real.sinh r) ^ 2) x :=
    fun x _ ↦ by
      have h2 : HasDerivAt F
          (r ^ 2 * (Real.cosh (2 * r * x) * (2 * r) / (4 * r) + 1 / 2) / Real.sinh r ^ 2) x :=
        ((((hasDerivAt_sinh_mul (2 * r) x).div_const (4 * r)).add
          ((hasDerivAt_id x).div_const 2)).const_mul (r ^ 2)).div_const _
      convert h2 using 1
      have hcosh2 : Real.cosh (2 * r * x) = 2 * Real.cosh (r * x) ^ 2 - 1 := by
        rw [show 2 * r * x = 2 * (r * x) by ring, Real.cosh_two_mul, Real.sinh_sq]; ring
      rw [hcosh2]; field_simp [hr, hsinh]; ring
  have hint : IntervalIntegrable (fun x ↦ (r * Real.cosh (r * x) / Real.sinh r) ^ 2)
      MeasureTheory.volume 0 1 :=
    (((continuous_const.mul (Real.continuous_cosh.comp
      (continuous_const.mul continuous_id))).div_const _).pow 2).intervalIntegrable 0 1
  rw [integral_eq_sub_of_hasDerivAt hd hint]; dsimp only [F]
  rw [mul_one, mul_zero, Real.sinh_zero, Real.sinh_two_mul]
  simp only [zero_div, add_zero]; field_simp [hr, hsinh]; ring

end Papers.arxiv_2508_11108

end

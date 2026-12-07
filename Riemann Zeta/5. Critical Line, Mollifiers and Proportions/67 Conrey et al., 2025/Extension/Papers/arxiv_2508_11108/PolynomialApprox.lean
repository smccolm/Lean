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

public import Mathlib.Algebra.Polynomial.Basic
public import Papers.arxiv_2508_11108.Defs

import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Weierstrass `C¹`-Polynomial Approximation for Admissible Mollifier Weights

This module formalizes Section 2.1 (`\label{Q-funcopt}`, L288–292) of J. B. Conrey,
D. W. Farmer, C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`), showing that every
`AdmissibleQ` function `Q` on `[0, 1]` can be uniformly approximated in `C¹([0, 1])` by
polynomials `p` satisfying `AdmissibleQ p.eval` and `AdmissibleQDeriv p.eval`, proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2508.11108».exists_polynomial_admissibleQ_approx`: uniform `C¹([0, 1])`
  approximation of any `AdmissibleQ` function by polynomials preserving both `AdmissibleQ`
  and `AdmissibleQDeriv`.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - Section 2.1 (`\label{Q-funcopt}`, L288–292): `exists_polynomial_admissibleQ_approx`.

-/

public section

noncomputable section

open Set Real MeasureTheory intervalIntegral

namespace Papers.arxiv_2508_11108

/-! ### 1. Interval Calculus Helpers -/

private theorem hasDerivAt_of_contDiffOn_one {a b : ℝ} {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt f (deriv f t) t := by
  have hnhds : Icc a b ∈ nhds t := Icc_mem_nhds ht.1 ht.2
  have hdiff : DifferentiableAt ℝ f t :=
    (hf.differentiableOn one_ne_zero t (Ioo_subset_Icc_self ht)).differentiableAt hnhds
  exact hdiff.hasDerivAt

private theorem eqOn_Ioo_derivWithin_Icc {a b : ℝ} {f : ℝ → ℝ} :
    EqOn (deriv f) (derivWithin f (Icc a b)) (Ioo a b) := by
  intro t ht
  exact (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

private theorem continuousOn_derivWithin_Icc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ 1 f (Icc a b)) :
    ContinuousOn (derivWithin f (Icc a b)) (Icc a b) :=
  hf.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl

/-! ### 2. Polynomial Antiderivative Helpers -/

private def polyIntegral (r : Polynomial ℝ) : Polynomial ℝ :=
  ∑ i ∈ Finset.range (r.natDegree + 1),
    Polynomial.C (r.coeff i / (i + 1 : ℝ)) * Polynomial.X ^ (i + 1)

private theorem polyIntegral_eval_zero (r : Polynomial ℝ) : (polyIntegral r).eval 0 = 0 := by
  rw [polyIntegral, ← Polynomial.coe_evalRingHom, map_sum]; simp

private theorem polyIntegral_derivative (r : Polynomial ℝ) :
    (polyIntegral r).derivative = r := by
  rw [polyIntegral, map_sum]
  have hterm : ∀ i ∈ Finset.range (r.natDegree + 1),
      (Polynomial.C (r.coeff i / (i + 1 : ℝ)) * Polynomial.X ^ (i + 1)).derivative =
        Polynomial.monomial i (r.coeff i) := by
    intro i _
    rw [Polynomial.derivative_C_mul_X_pow]
    have hi : (i + 1 : ℝ) ≠ 0 := by positivity
    simp only [Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    rw [div_mul_cancel₀ _ hi]
    ext k
    by_cases h : k = i <;> simp [h, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]
  rw [Finset.sum_congr rfl hterm, ← r.as_sum_range]

/-! ### 3. Weierstrass `C¹`-Polynomial Approximation -/

/-- Weierstrass `C¹`-polynomial approximation (Section 2.1, L288–292): every `AdmissibleQ` function
`Q` is uniformly approximated in `C¹([0, 1])` by polynomials `p` satisfying `AdmissibleQ p.eval`
and `AdmissibleQDeriv p.eval`. -/
theorem exists_polynomial_admissibleQ_approx {Q : ℝ → ℝ} (hQ : AdmissibleQ Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Polynomial ℝ,
      AdmissibleQ p.eval ∧
      AdmissibleQDeriv p.eval ∧
      (∀ y ∈ Icc (0 : ℝ) 1, |p.eval y - Q y| < ε) ∧
      (∀ y ∈ Icc (0 : ℝ) 1, |deriv p.eval y - derivWithin Q (Icc 0 1) y| < ε) ∧
      (∀ y ∈ Ioo (0 : ℝ) 1, |deriv p.eval y - deriv Q y| < ε) := by
  let g : ℝ → ℝ := derivWithin Q (Icc 0 1)
  have hg_cont : ContinuousOn g (Icc 0 1) := continuousOn_derivWithin_Icc zero_lt_one hQ.1
  have hg_sym : ∀ y ∈ Icc (0 : ℝ) 1, g (1 - y) = g y := by
    intro y hy
    have hmaps : MapsTo (fun x : ℝ ↦ 1 - x) (Icc 0 1) (Icc 0 1) := fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have hdQ1 : HasDerivWithinAt Q (g y) (Icc 0 1) y :=
      (hQ.1.differentiableOn one_ne_zero y hy).hasDerivWithinAt
    have hdQ2 : HasDerivWithinAt Q (g (1 - y)) (Icc 0 1) (1 - y) :=
      (hQ.1.differentiableOn one_ne_zero (1 - y) (hmaps hy)).hasDerivWithinAt
    have hd_sub : HasDerivWithinAt (fun x : ℝ ↦ 1 - x) (-1) (Icc 0 1) y :=
      ((hasDerivAt_id y).const_sub (1 : ℝ)).hasDerivWithinAt
    have hd_sum : HasDerivWithinAt (fun x : ℝ ↦ Q x + Q (1 - x)) (g y + g (1 - y) * (-1))
        (Icc 0 1) y := hdQ1.add (HasDerivWithinAt.comp y hdQ2 hd_sub hmaps)
    have hd_zero : HasDerivWithinAt (fun x : ℝ ↦ Q x + Q (1 - x)) 0 (Icc 0 1) y :=
      (hasDerivWithinAt_const y (Icc 0 1) (1 : ℝ)).congr
        (fun x hx ↦ hQ.2.2 x hx) (hQ.2.2 y hy)
    have huniq := congrArg (fun f ↦ f 1) ((uniqueDiffOn_Icc zero_lt_one y hy).eq hd_sum hd_zero)
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, one_mul, mul_zero] at huniq
    linarith
  obtain ⟨q₀, hq₀_approx⟩ :=
    exists_polynomial_near_of_continuousOn (0 : ℝ) 1 g hg_cont (ε / 3) (by positivity)
  let q₁ : Polynomial ℝ :=
    Polynomial.C (1 / 2 : ℝ) * (q₀ + q₀.comp (Polynomial.C 1 - Polynomial.X))
  have hq₁_sym : ∀ y : ℝ, q₁.eval (1 - y) = q₁.eval y := fun y ↦ by
    simp only [q₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X, sub_sub_cancel]; ring
  have hq₁_approx : ∀ y ∈ Icc (0 : ℝ) 1, |q₁.eval y - g y| < ε / 3 := by
    intro y hy
    have hny : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have h1 := hq₀_approx y hy
    have h2 := hq₀_approx (1 - y) hny
    rw [hg_sym y hy] at h2
    have hev : q₁.eval y - g y = ((q₀.eval y - g y) + (q₀.eval (1 - y) - g y)) / 2 := by
      simp only [q₁, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add,
        Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X]; ring
    rw [hev, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htri := abs_add_le (q₀.eval y - g y) (q₀.eval (1 - y) - g y)
    linarith
  have hg_int : ∫ t in (0 : ℝ)..1, g t = -1 := by
    have hftc : ∫ t in (0 : ℝ)..1, g t = Q 1 - Q 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hQ.1.continuousOn
        (fun t ht ↦ ?_) (hg_cont.intervalIntegrable_of_Icc zero_le_one)
      have hd := hasDerivAt_of_contDiffOn_one hQ.1 ht
      rwa [eqOn_Ioo_derivWithin_Icc ht] at hd
    rw [hftc, hQ.eval_one, hQ.2.1]; ring
  let c : ℝ := -1 - ∫ t in (0 : ℝ)..1, q₁.eval t
  have hc_bound : |c| ≤ ε / 3 := by
    have hdiff : c = -(∫ t in (0 : ℝ)..1, (q₁.eval t - g t)) := by
      rw [intervalIntegral.integral_sub (q₁.continuous.intervalIntegrable 0 1)
        (hg_cont.intervalIntegrable_of_Icc zero_le_one), hg_int]
      dsimp only [c]; ring
    rw [hdiff, abs_neg]
    have hle := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun t : ℝ ↦ q₁.eval t - g t) zero_le_one
    have hconst : ∫ _ in (0 : ℝ)..1, (ε / 3 : ℝ) = ε / 3 := by simp
    have hmono : ∫ t in (0 : ℝ)..1, |q₁.eval t - g t| ≤ ∫ _ in (0 : ℝ)..1, (ε / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((q₁.continuous.intervalIntegrable 0 1).sub
          (hg_cont.intervalIntegrable_of_Icc zero_le_one)).abs
        intervalIntegrable_const fun t ht ↦ (hq₁_approx t ht).le
    linarith
  let r : Polynomial ℝ := q₁ + Polynomial.C c
  have hr_sym : ∀ y : ℝ, r.eval (1 - y) = r.eval y := fun y ↦ by
    simp only [r, Polynomial.eval_add, Polynomial.eval_C, hq₁_sym]
  have hr_int : ∫ t in (0 : ℝ)..1, r.eval t = -1 := by
    simp only [r, Polynomial.eval_add, Polynomial.eval_C]
    rw [intervalIntegral.integral_add (q₁.continuous.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const]
    simp only [smul_eq_mul, sub_zero, one_mul]; dsimp only [c]; ring
  have hr_approx : ∀ y ∈ Icc (0 : ℝ) 1, |r.eval y - g y| < 2 * ε / 3 := by
    intro y hy
    have hev : r.eval y - g y = (q₁.eval y - g y) + c := by
      simp only [r, Polynomial.eval_add, Polynomial.eval_C]; ring
    rw [hev]
    have htri := abs_add_le (q₁.eval y - g y) c
    linarith [hq₁_approx y hy]
  let p : Polynomial ℝ := Polynomial.C 1 + polyIntegral r
  have hp_der_eq : p.derivative = r := by simp [p, polyIntegral_derivative]
  have hp_deriv : ∀ y : ℝ, deriv p.eval y = r.eval y := fun y ↦ by
    have hd := p.hasDerivAt y; rw [hp_der_eq] at hd; exact hd.deriv
  have hp0 : p.eval 0 = 1 := by simp [p, polyIntegral_eval_zero]
  have hp_ftc : ∀ y : ℝ, p.eval y = 1 + ∫ t in (0 : ℝ)..y, r.eval t := by
    intro y
    have hftc : ∫ t in (0 : ℝ)..y, r.eval t = p.eval y - p.eval 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ p.eval t)
        (fun t _ ↦ ?_) (r.continuous.intervalIntegrable 0 y)
      have hd := p.hasDerivAt t; rwa [hp_der_eq] at hd
    linarith
  have hp_sym : ∀ y : ℝ, p.eval y + p.eval (1 - y) = 1 := by
    intro y
    have h1 := intervalIntegral.integral_comp_sub_left (f := fun t : ℝ ↦ r.eval t)
      (a := y) (b := 1) (d := 1)
    simp only [sub_self] at h1
    have hcongr : ∫ x in y..1, r.eval (1 - x) = ∫ x in y..1, r.eval x :=
      intervalIntegral.integral_congr fun x _ ↦ hr_sym x
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (r.continuous.intervalIntegrable 0 y) (r.continuous.intervalIntegrable y 1)
    rw [hp_ftc y, hp_ftc (1 - y), ← h1, hcongr]
    linarith
  have hp_c1 : ContDiffOn ℝ 1 p.eval (Icc 0 1) := by
    have hcd : ContDiff ℝ 1 (fun x : ℝ ↦ p.eval x) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨p.differentiable, ?_⟩
      have hfn : deriv (fun x : ℝ ↦ p.eval x) = fun x : ℝ ↦ r.eval x := funext hp_deriv
      rw [hfn]; exact r.continuous
    exact hcd.contDiffOn
  refine ⟨p, ⟨hp_c1, hp0, fun y _ ↦ hp_sym y⟩,
    ⟨hp_c1, hp0, fun y _ ↦ by rw [hp_deriv y, hp_deriv (1 - y), hr_sym y]⟩, ?_, ?_, ?_⟩
  · intro y hy
    have hQ_ftc : Q y - Q 0 = ∫ t in (0 : ℝ)..y, g t := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
        (hQ.1.continuousOn.mono (Icc_subset_Icc_right hy.2))
        (fun t ht ↦ ?_)
        ((hg_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)).symm
      have hd := hasDerivAt_of_contDiffOn_one hQ.1 ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩
      rwa [eqOn_Ioo_derivWithin_Icc ⟨ht.1, lt_of_lt_of_le ht.2 hy.2⟩] at hd
    have hdiff_eq : p.eval y - Q y = ∫ t in (0 : ℝ)..y, (r.eval t - g t) := by
      rw [hp_ftc y, intervalIntegral.integral_sub (r.continuous.intervalIntegrable 0 y)
        ((hg_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1),
        ← hQ_ftc, hQ.2.1]; ring
    rw [hdiff_eq]
    have habs := intervalIntegral.abs_integral_le_integral_abs
      (μ := volume) (f := fun t : ℝ ↦ r.eval t - g t) hy.1
    have hmono : ∫ t in (0 : ℝ)..y, |r.eval t - g t| ≤ ∫ _ in (0 : ℝ)..y, (2 * ε / 3 : ℝ) := by
      refine intervalIntegral.integral_mono_on hy.1
        ((r.continuous.intervalIntegrable 0 y).sub
          ((hg_cont.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)).abs
        intervalIntegrable_const fun t ht ↦ (hr_approx t ⟨ht.1, le_trans ht.2 hy.2⟩).le
    have hconst : ∫ _ in (0 : ℝ)..y, (2 * ε / 3 : ℝ) = (2 * ε / 3) * y := by simp; ring
    have hy_le : (2 * ε / 3) * y ≤ 2 * ε / 3 := mul_le_of_le_one_right (by positivity) hy.2
    linarith
  · intro y hy; rw [hp_deriv y]; linarith [hr_approx y hy]
  · intro y hy; rw [hp_deriv y, eqOn_Ioo_derivWithin_Icc hy]
    linarith [hr_approx y (Ioo_subset_Icc_self hy)]

end Papers.arxiv_2508_11108

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargavi Jonnadula, Jon Keating, Francesco
   Mezzadri, "On the moments of characteristic polynomials", arXiv:2106.11743,
   https://arxiv.org/abs/2106.11743, DOI: https://doi.org/10.1017/S0017089522000258. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre.Basic
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import PaperLib.Probability.RandomMatrix.GaussianBetaEnsemble
public import Papers.arxiv_2106_11743.Defs
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Gaussian and Laguerre Unitary Ensembles: Orthogonality and Partitions

This module establishes the scalar and multivariate orthogonality relations and exact partition
functions for the Gaussian (GUE) and Laguerre (LUE) unitary ensembles on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers, under standard Lean axioms.

## Main declarations

- **Gaussian Unitary Ensemble (Hermite)**: `gueWeight`, `gueNormSq`,
  `isMonicOrthogonalOn_gue`, `opePartition_gue`, `opeWeight_gue_eq_gbeWeight`,
  `opePartition_gue_eq_gbePartition`, `gbePartition_two_eq`, `opeEigenMeasure_gue_eq_gbeMeasure`,
  `integral_multivariateHermite_mul_opeEigenMeasure`,
  `integral_multivariateHermite_mul_gbeMeasure`.
- **Laguerre Unitary Ensemble (Laguerre)**: `lueWeight`, `lueNormSq`,
  `isMonicOrthogonalOn_lue`, `opePartition_lue`, `opePartition_lue_Ici`,
  `opeEigenMeasure_lue_Ici`, `integral_multivariateLaguerre_mul_opeEigenMeasure`.

## Source correspondence (`moments_v7.tex`)

- Section 2, eqs. (2.4)–(2.15): Gaussian and Laguerre weights, monic polynomials, one-variable
  orthogonality relations, exact partition functions, and multivariate orthogonality relations.
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory ProbabilityTheory
open scoped Polynomial Nat ENNReal

/-! ### Gaussian Unitary Ensemble (Hermite) -/

section GUE

/-- The GUE scalar weight $w^{(H)}(x) = \exp(-N x^2 / 2)$ on $\mathbb{R}$. -/
noncomputable def gueWeight (N x : ℝ) : ℝ :=
  Real.exp (-(N * x ^ 2 / 2))

theorem gueWeight_def (N : ℝ) :
    gueWeight N = fun x ↦ Real.exp (-(N * x ^ 2 / 2)) := by
  rfl

@[simp, grind =]
theorem gueWeight_apply (N x : ℝ) :
    gueWeight N x = Real.exp (-(N * x ^ 2 / 2)) := by
  rfl

theorem gueWeight_nonneg (N x : ℝ) : 0 ≤ gueWeight N x :=
  (Real.exp_pos _).le

/-- Squared $L^2(\mathbb{R}, e^{-N x^2 / 2}\,dx)$ norm of `Polynomial.monicScaledHermite N k`:
$h_k^{(H)} = \sqrt{2\pi} k! / N^{k + 1/2}$. -/
noncomputable def gueNormSq (N : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt (2 * Real.pi) * (k.factorial : ℝ) / N ^ ((k : ℝ) + 1 / 2)

theorem gueNormSq_def (N : ℝ) (k : ℕ) :
    gueNormSq N k = Real.sqrt (2 * Real.pi) * (k.factorial : ℝ) / N ^ ((k : ℝ) + 1 / 2) := by
  rfl

theorem gueNormSq_pos {N : ℝ} (hN : 0 < N) (k : ℕ) : 0 < gueNormSq N k := by
  rw [gueNormSq_def]
  positivity

private lemma integrable_eval_mul_gueWeight {N : ℝ} (hN : 0 < N) (Q : ℝ[X]) :
    Integrable (fun x : ℝ ↦ Q.eval x * gueWeight N x) := by
  let w0 : NNReal := ⟨N⁻¹, (inv_pos.mpr hN).le⟩
  have hw0 : w0 ≠ 0 := by
    intro h
    have h0 : (w0 : ℝ) = 0 := congrArg NNReal.toReal h
    exact (inv_pos.mpr hN).ne' h0
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 Q hw0
  refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  have hw_eq : (w0 : ℝ) = N⁻¹ := rfl
  simp only [sub_zero, gueWeight_apply, hw_eq]
  congr 2
  field_simp [hN.ne']

/-- Monic orthogonality of `Polynomial.monicScaledHermite N` on `Set.univ` with weight `gueWeight N`
for `0 < N`. -/
theorem isMonicOrthogonalOn_gue {N : ℝ} (hN : 0 < N) :
    Polynomial.IsMonicOrthogonalOn Set.univ (gueWeight N)
      (Polynomial.monicScaledHermite N) (gueNormSq N) where
  monic k := Polynomial.monic_monicScaledHermite N k
  natDegree k := Polynomial.natDegree_monicScaledHermite N k
  integrable m n := by
    rw [integrableOn_univ]
    have h := integrable_eval_mul_gueWeight hN
      (Polynomial.monicScaledHermite N m * Polynomial.monicScaledHermite N n)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Polynomial.eval_mul]
  integrable_mul_x m n := by
    rw [integrableOn_univ]
    have h := integrable_eval_mul_gueWeight hN
      (Polynomial.X * Polynomial.monicScaledHermite N m * Polynomial.monicScaledHermite N n)
    refine h.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Polynomial.eval_mul, mul_assoc]
  normSq_pos k := gueNormSq_pos hN k
  ortho m n := by
    rw [Measure.restrict_univ]
    have hrew :
        (fun x : ℝ ↦ (Polynomial.monicScaledHermite N m).eval x *
          (Polynomial.monicScaledHermite N n).eval x * gueWeight N x) =
        fun x : ℝ ↦
          N ^ (-((m : ℝ) + (n : ℝ)) / 2) *
            ((Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite m) *
              Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite n)) *
              Real.exp (-((Real.sqrt N * x) ^ 2 / 2))) := by
      ext x
      rw [Polynomial.eval_monicScaledHermite_eq_aeval_hermite hN m x,
        Polynomial.eval_monicScaledHermite_eq_aeval_hermite hN n x, gueWeight_apply]
      have hsq : (Real.sqrt N * x) ^ 2 / 2 = N * x ^ 2 / 2 := by
        rw [mul_pow, Real.sq_sqrt hN.le]
      have hpow : N ^ (-(m : ℝ) / 2) * N ^ (-(n : ℝ) / 2) =
          N ^ (-((m : ℝ) + (n : ℝ)) / 2) := by
        rw [← Real.rpow_add hN]
        congr 1
        ring
      rw [hsq]
      calc (N ^ (-(m : ℝ) / 2) * Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite m)) *
            (N ^ (-(n : ℝ) / 2) * Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite n)) *
            Real.exp (-(N * x ^ 2 / 2))
          = (N ^ (-(m : ℝ) / 2) * N ^ (-(n : ℝ) / 2)) *
              ((Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite m) *
                Polynomial.aeval (Real.sqrt N * x) (Polynomial.hermite n)) *
                Real.exp (-(N * x ^ 2 / 2))) := by ring
        _ = _ := by rw [hpow]
    have hsub := Measure.integral_comp_mul_left
      (fun u : ℝ ↦
        Polynomial.aeval u (Polynomial.hermite m) *
          Polynomial.aeval u (Polynomial.hermite n) * Real.exp (-(u ^ 2 / 2)))
      (Real.sqrt N)
    rw [hrew, integral_const_mul, hsub, TauCeti.integral_hermite_mul_hermite_mul_gaussian m n]
    have hsqrt_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
    rw [abs_of_pos (inv_pos.mpr hsqrt_pos), smul_eq_mul]
    split_ifs with hmn
    · subst hmn
      rw [gueNormSq_def]
      have hinv : (Real.sqrt N)⁻¹ = N ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hN.le]
      have hpow : N ^ (-((m : ℝ) + (m : ℝ)) / 2) * N ^ (-(1 / 2 : ℝ)) =
          (N ^ ((m : ℝ) + 1 / 2))⁻¹ := by
        rw [← Real.rpow_add hN, ← Real.rpow_neg hN.le]
        congr 1
        ring
      rw [hinv, ← mul_assoc, hpow]
      ring
    · simp

private lemma sum_range_add_half (n : ℕ) :
    ∑ j ∈ Finset.range n, ((j : ℝ) + 1 / 2) = (n : ℝ) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

private lemma factorial_mul_prod_factorial (n : ℕ) :
    (n.factorial : ℝ) * ∏ j ∈ Finset.range n, (j.factorial : ℝ) =
      ∏ j ∈ Finset.range n, ((j + 1).factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    ring

/-- Exact GUE partition function (eq. (2.11)):
$\mathscr{Z}_n^{(H)}(N) = \frac{(2\pi)^{n/2}}{N^{n^2/2}} \prod_{j=1}^n j!$. -/
theorem opePartition_gue {N : ℝ} (hN : 0 < N) (n : ℕ) :
    opePartition Set.univ (gueWeight N) n =
      (2 * Real.pi) ^ ((n : ℝ) / 2) / N ^ ((n : ℝ) ^ 2 / 2) *
        ∏ j ∈ Finset.range n, ((j + 1).factorial : ℝ) := by
  rw [opePartition_eq_factorial_mul_prod (isMonicOrthogonalOn_gue hN) n]
  simp_rw [gueNormSq_def, Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range]
  have hsqrt : (Real.sqrt (2 * Real.pi)) ^ n = (2 * Real.pi) ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hpow : (∏ j ∈ Finset.range n, N ^ ((j : ℝ) + 1 / 2)) = N ^ ((n : ℝ) ^ 2 / 2) := by
    rw [← Real.rpow_sum_of_pos hN, sum_range_add_half]
  rw [hsqrt, hpow, ← factorial_mul_prod_factorial n]
  ring

/-- Equality between the GUE orthogonal-polynomial ensemble weight and `gbeWeight N 2`. -/
theorem opeWeight_gue_eq_gbeWeight (N : ℕ) (x : Fin N → ℝ) :
    opeWeight (gueWeight N) N x = gbeWeight N 2 x := by
  rw [opeWeight_apply, gbeWeight_def, vandermondeProd_def]
  simp only [gueWeight_apply, Real.rpow_two, sq_abs]
  have hpow : (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j)) ^ 2 =
      ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    simp_rw [Finset.prod_pow]
  have hexp : (∏ j : Fin N, Real.exp (-((N : ℝ) * x j ^ 2 / 2))) =
      Real.exp (-(((N : ℝ) * 2 / 4) * ∑ k : Fin N, x k ^ 2)) := by
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum]
    ring
  rw [hpow, hexp, mul_comm]

/-- Equality between the GUE partition function `opePartition` and `gbePartition N 2`. -/
theorem opePartition_gue_eq_gbePartition (N : ℕ) :
    opePartition Set.univ (gueWeight N) N = gbePartition N 2 := by
  rw [opePartition_def, gbePartition_def, Set.pi_univ, Measure.restrict_univ]
  exact integral_congr_ae (Filter.Eventually.of_forall (opeWeight_gue_eq_gbeWeight N))

/-- Closed-form evaluation of `ProbabilityTheory.gbePartition N 2` for `1 ≤ N`. -/
theorem gbePartition_two_eq {N : ℕ} (hN : 1 ≤ N) :
    gbePartition N 2 =
      (2 * Real.pi) ^ ((N : ℝ) / 2) / (N : ℝ) ^ ((N : ℝ) ^ 2 / 2) *
        ∏ j ∈ Finset.range N, ((j + 1).factorial : ℝ) := by
  rw [← opePartition_gue_eq_gbePartition, opePartition_gue (Nat.cast_pos.mpr hN) N]

/-- Equality of probability measures `opeEigenMeasure Set.univ (gueWeight N) N = gbeMeasure N 2`.
-/
theorem opeEigenMeasure_gue_eq_gbeMeasure (N : ℕ) :
    opeEigenMeasure Set.univ (gueWeight N) N = gbeMeasure N 2 := by
  rw [opeEigenMeasure_def, gbeMeasure_def]
  have hpi : (Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict Set.univ) =
      (volume : Measure (Fin N → ℝ)) := by
    simp [Measure.restrict_univ]
    rfl
  rw [hpi]
  congr 1
  ext x
  rw [gbeDensity_def, opePartition_gue_eq_gbePartition, opeWeight_gue_eq_gbeWeight]

/-- Exact multivariate Hermite orthogonality under `opeEigenMeasure Set.univ (gueWeight N) n`
(eq. (2.14)). -/
theorem integral_multivariateHermite_mul_opeEigenMeasure {N : ℝ} (hN : 0 < N) {n : ℕ}
    {μ ν : YoungDiagram} [Decidable (μ = ν)] (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateHermite N n μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateHermite N n ν)
        ∂(opeEigenMeasure Set.univ (gueWeight N) n) =
      if μ = ν then N ^ (-(μ.card : ℤ)) * (μ.shiftedContentProd n : ℝ) else 0 := by
  have hO := isMonicOrthogonalOn_gue hN
  rw [MvPolynomial.multivariateHermite_def, MvPolynomial.multivariateHermite_def,
    integral_multivariateMonicPoly_mul_opeEigenMeasure MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg N x) hO hμ hν]
  split_ifs with hμν
  · subst hμν
    simp_rw [gueNormSq_def]
    have hfac_ne : (∏ j : Fin n, ((μ.betaNumber n j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hbot_ne : (∏ j : Fin n, ((n - 1 - j.1).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hterm :
        (∏ j : Fin n,
          (Real.sqrt (2 * Real.pi) * ((μ.betaNumber n j).factorial : ℝ) /
              N ^ ((μ.betaNumber n j : ℝ) + 1 / 2)) /
            (Real.sqrt (2 * Real.pi) * ((n - 1 - j.1).factorial : ℝ) /
              N ^ (((n - 1 - j.1 : ℕ) : ℝ) + 1 / 2))) =
        (∏ j : Fin n, (((μ.betaNumber n j).factorial : ℝ) / ((n - 1 - j.1).factorial : ℝ))) *
          ∏ j : Fin n, N ^ (-((μ.rowLen j : ℕ) : ℝ)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hpow1 : N ^ ((μ.betaNumber n j : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      have hpow2 : N ^ (((n - 1 - j.1 : ℕ) : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos hN _).ne'
      have hbeta : (μ.betaNumber n j : ℝ) = (μ.rowLen j : ℝ) + ((n - 1 - j.1 : ℕ) : ℝ) := by
        rw [YoungDiagram.betaNumber_def]
        push_cast
        ring
      have hdiv : N ^ (((n - 1 - j.1 : ℕ) : ℝ) + 1 / 2) / N ^ ((μ.betaNumber n j : ℝ) + 1 / 2) =
          N ^ (-((μ.rowLen j : ℕ) : ℝ)) := by
        rw [← Real.rpow_sub hN, hbeta]
        congr 1
        ring
      rw [← hdiv]
      field_simp [hsqrt_ne, hpow1, hpow2]
    have hshift :
        (∏ j : Fin n, (((μ.betaNumber n j).factorial : ℝ) / ((n - 1 - j.1).factorial : ℝ))) =
          (μ.shiftedContentProd n : ℝ) := by
      have hc := congrArg (Rat.cast : ℚ → ℝ) (YoungDiagram.cast_shiftedContentProd_eq_prod_fin hμ)
      push_cast at hc
      rw [hc]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      rw [YoungDiagram.betaNumber_def,
        show μ.rowLen j + (n - 1 - j.1) = μ.rowLen j + n - 1 - j.1 by omega]
    have hNpow :
        (∏ j : Fin n, N ^ (-((μ.rowLen j : ℕ) : ℝ))) = N ^ (-(μ.card : ℤ)) := by
      rw [← Real.rpow_sum_of_pos hN, ← Real.rpow_intCast]
      congr 1
      have hsum : ∑ j : Fin n, -((μ.rowLen j : ℕ) : ℝ) = -(μ.card : ℝ) := by
        rw [Finset.sum_neg_distrib]
        congr 1
        rw [YoungDiagram.card_eq_sum_range_rowLen μ hμ, Nat.cast_sum,
          Fin.sum_univ_eq_sum_range (fun j ↦ (μ.rowLen j : ℝ)) n]
      rw [hsum]
      push_cast
      rfl
    rw [hterm, hshift, hNpow, mul_comm]
  · rfl

/-- Exact multivariate Hermite orthogonality under `ProbabilityTheory.gbeMeasure n 2`. -/
theorem integral_multivariateHermite_mul_gbeMeasure (n : ℕ) (hn : 1 ≤ n)
    {μ ν : YoungDiagram} [Decidable (μ = ν)] (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateHermite (n : ℝ) n μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateHermite (n : ℝ) n ν)
        ∂(gbeMeasure n 2) =
      if μ = ν then (n : ℝ) ^ (-(μ.card : ℤ)) * (μ.shiftedContentProd n : ℝ) else 0 := by
  rw [← opeEigenMeasure_gue_eq_gbeMeasure n]
  exact integral_multivariateHermite_mul_opeEigenMeasure (Nat.cast_pos.mpr hn) hμ hν

end GUE

/-! ### Laguerre Unitary Ensemble (Laguerre) -/

section LUE

/-- The LUE scalar weight $w^{(L)}(x) = x^\gamma \exp(-2 N x)$ on $(0, \infty)$ ($\gamma > -1$). -/
noncomputable def lueWeight (N γ x : ℝ) : ℝ :=
  x ^ γ * Real.exp (-2 * N * x)

theorem lueWeight_def (N γ : ℝ) :
    lueWeight N γ = fun x ↦ x ^ γ * Real.exp (-2 * N * x) := by
  rfl

@[simp, grind =]
theorem lueWeight_apply (N γ x : ℝ) :
    lueWeight N γ x = x ^ γ * Real.exp (-2 * N * x) := by
  rfl

theorem lueWeight_nonneg {N γ x : ℝ} (hx : 0 ≤ x) : 0 ≤ lueWeight N γ x :=
  mul_nonneg (Real.rpow_nonneg hx γ) (Real.exp_nonneg _)

/-- Squared $L^2((0, \infty), x^\gamma e^{-2Nx}\,dx)$ norm of
`Polynomial.monicScaledLaguerre N γ k`:
$h_k^{(L)} = k! \, \Gamma(k + \gamma + 1) / (2N)^{2k + \gamma + 1}$. -/
noncomputable def lueNormSq (N γ : ℝ) (k : ℕ) : ℝ :=
  (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + γ + 1) / (2 * N) ^ ((2 : ℝ) * k + γ + 1)

theorem lueNormSq_def (N γ : ℝ) (k : ℕ) :
    lueNormSq N γ k =
      (k.factorial : ℝ) * Real.Gamma ((k : ℝ) + γ + 1) / (2 * N) ^ ((2 : ℝ) * k + γ + 1) := by
  rfl

theorem lueNormSq_pos {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) (k : ℕ) : 0 < lueNormSq N γ k := by
  rw [lueNormSq_def]
  have hk : (0 : ℝ) < (k : ℝ) + γ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos k)) (Real.Gamma_pos_of_pos hk))
    (Real.rpow_pos_of_pos (by positivity) _)

private lemma integral_Ioi_comp_mul_left_pos {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), g (c * x)) = c⁻¹ * ∫ u in Set.Ioi (0 : ℝ), g u := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  have hcomp :
      (fun x : ℝ ↦ (Set.Ioi (0 : ℝ)).indicator (fun y ↦ g (c * y)) x) =
        fun x : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator g) (c * x) := by
    ext x
    by_cases hx : 0 < x
    · have hcx : 0 < c * x := mul_pos hc hx
      simp [hx, hcx]
    · have hcx : ¬ 0 < c * x := fun h ↦ hx (pos_of_mul_pos_right h hc.le)
      simp [hx, hcx]
  rw [hcomp, Measure.integral_comp_mul_left ((Set.Ioi (0 : ℝ)).indicator g) c,
    abs_of_pos (inv_pos.mpr hc), smul_eq_mul]

private lemma integrableOn_Ioi_comp_mul_left_iff {c : ℝ} (hc : 0 < c) (g : ℝ → ℝ) :
    IntegrableOn (fun x : ℝ ↦ g (c * x)) (Set.Ioi 0) ↔ IntegrableOn g (Set.Ioi 0) := by
  rw [← integrable_indicator_iff (f := fun x : ℝ ↦ g (c * x)) (measurableSet_Ioi (a := (0 : ℝ))),
    ← integrable_indicator_iff (f := g) (measurableSet_Ioi (a := (0 : ℝ)))]
  have hcomp :
      (Set.Ioi (0 : ℝ)).indicator (fun y ↦ g (c * y)) =
        fun x : ℝ ↦ ((Set.Ioi (0 : ℝ)).indicator g) (c * x) := by
    ext x
    by_cases hx : 0 < x
    · have hcx : 0 < c * x := mul_pos hc hx
      simp [hx, hcx]
    · have hcx : ¬ 0 < c * x := fun h ↦ hx (pos_of_mul_pos_right h hc.le)
      simp [hx, hcx]
  rw [hcomp]
  exact integrable_comp_mul_left_iff ((Set.Ioi (0 : ℝ)).indicator g) hc.ne'

/-- Monic orthogonality of `Polynomial.monicScaledLaguerre N γ` on `Set.Ioi 0` with weight
`lueWeight N γ` for `0 < N` and `-1 < γ`. -/
theorem isMonicOrthogonalOn_lue {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) :
    Polynomial.IsMonicOrthogonalOn (Set.Ioi 0) (lueWeight N γ)
      (Polynomial.monicScaledLaguerre N γ) (lueNormSq N γ) where
  monic k := Polynomial.monic_monicScaledLaguerre hN.ne' γ k
  natDegree k := Polynomial.natDegree_monicScaledLaguerre hN.ne' γ k
  integrable m n := by
    have h2N : 0 < 2 * N := by positivity
    let P := Polynomial.genLaguerre ℝ γ m * Polynomial.genLaguerre ℝ γ n
    let Cmn : ℝ := ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m) *
      ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ)
    have hint : IntegrableOn (fun u : ℝ ↦ Cmn * (P.eval u * (u ^ γ * Real.exp (-u))))
        (Set.Ioi 0) :=
      (Polynomial.integrableOn_poly_mul_laguerreWeight hγ P).const_mul Cmn
    rw [← integrableOn_Ioi_comp_mul_left_iff h2N] at hint
    refine hint.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.monicScaledLaguerre_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, lueWeight_apply, P, Cmn]
    have hpow : (2 * N) ^ (-γ) * (2 * N * x) ^ γ = x ^ γ := by
      rw [Real.mul_rpow h2N.le hx.le, ← mul_assoc, ← Real.rpow_add h2N, neg_add_cancel,
        Real.rpow_zero, one_mul]
    have hexp : Real.exp (-(2 * N * x)) = Real.exp (-2 * N * x) := by ring_nf
    calc ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ)) *
          ((Polynomial.genLaguerre ℝ γ m).eval (2 * N * x) *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x) *
            ((2 * N * x) ^ γ * Real.exp (-(2 * N * x))))
        = ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
            (Polynomial.genLaguerre ℝ γ m).eval (2 * N * x)) *
          ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n *
            (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x)) *
          (((2 * N) ^ (-γ) * (2 * N * x) ^ γ) * Real.exp (-(2 * N * x))) := by ring
      _ = _ := by rw [hpow, hexp]
  integrable_mul_x m n := by
    have h2N : 0 < 2 * N := by positivity
    let P := Polynomial.X * Polynomial.genLaguerre ℝ γ m * Polynomial.genLaguerre ℝ γ n
    let Cmn : ℝ := ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m) *
      ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ - 1)
    have hint : IntegrableOn (fun u : ℝ ↦ Cmn * (P.eval u * (u ^ γ * Real.exp (-u))))
        (Set.Ioi 0) :=
      (Polynomial.integrableOn_poly_mul_laguerreWeight hγ P).const_mul Cmn
    rw [← integrableOn_Ioi_comp_mul_left_iff h2N] at hint
    refine hint.congr_fun (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
    simp only [Polynomial.monicScaledLaguerre_def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_X, lueWeight_apply, P, Cmn]
    have hpow : (2 * N) ^ (-γ - 1) * (2 * N * x) * (2 * N * x) ^ γ = x * x ^ γ := by
      have hr : (2 * N) ^ (-γ - 1) * (2 * N) * (2 * N) ^ γ = 1 := by
        calc (2 * N) ^ (-γ - 1) * (2 * N) * (2 * N) ^ γ
            = (2 * N) ^ (-γ - 1) * (2 * N) ^ (1 : ℝ) * (2 * N) ^ γ := by rw [Real.rpow_one]
          _ = (2 * N) ^ ((-γ - 1) + 1 + γ) := by rw [← Real.rpow_add h2N, ← Real.rpow_add h2N]
          _ = 1 := by simp
      calc (2 * N) ^ (-γ - 1) * (2 * N * x) * (2 * N * x) ^ γ
          = (2 * N) ^ (-γ - 1) * (2 * N * x) * ((2 * N) ^ γ * x ^ γ) := by
              rw [Real.mul_rpow h2N.le hx.le]
        _ = ((2 * N) ^ (-γ - 1) * (2 * N) * (2 * N) ^ γ) * (x * x ^ γ) := by ring
        _ = x * x ^ γ := by rw [hr, one_mul]
    have hexp : Real.exp (-(2 * N * x)) = Real.exp (-2 * N * x) := by ring_nf
    calc ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ - 1)) *
          ((2 * N * x * (Polynomial.genLaguerre ℝ γ m).eval (2 * N * x) *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x)) *
            ((2 * N * x) ^ γ * Real.exp (-(2 * N * x))))
        = (2 * N * x * ((2 * N) ^ (-γ - 1) * (2 * N * x) ^ γ)) *
            (((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
              (Polynomial.genLaguerre ℝ γ m).eval (2 * N * x)) *
             ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x)) *
             Real.exp (-(2 * N * x))) := by ring
      _ = ((2 * N) ^ (-γ - 1) * (2 * N * x) * (2 * N * x) ^ γ) *
            (((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
              (Polynomial.genLaguerre ℝ γ m).eval (2 * N * x)) *
             ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x)) *
             Real.exp (-(2 * N * x))) := by ring
      _ = _ := by rw [hpow, hexp]; ring
  normSq_pos k := lueNormSq_pos hN hγ k
  ortho m n := by
    have h2N : 0 < 2 * N := by positivity
    let Cmn : ℝ := ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m) *
      ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ)
    have hcongr :
        ∫ x in Set.Ioi (0 : ℝ),
            (Polynomial.monicScaledLaguerre N γ m).eval x *
              (Polynomial.monicScaledLaguerre N γ n).eval x * lueWeight N γ x =
          ∫ x in Set.Ioi (0 : ℝ),
            Cmn * ((Polynomial.genLaguerre ℝ γ m).eval (2 * N * x) *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x) *
              ((2 * N * x) ^ γ * Real.exp (-(2 * N * x)))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      simp only [Polynomial.monicScaledLaguerre_def, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_comp, Polynomial.eval_X, lueWeight_apply, Cmn]
      have hpow : (2 * N) ^ (-γ) * (2 * N * x) ^ γ = x ^ γ := by
        rw [Real.mul_rpow h2N.le hx.le, ← mul_assoc, ← Real.rpow_add h2N, neg_add_cancel,
          Real.rpow_zero, one_mul]
      have hexp : Real.exp (-(2 * N * x)) = Real.exp (-2 * N * x) := by ring_nf
      calc ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
              (Polynomial.genLaguerre ℝ γ m).eval (2 * N * x)) *
            ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n *
              (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x)) *
            (x ^ γ * Real.exp (-2 * N * x))
          = ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
              ((-1 : ℝ) ^ n * (n.factorial : ℝ) / (2 * N) ^ n) * (2 * N) ^ (-γ)) *
            ((Polynomial.genLaguerre ℝ γ m).eval (2 * N * x) *
                (Polynomial.genLaguerre ℝ γ n).eval (2 * N * x) *
              (((2 * N) ^ (-γ))⁻¹ * x ^ γ * Real.exp (-(2 * N * x)))) := by
            rw [← hexp]
            have hne : (2 * N) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos h2N _).ne'
            field_simp [hne]
        _ = _ := by
            have hinv : ((2 * N) ^ (-γ))⁻¹ * x ^ γ = (2 * N * x) ^ γ := by
              rw [← hpow]
              have hne : (2 * N) ^ (-γ) ≠ 0 := (Real.rpow_pos_of_pos h2N _).ne'
              field_simp [hne]
            rw [hinv]
    rw [hcongr, integral_const_mul,
      integral_Ioi_comp_mul_left_pos h2N (fun u : ℝ ↦
        (Polynomial.genLaguerre ℝ γ m).eval u * (Polynomial.genLaguerre ℝ γ n).eval u *
          (u ^ γ * Real.exp (-u))),
      Polynomial.integral_genLaguerre_mul hγ m n]
    split_ifs with hmn
    · subst hmn
      rw [lueNormSq_def]
      have hsq : (-1 : ℝ) ^ m * (-1 : ℝ) ^ m = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      have hrpow : (2 * N) ^ (-γ) * (2 * N)⁻¹ * ((2 * N) ^ m)⁻¹ * ((2 * N) ^ m)⁻¹ =
          ((2 * N) ^ ((2 : ℝ) * m + γ + 1))⁻¹ := by
        rw [← Real.rpow_natCast (2 * N) m, ← Real.rpow_neg h2N.le, ← Real.rpow_neg_one,
          ← Real.rpow_add h2N, ← Real.rpow_add h2N, ← Real.rpow_add h2N, ← Real.rpow_neg h2N.le]
        congr 1
        ring
      have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      dsimp only [Cmn]
      calc ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m *
              ((-1 : ℝ) ^ m * (m.factorial : ℝ) / (2 * N) ^ m) * (2 * N) ^ (-γ)) *
            ((2 * N)⁻¹ * (Real.Gamma (γ + ↑m + 1) / (m.factorial : ℝ)))
          = ((-1 : ℝ) ^ m * (-1 : ℝ) ^ m) *
              ((m.factorial : ℝ) * (m.factorial : ℝ) / (m.factorial : ℝ)) *
              Real.Gamma ((m : ℝ) + γ + 1) *
              ((2 * N) ^ (-γ) * (2 * N)⁻¹ * ((2 * N) ^ m)⁻¹ * ((2 * N) ^ m)⁻¹) := by
            rw [add_comm γ (m : ℝ)]
            ring
        _ = (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + γ + 1) *
              ((2 * N) ^ ((2 : ℝ) * m + γ + 1))⁻¹ := by
            rw [hsq, one_mul, mul_div_cancel_right₀ _ hmf, hrpow]
        _ = (m.factorial : ℝ) * Real.Gamma ((m : ℝ) + γ + 1) /
              (2 * N) ^ ((2 : ℝ) * m + γ + 1) := by rw [div_eq_mul_inv]
    · simp

private lemma sum_range_two_mul_add (γ : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, ((2 : ℝ) * j + γ + 1) = (n : ℝ) * ((n : ℝ) + γ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Exact LUE partition function (eq. (2.12)):
$\mathscr{Z}_n^{(L)}(N, \gamma) = \frac{n!}{(2N)^{n(n + \gamma)}} G_0(n, \gamma) G_0(n, 0)$. -/
theorem opePartition_lue {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) (n : ℕ) :
    opePartition (Set.Ioi 0) (lueWeight N γ) n =
      (n.factorial : ℝ) / (2 * N) ^ ((n : ℝ) * ((n : ℝ) + γ)) *
        ((⊥ : YoungDiagram).shiftedGammaProd n γ * (⊥ : YoungDiagram).shiftedGammaProd n 0) := by
  rw [opePartition_eq_factorial_mul_prod (isMonicOrthogonalOn_lue hN hγ) n]
  simp_rw [lueNormSq_def, Finset.prod_div_distrib, Finset.prod_mul_distrib]
  have h2N : 0 < 2 * N := by positivity
  have hpow : (∏ j ∈ Finset.range n, (2 * N) ^ ((2 : ℝ) * j + γ + 1)) =
      (2 * N) ^ ((n : ℝ) * ((n : ℝ) + γ)) := by
    rw [← Real.rpow_sum_of_pos h2N, sum_range_two_mul_add]
  have hGγ : (⊥ : YoungDiagram).shiftedGammaProd n γ =
      ∏ j ∈ Finset.range n, Real.Gamma ((j : ℝ) + γ + 1) := by
    rw [YoungDiagram.shiftedGammaProd_def, ← Finset.prod_range_reflect (fun j ↦
        Real.Gamma ((j : ℝ) + γ + 1)) n, ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have h1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    have h2 : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
    simp only [YoungDiagram.rowLen_bot, Nat.cast_zero, zero_add]
    rw [Nat.cast_sub h2, Nat.cast_sub h1]
    push_cast
    ring_nf
  have hG0 : (⊥ : YoungDiagram).shiftedGammaProd n 0 =
      ∏ j ∈ Finset.range n, (j.factorial : ℝ) := by
    rw [YoungDiagram.shiftedGammaProd_zero,
      ← Finset.prod_range_reflect (fun j ↦ (j.factorial : ℝ)) n,
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp
  rw [hpow, hGγ, hG0]
  ring

/-- Equality between LUE partition functions on `[0, ∞)` and `(0, ∞)`. -/
theorem opePartition_lue_Ici (N γ : ℝ) (n : ℕ) :
    opePartition (Set.Ici 0) (lueWeight N γ) n = opePartition (Set.Ioi 0) (lueWeight N γ) n := by
  rw [opePartition_def, opePartition_def]
  change ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ici (0 : ℝ)), opeWeight (lueWeight N γ) n x
      ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ)) =
    ∫ x in Set.univ.pi (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)), opeWeight (lueWeight N γ) n x
      ∂(Measure.pi fun _ : Fin n ↦ (volume : Measure ℝ))
  rw [Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  have hres : (volume : Measure ℝ).restrict (Set.Ici 0) =
      (volume : Measure ℝ).restrict (Set.Ioi 0) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  simp_rw [hres]

/-- Equality between LUE eigenvalue measures on `[0, ∞)` and `(0, ∞)`. -/
theorem opeEigenMeasure_lue_Ici (N γ : ℝ) (n : ℕ) :
    opeEigenMeasure (Set.Ici 0) (lueWeight N γ) n =
      opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n := by
  rw [opeEigenMeasure_def, opeEigenMeasure_def, opePartition_lue_Ici]
  have hres : (volume : Measure ℝ).restrict (Set.Ici 0) =
      (volume : Measure ℝ).restrict (Set.Ioi 0) :=
    Measure.restrict_congr_set Ioi_ae_eq_Ici.symm
  simp_rw [hres]

/-- Exact multivariate Laguerre orthogonality under
`opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n` (eq. (2.15)). -/
theorem integral_multivariateLaguerre_mul_opeEigenMeasure {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    {n : ℕ} {μ ν : YoungDiagram} [Decidable (μ = ν)]
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n ν)
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      if μ = ν then
        (2 * N) ^ (-(2 * (μ.card : ℤ))) *
          (μ.shiftedGammaProd n γ / (⊥ : YoungDiagram).shiftedGammaProd n γ) *
          (μ.shiftedContentProd n : ℝ)
      else 0 := by
  have hO := isMonicOrthogonalOn_lue hN hγ
  rw [MvPolynomial.multivariateLaguerre_def, MvPolynomial.multivariateLaguerre_def,
    integral_multivariateMonicPoly_mul_opeEigenMeasure measurableSet_Ioi
      (fun _ hx ↦ lueWeight_nonneg hx.le) hO hμ hν]
  split_ifs with hμν
  · subst hμν
    simp_rw [lueNormSq_def]
    have h2N : 0 < 2 * N := by positivity
    have hpow_ne : ∀ k : ℕ, (2 * N) ^ ((2 : ℝ) * k + γ + 1) ≠ 0 := fun k ↦
      (Real.rpow_pos_of_pos h2N _).ne'
    have hgam_ne : ∀ k : ℕ, Real.Gamma ((k : ℝ) + γ + 1) ≠ 0 := fun k ↦
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
    have hterm :
        (∏ j : Fin n,
          (((μ.betaNumber n j).factorial : ℝ) *
              Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1) /
              (2 * N) ^ ((2 : ℝ) * (μ.betaNumber n j : ℝ) + γ + 1)) /
            (((n - 1 - j.1).factorial : ℝ) * Real.Gamma (((n - 1 - j.1 : ℕ) : ℝ) + γ + 1) /
              (2 * N) ^ ((2 : ℝ) * ((n - 1 - j.1 : ℕ) : ℝ) + γ + 1))) =
        (∏ j : Fin n, (2 * N) ^ (-((2 : ℝ) * (μ.rowLen j : ℕ)))) *
          ((∏ j : Fin n, Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1)) /
            (∏ j : Fin n, Real.Gamma (((n - 1 - j.1 : ℕ) : ℝ) + γ + 1))) *
          (∏ j : Fin n,
            (((μ.betaNumber n j).factorial : ℝ) / ((n - 1 - j.1).factorial : ℝ))) := by
      symm
      simp_rw [← Finset.prod_div_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hbeta : (μ.betaNumber n j : ℝ) = (μ.rowLen j : ℝ) + ((n - 1 - j.1 : ℕ) : ℝ) := by
        rw [YoungDiagram.betaNumber_def]
        push_cast
        ring
      have hdiv : (2 * N) ^ ((2 : ℝ) * ((n - 1 - j.1 : ℕ) : ℝ) + γ + 1) /
            (2 * N) ^ ((2 : ℝ) * (μ.betaNumber n j : ℝ) + γ + 1) =
          (2 * N) ^ (-((2 : ℝ) * (μ.rowLen j : ℕ))) := by
        rw [← Real.rpow_sub h2N, hbeta]
        congr 1
        ring
      rw [← hdiv]
      field_simp [hpow_ne, hgam_ne]
    have h2Npow :
        (∏ j : Fin n, (2 * N) ^ (-((2 : ℝ) * (μ.rowLen j : ℕ)))) =
          (2 * N) ^ (-(2 * (μ.card : ℤ))) := by
      rw [← Real.rpow_sum_of_pos h2N, ← Real.rpow_intCast]
      congr 1
      have hsum : ∑ j : Fin n, -((2 : ℝ) * (μ.rowLen j : ℕ)) =
          -(2 : ℝ) * ∑ j : Fin n, (μ.rowLen j : ℝ) := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
        ring
      have hcard : ∑ j : Fin n, (μ.rowLen j : ℝ) = (μ.card : ℝ) := by
        rw [YoungDiagram.card_eq_sum_range_rowLen μ hμ, Nat.cast_sum,
          Fin.sum_univ_eq_sum_range (fun j ↦ (μ.rowLen j : ℝ)) n]
      rw [hsum, hcard]
      push_cast
      ring
    have hgam_ratio :
        ((∏ j : Fin n, Real.Gamma ((μ.betaNumber n j : ℝ) + γ + 1)) /
          (∏ j : Fin n, Real.Gamma (((n - 1 - j.1 : ℕ) : ℝ) + γ + 1))) =
          μ.shiftedGammaProd n γ / (⊥ : YoungDiagram).shiftedGammaProd n γ := by
      rw [YoungDiagram.shiftedGammaProd_def, YoungDiagram.shiftedGammaProd_def]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have h2 : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
        rw [YoungDiagram.betaNumber_def, Nat.cast_add, Nat.cast_sub h2, Nat.cast_sub h1]
        push_cast
        ring_nf
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
        have h2 : j.1 ≤ n - 1 := Nat.le_pred_of_lt j.isLt
        simp only [YoungDiagram.rowLen_bot, Nat.cast_zero, zero_add]
        rw [Nat.cast_sub h2, Nat.cast_sub h1]
        push_cast
        ring_nf
    have hshift :
        (∏ j : Fin n, (((μ.betaNumber n j).factorial : ℝ) / ((n - 1 - j.1).factorial : ℝ))) =
          (μ.shiftedContentProd n : ℝ) := by
      have hc := congrArg (Rat.cast : ℚ → ℝ) (YoungDiagram.cast_shiftedContentProd_eq_prod_fin hμ)
      push_cast at hc
      rw [hc]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have hj := j.isLt
      rw [YoungDiagram.betaNumber_def,
        show μ.rowLen j + (n - 1 - j.1) = μ.rowLen j + n - 1 - j.1 by omega]
    rw [hterm, h2Npow, hgam_ratio, hshift]
  · rfl

end LUE

end Papers.arxiv_2106_11743

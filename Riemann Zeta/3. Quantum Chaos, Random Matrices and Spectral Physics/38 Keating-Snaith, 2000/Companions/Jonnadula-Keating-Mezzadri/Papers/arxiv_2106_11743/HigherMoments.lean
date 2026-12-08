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

public import PaperLib.Probability.RandomMatrixUniversality.WignerEnsemble
public import Papers.arxiv_2106_11743.MomentsExpansion
public import Papers.arxiv_2106_11743.SecondMoment

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Positivity
import Papers.arxiv_2106_11743.SecondMomentAsymptotics

/-!
# Higher Moments of GUE Characteristic Polynomials: Correlations, Averages, and Taylor Bounds

Formalization of Section 4.2.2 (`Higher moments`, `moments_v7.tex:581–627`, eqs. (4.22),
(4.24)–(4.27)) of *On the moments of characteristic polynomials* (B. Jonnadula, J. P. Keating,
and F. Mezzadri, `arXiv:2106.11743`), proved under standard Lean axioms on canonical `Mathlib`,
`TauCeti`, and `PaperLib` carriers.

## Main results

- **Eq. (4.22)**: $p$-point GUE correlation function `opeCorrelationFun_gue` and its rescaled
  matrix-ensemble bridge `opeCorrelationFun_gue_eq_gaussianMatrixMeasure`.
- **Eqs. (4.24) & (4.26)**: large-$N$ asymptotics of the normalized $t^0$, $t^2$, and $t^4$
  coefficients for even and odd $N$ via `FactorialAsymptotics`.
- **Eqs. (4.25) & repaired (4.27)**: exact algebraic factorizations of the formal average
  `(Even + Odd) / 2` into $F_1(N, p, t)\,F_2(p, t)\,F_3(N, p, t)$, repairing the source paper's
  $N^{-1} t^2$ term in $F_3$ from $p(13p^2 - 1)/96$ to $p^3/8$ and supplying the missing
  $N^0 t^4$ term $p^2(p^2 - 1)/192$, together with quantitative Taylor bounds for
  $(\pi
ho_{\mathrm{sc}}(t))^{p^2}$ on $|t| \le 1$.

## Formalization Notes

* Section 4.2.2, eq. (4.27) (`moments_v7.tex:621–624`): the sub-leading factor written as
  `1 + N⁻¹ (p(8p² - 1)/12 + p t²(13p² - 1)/96 + O(t⁴)) + N⁻² (p²(32p⁴ - 56p² + 17)/144 + O(t²))`
  has true $N^{-1} t^2$ coefficient $p^3 / 8$ and true $N^0 t^4$ coefficient
  $p^2 (p^2 - 1) / 192$ (both differing from the printed values for every $p \ge 2$).
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

private lemma neg_one_div_pow_even (z : ℂ) (m p : ℕ) :
    (-(1 / z)) ^ (2 * m * p) = 1 / z ^ (2 * m * p) := by
  rw [neg_pow, one_div, inv_pow, show 2 * m * p = 2 * (m * p) by ring, pow_mul, neg_one_sq,
    one_pow, one_mul, one_div]

private lemma neg_one_div_pow_odd (z : ℂ) (m p : ℕ) :
    (-(1 / z)) ^ ((2 * m + 1) * p) = (-1 : ℂ) ^ p / z ^ ((2 * m + 1) * p) := by
  rw [neg_pow, one_div, inv_pow, show (2 * m + 1) * p = 2 * (m * p) + p by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul, div_eq_mul_inv]

/-! ### Section 4.2.2: Higher moments, correlations, formal average, and semicircle Taylor law -/

section HigherMoments

/-- General $p$-point eigenvalue correlation function of the GUE expressed via the $(N - p)$-point
squared characteristic polynomial expectation. -/
theorem opeCorrelationFun_gue {N p : ℕ} (hpN : p ≤ N) (t : Fin p → ℝ) :
    opeCorrelationFun Set.univ (gueWeight N) N p hpN t =
      ((N.factorial : ℝ) / ((N - p).factorial : ℝ)) *
        (opePartition Set.univ (gueWeight N) (N - p) /
          opePartition Set.univ (gueWeight N) N) *
        Real.exp (-(N : ℝ) / 2 * ∑ j : Fin p, t j ^ 2) * (vandermondeProd t) ^ 2 *
        ∫ x : Fin (N - p) → ℝ,
          (∏ j : Fin p, ∏ k : Fin (N - p), (t j - x k) ^ 2)
          ∂(opeEigenMeasure Set.univ (gueWeight N) (N - p)) := by
  by_cases hN : N = 0
  · subst hN; obtain rfl : p = 0 := by omega
    have hpi0 :
        (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ).restrict Set.univ) Set.univ = 1 := by
      rw [Measure.pi_univ]; simp
    have hvol : (volume : Measure (Fin 0 → ℝ)) (Set.univ.pi fun _ : Fin 0 ↦ Set.univ) = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) _ = 1
      rw [Set.pi_univ, Measure.pi_univ]; simp
    have hZ0 : opePartition Set.univ (gueWeight (0 : ℝ)) 0 = 1 := by
      rw [opePartition_def, show (fun x : Fin 0 → ℝ ↦ opeWeight (gueWeight 0) 0 x) = fun _ ↦ 1
        from funext fun x ↦ opeWeight_zero _ x, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hvol, ENNReal.toReal_one]
    have hE0 : ∫ x : Fin 0 → ℝ, (∏ j : Fin 0, ∏ k : Fin 0, (t j - x k) ^ 2)
        ∂(opeEigenMeasure Set.univ (gueWeight (0 : ℝ)) 0) = 1 := by
      simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, smul_eq_mul, mul_one]
      rw [opeEigenMeasure_def, Measure.real_def, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ, show (fun x : Fin 0 → ℝ ↦ ENNReal.ofReal ((opePartition Set.univ
          (gueWeight 0) 0)⁻¹ * opeWeight (gueWeight 0) 0 x)) = fun _ ↦ 1 from
          funext fun x ↦ by rw [hZ0, opeWeight_zero]; norm_num,
        lintegral_one, hpi0, ENNReal.toReal_one]
    have hpi : (∫ y : Fin 0 → ℝ in Set.univ.pi fun _ : Fin 0 ↦ Set.univ,
        opeWeight (gueWeight (0 : ℝ)) 0 (Fin.append t y ∘ Fin.cast (by omega))) = 1 := by
      rw [show (fun y : Fin 0 → ℝ ↦
          opeWeight (gueWeight 0) 0 (Fin.append t y ∘ Fin.cast (by omega))) = fun _ ↦ 1 from
        funext fun _ ↦ opeWeight_zero _ _, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, hvol, ENNReal.toReal_one]
    rw [opeCorrelationFun_def]
    simp only [Nat.cast_zero, Nat.sub_self, hZ0, hE0, vandermondeProd_zero]
    rw [hpi]; simp
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [opeCorrelationFun_eq_charpoly_sq MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue hNpos) hpN t]
    congr 2; simp_rw [gueWeight_apply, ← Real.exp_sum]
    rw [Finset.mul_sum]; congr 1; exact congrArg Real.exp (Finset.sum_congr rfl fun j _ ↦ by ring)

/-- Matrix-ensemble expectation bridge for a product of `p` squared GUE characteristic
polynomials at real nodes `t : Fin p → ℝ` and `1 ≤ n`. -/
theorem integral_prod_sq_opeEigenMeasure_gue_eq_gaussianMatrixMeasure {n p : ℕ} (hn : 1 ≤ n)
    (t : Fin p → ℝ) :
    ((∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ k : Fin n, (t j - x k) ^ 2)
        ∂(opeEigenMeasure Set.univ (gueWeight n) n) : ℝ) : ℂ) =
      ∫ g, (∏ j : Fin p, ((t j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        gaussianEnsemble 2 n g).det ^ 2) ∂(gaussianMatrixMeasure n) := by
  let v : Fin (2 * p) → ℂ := fun i ↦ (t (finProdFinEquiv.symm i).2 : ℂ)
  have hlhs : (∫ g, (∏ i : Fin (2 * p), ((v i) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        gaussianEnsemble 2 n g).det) ∂(gaussianMatrixMeasure n)) =
      ∫ g, (∏ j : Fin p, ((t j : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        gaussianEnsemble 2 n g).det ^ 2) ∂(gaussianMatrixMeasure n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_); dsimp only
    rw [← Fintype.prod_equiv (finProdFinEquiv : Fin 2 × Fin p ≃ Fin (2 * p))
        (fun q ↦ ((t q.2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - gaussianEnsemble 2 n g).det)
        (fun i ↦ ((v i) • (1 : Matrix (Fin n) (Fin n) ℂ) - gaussianEnsemble 2 n g).det)
        (fun q ↦ by dsimp [v]; rw [Equiv.symm_apply_apply]),
      Fintype.prod_prod_type, Fin.prod_univ_two, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by ring
  have hrhs : (∫ x : Fin n → ℝ, (∏ i : Fin (2 * p), ∏ k : Fin n, (v i - (x k : ℂ)))
        ∂(opeEigenMeasure Set.univ (gueWeight n) n)) =
      ∫ x : Fin n → ℝ, ((∏ j : Fin p, ∏ k : Fin n, (t j - x k) ^ 2 : ℝ) : ℂ)
        ∂(opeEigenMeasure Set.univ (gueWeight n) n) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_); dsimp only
    rw [← Fintype.prod_equiv (finProdFinEquiv : Fin 2 × Fin p ≃ Fin (2 * p))
        (fun q ↦ ∏ k : Fin n, ((t q.2 : ℂ) - (x k : ℂ)))
        (fun i ↦ ∏ k : Fin n, (v i - (x k : ℂ)))
        (fun q ↦ by dsimp [v]; rw [Equiv.symm_apply_apply]),
      Fintype.prod_prod_type, Fin.prod_univ_two, ← Finset.prod_mul_distrib]; push_cast
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun k _ ↦ by ring
  have hint : Integrable (fun x : Fin n → ℝ ↦ ∏ j : Fin p, ∏ k : Fin n, (t j - x k) ^ 2)
      (opeEigenMeasure Set.univ (gueWeight n) n) :=
    (integrable_eval_mvPolynomial_opeEigenMeasure MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg n x) (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hn)) (N := n)
      (∏ j : Fin p, ∏ k : Fin n, (MvPolynomial.C (t j) - MvPolynomial.X k) ^ 2)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  rw [← hlhs, integral_prod_det_gaussianEnsemble_two hn v, hrhs]
  exact (Complex.ofRealCLM.integral_comp_comm hint).symm

private lemma vandermondeProd_smul_general {n : ℕ} (R : ℝ) (u : Fin n → ℝ) :
    vandermondeProd (R • u) = R ^ (n * (n - 1) / 2) * vandermondeProd u := by
  rw [vandermondeProd_def, vandermondeProd_def]
  have hfac : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, ((R • u) i - (R • u) j)) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, R * (u i - u j) :=
    Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have hcard : (∑ i : Fin n, (Finset.Ioi i).card) = n * (n - 1) / 2 := by
    have htot : 2 * ∑ i : Fin n, (Finset.Ioi i).card = n * (n - 1) := by
      simp_rw [Fin.card_Ioi]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ n - 1 - k) n,
        Finset.sum_range_reflect (fun k ↦ k) n, Finset.sum_range_id]
      rcases Nat.even_mul_pred_self n with ⟨m, hm⟩; omega
    omega
  rw [hfac]; simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
    hcard]

/-- Variance rescaling relating the `(N - p)`-eigenvalue integral under `gueWeight N` to
`gueWeight ((N - p : ℕ) : ℝ)` for `p < N`. -/
theorem opeEigenMeasure_gue_integral_rescaled_prod {N p : ℕ} (hpN : p < N) (t : Fin p → ℝ) :
    ∫ y : Fin (N - p) → ℝ, (∏ j : Fin p, ∏ b : Fin (N - p), (t j - y b) ^ 2)
        ∂(opeEigenMeasure Set.univ (gueWeight N) (N - p)) =
      (((N - p : ℕ) : ℝ) / (N : ℝ)) ^ (p * (N - p)) *
        ∫ u : Fin (N - p) → ℝ,
          (∏ j : Fin p, ∏ b : Fin (N - p),
            (Real.sqrt ((N : ℝ) / ((N - p : ℕ) : ℝ)) * t j - u b) ^ 2)
          ∂(opeEigenMeasure Set.univ (gueWeight ((N - p : ℕ) : ℝ)) (N - p)) := by
  let n : ℕ := N - p
  have hn : 1 ≤ n := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let R : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = (n : ℝ) / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hRinv : R⁻¹ = Real.sqrt ((N : ℝ) / (n : ℝ)) := by
    dsimp only [R]; rw [Real.sqrt_div hnpos.le, inv_div, Real.sqrt_div hNpos.le]
  let f : (Fin n → ℝ) → ℝ :=
    fun y ↦ opeWeight (gueWeight N) n y * ∏ j : Fin p, ∏ b : Fin n, (t j - y b) ^ 2
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    f R (hR := hRpos.le)
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at hsmul
  have hcomp : (fun u : Fin n → ℝ ↦ f (R • u)) = fun u : Fin n → ℝ ↦
      R ^ (n * (n - 1) + 2 * (p * n)) *
        (opeWeight (gueWeight n) n u * ∏ j : Fin p, ∏ b : Fin n, (R⁻¹ * t j - u b) ^ 2) := by
    ext u; dsimp only [f]
    rw [opeWeight_apply, opeWeight_apply, vandermondeProd_smul_general, mul_pow, ← pow_mul,
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
    have hw : (∏ j : Fin n, gueWeight N ((R • u) j)) = ∏ j : Fin n, gueWeight n (u j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        simp only [gueWeight_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hR2]
        congr 2; field_simp [hNpos.ne']
    have hpoly : (∏ j : Fin p, ∏ b : Fin n, (t j - (R • u) b) ^ 2) =
        R ^ (2 * (p * n)) * ∏ j : Fin p, ∏ b : Fin n, (R⁻¹ * t j - u b) ^ 2 := by
      have hinner : ∀ j : Fin p, (∏ b : Fin n, (t j - (R • u) b) ^ 2) =
          R ^ (2 * n) * ∏ b : Fin n, (R⁻¹ * t j - u b) ^ 2 := fun j ↦ by
        have ht : ∀ b : Fin n, (t j - (R • u) b) ^ 2 = R ^ 2 * (R⁻¹ * t j - u b) ^ 2 := fun b ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]
          rw [show t j - R * u b = R * (R⁻¹ * t j - u b) by field_simp [hRpos.ne'], mul_pow]
        simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, ← pow_mul]
      simp_rw [hinner, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul, show 2 * n * p = 2 * (p * n) by ring]
    rw [hw, hpoly, pow_add]; ring
  have hint_y : (∫ y : Fin n → ℝ, f y) = R ^ (n ^ 2 + 2 * (p * n)) *
      ∫ u : Fin n → ℝ,
        opeWeight (gueWeight n) n u * ∏ j : Fin p, ∏ b : Fin n, (R⁻¹ * t j - u b) ^ 2 := by
    have h1 : R ^ n * (∫ u : Fin n → ℝ, f (R • u)) = ∫ y : Fin n → ℝ, f y := by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hRpos.ne'), one_mul]
    rw [← h1, hcomp, integral_const_mul, ← mul_assoc, ← pow_add]; congr 2; zify [hn]; ring
  have hpart : opePartition Set.univ (gueWeight N) n =
      R ^ (n ^ 2) * opePartition Set.univ (gueWeight n) n := by
    rw [opePartition_gue hNpos n, opePartition_gue hnpos n]
    have hpowR : R ^ (n ^ 2) = ((n : ℝ) / (N : ℝ)) ^ ((n : ℝ) ^ 2 / 2) := by
      rw [← Real.rpow_natCast R (n ^ 2),
        show R = ((n : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring
    rw [hpowR, Real.div_rpow hnpos.le hNpos.le]; field_simp [hNpos.ne', hnpos.ne']
  rw [integral_opeEigenMeasure MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue hNpos) n,
    integral_opeEigenMeasure MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg n x)
      (isMonicOrthogonalOn_gue hnpos) n]
  simp only [Set.pi_univ, Measure.restrict_univ, smul_eq_mul]
  rw [show Real.sqrt ((N : ℝ) / ((N - p : ℕ) : ℝ)) = R⁻¹ from hRinv.symm]
  change (opePartition Set.univ (gueWeight N) n)⁻¹ * (∫ y : Fin n → ℝ, f y) =
    ((n : ℝ) / (N : ℝ)) ^ (p * n) * ((opePartition Set.univ (gueWeight n) n)⁻¹ *
      ∫ u : Fin n → ℝ,
        opeWeight (gueWeight n) n u * ∏ j : Fin p, ∏ b : Fin n, (R⁻¹ * t j - u b) ^ 2)
  rw [hint_y, hpart, pow_add, ← hR2, ← pow_mul, mul_comm 2 (p * n)]
  field_simp [(opePartition_pos (isMonicOrthogonalOn_gue hnpos) n).ne',
    pow_ne_zero (n ^ 2) hRpos.ne']

/-- Combined matrix-expectation identity for `opeCorrelationFun Set.univ (gueWeight N) N p`
when `p < N`. -/
theorem opeCorrelationFun_gue_eq_gaussianMatrixMeasure {N p : ℕ} (hpN : p < N)
    (t : Fin p → ℝ) :
    ((opeCorrelationFun Set.univ (gueWeight N) N p hpN.le t : ℝ) : ℂ) =
      ((((N.factorial : ℝ) / ((N - p).factorial : ℝ)) *
          (opePartition Set.univ (gueWeight N) (N - p) /
            opePartition Set.univ (gueWeight N) N) *
          Real.exp (-(N : ℝ) / 2 * ∑ j : Fin p, t j ^ 2) * (vandermondeProd t) ^ 2 *
          (((N - p : ℕ) : ℝ) / (N : ℝ)) ^ (p * (N - p)) : ℝ) : ℂ) *
        ∫ g, (∏ j : Fin p, (((Real.sqrt ((N : ℝ) / ((N - p : ℕ) : ℝ)) * t j : ℝ) : ℂ) •
            (1 : Matrix (Fin (N - p)) (Fin (N - p)) ℂ) -
          gaussianEnsemble 2 (N - p) g).det ^ 2) ∂(gaussianMatrixMeasure (N - p)) := by
  rw [opeCorrelationFun_gue hpN.le t, opeEigenMeasure_gue_integral_rescaled_prod hpN t,
    ← mul_assoc _ _
      (∫ u, _ ∂(opeEigenMeasure Set.univ (gueWeight ((N - p : ℕ) : ℝ)) (N - p))),
    Complex.ofReal_mul,
    integral_prod_sq_opeEigenMeasure_gue_eq_gaussianMatrixMeasure (n := N - p) (by omega)]

/-- Normalized coefficient of $t^{2k}$ in
$\mathbb{E}_{2m}^{(H)}[\det(t - M)^{2p}] / \bigl(e^{-2mp} (4m)^{p^2} \gamma_p\bigr)$. -/
noncomputable def gueNormMomentEvenCoeff (m p k : ℕ) : ℝ :=
  (((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
      (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
        (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ))) *
    (gueMomentEvenCoeff m p k : ℝ)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueNormMomentEvenCoeff`. -/
theorem gueNormMomentEvenCoeff_def (m p k : ℕ) :
    gueNormMomentEvenCoeff m p k =
      (((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
          (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ))) *
        (gueMomentEvenCoeff m p k : ℝ) := by rfl

/-- Normalized coefficient of $t^{2k}$ in
$\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^{2p}] / \bigl(e^{-(2m+1)p} (4m+2)^{p^2} \gamma_p\bigr)$. -/
noncomputable def gueNormMomentOddCoeff (m p k : ℕ) : ℝ :=
  (((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
      ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
        (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
        (gueCenterConst p : ℝ))) *
    (gueMomentOddCoeff m p k : ℝ)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueNormMomentOddCoeff`. -/
theorem gueNormMomentOddCoeff_def (m p k : ℕ) :
    gueNormMomentOddCoeff m p k =
      (((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
          ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
            (gueCenterConst p : ℝ))) *
        (gueMomentOddCoeff m p k : ℝ) := by rfl

/-- Exact normalized GUE moment expansion at even dimension $N = 2m$ ($1 \le m$). -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_div_even {m : ℕ} (hm : 1 ≤ m) (p : ℕ)
    (t : ℂ) :
    (∫ g, ((t • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
        gaussianEnsemble 2 (2 * m) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m))) /
        ((Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range (2 * m * p + 1), (gueNormMomentEvenCoeff m p k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_even hm p t, neg_one_div_pow_even]
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h2m : (0 : ℝ) < 2 * ((2 * m : ℕ) : ℝ) := by positivity
  have hgc : (gueCenterConst p : ℝ) ≠ 0 := by exact_mod_cast (gueCenterConst_pos p).ne'
  rw [gueNormMomentEvenCoeff_def]
  have hreal :
      ((1 / (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p) *
          ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ)) /
          (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ))) *
          (gueMomentEvenCoeff m p k : ℝ) =
        (((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
            (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ))) *
          (gueMomentEvenCoeff m p k : ℝ) := by
    rw [pow_add]; field_simp [h2m.ne', (Real.exp_pos _).ne', hgc]
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ) * t ^ (2 * k)) hreal
  push_cast at hcast ⊢; linear_combination hcast

/-- Exact normalized GUE moment expansion at odd dimension $N = 2m + 1$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_div_odd (m p : ℕ) (t : ℂ) :
    (∫ g, ((t • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
        gaussianEnsemble 2 (2 * m + 1) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1))) /
        ((Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) =
      ∑ k ∈ Finset.range ((2 * m + 1) * p + 1),
        (gueNormMomentOddCoeff m p k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_odd m p t, neg_one_div_pow_odd]
  simp_rw [div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hN : (0 : ℝ) < 2 * ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hgc : (gueCenterConst p : ℝ) ≠ 0 := by exact_mod_cast (gueCenterConst_pos p).ne'
  have hsign : ((-1 : ℝ) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [gueNormMomentOddCoeff_def]
  have hreal :
      (((-1 : ℝ) ^ p / (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p) *
          ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ)) /
          (Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ))) *
          (gueMomentOddCoeff m p k : ℝ) =
        (((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
            ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
              (gueCenterConst p : ℝ))) *
          (gueMomentOddCoeff m p k : ℝ) := by
    rw [pow_add]
    field_simp [hN.ne', (Real.exp_pos _).ne', hgc, pow_ne_zero p (by norm_num : (-1 : ℝ) ≠ 0)]
    rw [hsign, one_mul]
  have hcast := congrArg (fun r : ℝ ↦ (r : ℂ) * t ^ (2 * k)) hreal
  push_cast at hcast ⊢; linear_combination hcast

/-- Asymptotics of the normalized even-$N$ $t^0$ coefficient through order $N^{-1}$. -/
theorem gueNormMomentEvenCoeff_zero_asymp_order_one (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |gueNormMomentEvenCoeff m p 0 -
            (1 + (p : ℝ) * (4 * (p : ℝ) ^ 2 + 1) / (6 * ((2 * m : ℕ) : ℝ)))| ≤
          C / ((2 * m : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := rectContentProd_mul_gueEvenBaseDet_asymp_order_one p
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [gueNormMomentEvenCoeff_def, gueMomentEvenCoeff_zero, Rat.cast_one, mul_one]
  simpa only [show ∀ a b c : ℝ, a / (6 * c) * b = a * b / (6 * c) by intros; ring] using hbd m hm

/-- Asymptotics of the normalized odd-$N$ $t^0$ coefficient through order $N^{-1}$. -/
theorem gueNormMomentOddCoeff_zero_asymp_order_one (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |gueNormMomentOddCoeff m p 0 -
            (1 + (p : ℝ) * (2 * (p : ℝ) ^ 2 - 1) / (3 * ((2 * m + 1 : ℕ) : ℝ)))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := rectContentProd_mul_gueOddBaseDet_asymp_order_one p
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [gueNormMomentOddCoeff_def, gueMomentOddCoeff_zero, Rat.cast_one, mul_one]
  simpa only [show ∀ a b c : ℝ, a / (3 * c) * b = a * b / (3 * c) by intros; ring] using hbd m hm

/-- Asymptotics of the normalized even-$N$ $t^0$ coefficient through order $N^{-2}$. -/
theorem gueNormMomentEvenCoeff_zero_asymp_order_two (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |gueNormMomentEvenCoeff m p 0 -
            (1 + (p : ℝ) * (4 * (p : ℝ) ^ 2 + 1) / (6 * ((2 * m : ℕ) : ℝ)) +
              (p : ℝ) ^ 2 * (16 * (p : ℝ) ^ 4 - 16 * (p : ℝ) ^ 2 - 11) /
                (72 * ((2 * m : ℕ) : ℝ) ^ 2))| ≤
          C / ((2 * m : ℕ) : ℝ) ^ 3 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le p 2
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [gueNormMomentEvenCoeff_def, gueMomentEvenCoeff_zero, Rat.cast_one, mul_one]
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, div_one,
    pow_one, gueEvenAsympCoeff_zero, gueEvenAsympCoeff_one, gueEvenAsympCoeff_two] at h
  convert h using 3; ring

/-- Asymptotics of the normalized odd-$N$ $t^0$ coefficient through order $N^{-2}$. -/
theorem gueNormMomentOddCoeff_zero_asymp_order_two (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |gueNormMomentOddCoeff m p 0 -
            (1 + (p : ℝ) * (2 * (p : ℝ) ^ 2 - 1) / (3 * ((2 * m + 1 : ℕ) : ℝ)) +
              (p : ℝ) ^ 2 * (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) /
                (18 * ((2 * m + 1 : ℕ) : ℝ) ^ 2))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 3 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p 2
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [gueNormMomentOddCoeff_def, gueMomentOddCoeff_zero, Rat.cast_one, mul_one]
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, div_one,
    pow_one, gueOddAsympCoeff_zero, gueOddAsympCoeff_one, gueOddAsympCoeff_two] at h
  convert h using 3; ring

/-- Exact vanishing of the normalized even-$N$ $t^2$ coefficient for every $m, p \in \mathbb{N}$.
-/
@[simp]
theorem gueNormMomentEvenCoeff_one (m p : ℕ) : gueNormMomentEvenCoeff m p 1 = 0 := by
  rw [gueNormMomentEvenCoeff_def, gueMomentEvenCoeff_one, Rat.cast_zero, mul_zero]

/-- Asymptotics of the normalized odd-$N$ $t^2$ coefficient to $\mathcal{O}(N^{-1})$. -/
theorem gueNormMomentOddCoeff_one_asymp (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |gueNormMomentOddCoeff m p 1 -
            (((2 * m + 1 : ℕ) : ℝ) * (p : ℝ) +
              (p : ℝ) ^ 2 * (2 * (p : ℝ) ^ 2 - 1) / 3)| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨N₀, C₀, hN₀, hC₀, hbd⟩ := rectContentProd_mul_gueOddBaseDet_asymp_order_one p
  refine ⟨N₀, C₀ * (p : ℝ), hN₀, by positivity, fun m hm ↦ ?_⟩
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  set R : ℝ := ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
    ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
      (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) * (gueCenterConst p : ℝ))
  set N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  set P : ℝ := 1 + (p : ℝ) / (3 * N) * (2 * (p : ℝ) ^ 2 - 1)
  have h1 : gueNormMomentOddCoeff m p 1 -
      (N * (p : ℝ) + (p : ℝ) ^ 2 * (2 * (p : ℝ) ^ 2 - 1) / 3) =
      (N * (p : ℝ)) * (R - P) := by
    rw [gueNormMomentOddCoeff_def, gueMomentOddCoeff_one]
    dsimp only [R, N, P]; push_cast; norm_num [Nat.factorial]; field_simp [hN.ne']
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  calc N * (p : ℝ) * |R - P|
      ≤ N * (p : ℝ) * (C₀ / N ^ 2) :=
        mul_le_mul_of_nonneg_left (hbd m hm) (by positivity)
    _ = C₀ * (p : ℝ) / N := by rw [sq]; field_simp [hN.ne']

/-- Asymptotics of the normalized odd-$N$ $t^2$ coefficient through $N^{-1}$ with
$\mathcal{O}(N^{-2})$ error. -/
theorem gueNormMomentOddCoeff_one_asymp_order_one (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |gueNormMomentOddCoeff m p 1 -
            (((2 * m + 1 : ℕ) : ℝ) * (p : ℝ) +
              (p : ℝ) ^ 2 * (2 * (p : ℝ) ^ 2 - 1) / 3 +
              (p : ℝ) ^ 3 * (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) /
                (18 * ((2 * m + 1 : ℕ) : ℝ)))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C₀, hN₀, hC₀, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p 2
  refine ⟨N₀, C₀ * (p : ℝ), hN₀, by positivity, fun m hm ↦ ?_⟩
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, div_one,
    pow_one, gueOddAsympCoeff_zero, gueOddAsympCoeff_one, gueOddAsympCoeff_two] at h
  set R : ℝ := ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
    ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
      (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) * (gueCenterConst p : ℝ))
  set N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  set P : ℝ := 1 + (p : ℝ) / 3 * (2 * (p : ℝ) ^ 2 - 1) / N +
    (p : ℝ) ^ 2 / 18 * (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) / N ^ 2
  have h1 : gueNormMomentOddCoeff m p 1 -
      (N * (p : ℝ) + (p : ℝ) ^ 2 * (2 * (p : ℝ) ^ 2 - 1) / 3 +
        (p : ℝ) ^ 3 * (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) / (18 * N)) =
      (N * (p : ℝ)) * (R - P) := by
    rw [gueNormMomentOddCoeff_def, gueMomentOddCoeff_one]
    dsimp only [R, N, P]; push_cast; norm_num [Nat.factorial]; field_simp [hN.ne']
  rw [h1, abs_mul, abs_of_nonneg (by positivity)]
  calc N * (p : ℝ) * |R - P|
      ≤ N * (p : ℝ) * (C₀ / N ^ 3) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = C₀ * (p : ℝ) / N ^ 2 := by rw [pow_succ']; field_simp [hN.ne']

/-- Large-$N$ asymptotic expansion of the normalized even-$N$ $t^4$ coefficient through order
$N^0$ with $\mathcal{O}(N^{-1})$ error. -/
theorem gueNormMomentEvenCoeff_two_asymp (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |gueNormMomentEvenCoeff m p 2 -
            (((2 * m : ℕ) : ℝ) ^ 3 * (p : ℝ) / 6 *
              (1 + (p : ℝ) * (4 * (p : ℝ) ^ 2 + 1) / (6 * ((2 * m : ℕ) : ℝ)) +
                (p : ℝ) ^ 2 * (16 * (p : ℝ) ^ 4 - 16 * (p : ℝ) ^ 2 - 11) /
                  (72 * ((2 * m : ℕ) : ℝ) ^ 2) +
                (p : ℝ) * (320 * (p : ℝ) ^ 8 - 1200 * (p : ℝ) ^ 6 + 708 * (p : ℝ) ^ 4 +
                    1265 * (p : ℝ) ^ 2 - 756) /
                  (6480 * ((2 * m : ℕ) : ℝ) ^ 3)))| ≤
          C / ((2 * m : ℕ) : ℝ) := by
  obtain ⟨N₀, C₀, hN₀, hC₀, hbd⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le p 3
  refine ⟨N₀, C₀ * (p : ℝ) / 6, hN₀, by positivity, fun m hm ↦ ?_⟩
  have hN : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, div_one, pow_one, gueEvenAsympCoeff_zero, gueEvenAsympCoeff_one,
    gueEvenAsympCoeff_two, gueEvenAsympCoeff_three] at h
  set R : ℝ := ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
    (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
      (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ))
  set N : ℝ := ((2 * m : ℕ) : ℝ)
  set P : ℝ := 1 + (p : ℝ) * (4 * (p : ℝ) ^ 2 + 1) / (6 * N) +
    (p : ℝ) ^ 2 * (16 * (p : ℝ) ^ 4 - 16 * (p : ℝ) ^ 2 - 11) / (72 * N ^ 2) +
    (p : ℝ) * (320 * (p : ℝ) ^ 8 - 1200 * (p : ℝ) ^ 6 + 708 * (p : ℝ) ^ 4 +
      1265 * (p : ℝ) ^ 2 - 756) / (6480 * N ^ 3)
  have hdiff : gueNormMomentEvenCoeff m p 2 - N ^ 3 * (p : ℝ) / 6 * P =
      (N ^ 3 * (p : ℝ) / 6) * (R - P) := by
    rw [gueNormMomentEvenCoeff_def, gueMomentEvenCoeff_two]
    dsimp only [R, N, P]; push_cast; norm_num [Nat.factorial]; field_simp [hN.ne']; ring
  rw [hdiff, abs_mul, abs_of_nonneg (by positivity)]
  calc (N ^ 3 * (p : ℝ) / 6) * |R - P|
      ≤ (N ^ 3 * (p : ℝ) / 6) * (C₀ / N ^ 4) :=
        mul_le_mul_of_nonneg_left (by convert h using 3; dsimp only [R, N, P]; ring) (by positivity)
    _ = C₀ * (p : ℝ) / 6 / N := by field_simp [hN.ne']

/-- Large-$N$ asymptotic expansion of the normalized odd-$N$ $t^4$ coefficient through order $N^0$
with $\mathcal{O}(N^{-1})$ error. -/
theorem gueNormMomentOddCoeff_two_asymp (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |gueNormMomentOddCoeff m p 2 -
            (((2 * m + 1 : ℕ) : ℝ) ^ 3 * (p : ℝ) / 6 *
              (-1 - 2 * (p : ℝ) * ((p : ℝ) ^ 2 - 2) / (3 * ((2 * m + 1 : ℕ) : ℝ)) -
                (p : ℝ) ^ 2 * (4 * (p : ℝ) ^ 4 - 22 * (p : ℝ) ^ 2 + 13) /
                  (18 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) -
                (p : ℝ) * (20 * (p : ℝ) ^ 8 - 210 * (p : ℝ) ^ 6 + 483 * (p : ℝ) ^ 4 -
                    385 * (p : ℝ) ^ 2 + 54) /
                  (405 * ((2 * m + 1 : ℕ) : ℝ) ^ 3)))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨N₀, C₀, hN₀, hC₀, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p 3
  let E : ℝ := |(p : ℝ) ^ 2 * gueOddAsympCoeff p 3 / 6|
  refine ⟨N₀, C₀ * ((p : ℝ) * (1 + (p : ℝ))) / 6 + E, hN₀, by positivity, fun m hm ↦ ?_⟩
  have hN : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hN_ge : (1 : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m + 1)
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, div_one, pow_one, gueOddAsympCoeff_zero] at h
  set R : ℝ := ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
    ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
      (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) * (gueCenterConst p : ℝ))
  set N : ℝ := ((2 * m + 1 : ℕ) : ℝ)
  set P : ℝ := 1 + gueOddAsympCoeff p 1 / N + gueOddAsympCoeff p 2 / N ^ 2 +
    gueOddAsympCoeff p 3 / N ^ 3
  have hP_id : (N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6) * P -
      (N ^ 3 * (p : ℝ) / 6 *
        (-1 - 2 * (p : ℝ) * ((p : ℝ) ^ 2 - 2) / (3 * N) -
          (p : ℝ) ^ 2 * (4 * (p : ℝ) ^ 4 - 22 * (p : ℝ) ^ 2 + 13) / (18 * N ^ 2) -
          (p : ℝ) * (20 * (p : ℝ) ^ 8 - 210 * (p : ℝ) ^ 6 + 483 * (p : ℝ) ^ 4 -
            385 * (p : ℝ) ^ 2 + 54) / (405 * N ^ 3))) =
      (p : ℝ) ^ 2 * gueOddAsympCoeff p 3 / 6 / N := by
    dsimp only [P]; rw [gueOddAsympCoeff_one, gueOddAsympCoeff_two, gueOddAsympCoeff_three]
    field_simp [hN.ne']; ring
  have hcoeff : gueNormMomentOddCoeff m p 2 = (N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6) * R := by
    rw [gueNormMomentOddCoeff_def, gueMomentOddCoeff_two]
    dsimp only [R, N]; push_cast; norm_num [Nat.factorial]; ring
  have hpN : |(p : ℝ) - N| ≤ N * (1 + (p : ℝ)) := by
    have : (p : ℝ) ≤ N * (p : ℝ) := le_mul_of_one_le_left (Nat.cast_nonneg p) hN_ge
    calc |(p : ℝ) - N| ≤ |(p : ℝ)| + |N| := abs_sub _ _
      _ = (p : ℝ) + N := by rw [abs_of_nonneg (Nat.cast_nonneg p), abs_of_pos hN]
      _ ≤ N * (1 + (p : ℝ)) := by linarith
  have hmul_bd : |N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6| ≤
      N ^ 3 * ((p : ℝ) * (1 + (p : ℝ))) / 6 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg N),
      abs_of_nonneg (Nat.cast_nonneg p), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc N ^ 2 * (p : ℝ) * |(p : ℝ) - N| / 6
        ≤ N ^ 2 * (p : ℝ) * (N * (1 + (p : ℝ))) / 6 := by gcongr
      _ = N ^ 3 * ((p : ℝ) * (1 + (p : ℝ))) / 6 := by ring
  have hrem : |(N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6) * (R - P)| ≤
      (C₀ * ((p : ℝ) * (1 + (p : ℝ))) / 6) / N := by
    rw [abs_mul]
    calc |N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6| * |R - P|
        ≤ (N ^ 3 * ((p : ℝ) * (1 + (p : ℝ))) / 6) * (C₀ / N ^ 4) :=
          mul_le_mul hmul_bd h (abs_nonneg _) (by positivity)
      _ = (C₀ * ((p : ℝ) * (1 + (p : ℝ))) / 6) / N := by field_simp [hN.ne']
  have hE : |(p : ℝ) ^ 2 * gueOddAsympCoeff p 3 / 6 / N| = E / N := by
    rw [abs_div, abs_of_pos hN]
  rw [hcoeff]
  calc |N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6 * R - _|
      = |(N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6) * (R - P) +
          (p : ℝ) ^ 2 * gueOddAsympCoeff p 3 / 6 / N| := by congr 1; linear_combination hP_id
    _ ≤ |(N ^ 2 * (p : ℝ) * ((p : ℝ) - N) / 6) * (R - P)| +
          |(p : ℝ) ^ 2 * gueOddAsympCoeff p 3 / 6 / N| := abs_add_le _ _
    _ ≤ (C₀ * ((p : ℝ) * (1 + (p : ℝ))) / 6 + E) / N := by
          rw [add_div]; exact add_le_add hrem hE.le

/-- Formal average of the even and odd asymptotic $t^0$ coefficients through $N^{-2}$. -/
noncomputable def gueHigherAvgZero (N p : ℝ) : ℝ :=
  1 + p * (8 * p ^ 2 - 1) / (12 * N) + p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / (144 * N ^ 2)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueHigherAvgZero`. -/
theorem gueHigherAvgZero_def (N p : ℝ) :
    gueHigherAvgZero N p =
      1 + p * (8 * p ^ 2 - 1) / (12 * N) +
        p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / (144 * N ^ 2) := by rfl

/-- Formal average of the even and odd asymptotic $t^2$ coefficients through $N^{-1}$. -/
noncomputable def gueHigherAvgTwo (N p : ℝ) : ℝ :=
  N * p / 2 + p ^ 2 * (2 * p ^ 2 - 1) / 6 + p ^ 3 * (4 * p ^ 4 - 10 * p ^ 2 + 7) / (36 * N)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueHigherAvgTwo`. -/
theorem gueHigherAvgTwo_def (N p : ℝ) :
    gueHigherAvgTwo N p =
      N * p / 2 + p ^ 2 * (2 * p ^ 2 - 1) / 6 +
        p ^ 3 * (4 * p ^ 4 - 10 * p ^ 2 + 7) / (36 * N) := by rfl

/-- Formal average of the even and odd asymptotic $t^4$ coefficients through $N^0$. -/
noncomputable def gueHigherAvgFour (N p : ℝ) : ℝ :=
  N ^ 2 * p ^ 2 / 8 + N * p ^ 3 * (8 * p ^ 2 - 7) / 96 +
    p ^ 2 * (16 * p ^ 6 - 52 * p ^ 4 + 55 * p ^ 2 - 12) / 576

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueHigherAvgFour`. -/
theorem gueHigherAvgFour_def (N p : ℝ) :
    gueHigherAvgFour N p =
      N ^ 2 * p ^ 2 / 8 + N * p ^ 3 * (8 * p ^ 2 - 7) / 96 +
        p ^ 2 * (16 * p ^ 6 - 52 * p ^ 4 + 55 * p ^ 2 - 12) / 576 := by rfl

/-- First factor $F_1(N, p, t) = 1 + \frac{N p}{2} t^2 + \frac{N^2 p^2}{8} t^4$ (Taylor truncation
of $\exp(N p t^2 / 2)$). -/
noncomputable def gueFactorOne (N p t : ℝ) : ℝ :=
  1 + N * p / 2 * t ^ 2 + N ^ 2 * p ^ 2 / 8 * t ^ 4

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueFactorOne`. -/
theorem gueFactorOne_def (N p t : ℝ) :
    gueFactorOne N p t = 1 + N * p / 2 * t ^ 2 + N ^ 2 * p ^ 2 / 8 * t ^ 4 := by rfl

/-- Second factor $F_2(p, t) = 1 - \frac{p^2}{8} t^2 + \frac{p^2(p^2 - 2)}{128} t^4$ (Taylor
truncation of $(\pi \rho_{\mathrm{sc}}(t))^{p^2}$). -/
noncomputable def gueFactorTwo (p t : ℝ) : ℝ :=
  1 - p ^ 2 / 8 * t ^ 2 + p ^ 2 * (p ^ 2 - 2) / 128 * t ^ 4

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueFactorTwo`. -/
theorem gueFactorTwo_def (p t : ℝ) :
    gueFactorTwo p t = 1 - p ^ 2 / 8 * t ^ 2 + p ^ 2 * (p ^ 2 - 2) / 128 * t ^ 4 := by rfl

/-- Repaired sub-leading factor $F_3(N, p, t)$ with corrected $N^{-1} t^2$ coefficient $p^3 / 8$
and $N^0 t^4$ coefficient $p^2 (p^2 - 1) / 192$. -/
noncomputable def gueFactorThree (N p t : ℝ) : ℝ :=
  1 + p ^ 2 * (p ^ 2 - 1) / 192 * t ^ 4 +
    1 / N * (p * (8 * p ^ 2 - 1) / 12 + p ^ 3 / 8 * t ^ 2) +
    1 / N ^ 2 * (p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / 144)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueFactorThree`. -/
theorem gueFactorThree_def (N p t : ℝ) :
    gueFactorThree N p t =
      1 + p ^ 2 * (p ^ 2 - 1) / 192 * t ^ 4 +
        1 / N * (p * (8 * p ^ 2 - 1) / 12 + p ^ 3 / 8 * t ^ 2) +
        1 / N ^ 2 * (p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / 144) := by rfl

/-- Formal average of the even and odd asymptotic expansions agrees with `gueHigherAvgZero`,
`gueHigherAvgTwo`, and `gueHigherAvgFour` at $t^0$, $t^2$, and $t^4$. -/
theorem gueHigherAvg_from_even_odd {N p : ℝ} (hN : N ≠ 0) :
    (((1 + p * (4 * p ^ 2 + 1) / (6 * N) +
        p ^ 2 * (16 * p ^ 4 - 16 * p ^ 2 - 11) / (72 * N ^ 2)) +
      (1 + p * (2 * p ^ 2 - 1) / (3 * N) +
        p ^ 2 * (4 * p ^ 4 - 10 * p ^ 2 + 7) / (18 * N ^ 2))) / 2 = gueHigherAvgZero N p) ∧
    ((0 + (N * p + p ^ 2 * (2 * p ^ 2 - 1) / 3 +
        p ^ 3 * (4 * p ^ 4 - 10 * p ^ 2 + 7) / (18 * N))) / 2 = gueHigherAvgTwo N p) ∧
    ((((N ^ 3 * p / 6) * (1 + p * (4 * p ^ 2 + 1) / (6 * N) +
          p ^ 2 * (16 * p ^ 4 - 16 * p ^ 2 - 11) / (72 * N ^ 2) +
          p * (320 * p ^ 8 - 1200 * p ^ 6 + 708 * p ^ 4 + 1265 * p ^ 2 - 756) /
            (6480 * N ^ 3))) +
      ((N ^ 3 * p / 6) * (-1 - 2 * p * (p ^ 2 - 2) / (3 * N) -
          p ^ 2 * (4 * p ^ 4 - 22 * p ^ 2 + 13) / (18 * N ^ 2) -
          p * (20 * p ^ 8 - 210 * p ^ 6 + 483 * p ^ 4 - 385 * p ^ 2 + 54) /
            (405 * N ^ 3)))) / 2 = gueHigherAvgFour N p) := by
  rw [gueHigherAvgZero_def, gueHigherAvgTwo_def, gueHigherAvgFour_def]
  refine ⟨?_, ?_, ?_⟩ <;> [field_simp [hN]; field_simp [hN]; field_simp [hN]] <;> ring

/-- Algebraic factorization through $t^2$: product `(1 + N p t^2 / 2)(1 - p^2 t^2 / 8)
(1 + p(8p^2 - 1)/(12N))` reproduces the formal average at orders $N^0, N^{-1}$ (in $t^0$) and
$N^1, N^0$ (in $t^2$). -/
theorem gueHigherAvg_eq_order_two_factorization {N p : ℝ} (hN : N ≠ 0) (t : ℝ) :
    (1 + N * p * t ^ 2 / 2) * (1 - p ^ 2 * t ^ 2 / 8) * (1 + p * (8 * p ^ 2 - 1) / (12 * N)) =
      ((1 + p * (4 * p ^ 2 + 1) / (6 * N)) + (1 + p * (2 * p ^ 2 - 1) / (3 * N))) / 2 +
        ((0 + (N * p + p ^ 2 * (2 * p ^ 2 - 1) / 3)) / 2 -
          p ^ 3 * (8 * p ^ 2 - 1) / (96 * N)) * t ^ 2 -
        (N * p ^ 3 / 16 * (1 + p * (8 * p ^ 2 - 1) / (12 * N))) * t ^ 4 := by
  field_simp [hN]; ring

/-- Repaired algebraic factorization through $t^4$: `gueFactorOne N p t * gueFactorTwo p t *
gueFactorThree N p t` reproduces the formal average `(Even + Odd) / 2` exactly at `t^0` (orders
`N^0, N⁻¹, N⁻²`), `t^2` (orders `N¹, N^0, N⁻¹`), and `t^4` (orders `N², N¹, N^0`). -/
theorem gueHigherAvg_eq_order_four_factorization {N p : ℝ} (hN : N ≠ 0) (t : ℝ) :
    ∃ (c41 c42 c6 c8 c10 c12 : ℝ),
      gueFactorOne N p t * gueFactorTwo p t * gueFactorThree N p t =
        gueHigherAvgZero N p +
          (gueHigherAvgTwo N p - p ^ 4 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / (1152 * N ^ 2)) *
            t ^ 2 +
          (gueHigherAvgFour N p + c41 / N + c42 / N ^ 2) * t ^ 4 +
          c6 * t ^ 6 + c8 * t ^ 8 + c10 * t ^ 10 + c12 * t ^ 12 := by
  let a2 : ℝ := N * p / 2 - p ^ 2 / 8
  let a4 : ℝ := N ^ 2 * p ^ 2 / 8 - N * p ^ 3 / 16 + p ^ 2 * (p ^ 2 - 2) / 128
  let a6 : ℝ := N * p / 2 * (p ^ 2 * (p ^ 2 - 2) / 128) - N ^ 2 * p ^ 2 / 8 * (p ^ 2 / 8)
  let a8 : ℝ := N ^ 2 * p ^ 2 / 8 * (p ^ 2 * (p ^ 2 - 2) / 128)
  let f301 : ℝ := p * (8 * p ^ 2 - 1) / 12
  let f302 : ℝ := p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / 144
  let f30 : ℝ := 1 + f301 / N + f302 / N ^ 2
  let f32 : ℝ := p ^ 3 / (8 * N)
  let f34 : ℝ := p ^ 2 * (p ^ 2 - 1) / 192
  let c41 : ℝ := -(p ^ 5 / 64) - p ^ 3 / 16 * f302 + (p ^ 2 * (p ^ 2 - 2) / 128) * f301
  let c42 : ℝ := (p ^ 2 * (p ^ 2 - 2) / 128) * f302
  refine ⟨c41, c42, a2 * f34 + a4 * f32 + a6 * f30, a4 * f34 + a6 * f32 + a8 * f30,
    a6 * f34 + a8 * f32, a8 * f34, ?_⟩
  dsimp only [a2, a4, a6, a8, f30, f301, f302, f32, f34, c41, c42]
  rw [gueFactorOne_def, gueFactorTwo_def, gueFactorThree_def, gueHigherAvgZero_def,
    gueHigherAvgTwo_def, gueHigherAvgFour_def]
  field_simp [hN]; ring

/-- Exact uniqueness and non-equivalence with the printed values in `gueFactorThree`: any
candidate coefficients `a` (for $N^{-1} t^2$) and `b` (for $N^0 t^4$) whose product matches
`gueHigherAvgTwo` at order $N^{-1} t^2$ and `gueHigherAvgFour` at order $N^0 t^4$ must equal
`p ^ 3 / 8` and `p ^ 2 * (p ^ 2 - 1) / 192`, both differing from `p * (13 * p ^ 2 - 1) / 96` and
`0` for all `2 ≤ p`. -/
theorem gueFactorThree_coeff_uniqueness (p a b : ℝ) :
    ((p / 2 * (p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / 144) -
        p ^ 2 / 8 * (p * (8 * p ^ 2 - 1) / 12) + a =
      p ^ 3 * (4 * p ^ 4 - 10 * p ^ 2 + 7) / 36) ∧
      (p ^ 2 / 8 * (p ^ 2 * (32 * p ^ 4 - 56 * p ^ 2 + 17) / 144) -
        p ^ 3 / 16 * (p * (8 * p ^ 2 - 1) / 12) +
        p ^ 2 * (p ^ 2 - 2) / 128 + p / 2 * a + b =
      p ^ 2 * (16 * p ^ 6 - 52 * p ^ 4 + 55 * p ^ 2 - 12) / 576)) ↔
    a = p ^ 3 / 8 ∧ b = p ^ 2 * (p ^ 2 - 1) / 192 := by
  constructor
  · rintro ⟨ha, hb⟩; have ha' : a = p ^ 3 / 8 := by linarith
    subst ha'; exact ⟨rfl, by linarith⟩
  · rintro ⟨rfl, rfl⟩; constructor <;> ring

/-- Strict discrepancy between the repaired and printed $F_3$ coefficients for every integer
$p \ge 2$ (while agreeing at $p = 1$). -/
theorem gueFactorThree_repaired_vs_source {p : ℕ} (hp : 2 ≤ p) :
    ((p : ℝ) ^ 3 / 8 ≠ (p : ℝ) * (13 * (p : ℝ) ^ 2 - 1) / 96) ∧
      ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 1) / 192 ≠ 0) := by
  have hp_real : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  refine ⟨fun heq ↦ ?_, by positivity⟩
  exact (by positivity : 0 < (p : ℝ) * ((p : ℝ) ^ 2 - 1) / 96).ne' (by linarith)

/-- Real-power identity `(π * stdSemicircleDensity t) ^ (p ^ 2) = (1 - t^2 / 4) ^ (p^2 / 2)` for
`|t| ≤ 2`. -/
theorem pi_mul_stdSemicircleDensity_pow_eq_rpow (p : ℕ) {t : ℝ} (ht : |t| ≤ 2) :
    (Real.pi * stdSemicircleDensity t) ^ (p ^ 2) = (1 - t ^ 2 / 4) ^ ((p : ℝ) ^ 2 / 2) := by
  rw [pi_mul_stdSemicircleDensity_eq_sqrt, Real.sqrt_eq_rpow]
  have ht2 : t ^ 2 ≤ 4 := by nlinarith [abs_le.mp ht]
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; push_cast; ring

private lemma abs_pow_sub_pow_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) (n : ℕ) :
    |a ^ n - b ^ n| ≤ (n : ℝ) * |a - b| := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ha_pow : |a ^ n| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg a) ha
    calc |a ^ (n + 1) - b ^ (n + 1)|
        = |(a - b) * a ^ n + b * (a ^ n - b ^ n)| := by congr 1; ring
      _ ≤ |a - b| * |a ^ n| + |b| * |a ^ n - b ^ n| := by
          simpa only [abs_mul] using abs_add_le ((a - b) * a ^ n) (b * (a ^ n - b ^ n))
      _ ≤ |a - b| * 1 + 1 * ((n : ℝ) * |a - b|) := by gcongr
      _ = ((n + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

private lemma abs_sqrt_sub_deg4_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.sqrt (1 - t ^ 2 / 4) - (1 - t ^ 2 / 8 - t ^ 4 / 128)| ≤ t ^ 6 / 256 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have ht4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
  set q : ℝ := 1 - t ^ 2 / 8 - t ^ 4 / 128
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsum : 1 ≤ Real.sqrt (1 - t ^ 2 / 4) + q := by
    have : (1 / 2 : ℝ) ≤ q := by dsimp [q]; linarith
    linarith [hhalf ▸ Real.sqrt_le_sqrt (by linarith : (1 / 4 : ℝ) ≤ 1 - t ^ 2 / 4)]
  have hsq : |Real.sqrt (1 - t ^ 2 / 4) - q| * (Real.sqrt (1 - t ^ 2 / 4) + q) =
      |(1 - t ^ 2 / 4) - q ^ 2| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (1 - t ^ 2 / 4) + q by linarith), ← abs_mul,
      show (Real.sqrt (1 - t ^ 2 / 4) - q) * (Real.sqrt (1 - t ^ 2 / 4) + q) =
        Real.sqrt (1 - t ^ 2 / 4) ^ 2 - q ^ 2 by ring, Real.sq_sqrt (by linarith)]
  have hle : |Real.sqrt (1 - t ^ 2 / 4) - q| ≤ |(1 - t ^ 2 / 4) - q ^ 2| := by
    nlinarith [abs_nonneg (Real.sqrt (1 - t ^ 2 / 4) - q)]
  rw [show (1 - t ^ 2 / 4) - q ^ 2 = -((1 / 8 + 1 / 64 * (t ^ 2 / 4)) * (t ^ 2 / 4) ^ 3)
    by dsimp [q]; ring, abs_neg,
    abs_of_nonneg (show 0 ≤ (1 / 8 + 1 / 64 * (t ^ 2 / 4)) * (t ^ 2 / 4) ^ 3 by positivity)] at hle
  exact hle.trans (calc (1 / 8 + 1 / 64 * (t ^ 2 / 4)) * (t ^ 2 / 4) ^ 3
      ≤ (1 / 4) * (t ^ 2 / 4) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = t ^ 6 / 256 := by ring)

private lemma abs_deg4_pow_sub_taylorFour_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(1 - t ^ 2 / 8 - t ^ 4 / 128) ^ n -
        (1 - (n : ℝ) * t ^ 2 / 8 + (n : ℝ) * ((n : ℝ) - 2) * t ^ 4 / 128)| ≤
      (2 ^ n + ((n * (n - 1) : ℕ) : ℝ)) * t ^ 6 := by
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have ht4 : t ^ 4 ≤ t ^ 2 := by nlinarith [sq_nonneg t]
  set u : ℝ := -(t ^ 2 / 8 + t ^ 4 / 128)
  have hu_le : |u| ≤ t ^ 2 := by
    dsimp [u]; rw [abs_neg, abs_of_nonneg (by positivity)]; linarith [sq_nonneg t]
  have hu_one : |u| ≤ 1 := hu_le.trans ht2
  have hadd : (1 - t ^ 2 / 8 - t ^ 4 / 128) ^ n =
      ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * u ^ i := by
    rw [show (1 - t ^ 2 / 8 - t ^ 4 / 128 : ℝ) = u + 1 by dsimp [u]; ring, add_pow]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [one_pow, mul_one, mul_comm]
  rw [hadd]; rcases n with _ | _ | n
  · simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right, pow_zero, Nat.cast_one,
      mul_one, Nat.cast_zero, zero_mul, zero_div, sub_zero, add_zero, sub_self, abs_zero]
    positivity
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right,
      Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one, mul_one]
    rw [show 1 + 1 * u - (1 - 1 * t ^ 2 / 8 + 1 * (1 - 2) * t ^ 4 / 128) = (0 : ℝ) by
      dsimp [u]; ring, abs_zero]; positivity
  · have hsplit : (∑ i ∈ Finset.range (n + 2 + 1), ((n + 2).choose i : ℝ) * u ^ i) =
        1 + ((n + 2 : ℕ) : ℝ) * u + (((n + 2).choose 2 : ℕ) : ℝ) * u ^ 2 +
          ∑ j ∈ Finset.range n, ((n + 2).choose (j + 3) : ℝ) * u ^ (j + 3) := by
      rw [show n + 2 + 1 = 3 + n by omega, Finset.sum_range_add, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one]
      simp only [Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one]
      simp_rw [Nat.add_comm 3]
      ring
    have hc2 : (((n + 2).choose 2 : ℕ) : ℝ) = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 := by
      have h : (n + 2).choose 2 * 2 = (n + 2) * (n + 1) := by
        rw [Nat.choose_two_right, Nat.div_mul_cancel (even_iff_two_dvd.mp
          (Nat.even_mul_pred_self (n + 2))), show n + 2 - 1 = n + 1 by omega]
      linarith [show (((n + 2).choose 2 : ℕ) : ℝ) * 2 = ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)
        from by exact_mod_cast h]
    have hlow : 1 + ((n + 2 : ℕ) : ℝ) * u + (((n + 2).choose 2 : ℕ) : ℝ) * u ^ 2 -
          (1 - ((n + 2 : ℕ) : ℝ) * t ^ 2 / 8 +
            ((n + 2 : ℕ) : ℝ) * (((n + 2 : ℕ) : ℝ) - 2) * t ^ 4 / 128) =
        (((n + 2).choose 2 : ℕ) : ℝ) * (t ^ 6 / 512 + t ^ 8 / 16384) := by
      rw [hc2]; dsimp [u]; push_cast; ring
    have hlow_bd : |(((n + 2).choose 2 : ℕ) : ℝ) * (t ^ 6 / 512 + t ^ 8 / 16384)| ≤
        (((n + 2) * (n + 1) : ℕ) : ℝ) * t ^ 6 := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (by positivity), hc2]
      have hfac : t ^ 6 / 512 + t ^ 8 / 16384 ≤ t ^ 6 := by nlinarith [pow_nonneg (sq_nonneg t) 3]
      calc (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) / 2) * (t ^ 6 / 512 + t ^ 8 / 16384)
          ≤ (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ)) * t ^ 6 :=
            mul_le_mul (by
              have hnn : (0 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by positivity
              linarith) hfac (by positivity) (by positivity)
        _ = (((n + 2) * (n + 1) : ℕ) : ℝ) * t ^ 6 := by push_cast; ring
    have htail_bd : |∑ j ∈ Finset.range n, ((n + 2).choose (j + 3) : ℝ) * u ^ (j + 3)| ≤
        2 ^ (n + 2) * t ^ 6 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ j ∈ Finset.range n, |((n + 2).choose (j + 3) : ℝ) * u ^ (j + 3)| ≤
          ((n + 2).choose (j + 3) : ℝ) * t ^ 6 := fun j _ ↦ by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, pow_add]
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        calc |u| ^ j * |u| ^ 3 ≤ 1 * (t ^ 2) ^ 3 := mul_le_mul
              (pow_le_one₀ (abs_nonneg u) hu_one) (pow_le_pow_left₀ (abs_nonneg u) hu_le 3)
              (by positivity) zero_le_one
          _ = t ^ 6 := by ring
      calc ∑ j ∈ Finset.range n, |((n + 2).choose (j + 3) : ℝ) * u ^ (j + 3)|
          ≤ (∑ j ∈ Finset.range n, ((n + 2).choose (j + 3) : ℝ)) * t ^ 6 := by
            rw [Finset.sum_mul]; exact Finset.sum_le_sum hterm
        _ ≤ (∑ i ∈ Finset.range (n + 2 + 1), ((n + 2).choose i : ℝ)) * t ^ 6 := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [show n + 2 + 1 = 3 + n by omega, Finset.sum_range_add]; simp_rw [Nat.add_comm 3]
            exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        _ = 2 ^ (n + 2) * t ^ 6 := by norm_cast; rw [Nat.sum_range_choose]
    rw [hsplit, show ∀ A B C : ℝ, (A + B) - C = (A - C) + B from fun _ _ _ ↦ by ring, hlow]
    calc |(((n + 2).choose 2 : ℕ) : ℝ) * (t ^ 6 / 512 + t ^ 8 / 16384) +
            ∑ j ∈ Finset.range n, ((n + 2).choose (j + 3) : ℝ) * u ^ (j + 3)|
        ≤ (((n + 2) * (n + 1) : ℕ) : ℝ) * t ^ 6 + 2 ^ (n + 2) * t ^ 6 :=
          (abs_add_le _ _).trans (add_le_add hlow_bd htail_bd)
      _ = (2 ^ (n + 2) + (((n + 2) * (n + 2 - 1) : ℕ) : ℝ)) * t ^ 6 := by
          rw [show n + 2 - 1 = n + 1 by omega]; ring

/-- Quantitative $\mathcal{O}(t^6)$ Taylor bound for $(\pi \rho_{\mathrm{sc}}(t))^{p^2}$ at its
degree-4 Taylor polynomial $1 - \frac{p^2}{8} t^2 + \frac{p^2(p^2 - 2)}{128} t^4$ on
`|t| ≤ 1`. -/
theorem abs_pi_mul_stdSemicircleDensity_pow_sub_taylorFour_le (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) -
          (1 - (p : ℝ) ^ 2 * t ^ 2 / 8 +
            (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) * t ^ 4 / 128)| ≤ C * t ^ 6 := by
  let n : ℕ := p ^ 2
  refine ⟨(n : ℝ) / 256 + (2 ^ n + ((n * (n - 1) : ℕ) : ℝ)), by positivity, fun t ht ↦ ?_⟩
  rw [pi_mul_stdSemicircleDensity_eq_sqrt]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have ht4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
  have ha1 : |Real.sqrt (1 - t ^ 2 / 4)| ≤ 1 :=
    abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (1 - t ^ 2 / 4)],
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [sq_nonneg t]⟩⟩
  have hb1 : |1 - t ^ 2 / 8 - t ^ 4 / 128| ≤ 1 :=
    abs_le.mpr ⟨by linarith, by linarith [sq_nonneg t, sq_nonneg (t ^ 2)]⟩
  have hpow := abs_pow_sub_pow_le ha1 hb1 n
  have h1 : |Real.sqrt (1 - t ^ 2 / 4) ^ n - (1 - t ^ 2 / 8 - t ^ 4 / 128) ^ n| ≤
      (n : ℝ) / 256 * t ^ 6 :=
    hpow.trans (calc (n : ℝ) * |Real.sqrt (1 - t ^ 2 / 4) - (1 - t ^ 2 / 8 - t ^ 4 / 128)|
        ≤ (n : ℝ) * (t ^ 6 / 256) :=
          mul_le_mul_of_nonneg_left (abs_sqrt_sub_deg4_le ht) (Nat.cast_nonneg n)
      _ = (n : ℝ) / 256 * t ^ 6 := by ring)
  have h2 := abs_deg4_pow_sub_taylorFour_le n ht
  rw [show (n : ℝ) = (p : ℝ) ^ 2 by dsimp [n]; push_cast; ring] at h2
  calc |Real.sqrt (1 - t ^ 2 / 4) ^ (p ^ 2) -
          (1 - (p : ℝ) ^ 2 * t ^ 2 / 8 + (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) * t ^ 4 / 128)|
      = |(Real.sqrt (1 - t ^ 2 / 4) ^ n - (1 - t ^ 2 / 8 - t ^ 4 / 128) ^ n) +
          ((1 - t ^ 2 / 8 - t ^ 4 / 128) ^ n -
            (1 - (p : ℝ) ^ 2 * t ^ 2 / 8 + (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) * t ^ 4 / 128))| :=
          by dsimp [n]; ring_nf
    _ ≤ ((n : ℝ) / 256 + (2 ^ n + ((n * (n - 1) : ℕ) : ℝ))) * t ^ 6 := by
          linarith [(abs_add_le _ _).trans (add_le_add h1 h2)]

/-- Quantitative $\mathcal{O}(t^4)$ Taylor bound for $(\pi \rho_{\mathrm{sc}}(t))^{p^2}$ at its
degree-2 Taylor polynomial $1 - \frac{p^2}{8} t^2$ on `|t| ≤ 1`. -/
theorem abs_pi_mul_stdSemicircleDensity_pow_sub_taylorTwo_le (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 →
      |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - (1 - (p : ℝ) ^ 2 * t ^ 2 / 8)| ≤
        C * t ^ 4 := by
  obtain ⟨C₄, hC₄, hbd⟩ := abs_pi_mul_stdSemicircleDensity_pow_sub_taylorFour_le p
  refine ⟨C₄ + |(p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128|, by positivity, fun t ht ↦ ?_⟩
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have ht6 : t ^ 6 ≤ t ^ 4 := by nlinarith [pow_nonneg (sq_nonneg t) 2]
  have hterm : |((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128) * t ^ 4| =
      |(p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128| * t ^ 4 := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ t ^ 4 by positivity)]
  calc |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - (1 - (p : ℝ) ^ 2 * t ^ 2 / 8)|
      = |((Real.pi * stdSemicircleDensity t) ^ (p ^ 2) -
            (1 - (p : ℝ) ^ 2 * t ^ 2 / 8 + (p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) * t ^ 4 / 128)) +
          ((p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128) * t ^ 4| := by congr 1; ring
    _ ≤ C₄ * t ^ 6 + |(p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128| * t ^ 4 :=
          (abs_add_le _ _).trans (add_le_add (hbd t ht) hterm.le)
    _ ≤ (C₄ + |(p : ℝ) ^ 2 * ((p : ℝ) ^ 2 - 2) / 128|) * t ^ 4 := by
          linarith [mul_le_mul_of_nonneg_left ht6 hC₄]

/-- Derivative of $t \mapsto (\pi \rho_{\mathrm{sc}}(t))^{p^2}$ at $t = 0$ vanishes. -/
theorem hasDerivAt_pi_mul_stdSemicircleDensity_pow_zero (p : ℕ) :
    HasDerivAt (fun t : ℝ ↦ (Real.pi * stdSemicircleDensity t) ^ (p ^ 2)) 0 0 := by
  obtain ⟨C, hC, hbd⟩ := abs_pi_mul_stdSemicircleDensity_pow_sub_taylorTwo_le p
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hval0 : (Real.pi * stdSemicircleDensity 0) ^ (p ^ 2) = 1 := by
    simp [stdSemicircleDensity_zero]
  simp_rw [zero_add, hval0, smul_eq_mul, mul_zero, sub_zero]
  refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
  have hpos : 0 < C + |(p : ℝ) ^ 2 / 8| + 1 := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min zero_lt_one (div_pos hc hpos))]
    with t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
  have ht1 : |t| ≤ 1 := ht.le.trans (min_le_left _ _)
  have ht4 : t ^ 4 ≤ t ^ 2 := by
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht1]
    nlinarith [sq_nonneg t]
  have hlin : |1 - (p : ℝ) ^ 2 * t ^ 2 / 8 - 1| = |(p : ℝ) ^ 2 / 8| * t ^ 2 := by
    rw [show 1 - (p : ℝ) ^ 2 * t ^ 2 / 8 - 1 = -(((p : ℝ) ^ 2 / 8) * t ^ 2) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sq_nonneg t)]
  have htri : |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - 1| ≤
      (C + |(p : ℝ) ^ 2 / 8|) * t ^ 2 := by
    calc |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - 1|
        = |((Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - (1 - (p : ℝ) ^ 2 * t ^ 2 / 8)) +
            (1 - (p : ℝ) ^ 2 * t ^ 2 / 8 - 1)| := by congr 1; ring
      _ ≤ C * t ^ 4 + |(p : ℝ) ^ 2 / 8| * t ^ 2 :=
            (abs_add_le _ _).trans (add_le_add (hbd t ht1) hlin.le)
      _ ≤ (C + |(p : ℝ) ^ 2 / 8|) * t ^ 2 := by linarith [mul_le_mul_of_nonneg_left ht4 hC]
  have ht_bd : (C + |(p : ℝ) ^ 2 / 8|) * |t| ≤ c := by
    calc (C + |(p : ℝ) ^ 2 / 8|) * |t|
        ≤ (C + |(p : ℝ) ^ 2 / 8| + 1) * |t| := by nlinarith [abs_nonneg t]
      _ ≤ (C + |(p : ℝ) ^ 2 / 8| + 1) * (c / (C + |(p : ℝ) ^ 2 / 8| + 1)) :=
          mul_le_mul_of_nonneg_left (ht.le.trans (min_le_right _ _)) hpos.le
      _ = c := mul_div_cancel₀ c hpos.ne'
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |(Real.pi * stdSemicircleDensity t) ^ (p ^ 2) - 1|
      ≤ (C + |(p : ℝ) ^ 2 / 8|) * t ^ 2 := htri
    _ = ((C + |(p : ℝ) ^ 2 / 8|) * |t|) * |t| := by rw [← sq_abs t, sq]; ring
    _ ≤ c * |t| := mul_le_mul_of_nonneg_right ht_bd (abs_nonneg t)

end HigherMoments

end Papers.arxiv_2106_11743

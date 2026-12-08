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
public import Papers.arxiv_2106_11743.FactorialAsymptotics
public import Papers.arxiv_2106_11743.SecondMoment

import Mathlib.Tactic.Positivity

/-!
# Second Moment of GUE Characteristic Polynomials: Asymptotics and Semicircle Limit

Formalization of the large-$N$ second-moment expansions and semicircle comparison in Section 4.2.1
(`\label{sec:second moment}`, eqs. (4.19)–(4.21)) and Appendix B
(`\label{app:more about second moment}`, eqs. (B.9)–(B.12)) of Jonnadula, Keating, and Mezzadri
(`arXiv:2106.11743v1`):
1. Exact convergent power series of
   $\exp(-N t^2 / 2)\,\mathbb{E}_N^{(H)}[\det(t - M)^2]$ for even $N = 2m$ and odd $N = 2m + 1$
   (building on the exact finite-$N$ formulas of `Papers.arxiv_2106_11743.SecondMoment`, where
   eq. (B.8) at `moments_v7.tex:921` uses the repaired odd-$N$ diagonal indicator `Odd k`).
2. Eqs. (4.21) & (B.10)–(B.11): large-$N$ asymptotic expansions of the normalized $t^{2k}$
   coefficients ($0 \le k \le 5$) for even and odd $N$ up to $\mathcal{O}(N^{-1})$.
3. Eqs. (4.19)–(4.20) & (B.12): exact cancellation of all $N$-dependent terms upon averaging the
   even-$N$ and odd-$N$ asymptotic polynomials to
   $1 - \frac{1}{8} t^2 - \frac{1}{128} t^4 - \frac{1}{1024} t^6 - \frac{5}{32768} t^8 -
   \frac{7}{262144} t^{10}$, and quantitative Taylor comparison with
   $\pi \rho_{\mathrm{sc}}(t) = \sqrt{1 - t^2 / 4}$ on `ProbabilityTheory.stdSemicircleDensity`.

All declarations are proved under standard Lean axioms.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Eqs. (4.19)–(4.21) & (B.9)–(B.12): Exponential power series & semicircle limit -/

section AsymptoticsSemicircle

/-- Normalized coefficient of $t^{2k}$ in
$(2N)^{-1} e^{N - N t^2 / 2} \mathbb{E}_N^{(H)}[\det(t - M)^2]$ for even $N = 2m$. -/
noncomputable def secondMomentExpCoeffEven (m k : ℕ) : ℝ :=
  (((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ) /
      (Real.exp (-((2 * m : ℕ) : ℝ)) * (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m + 1))) *
    ∑ r ∈ Finset.range (min k (2 * m) + 1),
      (-((2 * m : ℕ) : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) *
        (secondMomentEvenNormCoeff m r : ℝ)

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentExpCoeffEven`. -/
theorem secondMomentExpCoeffEven_def (m k : ℕ) :
    secondMomentExpCoeffEven m k =
      (((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ) /
          (Real.exp (-((2 * m : ℕ) : ℝ)) * (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m + 1))) *
        ∑ r ∈ Finset.range (min k (2 * m) + 1),
          (-((2 * m : ℕ) : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) *
            (secondMomentEvenNormCoeff m r : ℝ) := by rfl

/-- Normalized coefficient of $t^{2k}$ in
$(2N)^{-1} e^{N - N t^2 / 2} \mathbb{E}_N^{(H)}[\det(t - M)^2]$ for odd $N = 2m + 1$. -/
noncomputable def secondMomentExpCoeffOdd (m k : ℕ) : ℝ :=
  (((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ) /
      ((-1 : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ)) *
        (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 2))) *
    ∑ r ∈ Finset.range (min k (2 * m + 1) + 1),
      (-((2 * m + 1 : ℕ) : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) *
        (secondMomentOddNormCoeff m r : ℝ)

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentExpCoeffOdd`. -/
theorem secondMomentExpCoeffOdd_def (m k : ℕ) :
    secondMomentExpCoeffOdd m k =
      (((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ) /
          ((-1 : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ)) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 2))) *
        ∑ r ∈ Finset.range (min k (2 * m + 1) + 1),
          (-((2 * m + 1 : ℕ) : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) *
            (secondMomentOddNormCoeff m r : ℝ) := by rfl

private lemma hasSum_exp_mul_finset_sum (a : ℝ) (M : ℕ) (c : ℕ → ℝ) (t : ℝ) :
    HasSum (fun k : ℕ ↦ (∑ r ∈ Finset.range (min k M + 1),
        (a ^ (k - r) / ((k - r).factorial : ℝ)) * c r) * t ^ (2 * k))
      (Real.exp (a * t ^ 2) * ∑ r ∈ Finset.range (M + 1), c r * t ^ (2 * r)) := by
  have hexp : HasSum (fun s : ℕ ↦ (a * t ^ 2) ^ s / (s.factorial : ℝ)) (Real.exp (a * t ^ 2)) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp (a * t ^ 2)
  have hterm : ∀ r ∈ Finset.range (M + 1), HasSum (fun k : ℕ ↦
      if r ≤ k then (a ^ (k - r) / ((k - r).factorial : ℝ)) * c r * t ^ (2 * k) else 0)
      (Real.exp (a * t ^ 2) * (c r * t ^ (2 * r))) := by
    intro r _; rw [← hasSum_nat_add_iff' r]
    simp only [Nat.le_add_left, ite_true, Nat.add_sub_cancel]
    have h0 : ∑ x ∈ Finset.range r,
        (if r ≤ x then (a ^ (x - r) / ((x - r).factorial : ℝ)) * c r * t ^ (2 * x) else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hx))
    have hfn : (fun n : ℕ ↦ (a ^ n / (n.factorial : ℝ)) * c r * t ^ (2 * (n + r))) =
        fun n : ℕ ↦ ((a * t ^ 2) ^ n / (n.factorial : ℝ)) * (c r * t ^ (2 * r)) := by
      ext n; rw [mul_pow, mul_add, pow_add, pow_mul, pow_mul]; ring
    rw [h0, sub_zero, hfn]; exact hexp.mul_right _
  have hsum := hasSum_sum hterm; rw [← Finset.mul_sum] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [Finset.sum_mul, ← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right k M)))
    (fun r hr hnot ↦ ite_eq_right fun h ↦ hnot (Finset.mem_range.mpr
      (Nat.lt_succ_of_le (le_min h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))))))]
  exact Finset.sum_congr rfl fun r hr ↦
    (ite_eq_left ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)).trans (min_le_left k M))).symm

private lemma hasSum_scaled_exp_series {N : ℕ} {B D pref scale : ℝ} (c : ℕ → ℝ) (t : ℝ)
    (hBD : scale * (B / D) = pref) (I : ℝ)
    (hI : I = pref * ∑ r ∈ Finset.range (N + 1), c r * t ^ (2 * r)) :
    HasSum (fun k : ℕ ↦ scale * ((B / D) * ∑ r ∈ Finset.range (min k N + 1),
        (-(N : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) * c r) * t ^ (2 * k))
      (Real.exp (-(N : ℝ) * t ^ 2 / 2) * I) := by
  rw [hI, show -(N : ℝ) * t ^ 2 / 2 = (-(N : ℝ) / 2) * t ^ 2 by ring]
  have hs := (hasSum_exp_mul_finset_sum (-(N : ℝ) / 2) N c t).mul_left pref
  rw [show pref * (Real.exp ((-(N : ℝ) / 2) * t ^ 2) *
      ∑ r ∈ Finset.range (N + 1), c r * t ^ (2 * r)) = Real.exp ((-(N : ℝ) / 2) * t ^ 2) *
      (pref * ∑ r ∈ Finset.range (N + 1), c r * t ^ (2 * r)) by ring] at hs
  exact hs.congr_fun fun k ↦ by
    rw [← mul_assoc _ _ (t ^ (2 * k)), ← mul_assoc scale, hBD, mul_assoc]

/-- Exact convergent power series expansion of
$\exp(-m t^2)\,\mathbb{E}_{2m}^{(H)}[\det(t - M)^2]$ for even $N = 2m$ ($1 \le m$). -/
theorem hasSum_secondMomentExpCoeffEven {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    HasSum
      (fun k : ℕ ↦ (2 * ((2 * m : ℕ) : ℝ) * Real.exp (-((2 * m : ℕ) : ℝ))) *
        secondMomentExpCoeffEven m k * t ^ (2 * k))
      (Real.exp (-((2 * m : ℕ) : ℝ) * t ^ 2 / 2) *
        (∫ g, (((t : ℂ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
          gaussianEnsemble 2 (2 * m) g).det) ^ 2 ∂(gaussianMatrixMeasure (2 * m))).re) := by
  have hm_pos : (0 : ℝ) < (2 * ((2 * m : ℕ) : ℝ)) := by positivity
  have hexp_ne : Real.exp (-((2 * m : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hBD : (2 * ((2 * m : ℕ) : ℝ) * Real.exp (-((2 * m : ℕ) : ℝ))) *
      (((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ) /
        (Real.exp (-((2 * m : ℕ) : ℝ)) * (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m + 1))) =
      ((-(1 / (2 * ((2 * m : ℕ) : ℝ)))) ^ (2 * m) *
        ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ)) := by
    rw [neg_pow, one_div, inv_pow, Even.neg_one_pow (even_two_mul m), one_mul, pow_succ]
    field_simp [hm_pos.ne', hexp_ne]
  have hre : (∫ g, (((t : ℂ) • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
        gaussianEnsemble 2 (2 * m) g).det) ^ 2 ∂(gaussianMatrixMeasure (2 * m))).re =
      ((-(1 / (2 * ((2 * m : ℕ) : ℝ)))) ^ (2 * m) *
          ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ)) *
        ∑ r ∈ Finset.range (2 * m + 1), (secondMomentEvenNormCoeff m r : ℝ) * t ^ (2 * r) := by
    have h0 := congrArg Complex.re (integral_det_sq_gaussianEnsemble_two_even hm (t : ℂ))
    rwa [show ((-(1 / (2 * ((2 * m : ℕ) : ℂ)))) ^ (2 * m) *
        ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range (2 * m + 1),
          (-2 * ((2 * m : ℕ) : ℂ)) ^ k * (secondMomentEvenTerm m k : ℂ) * (t : ℂ) ^ (2 * k)) =
      ((((-(1 / (2 * ((2 * m : ℕ) : ℝ)))) ^ (2 * m) *
          ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ)) *
        ∑ r ∈ Finset.range (2 * m + 1),
          (secondMomentEvenNormCoeff m r : ℝ) * t ^ (2 * r) : ℝ) : ℂ) by
      simp only [secondMomentEvenNormCoeff_def]; push_cast; rfl, Complex.ofReal_re] at h0
  exact hasSum_scaled_exp_series (fun r ↦ (secondMomentEvenNormCoeff m r : ℝ)) t hBD _ hre

/-- Exact convergent power series expansion of
$\exp(-(2m + 1) t^2 / 2)\,\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^2]$ for odd $N = 2m + 1$. -/
theorem hasSum_secondMomentExpCoeffOdd (m : ℕ) (t : ℝ) :
    HasSum
      (fun k : ℕ ↦ (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ))) *
        secondMomentExpCoeffOdd m k * t ^ (2 * k))
      (Real.exp (-((2 * m + 1 : ℕ) : ℝ) * t ^ 2 / 2) *
        (∫ g, (((t : ℂ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
          gaussianEnsemble 2 (2 * m + 1) g).det) ^ 2
            ∂(gaussianMatrixMeasure (2 * m + 1))).re) := by
  have hm_pos : (0 : ℝ) < (2 * ((2 * m + 1 : ℕ) : ℝ)) := by positivity
  have hexp_ne : Real.exp (-((2 * m + 1 : ℕ) : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
  have hBD : (2 * ((2 * m + 1 : ℕ) : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ))) *
      (((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ) /
        ((-1 : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ)) *
          (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 2))) =
      ((-(1 / (2 * ((2 * m + 1 : ℕ) : ℝ)))) ^ (2 * m + 1) *
        ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ)) := by
    rw [neg_pow, one_div, inv_pow, Odd.neg_one_pow ⟨m, rfl⟩,
      show 2 * m + 2 = (2 * m + 1) + 1 by omega, pow_succ]
    field_simp [hm_pos.ne', hexp_ne]
  have hre : (∫ g, (((t : ℂ) • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
        gaussianEnsemble 2 (2 * m + 1) g).det) ^ 2 ∂(gaussianMatrixMeasure (2 * m + 1))).re =
      ((-(1 / (2 * ((2 * m + 1 : ℕ) : ℝ)))) ^ (2 * m + 1) *
          ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ)) *
        ∑ r ∈ Finset.range (2 * m + 2), (secondMomentOddNormCoeff m r : ℝ) * t ^ (2 * r) := by
    have h0 := congrArg Complex.re (integral_det_sq_gaussianEnsemble_two_odd m (t : ℂ))
    rwa [show ((-(1 / (2 * ((2 * m + 1 : ℕ) : ℂ)))) ^ (2 * m + 1) *
        ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range (2 * m + 2),
          (-2 * ((2 * m + 1 : ℕ) : ℂ)) ^ k * (secondMomentOddTerm m k : ℂ) * (t : ℂ) ^ (2 * k)) =
      ((((-(1 / (2 * ((2 * m + 1 : ℕ) : ℝ)))) ^ (2 * m + 1) *
          ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ)) *
        ∑ r ∈ Finset.range (2 * m + 2),
          (secondMomentOddNormCoeff m r : ℝ) * t ^ (2 * r) : ℝ) : ℂ) by
      simp only [secondMomentOddNormCoeff_def]; push_cast; rfl, Complex.ofReal_re] at h0
  exact hasSum_scaled_exp_series (fun r ↦ (secondMomentOddNormCoeff m r : ℝ)) t hBD _ hre

/-- Asymptotic polynomial $P_k^{\mathrm{even}}(x)$ in $N = x$ for the normalized coefficient of
$t^{2k}$ at even matrix dimensions ($0 \le k \le 5$). -/
noncomputable def secondMomentAsympEvenPoly (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => -5 / 12 - 1 / 2 * x
  | 2 => -811 / 77760 + 17 / 216 * x + 19 / 72 * x ^ 2 + 1 / 6 * x ^ 3
  | 3 => -640879 / 587865600 + 799 / 1749600 * x - 3667 / 291600 * x ^ 2 -
      323 / 6480 * x ^ 3 - 31 / 540 * x ^ 4 - 1 / 45 * x ^ 5
  | 4 => -2760187979 / 17777055744000 + 1294507 / 92588832000 * x -
      19699 / 411505920 * x ^ 2 + 76831 / 48988800 * x ^ 3 + 111283 / 16329600 * x ^ 4 +
      83 / 9072 * x ^ 5 + 43 / 7560 * x ^ 6 + 1 / 630 * x ^ 7
  | 5 => -757840577109731 / 28510842002227200000 + 81737203 / 299987815680000 * x -
      6456383 / 4999796928000 * x ^ 2 + 38977997 / 8332994880000 * x ^ 3 -
      14342549 / 92588832000 * x ^ 4 - 633779 / 881798400 * x ^ 5 -
      203579 / 183708000 * x ^ 6 - 1661 / 2041200 * x ^ 7 - 11 / 34020 * x ^ 8 -
      1 / 14175 * x ^ 9
  | _ => 0

/-- Asymptotic polynomial $P_k^{\mathrm{odd}}(x)$ in $N = x$ for the normalized coefficient of
$t^{2k}$ at odd matrix dimensions ($0 \le k \le 5$). -/
noncomputable def secondMomentAsympOddPoly (k : ℕ) (x : ℝ) : ℝ :=
  match k with
  | 0 => 1
  | 1 => 1 / 6 + 1 / 2 * x
  | 2 => -101 / 19440 - 17 / 216 * x - 19 / 72 * x ^ 2 - 1 / 6 * x ^ 3
  | 3 => -15853 / 18370800 - 799 / 1749600 * x + 3667 / 291600 * x ^ 2 +
      323 / 6480 * x ^ 3 + 31 / 540 * x ^ 4 + 1 / 45 * x ^ 5
  | 4 => -166558681 / 1111065984000 - 1294507 / 92588832000 * x +
      19699 / 411505920 * x ^ 2 - 76831 / 48988800 * x ^ 3 - 111283 / 16329600 * x ^ 4 -
      83 / 9072 * x ^ 5 - 43 / 7560 * x ^ 6 - 1 / 630 * x ^ 7
  | 5 => -11950041519721 / 445481906284800000 - 81737203 / 299987815680000 * x +
      6456383 / 4999796928000 * x ^ 2 - 38977997 / 8332994880000 * x ^ 3 +
      14342549 / 92588832000 * x ^ 4 + 633779 / 881798400 * x ^ 5 +
      203579 / 183708000 * x ^ 6 + 1661 / 2041200 * x ^ 7 + 11 / 34020 * x ^ 8 +
      1 / 14175 * x ^ 9
  | _ => 0

@[simp] theorem secondMomentAsympEvenPoly_zero (x : ℝ) :
    secondMomentAsympEvenPoly 0 x = 1 := by rfl
@[simp] theorem secondMomentAsympEvenPoly_one (x : ℝ) :
    secondMomentAsympEvenPoly 1 x = -5 / 12 - 1 / 2 * x := by rfl
@[simp] theorem secondMomentAsympEvenPoly_two (x : ℝ) :
    secondMomentAsympEvenPoly 2 x =
      -811 / 77760 + 17 / 216 * x + 19 / 72 * x ^ 2 + 1 / 6 * x ^ 3 := by rfl
@[simp] theorem secondMomentAsympEvenPoly_three (x : ℝ) :
    secondMomentAsympEvenPoly 3 x =
      -640879 / 587865600 + 799 / 1749600 * x - 3667 / 291600 * x ^ 2 -
        323 / 6480 * x ^ 3 - 31 / 540 * x ^ 4 - 1 / 45 * x ^ 5 := by rfl
@[simp] theorem secondMomentAsympEvenPoly_four (x : ℝ) :
    secondMomentAsympEvenPoly 4 x =
      -2760187979 / 17777055744000 + 1294507 / 92588832000 * x -
        19699 / 411505920 * x ^ 2 + 76831 / 48988800 * x ^ 3 + 111283 / 16329600 * x ^ 4 +
        83 / 9072 * x ^ 5 + 43 / 7560 * x ^ 6 + 1 / 630 * x ^ 7 := by rfl
@[simp] theorem secondMomentAsympEvenPoly_five (x : ℝ) :
    secondMomentAsympEvenPoly 5 x =
      -757840577109731 / 28510842002227200000 + 81737203 / 299987815680000 * x -
        6456383 / 4999796928000 * x ^ 2 + 38977997 / 8332994880000 * x ^ 3 -
        14342549 / 92588832000 * x ^ 4 - 633779 / 881798400 * x ^ 5 -
        203579 / 183708000 * x ^ 6 - 1661 / 2041200 * x ^ 7 - 11 / 34020 * x ^ 8 -
        1 / 14175 * x ^ 9 := by rfl
@[simp] theorem secondMomentAsympOddPoly_zero (x : ℝ) :
    secondMomentAsympOddPoly 0 x = 1 := by rfl
@[simp] theorem secondMomentAsympOddPoly_one (x : ℝ) :
    secondMomentAsympOddPoly 1 x = 1 / 6 + 1 / 2 * x := by rfl
@[simp] theorem secondMomentAsympOddPoly_two (x : ℝ) :
    secondMomentAsympOddPoly 2 x =
      -101 / 19440 - 17 / 216 * x - 19 / 72 * x ^ 2 - 1 / 6 * x ^ 3 := by rfl
@[simp] theorem secondMomentAsympOddPoly_three (x : ℝ) :
    secondMomentAsympOddPoly 3 x =
      -15853 / 18370800 - 799 / 1749600 * x + 3667 / 291600 * x ^ 2 +
        323 / 6480 * x ^ 3 + 31 / 540 * x ^ 4 + 1 / 45 * x ^ 5 := by rfl
@[simp] theorem secondMomentAsympOddPoly_four (x : ℝ) :
    secondMomentAsympOddPoly 4 x =
      -166558681 / 1111065984000 - 1294507 / 92588832000 * x +
        19699 / 411505920 * x ^ 2 - 76831 / 48988800 * x ^ 3 - 111283 / 16329600 * x ^ 4 -
        83 / 9072 * x ^ 5 - 43 / 7560 * x ^ 6 - 1 / 630 * x ^ 7 := by rfl
@[simp] theorem secondMomentAsympOddPoly_five (x : ℝ) :
    secondMomentAsympOddPoly 5 x =
      -11950041519721 / 445481906284800000 - 81737203 / 299987815680000 * x +
        6456383 / 4999796928000 * x ^ 2 - 38977997 / 8332994880000 * x ^ 3 +
        14342549 / 92588832000 * x ^ 4 + 633779 / 881798400 * x ^ 5 +
        203579 / 183708000 * x ^ 6 + 1661 / 2041200 * x ^ 7 + 11 / 34020 * x ^ 8 +
        1 / 14175 * x ^ 9 := by rfl

private lemma sum_range_ite_add_lt {α : Type*} [AddCommMonoid α] (m : ℕ) (h : m ≤ 10)
    (f : ℕ → α) :
    (∑ d ∈ Finset.range 10, if d + m < 10 then f d else 0) =
      ∑ d ∈ Finset.range (10 - m), f d := by
  rw [← Finset.sum_subset (Finset.range_mono (by omega : 10 - m ≤ 10))
    (fun _ _ hnot ↦ ite_eq_right (fun hlt ↦ hnot (Finset.mem_range.mpr (by omega))))]
  exact Finset.sum_congr rfl fun d hd ↦ ite_eq_left (by have := Finset.mem_range.mp hd; omega)

private lemma abs_mul_poly_sub_nonneg_part_le
    {R : ℕ → ℝ} {x : ℕ → ℝ} (a q : ℕ → ℝ) {N₀ C₀ : ℝ} (hN₀ : 1 ≤ N₀) (hC₀ : 0 ≤ C₀)
    (hR : ∀ m, N₀ ≤ x m → |R m - ∑ i ∈ Finset.range 10, a i / (x m) ^ i| ≤ C₀ / (x m) ^ 10) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m, N₀ ≤ x m →
      |R m * (∑ j ∈ Finset.range 10, q j * (x m) ^ j) -
        ∑ d ∈ Finset.range 10, (∑ i ∈ Finset.range (10 - d), a i * q (i + d)) * (x m) ^ d| ≤
          C / x m := by
  let Q1 : ℝ := ∑ j ∈ Finset.range 10, |q j|
  let Q2 : ℝ := ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10, if j < i then |a i * q j| else 0
  refine ⟨C₀ * Q1 + Q2, by positivity, fun m hm ↦ ?_⟩
  have hxm : 1 ≤ x m := hN₀.trans hm; have hxm_pos : 0 < x m := by positivity
  let A : ℝ := ∑ i ∈ Finset.range 10, a i / (x m) ^ i
  let Q : ℝ := ∑ j ∈ Finset.range 10, q j * (x m) ^ j
  let P : ℝ := ∑ d ∈ Finset.range 10, (∑ i ∈ Finset.range (10 - d), a i * q (i + d)) * (x m) ^ d
  have hAQ : A * Q = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      if j < i then (a i * q j) / (x m) ^ (i - j) else (a i * q j) * (x m) ^ (j - i) := by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs with hji
    · rw [show (x m) ^ i = (x m) ^ (i - j) * (x m) ^ j by
        rw [← pow_add, Nat.sub_add_cancel hji.le]]; field_simp [hxm_pos.ne']
    · rw [show (x m) ^ j = (x m) ^ i * (x m) ^ (j - i) by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.le_of_not_lt hji)]]; field_simp [hxm_pos.ne']
  have hP : P = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      if j < i then 0 else (a i * q j) * (x m) ^ (j - i) := by
    have h1 : P = ∑ d ∈ Finset.range 10, ∑ i ∈ Finset.range 10,
        if i + d < 10 then a i * q (i + d) * (x m) ^ d else 0 := Finset.sum_congr rfl fun d hd ↦ by
      rw [Finset.sum_mul]
      exact (sum_range_ite_add_lt d (Nat.le_of_lt (Finset.mem_range.mp hd)) _).symm
    rw [h1, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi10 := Finset.mem_range.mp hi
    have hL : (∑ d ∈ Finset.range 10, if i + d < 10 then a i * q (i + d) * (x m) ^ d else 0) =
        ∑ d ∈ Finset.range (10 - i), a i * q (i + d) * (x m) ^ d :=
      (Finset.sum_congr rfl fun _ _ ↦ if_congr (by rw [add_comm]) rfl rfl).trans
        (sum_range_ite_add_lt i hi10.le _)
    have hR : (∑ j ∈ Finset.range 10, if j < i then (0 : ℝ) else a i * q j * (x m) ^ (j - i)) =
        ∑ d ∈ Finset.range (10 - i), a i * q (i + d) * (x m) ^ d := by
      conv_lhs => rw [← show i + (10 - i) = 10 by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun j hj ↦ ite_eq_left (Finset.mem_range.mp hj)), zero_add]
      exact Finset.sum_congr rfl fun d _ ↦ by rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
    exact hL.trans hR.symm
  have hsplit : A * Q - P = ∑ i ∈ Finset.range 10, ∑ j ∈ Finset.range 10,
      if j < i then (a i * q j) / (x m) ^ (i - j) else 0 := by
    rw [hAQ, hP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_sub_distrib _ _).symm.trans
      (Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring)
  have hQ_bd : |Q| ≤ Q1 * (x m) ^ 9 := calc
    |Q| ≤ ∑ j ∈ Finset.range 10, |q j * (x m) ^ j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range 10, |q j| * (x m) ^ j :=
        Finset.sum_congr rfl fun j _ ↦ by rw [abs_mul, abs_pow, abs_of_pos hxm_pos]
    _ ≤ ∑ j ∈ Finset.range 10, |q j| * (x m) ^ 9 := Finset.sum_le_sum fun j hj ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxm
          (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (abs_nonneg _)
    _ = Q1 * (x m) ^ 9 := (Finset.sum_mul _ _ _).symm
  have htail_bd : |A * Q - P| ≤ Q2 / x m := by
    rw [hsplit]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ ↦
      Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hji
    · rw [abs_div, abs_pow, abs_of_pos hxm_pos]
      exact div_le_div_of_nonneg_left (abs_nonneg _) hxm_pos (le_self_pow₀ hxm (by omega))
    · simp
  calc |R m * Q - P| = |(R m - A) * Q + (A * Q - P)| := by ring_nf
    _ ≤ |R m - A| * |Q| + |A * Q - P| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (C₀ / (x m) ^ 10) * (Q1 * (x m) ^ 9) + Q2 / x m :=
        add_le_add (mul_le_mul (hR m hm) hQ_bd (abs_nonneg _) (by positivity)) htail_bd
    _ = (C₀ * Q1 + Q2) / x m := by field_simp [hxm_pos.ne']

private def asympRatioEvenCoeff (i : ℕ) : ℚ :=
  ([1, 5 / 6, -11 / 72, 337 / 6480, 985 / 31104, -360013 / 6531840,
    -46723609 / 1175731200, 224766221 / 1410877440,
    41757020981 / 338610585600, -889926952101377 / 1005673439232000] : List ℚ).getD i 0

private def asympRatioOddCoeff (i : ℕ) : ℚ :=
  ([1, 1 / 3, 1 / 18, -31 / 810, -139 / 9720, 9871 / 204120,
    324179 / 18370800, -8225671 / 55112400,
    -69685339 / 1322697600, 1674981058019 / 1964205936000] : List ℚ).getD i 0

private def normEvenPolyList (r : ℕ) : List ℚ :=
  match r with
  | 0 => [1]
  | 2 => [0, 0, 0, 1 / 6]
  | 3 => [0, 0, 0, 0, 2 / 45, -1 / 45]
  | 4 => [0, 0, 0, 0, 0, 1 / 140, -17 / 2520, 1 / 630]
  | 5 => [0, 0, 0, 0, 0, 0, 4 / 4725, -17 / 14175, 1 / 1890, -1 / 14175]
  | _ => []

private def normOddPolyList (r : ℕ) : List ℚ :=
  match r with
  | 0 => [1]
  | 1 => [0, 1]
  | 2 => [0, 0, 1 / 6, -1 / 6]
  | 3 => [0, 0, 0, 1 / 90, -1 / 30, 1 / 45]
  | 4 => [0, 0, 0, 0, -1 / 840, -1 / 315, 1 / 168, -1 / 630]
  | 5 => [0, 0, 0, 0, 0, -17 / 37800, -1 / 28350, 103 / 113400, -1 / 2025, 1 / 14175]
  | _ => []

private def normEvenPolyCoeff (r d : ℕ) : ℚ := (normEvenPolyList r).getD d 0
private def normOddPolyCoeff (r d : ℕ) : ℚ := (normOddPolyList r).getD d 0

private lemma normEvenPolyCoeff_vanish (k r d : ℕ) (hk : k ≤ 5) (hr : r ≤ k)
    (hd : 10 ≤ k - r + d) : normEvenPolyCoeff r d = 0 := by
  have hlen : (normEvenPolyList r).length ≤ d := by
    rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [normEvenPolyList] <;> omega
  simp [normEvenPolyCoeff, List.getElem?_eq_none hlen]

private lemma normOddPolyCoeff_vanish (k r d : ℕ) (hk : k ≤ 5) (hr : r ≤ k)
    (hd : 10 ≤ k - r + d) : normOddPolyCoeff r d = 0 := by
  have hlen : (normOddPolyList r).length ≤ d := by
    rcases r with _ | _ | _ | _ | _ | _ | r <;> simp [normOddPolyList] <;> omega
  simp [normOddPolyCoeff, List.getElem?_eq_none hlen]

private def expInnerCoeff (normPoly : ℕ → ℕ → ℚ) (k j : ℕ) : ℚ :=
  ∑ r ∈ Finset.range (k + 1),
    if k - r ≤ j then ((-1 / 2 : ℚ) ^ (k - r) / ((k - r)! : ℚ)) * normPoly r (j - (k - r))
    else 0

private lemma sum_exp_inner_eq (normCoeff normPoly : ℕ → ℕ → ℚ) (N : ℕ → ℕ)
    (hpoly : ∀ r, r ≤ 5 → ∀ m, 5 ≤ m →
      normCoeff m r = ∑ d ∈ Finset.range 10, normPoly r d * (N m : ℚ) ^ d)
    (hvanish : ∀ k r d, k ≤ 5 → r ≤ k → 10 ≤ k - r + d → normPoly r d = 0)
    {k : ℕ} (hk : k ≤ 5) {m : ℕ} (hm : 5 ≤ m) :
    (∑ r ∈ Finset.range (k + 1),
      (-(N m : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) * (normCoeff m r : ℝ)) =
      ∑ j ∈ Finset.range 10, (expInnerCoeff normPoly k j : ℝ) * (N m : ℝ) ^ j := by
  have h1 :
      (∑ r ∈ Finset.range (k + 1),
        (-(N m : ℝ) / 2) ^ (k - r) / ((k - r).factorial : ℝ) * (normCoeff m r : ℝ)) =
        ∑ r ∈ Finset.range (k + 1), ∑ d ∈ Finset.range 10,
          (((-1 / 2 : ℚ) ^ (k - r) / ((k - r)! : ℚ)) * normPoly r d : ℝ) *
            (N m : ℝ) ^ (k - r + d) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hnc : (normCoeff m r : ℝ) = ∑ d ∈ Finset.range 10, (normPoly r d : ℝ) * (N m : ℝ) ^ d := by
      exact_mod_cast hpoly r (hrk.trans hk) m hm
    rw [hnc, Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [show -(N m : ℝ) / 2 = (-1 / 2 : ℝ) * (N m : ℝ) by ring, mul_pow, pow_add]; push_cast; ring
  rw [h1]
  have h2 : ∀ r ∈ Finset.range (k + 1),
      (∑ d ∈ Finset.range 10, (((-1 / 2 : ℚ) ^ (k - r) / ((k - r)! : ℚ)) * normPoly r d : ℝ) *
          (N m : ℝ) ^ (k - r + d)) =
        ∑ j ∈ Finset.range 10, if k - r ≤ j then
          (((-1 / 2 : ℚ) ^ (k - r) / ((k - r)! : ℚ)) * normPoly r (j - (k - r)) : ℝ) *
            (N m : ℝ) ^ j else 0 := by
    intro r hr; have hrk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    conv_lhs => rw [← show (10 - (k - r)) + (k - r) = 10 by omega, Finset.sum_range_add, add_comm]
    rw [Finset.sum_eq_zero (fun d _ ↦ by
      rw [hvanish k r _ hk hrk (by omega), Rat.cast_zero, mul_zero, zero_mul]), zero_add]
    conv_rhs =>
      rw [← show (k - r) + (10 - (k - r)) = 10 by omega, Finset.sum_range_add,
        Finset.sum_eq_zero (fun j hj ↦ ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hj))),
        zero_add]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [ite_eq_left (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [expInnerCoeff]; push_cast; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun r _ ↦ by split_ifs <;> simp

private lemma secondMomentEvenNormCoeff_eq_poly {r : ℕ} (hr : r ≤ 5) {m : ℕ} (hm : 5 ≤ m) :
    secondMomentEvenNormCoeff m r =
      ∑ d ∈ Finset.range 10, normEvenPolyCoeff r d * ((2 * m : ℕ) : ℚ) ^ d := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Finset.sum_range_succ, normEvenPolyCoeff, normEvenPolyList]
  · rw [secondMomentEvenNormCoeff_one (by omega)]; simp [normEvenPolyCoeff, normEvenPolyList]
  · rw [secondMomentEvenNormCoeff_two (by omega)]
    simp [Finset.sum_range_succ, normEvenPolyCoeff, normEvenPolyList]; ring
  · rw [secondMomentEvenNormCoeff_three (by omega)]
    simp [Finset.sum_range_succ, normEvenPolyCoeff, normEvenPolyList]; ring
  · rw [secondMomentEvenNormCoeff_four (by omega)]
    simp [Finset.sum_range_succ, normEvenPolyCoeff, normEvenPolyList]; ring
  · rw [secondMomentEvenNormCoeff_five (by omega)]
    simp [Finset.sum_range_succ, normEvenPolyCoeff, normEvenPolyList]; ring

private lemma secondMomentOddNormCoeff_eq_poly {r : ℕ} (hr : r ≤ 5) {m : ℕ} (hm : 5 ≤ m) :
    secondMomentOddNormCoeff m r =
      ∑ d ∈ Finset.range 10, normOddPolyCoeff r d * ((2 * m + 1 : ℕ) : ℚ) ^ d := by
  have hr' : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
  rcases hr' with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]
  · rw [secondMomentOddNormCoeff_one (by omega)]
    simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]
  · rw [secondMomentOddNormCoeff_two (by omega)]
    simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]; ring
  · rw [secondMomentOddNormCoeff_three (by omega)]
    simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]; ring
  · rw [secondMomentOddNormCoeff_four (by omega)]
    simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]; ring
  · rw [secondMomentOddNormCoeff_five (by omega)]
    simp [Finset.sum_range_succ, normOddPolyCoeff, normOddPolyList]; ring

private def expInnerEvenVal (k j : ℕ) : ℚ :=
  ((match k with
    | 0 => [1]
    | 1 => [0, -1 / 2]
    | 2 => [0, 0, 1 / 8, 1 / 6]
    | 3 => [0, 0, 0, -1 / 48, -7 / 180, -1 / 45]
    | 4 => [0, 0, 0, 0, 1 / 384, 29 / 5040, 11 / 2520, 1 / 630]
    | 5 => [0, 0, 0, 0, 0, -1 / 3840, -97 / 151200, -137 / 226800, -1 / 3780, -1 / 14175]
    | _ => [] : List ℚ)).getD j 0

private def expInnerOddVal (k j : ℕ) : ℚ :=
  ((match k with
    | 0 => [1]
    | 1 => [0, 1 / 2]
    | 2 => [0, 0, -5 / 24, -1 / 6]
    | 3 => [0, 0, 0, 23 / 720, 1 / 20, 1 / 45]
    | 4 => [0, 0, 0, 0, -167 / 40320, -37 / 5040, -13 / 2520, -1 / 630]
    | 5 => [0, 0, 0, 0, 0, 491 / 1209600, 389 / 453600, 23 / 32400, 17 / 56700, 1 / 14175]
    | _ => [] : List ℚ)).getD j 0

private lemma expInnerEvenVal_eq {k j : ℕ} (hk : k ≤ 5) (hj : j < 10) :
    expInnerCoeff normEvenPolyCoeff k j = expInnerEvenVal k j := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    ( dsimp only [expInnerCoeff, normEvenPolyCoeff, normEvenPolyList, expInnerEvenVal]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial] ) )

private lemma expInnerOddVal_eq {k j : ℕ} (hk : k ≤ 5) (hj : j < 10) :
    expInnerCoeff normOddPolyCoeff k j = expInnerOddVal k j := by
  rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5) with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
      j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    ( dsimp only [expInnerCoeff, normOddPolyCoeff, normOddPolyList, expInnerOddVal]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      norm_num [Nat.factorial] ) )

private lemma conv_even_eq {k : ℕ} (hk : k ≤ 5) (x : ℝ) :
    (∑ d ∈ Finset.range 10,
      (∑ i ∈ Finset.range (10 - d),
        (asympRatioEvenCoeff i : ℝ) * (expInnerCoeff normEvenPolyCoeff k (i + d) : ℝ)) *
        x ^ d) = secondMomentAsympEvenPoly k x := by
  have hrw : ∀ d ∈ Finset.range 10,
      (∑ i ∈ Finset.range (10 - d),
        (asympRatioEvenCoeff i : ℝ) * (expInnerCoeff normEvenPolyCoeff k (i + d) : ℝ)) =
        ((∑ i ∈ Finset.range (10 - d), asympRatioEvenCoeff i * expInnerEvenVal k (i + d) : ℚ) :
          ℝ) := fun d hd ↦ by
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hd; have := Finset.mem_range.mp hi
    rw [expInnerEvenVal_eq hk (by omega)]
  rw [Finset.sum_congr rfl fun d hd ↦ by rw [hrw d hd]]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  clear hk
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, asympRatioEvenCoeff,
      expInnerEvenVal, secondMomentAsympEvenPoly]
    norm_num [sub_eq_add_neg] )

private lemma conv_odd_eq {k : ℕ} (hk : k ≤ 5) (x : ℝ) :
    (∑ d ∈ Finset.range 10,
      (∑ i ∈ Finset.range (10 - d),
        (asympRatioOddCoeff i : ℝ) * (expInnerCoeff normOddPolyCoeff k (i + d) : ℝ)) *
        x ^ d) = secondMomentAsympOddPoly k x := by
  have hrw : ∀ d ∈ Finset.range 10,
      (∑ i ∈ Finset.range (10 - d),
        (asympRatioOddCoeff i : ℝ) * (expInnerCoeff normOddPolyCoeff k (i + d) : ℝ)) =
        ((∑ i ∈ Finset.range (10 - d), asympRatioOddCoeff i * expInnerOddVal k (i + d) : ℚ) :
          ℝ) := fun d hd ↦ by
    push_cast; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have := Finset.mem_range.mp hd; have := Finset.mem_range.mp hi
    rw [expInnerOddVal_eq hk (by omega)]
  rw [Finset.sum_congr rfl fun d hd ↦ by rw [hrw d hd]]
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  clear hk
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
  ( simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, asympRatioOddCoeff,
      expInnerOddVal, secondMomentAsympOddPoly]
    norm_num [sub_eq_add_neg] )

/-- **Eqs. (4.21) & (B.10)–(B.11), even-$N$ case**: for every $0 \le k \le 5$, the normalized
coefficient of $t^{2k}$ in $(2N)^{-1} e^{N - N t^2 / 2} \mathbb{E}_N^{(H)}[\det(t - M)^2]$ at
even $N = 2m$ agrees with `secondMomentAsympEvenPoly k N` up to $\mathcal{O}(N^{-1})$. -/
theorem secondMomentExpCoeffEven_asymp {k : ℕ} (hk : k ≤ 5) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |secondMomentExpCoeffEven m k -
          secondMomentAsympEvenPoly k ((2 * m : ℕ) : ℝ)| ≤ C / ((2 * m : ℕ) : ℝ) := by
  obtain ⟨N₁, C₀, hN₁, hC₀, hR⟩ := rectContentProd_mul_gueEvenBaseDet_one_asymp_order_nine
  let R : ℕ → ℝ := fun m ↦
    ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ) /
      (Real.exp (-((2 * m : ℕ) : ℝ)) * (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m + 1))
  let N₀ : ℕ := max N₁ 10
  have hN₀ : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
  have hR' : ∀ m : ℕ, (N₀ : ℝ) ≤ ((2 * m : ℕ) : ℝ) →
      |R m - ∑ i ∈ Finset.range 10, (asympRatioEvenCoeff i : ℝ) / ((2 * m : ℕ) : ℝ) ^ i| ≤
        C₀ / ((2 * m : ℕ) : ℝ) ^ 10 := by
    intro m hm_real
    have h := hR m ((le_max_left N₁ 10).trans (by exact_mod_cast hm_real))
    let x : ℝ := ((2 * m : ℕ) : ℝ)
    have hsum : (∑ i ∈ Finset.range 10, (asympRatioEvenCoeff i : ℝ) / x ^ i) =
        1 + 5 / (6 * x) - 11 / (72 * x ^ 2) + 337 / (6480 * x ^ 3) +
          985 / (31104 * x ^ 4) - 360013 / (6531840 * x ^ 5) -
          46723609 / (1175731200 * x ^ 6) + 224766221 / (1410877440 * x ^ 7) +
          41757020981 / (338610585600 * x ^ 8) -
          889926952101377 / (1005673439232000 * x ^ 9) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one,
        pow_one, asympRatioEvenCoeff, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      push_cast; ring
    change |R m - ∑ i ∈ Finset.range 10, (asympRatioEvenCoeff i : ℝ) / x ^ i| ≤ C₀ / x ^ 10
    rw [hsum]; exact h
  obtain ⟨C, hC, hmul⟩ := abs_mul_poly_sub_nonneg_part_le
    (fun i ↦ (asympRatioEvenCoeff i : ℝ))
    (fun j ↦ (expInnerCoeff normEvenPolyCoeff k j : ℝ)) hN₀ hC₀ hR'
  refine ⟨N₀, C, by omega, hC, fun m hm_nat ↦ ?_⟩
  have hbound := hmul m (by exact_mod_cast hm_nat)
  have hinner := sum_exp_inner_eq secondMomentEvenNormCoeff normEvenPolyCoeff (fun m ↦ 2 * m)
    (fun r hr m' hm' ↦ secondMomentEvenNormCoeff_eq_poly hr hm') normEvenPolyCoeff_vanish
    hk (by omega : 5 ≤ m)
  rw [conv_even_eq hk] at hbound
  rw [secondMomentExpCoeffEven_def, min_eq_left (by omega : k ≤ 2 * m)]
  simpa only [R, hinner] using hbound

/-- **Eqs. (4.21) & (B.10)–(B.11), odd-$N$ case**: for every $0 \le k \le 5$, the normalized
coefficient of $t^{2k}$ in $(2N)^{-1} e^{N - N t^2 / 2} \mathbb{E}_N^{(H)}[\det(t - M)^2]$ at
odd $N = 2m + 1$ agrees with `secondMomentAsympOddPoly k N` up to $\mathcal{O}(N^{-1})$. -/
theorem secondMomentExpCoeffOdd_asymp {k : ℕ} (hk : k ≤ 5) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |secondMomentExpCoeffOdd m k -
          secondMomentAsympOddPoly k ((2 * m + 1 : ℕ) : ℝ)| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) := by
  obtain ⟨N₁, C₀, hN₁, hC₀, hR⟩ := rectContentProd_mul_gueOddBaseDet_one_asymp_order_nine
  let R : ℕ → ℝ := fun m ↦
    ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ) /
      ((-1 : ℝ) * Real.exp (-((2 * m + 1 : ℕ) : ℝ)) *
        (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (2 * m + 2))
  let N₀ : ℕ := max N₁ 11
  have hN₀ : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ N₀)
  have hR' : ∀ m : ℕ, (N₀ : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) →
      |R m - ∑ i ∈ Finset.range 10, (asympRatioOddCoeff i : ℝ) / ((2 * m + 1 : ℕ) : ℝ) ^ i| ≤
        C₀ / ((2 * m + 1 : ℕ) : ℝ) ^ 10 := by
    intro m hm_real
    have h := hR m ((le_max_left N₁ 11).trans (by exact_mod_cast hm_real))
    let x : ℝ := ((2 * m + 1 : ℕ) : ℝ)
    have hsum : (∑ i ∈ Finset.range 10, (asympRatioOddCoeff i : ℝ) / x ^ i) =
        1 + 1 / (3 * x) + 1 / (18 * x ^ 2) - 31 / (810 * x ^ 3) -
          139 / (9720 * x ^ 4) + 9871 / (204120 * x ^ 5) +
          324179 / (18370800 * x ^ 6) - 8225671 / (55112400 * x ^ 7) -
          69685339 / (1322697600 * x ^ 8) +
          1674981058019 / (1964205936000 * x ^ 9) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one,
        pow_one, asympRatioOddCoeff, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.getD_some]
      push_cast; ring
    change |R m - ∑ i ∈ Finset.range 10, (asympRatioOddCoeff i : ℝ) / x ^ i| ≤ C₀ / x ^ 10
    rw [hsum]; simpa only [R, x, show (2 * m + 1) + 1 = 2 * m + 2 by omega] using h
  obtain ⟨C, hC, hmul⟩ := abs_mul_poly_sub_nonneg_part_le
    (fun i ↦ (asympRatioOddCoeff i : ℝ))
    (fun j ↦ (expInnerCoeff normOddPolyCoeff k j : ℝ)) hN₀ hC₀ hR'
  refine ⟨N₀, C, by omega, hC, fun m hm_nat ↦ ?_⟩
  have hbound := hmul m (by exact_mod_cast hm_nat)
  have hinner := sum_exp_inner_eq secondMomentOddNormCoeff normOddPolyCoeff (fun m ↦ 2 * m + 1)
    (fun r hr m' hm' ↦ secondMomentOddNormCoeff_eq_poly hr hm') normOddPolyCoeff_vanish
    hk (by omega : 5 ≤ m)
  rw [conv_odd_eq hk] at hbound
  rw [secondMomentExpCoeffOdd_def, min_eq_left (by omega : k ≤ 2 * m + 1)]
  simpa only [R, hinner] using hbound

/-- Degree-6 Taylor polynomial of $\pi \rho_{\mathrm{sc}}(t) = \sqrt{1 - t^2/4}$ from eq.
(4.20). -/
noncomputable def semicircleTaylorSix (t : ℝ) : ℝ :=
  1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6

/-- Definitional expansion of `Papers.arxiv_2106_11743.semicircleTaylorSix`. -/
theorem semicircleTaylorSix_def (t : ℝ) :
    semicircleTaylorSix t = 1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 := by rfl

/-- Degree-10 Taylor polynomial of $\pi \rho_{\mathrm{sc}}(t) = \sqrt{1 - t^2/4}$ from eq.
(B.12). -/
noncomputable def semicircleTaylorTen (t : ℝ) : ℝ :=
  1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 - 5 / 32768 * t ^ 8 -
    7 / 262144 * t ^ 10

/-- Definitional expansion of `Papers.arxiv_2106_11743.semicircleTaylorTen`. -/
theorem semicircleTaylorTen_def (t : ℝ) :
    semicircleTaylorTen t =
      1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 - 5 / 32768 * t ^ 8 -
        7 / 262144 * t ^ 10 := by rfl

/-- Exact cancellation of all $N$-dependent terms in the average of the even-$N$ and odd-$N$
asymptotic polynomials for $t^{2k}$ ($0 \le k \le 5$). -/
theorem secondMomentAsymp_avg_coeff_eq {k : ℕ} (hk : k ≤ 5) (x : ℝ) :
    (secondMomentAsympEvenPoly k x + secondMomentAsympOddPoly k x) / 2 =
      match k with
      | 0 => 1
      | 1 => -1 / 8
      | 2 => -1 / 128
      | 3 => -1 / 1024
      | 4 => -5 / 32768
      | 5 => -7 / 262144
      | _ => 0 := by
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases hk' with rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [secondMomentAsympEvenPoly, secondMomentAsympOddPoly]; ring)

/-- **Eq. (4.20)**: formal average of the even-$N$ and odd-$N$ asymptotic
expansions through $t^6$ equals `semicircleTaylorSix t`. -/
theorem secondMomentAsymp_avg_six_eq (x t : ℝ) :
    (∑ k ∈ Finset.range 4,
      ((secondMomentAsympEvenPoly k x + secondMomentAsympOddPoly k x) / 2) * t ^ (2 * k)) =
      semicircleTaylorSix t := by
  have h (k : ℕ) (hk : k ≤ 5) := secondMomentAsymp_avg_coeff_eq hk x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega), semicircleTaylorSix_def]
  ring

/-- **Eq. (B.12)**: formal average of the even-$N$ and odd-$N$ asymptotic
expansions through $t^{10}$ equals `semicircleTaylorTen t`. -/
theorem secondMomentAsymp_avg_eq (x t : ℝ) :
    (∑ k ∈ Finset.range 6,
      ((secondMomentAsympEvenPoly k x + secondMomentAsympOddPoly k x) / 2) * t ^ (2 * k)) =
      semicircleTaylorTen t := by
  have h (k : ℕ) (hk : k ≤ 5) := secondMomentAsymp_avg_coeff_eq hk x
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h 0 (by omega),
    h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega),
    semicircleTaylorTen_def]
  ring

/-- Identification $\pi \rho_{\mathrm{sc}}(t) = \sqrt{1 - t^2/4}$ using the canonical semicircle
density `ProbabilityTheory.stdSemicircleDensity` (eq. (4.19)). -/
theorem pi_mul_stdSemicircleDensity_eq_sqrt (t : ℝ) :
    Real.pi * stdSemicircleDensity t = Real.sqrt (1 - t ^ 2 / 4) := by
  have hpi : Real.pi * ((2 * Real.pi)⁻¹ * Real.sqrt (4 - t ^ 2)) =
      (2 : ℝ)⁻¹ * Real.sqrt (4 - t ^ 2) := by field_simp [Real.pi_ne_zero]
  have hhalf : (2 : ℝ)⁻¹ = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ)⁻¹ ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [stdSemicircleDensity_def, hpi, hhalf, ← Real.sqrt_mul (by norm_num)]; congr 1; ring

private lemma abs_sqrt_sub_le_of_sq_sub {a b : ℝ} (ha : 1 / 4 ≤ a) (hb : 1 / 2 ≤ b) :
    |Real.sqrt a - b| ≤ |a - b ^ 2| := by
  have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 : 1 ≤ Real.sqrt a + b := by linarith [hhalf ▸ Real.sqrt_le_sqrt ha]
  have hsq : |Real.sqrt a - b| * (Real.sqrt a + b) = |a - b ^ 2| := by
    rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + b), ← abs_mul,
      show (Real.sqrt a - b) * (Real.sqrt a + b) = Real.sqrt a ^ 2 - b ^ 2 by ring,
      Real.sq_sqrt (by linarith)]
  nlinarith [abs_nonneg (Real.sqrt a - b)]

/-- Quantitative $\mathcal{O}(t^8)$ Taylor approximation of $\pi \rho_{\mathrm{sc}}(t)$ by
`semicircleTaylorSix t` for `|t| ≤ 1` (eq. (4.20)). -/
theorem abs_pi_mul_stdSemicircleDensity_sub_taylorSix_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.pi * stdSemicircleDensity t - semicircleTaylorSix t| ≤ (1 / 2048 : ℝ) * t ^ 8 := by
  rw [pi_mul_stdSemicircleDensity_eq_sqrt, semicircleTaylorSix_def]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hpow4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
  have hpow6 : t ^ 6 ≤ 1 := by nlinarith [sq_nonneg t]
  have hb : 1 / 2 ≤ 1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 := by linarith
  have hle := abs_sqrt_sub_le_of_sq_sub (a := 1 - t ^ 2 / 4) (by linarith) hb
  have hdiff : (1 - t ^ 2 / 4) - (1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6) ^ 2 =
      -((5 / 64 + 1 / 64 * (t ^ 2 / 4) + 1 / 256 * (t ^ 2 / 4) ^ 2) * (t ^ 2 / 4) ^ 4) := by ring
  have hpos : 0 ≤ (5 / 64 + 1 / 64 * (t ^ 2 / 4) + 1 / 256 * (t ^ 2 / 4) ^ 2) *
      (t ^ 2 / 4) ^ 4 := by positivity
  have hcoeff : 5 / 64 + 1 / 64 * (t ^ 2 / 4) + 1 / 256 * (t ^ 2 / 4) ^ 2 ≤ 1 / 8 := by
    nlinarith [sq_nonneg (t ^ 2 / 4)]
  rw [hdiff, abs_neg, abs_of_nonneg hpos] at hle
  exact hle.trans (calc
    _ ≤ (1 / 8) * (t ^ 2 / 4) ^ 4 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (1 / 2048 : ℝ) * t ^ 8 := by ring)

/-- Quantitative $\mathcal{O}(t^{12})$ Taylor approximation of $\pi \rho_{\mathrm{sc}}(t)$ by
`semicircleTaylorTen t` for `|t| ≤ 1` (eq. (B.12)). -/
theorem abs_pi_mul_stdSemicircleDensity_sub_taylorTen_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.pi * stdSemicircleDensity t - semicircleTaylorTen t| ≤ (1 / 65536 : ℝ) * t ^ 12 := by
  rw [pi_mul_stdSemicircleDensity_eq_sqrt, semicircleTaylorTen_def]
  have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
  have hpow4 : t ^ 4 ≤ 1 := by nlinarith [sq_nonneg t]
  have hpow6 : t ^ 6 ≤ 1 := by nlinarith [sq_nonneg t]
  have hpow8 : t ^ 8 ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
  have hpow10 : t ^ 10 ≤ 1 := by nlinarith [sq_nonneg (t ^ 2)]
  have hb : 1 / 2 ≤ 1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 -
      5 / 32768 * t ^ 8 - 7 / 262144 * t ^ 10 := by linarith
  have hle := abs_sqrt_sub_le_of_sq_sub (a := 1 - t ^ 2 / 4) (by linarith) hb
  have hdiff : (1 - t ^ 2 / 4) - (1 - 1 / 8 * t ^ 2 - 1 / 128 * t ^ 4 - 1 / 1024 * t ^ 6 -
      5 / 32768 * t ^ 8 - 7 / 262144 * t ^ 10) ^ 2 =
      -((21 / 512 + 3 / 256 * (t ^ 2 / 4) + 81 / 16384 * (t ^ 2 / 4) ^ 2 +
        35 / 16384 * (t ^ 2 / 4) ^ 3 + 49 / 65536 * (t ^ 2 / 4) ^ 4) * (t ^ 2 / 4) ^ 6) := by
    ring
  have hpos : 0 ≤ (21 / 512 + 3 / 256 * (t ^ 2 / 4) + 81 / 16384 * (t ^ 2 / 4) ^ 2 +
      35 / 16384 * (t ^ 2 / 4) ^ 3 + 49 / 65536 * (t ^ 2 / 4) ^ 4) *
      (t ^ 2 / 4) ^ 6 := by positivity
  have h2 : (t ^ 2 / 4) ^ 2 ≤ 1 / 16 := by nlinarith
  have h3 : (t ^ 2 / 4) ^ 3 ≤ 1 / 64 := by nlinarith [sq_nonneg (t ^ 2 / 4)]
  have h4 : (t ^ 2 / 4) ^ 4 ≤ 1 / 256 := by nlinarith [sq_nonneg (t ^ 2 / 4)]
  have hcoeff : 21 / 512 + 3 / 256 * (t ^ 2 / 4) + 81 / 16384 * (t ^ 2 / 4) ^ 2 +
      35 / 16384 * (t ^ 2 / 4) ^ 3 + 49 / 65536 * (t ^ 2 / 4) ^ 4 ≤ 1 / 16 := by linarith
  rw [hdiff, abs_neg, abs_of_nonneg hpos] at hle
  exact hle.trans (calc
    _ ≤ (1 / 16) * (t ^ 2 / 4) ^ 6 := mul_le_mul_of_nonneg_right hcoeff (by positivity)
    _ = (1 / 65536 : ℝ) * t ^ 12 := by ring)

end AsymptoticsSemicircle

end Papers.arxiv_2106_11743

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

public import Papers.arxiv_2106_11743.FactorialCoefficients
public import Papers.arxiv_2106_11743.RectHermiteDet

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Papers.arxiv_2106_11743.LowWeightDet

/-!
# Large-$N$ Asymptotic Expansions of GUE Factorial Ratios

This module formalizes the intermediate Gamma-duplication and rising-product identities and the
arbitrary-order and explicit low-order large-$N$ asymptotic expansions for the even- and
odd-dimensional GUE rectangular factorial ratios
`Papers.arxiv_2106_11743.rectContentProd (2 * m) (2 * p) *
Papers.arxiv_2106_11743.gueEvenBaseDet p m` and
`Papers.arxiv_2106_11743.rectContentProd (2 * m + 1) (2 * p) *
Papers.arxiv_2106_11743.gueOddBaseDet p m`, building on `Real.gammaQuotient`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11743.even_factorial_ratio_prod_Icc`,
  `Papers.arxiv_2106_11743.even_single_factorial_ratio_eq_gamma_mul_prod`,
  `Papers.arxiv_2106_11743.gamma_two_mul_div_gamma_eq`,
  `Papers.arxiv_2106_11743.gamma_two_mul_div_gamma_add_half_eq`,
  `Papers.arxiv_2106_11743.odd_factorial_ratio_prod_Icc`,
  `Papers.arxiv_2106_11743.odd_single_factorial_ratio_eq_gamma_div`,
  `Papers.arxiv_2106_11743.odd_single_factorial_ratio_eq_gamma_mul_prod`,
  `Papers.arxiv_2106_11743.odd_prefactor_factorial_ratio_eq_gamma_div`,
  `Papers.arxiv_2106_11743.odd_prefactor_factorial_ratio_eq_prod_Icc`:
  exact rising-product, Gamma-ratio, and duplication identities for the even and odd factorial
  factors.
* `Papers.arxiv_2106_11743.exists_abs_gammaQuotient_div_exp_leading_sub_le`,
  `Papers.arxiv_2106_11743.exists_abs_gammaQuotient_sub_exp_leading_mul_le`: uniform
  arbitrary-order multiplicative asymptotics for possibly unbalanced Gamma quotients (`Λ ≠ 0`
  permitted).
* `Papers.arxiv_2106_11743.gueEvenGammaQuotient_eq`,
  `Papers.arxiv_2106_11743.gueOddGammaQuotient_eq`: exact Gamma-quotient bridges for all
  $m, p \in \mathbb{N}$.
* `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le`,
  `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueEvenBaseDet_sub_le`,
  `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le`,
  `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueOddBaseDet_sub_le`:
  arbitrary-order $\mathcal{O}(N^{-(M+1)})$ relative and absolute asymptotic expansions for
  arbitrary $p \in \mathbb{N}$.
* `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_asymp_order_one`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_asymp_order_one`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_asymp_order_six`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_asymp_order_six`: explicit
  order-$1$ and order-$6$ ($\mathcal{O}(N^{-7})$) expansions for every $p \in \mathbb{N}$.
* `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_one_asymp_order_nine`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_one_asymp_order_nine`: $p = 1$
  expansions through $n = 9$ ($\mathcal{O}(N^{-10})$ error).
* `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_two_one_witness`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_three_two_witness`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_odd_sum_vanish_witness`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_even_sum_card_ne_vanish_witness`: concrete
  non-vacuity and vanishing witnesses.

## Source correspondence

* `moments_v7.tex`:
  - Section 4.1 (`\label{sec:at center}`, lines 473–478):
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_asymp_order_one`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_asymp_order_one`.
  - Appendix A (`\label{app:asymp_ratio_factorials}`, lines 793–859):
    - Eq. (A.1) (lines 793–797): `Papers.arxiv_2106_11743.even_factorial_ratio_prod_Icc`.
    - Eq. (A.2) (lines 799–801):
      `Papers.arxiv_2106_11743.even_single_factorial_ratio_eq_gamma_mul_prod`.
    - Eq. (A.3) (`\label{eq:duplication_formula}`, lines 803–805):
      `Papers.arxiv_2106_11743.gamma_two_mul_div_gamma_eq`,
      `Papers.arxiv_2106_11743.gamma_two_mul_div_gamma_add_half_eq`.
    - Eq. (A.6) (lines 815–819): `Papers.arxiv_2106_11743.odd_factorial_ratio_prod_Icc`.
    - Eq. (A.7) (lines 820–823):
      `Papers.arxiv_2106_11743.odd_single_factorial_ratio_eq_gamma_div`,
      `Papers.arxiv_2106_11743.odd_single_factorial_ratio_eq_gamma_mul_prod`.
    - Eq. (A.8) (lines 825–827):
      `Papers.arxiv_2106_11743.odd_prefactor_factorial_ratio_eq_gamma_div`,
      `Papers.arxiv_2106_11743.odd_prefactor_factorial_ratio_eq_prod_Icc`.
    - Eqs. (A.5), (A.9), (A.10), (A.11) (lines 811–813, 829–859):
      `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le`,
      `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueEvenBaseDet_sub_le`,
      `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le`,
      `Papers.arxiv_2106_11743.exists_abs_rectContentProd_mul_gueOddBaseDet_sub_le`,
      `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_asymp_order_six`,
      `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_asymp_order_six`.
  - Appendix B (`\label{app:more about second moment}`, lines 933–942):
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet_one_asymp_order_nine`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet_one_asymp_order_nine`.

## Formalization Notes

None.
-/

public section

open scoped Nat
open Real Finset

namespace Papers.arxiv_2106_11743

/-! ### Rising-product, Gamma-ratio, and duplication identities -/

section FactorialProductIdentities

private lemma factorial_add_eq_pow_mul_prod_Icc {N : ℕ} (hN : 1 ≤ N) (p j : ℕ) :
    (((N + p + j)! : ℕ) : ℝ) =
      ((N : ℝ) ^ p * (((N + j)! : ℕ) : ℝ)) *
        ∏ a ∈ Finset.Icc 1 p, (1 + ((j : ℝ) + (a : ℝ)) / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction p with
  | zero => simp
  | succ p ih =>
    rw [show N + (p + 1) + j = (N + p + j) + 1 by omega, Nat.factorial_succ,
      Nat.cast_mul, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ p + 1), pow_succ]
    have hstep :
        (N : ℝ) * (1 + ((j : ℝ) + ((p + 1 : ℕ) : ℝ)) / (N : ℝ)) =
          ((N + p + j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_ne]; ring
    linear_combination
      (((N : ℝ) ^ p * (((N + j)! : ℕ) : ℝ)) *
        ∏ a ∈ Finset.Icc 1 p, (1 + ((j : ℝ) + (a : ℝ)) / (N : ℝ))) * hstep.symm

private lemma factorial_add_eq_gamma_mul_prod_range {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    (((N + j)! : ℕ) : ℝ) =
      Gamma (N : ℝ) * (N : ℝ) ^ (j + 1) *
        ∏ a ∈ Finset.range (j + 1), (1 + (a : ℝ) / (N : ℝ)) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  induction j with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    simp only [add_zero, zero_add, pow_one, Finset.range_one, Finset.prod_singleton,
      Nat.cast_zero, zero_div, mul_one, Nat.cast_add, Nat.cast_one, Gamma_nat_eq_factorial,
      Nat.factorial_succ, Nat.cast_mul]
    ring
  | succ j ih =>
    rw [show N + (j + 1) = (N + j) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ih,
      Finset.prod_range_succ (fun a : ℕ ↦ (1 + (a : ℝ) / (N : ℝ))) (j + 1), pow_succ _ (j + 1)]
    have hstep :
        (N : ℝ) * (1 + ((j + 1 : ℕ) : ℝ) / (N : ℝ)) = ((N + j + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hN_ne]; ring
    rw [← hstep]
    ring

/-- Exact rising-product decomposition for the even-$N$ factorial ratio
$\frac{(2m+j)!(2m+p+j)!}{(m+j)!^2} =
  (2m)^p \frac{(2m+j)!^2}{(m+j)!^2} \prod_{a=1}^p \left(1 + \frac{j+a}{2m}\right)$
for $1 \le m$. -/
theorem even_factorial_ratio_prod_Icc {m : ℕ} (hm : 1 ≤ m) (p j : ℕ) :
    ((((2 * m + j)! : ℕ) : ℝ) * (((2 * m + p + j)! : ℕ) : ℝ)) /
        ((((m + j)! : ℕ) : ℝ) ^ 2) =
      ((2 * (m : ℝ)) ^ p * (((((2 * m + j)! : ℕ) : ℝ) ^ 2) / ((((m + j)! : ℕ) : ℝ) ^ 2))) *
        ∏ a ∈ Finset.Icc 1 p, (1 + ((j : ℝ) + (a : ℝ)) / (2 * (m : ℝ))) := by
  have h := factorial_add_eq_pow_mul_prod_Icc (N := 2 * m) (by omega) p j
  rw [h, Nat.cast_mul, Nat.cast_ofNat]
  ring

/-- Exact Gamma-and-product representation
$\frac{(2m+j)!}{(m+j)!} =
  2^{j+1} \frac{\Gamma(2m)}{\Gamma(m)}
    \prod_{a=0}^j \frac{1 + \frac{a}{2m}}{1 + \frac{a}{m}}$
for $1 \le m$. -/
theorem even_single_factorial_ratio_eq_gamma_mul_prod {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    (((2 * m + j)! : ℕ) : ℝ) / (((m + j)! : ℕ) : ℝ) =
      (2 : ℝ) ^ (j + 1) * (Gamma (2 * (m : ℝ)) / Gamma (m : ℝ)) *
        ∏ a ∈ Finset.range (j + 1),
          ((1 + (a : ℝ) / (2 * (m : ℝ))) / (1 + (a : ℝ) / (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hgm : Gamma (m : ℝ) ≠ 0 := (Gamma_pos_of_pos hm_pos).ne'
  have hp_ne : (∏ a ∈ Finset.range (j + 1), (1 + (a : ℝ) / (m : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ ↦ by positivity
  rw [factorial_add_eq_gamma_mul_prod_range (N := 2 * m) (by omega) j,
    factorial_add_eq_gamma_mul_prod_range hm j, Finset.prod_div_distrib,
    Nat.cast_mul, Nat.cast_ofNat, mul_pow]
  field_simp [hgm, hp_ne, hm_pos.ne']

/-- Duplication ratio identity $\frac{\Gamma(2z)}{\Gamma(z)} = 2^{2z - 1} \pi^{-1/2}
\Gamma(z + \frac{1}{2})$ for $z > 0$. -/
theorem gamma_two_mul_div_gamma_eq {z : ℝ} (hz : 0 < z) :
    Gamma (2 * z) / Gamma z = (2 : ℝ) ^ (2 * z - 1) / √π * Gamma (z + 1 / 2) := by
  have hdup : Gamma z * Gamma (z + 1 / 2) = Gamma (2 * z) * (2 : ℝ) ^ (1 - 2 * z) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half_of_pos hz
    simpa [show z + 1 / 2 = (2 * z + 1) / 2 by ring] using h
  have hgz : Gamma z ≠ 0 := (Gamma_pos_of_pos hz).ne'
  have hspi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hrpow : (2 : ℝ) ^ (2 * z - 1) * (2 : ℝ) ^ (1 - 2 * z) = 1 := by
    rw [← rpow_add two_pos]
    simp
  apply eq_of_sub_eq_zero
  field_simp [hgz, hspi]
  rw [show (2 * z + 1) / 2 = z + 1 / 2 by ring,
    show Gamma z * 2 ^ (2 * z - 1) * Gamma (z + 1 / 2) =
      2 ^ (2 * z - 1) * (Gamma z * Gamma (z + 1 / 2)) by ring, hdup]
  calc Gamma (2 * z) * √π - 2 ^ (2 * z - 1) * (Gamma (2 * z) * 2 ^ (1 - 2 * z) * √π)
      = Gamma (2 * z) * √π * (1 - 2 ^ (2 * z - 1) * 2 ^ (1 - 2 * z)) := by ring
    _ = Gamma z * √π * 0 := by rw [hrpow, sub_self, mul_zero, mul_zero]

/-- Duplication ratio identity $\frac{\Gamma(2z)}{\Gamma(z + \frac{1}{2})} =
2^{2z - 1} \pi^{-1/2} \Gamma(z)$ for $z > 0$. -/
theorem gamma_two_mul_div_gamma_add_half_eq {z : ℝ} (hz : 0 < z) :
    Gamma (2 * z) / Gamma (z + 1 / 2) = (2 : ℝ) ^ (2 * z - 1) / √π * Gamma z := by
  have hdup : Gamma z * Gamma (z + 1 / 2) = Gamma (2 * z) * (2 : ℝ) ^ (1 - 2 * z) * √π := by
    have h := Real.Gamma_mul_Gamma_add_half_of_pos hz
    simpa [show z + 1 / 2 = (2 * z + 1) / 2 by ring] using h
  have hgz : Gamma (z + 1 / 2) ≠ 0 := (Gamma_pos_of_pos (by linarith)).ne'
  have hspi : √π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hrpow : (2 : ℝ) ^ (2 * z - 1) * (2 : ℝ) ^ (1 - 2 * z) = 1 := by
    rw [← rpow_add two_pos]
    simp
  apply eq_of_sub_eq_zero
  field_simp [hgz, hspi]
  rw [show (2 * z + 1) / 2 = z + 1 / 2 by ring,
    show Gamma (z + 1 / 2) * 2 ^ (2 * z - 1) * Gamma z =
      2 ^ (2 * z - 1) * (Gamma z * Gamma (z + 1 / 2)) by ring, hdup]
  calc Gamma (2 * z) * √π - 2 ^ (2 * z - 1) * (Gamma (2 * z) * 2 ^ (1 - 2 * z) * √π)
      = Gamma (2 * z) * √π * (1 - 2 ^ (2 * z - 1) * 2 ^ (1 - 2 * z)) := by ring
    _ = Gamma (z + 1 / 2) * √π * 0 := by rw [hrpow, sub_self, mul_zero, mul_zero]

/-- Exact rising-product decomposition for the odd-$N$ factorial ratio
$\frac{(2m+1+p+j)!(2m+1+j)!}{(m+j)!^2} =
  (2m+1)^p \frac{(2m+1+j)!^2}{(m+j)!^2}
    \prod_{a=1}^p \left(1 + \frac{j+a}{2m+1}\right)$. -/
theorem odd_factorial_ratio_prod_Icc (m p j : ℕ) :
    ((((2 * m + 1 + p + j)! : ℕ) : ℝ) * (((2 * m + 1 + j)! : ℕ) : ℝ)) /
        ((((m + j)! : ℕ) : ℝ) ^ 2) =
      (((2 * (m : ℝ) + 1) ^ p) *
          (((((2 * m + 1 + j)! : ℕ) : ℝ) ^ 2) / ((((m + j)! : ℕ) : ℝ) ^ 2))) *
        ∏ a ∈ Finset.Icc 1 p, (1 + ((j : ℝ) + (a : ℝ)) / (2 * (m : ℝ) + 1)) := by
  have h := factorial_add_eq_pow_mul_prod_Icc (N := 2 * m + 1) (by omega) p j
  rw [h]
  push_cast
  ring

/-- Gamma-quotient identity $\frac{(2m+1+j)!}{(m+j)!} =
\frac{\Gamma(2z + j + 1)}{\Gamma(z + \frac{1}{2} + j)}$ for $z = m + \frac{1}{2}$. -/
theorem odd_single_factorial_ratio_eq_gamma_div (m j : ℕ) :
    (((2 * m + 1 + j)! : ℕ) : ℝ) / (((m + j)! : ℕ) : ℝ) =
      Gamma (2 * ((m : ℝ) + 1 / 2) + (j : ℝ) + 1) /
        Gamma (((m : ℝ) + 1 / 2) + 1 / 2 + (j : ℝ)) := by
  have h1 : 2 * ((m : ℝ) + 1 / 2) + (j : ℝ) + 1 = ((2 * m + 1 + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h2 : ((m : ℝ) + 1 / 2) + 1 / 2 + (j : ℝ) = ((m + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]

/-- Shifted rising-product identity
$\frac{(2m+1+j)!}{(m+j)!} =
  2^{j+1} z \frac{\Gamma(2z)}{\Gamma(z + \frac{1}{2})}
    \prod_{a=1}^j \frac{1 + \frac{a}{2z}}{1 + \frac{2a - 1}{2z}}$
for $z = m + \frac{1}{2}$. -/
theorem odd_single_factorial_ratio_eq_gamma_mul_prod (m j : ℕ) :
    (((2 * m + 1 + j)! : ℕ) : ℝ) / (((m + j)! : ℕ) : ℝ) =
      (2 : ℝ) ^ (j + 1) * ((m : ℝ) + 1 / 2) *
        (Gamma (2 * ((m : ℝ) + 1 / 2)) / Gamma (((m : ℝ) + 1 / 2) + 1 / 2)) *
        ∏ a ∈ Finset.Icc 1 j,
          ((1 + (a : ℝ) / (2 * ((m : ℝ) + 1 / 2))) /
            (1 + (2 * (a : ℝ) - 1) / (2 * ((m : ℝ) + 1 / 2)))) := by
  set z : ℝ := (m : ℝ) + 1 / 2
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  induction j with
  | zero =>
    have h2z : 2 * z = ((2 * m : ℕ) : ℝ) + 1 := by dsimp only [z]; push_cast; ring
    have hz1 : z + 1 / 2 = (m : ℝ) + 1 := by dsimp only [z]; ring
    have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [add_zero, add_zero, zero_add, pow_one,
      show Finset.Icc 1 0 = ∅ by rfl, Finset.prod_empty, mul_one,
      h2z, hz1, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
      Nat.factorial_succ (2 * m), Nat.cast_mul, ← h2z]
    field_simp [hfm]
    push_cast; linarith [h2z]
  | succ j ih =>
    have hlhs :
        (((2 * m + 1 + (j + 1))! : ℕ) : ℝ) / (((m + (j + 1))! : ℕ) : ℝ) =
          ((((2 * m + 1 + j)! : ℕ) : ℝ) / (((m + j)! : ℕ) : ℝ)) *
            (((2 * m + 1 + j + 1 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ)) := by
      rw [show 2 * m + 1 + (j + 1) = (2 * m + 1 + j) + 1 by omega,
        show m + (j + 1) = (m + j) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have hf1 : (((m + j)! : ℕ) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hf2 : ((m + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hf1, hf2]
    have hfac :
        2 * ((1 + ((j + 1 : ℕ) : ℝ) / (2 * z)) /
            (1 + (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * z))) =
          ((2 * m + 1 + j + 1 : ℕ) : ℝ) / ((m + j + 1 : ℕ) : ℝ) := by
      have hden1 : 1 + (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * z) ≠ 0 := by
        have hpos : 0 < (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * z) :=
          div_pos (by push_cast; linarith) (by positivity)
        linarith
      have hden2 : ((m + j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have hden1_val : 1 + (2 * ((j + 1 : ℕ) : ℝ) - 1) / (2 * z) =
          ((m + j + 1 : ℕ) : ℝ) / z := by
        dsimp only [z] at hz_ne ⊢
        field_simp [hz_ne]
        push_cast; ring
      have hnum_val : 1 + ((j + 1 : ℕ) : ℝ) / (2 * z) =
          ((2 * m + 1 + j + 1 : ℕ) : ℝ) / (2 * z) := by
        dsimp only [z] at hz_ne ⊢
        field_simp [hz_ne]
        push_cast; ring
      rw [hden1_val, hnum_val]
      field_simp [hden2, hz_ne]
    rw [hlhs, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1), pow_succ _ (j + 1), ← hfac]
    ring

/-- Gamma-quotient identity $\frac{m!}{(m+p)!} =
\frac{\Gamma(z + \frac{1}{2})}{\Gamma(z + p + \frac{1}{2})}$ for $z = m + \frac{1}{2}$. -/
theorem odd_prefactor_factorial_ratio_eq_gamma_div (m p : ℕ) :
    (m ! : ℝ) / (((m + p)! : ℕ) : ℝ) =
      Gamma (((m : ℝ) + 1 / 2) + 1 / 2) /
        Gamma (((m : ℝ) + 1 / 2) + (p : ℝ) + 1 / 2) := by
  have h1 : ((m : ℝ) + 1 / 2) + 1 / 2 = (m : ℝ) + 1 := by ring
  have h2 : ((m : ℝ) + 1 / 2) + (p : ℝ) + 1 / 2 = ((m + p : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]

/-- Reciprocal rising-product identity
$\frac{m!}{(m+p)!} = \frac{1}{z^p} \prod_{a=1}^p \frac{1}{1 + \frac{2a - 1}{2z}}$
for $z = m + \frac{1}{2}$. -/
theorem odd_prefactor_factorial_ratio_eq_prod_Icc (m p : ℕ) :
    (m ! : ℝ) / (((m + p)! : ℕ) : ℝ) =
      (1 / ((m : ℝ) + 1 / 2) ^ p) *
        ∏ a ∈ Finset.Icc 1 p,
          (1 / (1 + (2 * (a : ℝ) - 1) / (2 * ((m : ℝ) + 1 / 2)))) := by
  set z : ℝ := (m : ℝ) + 1 / 2
  have hz_pos : 0 < z := by dsimp only [z]; positivity
  induction p with
  | zero =>
    have hfm : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    simp [hfm]
  | succ p ih =>
    have hlhs :
        (m ! : ℝ) / (((m + (p + 1))! : ℕ) : ℝ) =
          ((m ! : ℝ) / (((m + p)! : ℕ) : ℝ)) * (1 / ((m + p + 1 : ℕ) : ℝ)) := by
      rw [show m + (p + 1) = (m + p) + 1 by omega, Nat.factorial_succ, Nat.cast_mul,
        div_mul_div_comm, mul_one, mul_comm]
    have hstep :
        (1 / z) * (1 / (1 + (2 * ((p + 1 : ℕ) : ℝ) - 1) / (2 * z))) =
          1 / ((m + p + 1 : ℕ) : ℝ) := by
      have hz_ne : z ≠ 0 := hz_pos.ne'
      have hden1_val : 1 + (2 * ((p + 1 : ℕ) : ℝ) - 1) / (2 * z) =
          ((m + p + 1 : ℕ) : ℝ) / z := by
        dsimp only [z] at hz_ne ⊢
        field_simp [hz_ne]
        push_cast; ring
      have hden2 : ((m + p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hden1_val]
      field_simp [hz_ne, hden2]
    rw [hlhs, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ p + 1), pow_succ, ← hstep]
    ring_nf

end FactorialProductIdentities

/-! ### Unbalanced multiplicative Gamma-quotient expansion and exact bridges -/

section UnbalancedQuotient

/-- **Uniform multiplicative expansion for arbitrary (possibly unbalanced) Gamma quotients (ratio
form)**: for finite index types `ι, κ`, truncation order `M : ℕ`, compact shift set `H ⊆ ℝ`, and
lower scaling bound `0 < c`, there exist `x₀ > 0` and `C ≥ 0` such that for all `x ≥ x₀`,
`lam j ≥ c`, `mu k ≥ c`, and `u j, v k ∈ H`, `gammaQuotient lam u mu v x` divided by
`exp (Λ * x * log x + Θ * x + U * log x + K)` differs from
`∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n` by at most
`C / x ^ (M + 1)`. -/
theorem exists_abs_gammaQuotient_div_exp_leading_sub_le (ι κ : Type*) [Fintype ι] [Fintype κ]
    (M : ℕ) {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        |gammaQuotient lam u mu v x /
            exp (gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
              gammaQuotientU u v * log x + gammaQuotientK lam u mu v) -
          ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          C / x ^ (M + 1) := by
  obtain ⟨x₁, C₁, hx₁, hC₁, hlog⟩ := exists_abs_log_gammaQuotient_sub_le ι κ M hH hc
  obtain ⟨B₀, hB₀, hcoeff⟩ := exists_abs_gammaQuotientLogCoeff_le ι κ M hH hc
  set B : ℝ := max B₀ C₁
  have hB : 0 ≤ B := le_trans hB₀ (le_max_left B₀ C₁)
  obtain ⟨x₂, C, hx₂, hC, hexp⟩ := exists_abs_exp_sub_sum_expSeriesCoeff_le M hB
  refine ⟨max x₁ x₂, C, lt_of_lt_of_le hx₁ (le_max_left x₁ x₂), hC,
    fun x hx lam u mu v hlam hmu hu hv ↦ ?_⟩
  have hx1 : x₁ ≤ x := (le_max_left x₁ x₂).trans hx
  have hx2 : x₂ ≤ x := (le_max_right x₁ x₂).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le hx₁ hx1
  obtain ⟨hF_pos, hlog_bd⟩ := hlog x hx1 lam u mu v hlam hmu hu hv
  set S : ℝ := ∑ n ∈ Finset.Icc 1 M, gammaQuotientLogCoeff lam u mu v n / x ^ n
  set base : ℝ := gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
    gammaQuotientU u v * log x + gammaQuotientK lam u mu v
  set r : ℝ := log (gammaQuotient lam u mu v x) - (base + S)
  have hr_bd : |r| ≤ B / x ^ (M + 1) := by
    dsimp only [r, base]
    exact hlog_bd.trans (div_le_div_of_nonneg_right (le_max_right B₀ C₁) (by positivity))
  have ha_bd : ∀ k ∈ Finset.Icc 1 M, |gammaQuotientLogCoeff lam u mu v k| ≤ B := fun k hk ↦
    (hcoeff lam u mu v hlam hmu hu hv k (Finset.mem_Icc.mp hk).2).trans (le_max_left B₀ C₁)
  have hdiv_eq : gammaQuotient lam u mu v x / exp base = exp (S + r) := by
    rw [← exp_log hF_pos, ← exp_sub]
    congr 1; dsimp only [r]; ring
  rw [hdiv_eq]
  simpa only [gammaQuotientMultCoeff_def] using
    hexp (gammaQuotientLogCoeff lam u mu v) ha_bd x hx2 r hr_bd

/-- **Uniform multiplicative expansion for arbitrary Gamma quotients (product form)**. -/
theorem exists_abs_gammaQuotient_sub_exp_leading_mul_le (ι κ : Type*) [Fintype ι] [Fintype κ]
    (M : ℕ) {H : Set ℝ} (hH : IsCompact H) {c : ℝ} (hc : 0 < c) :
    ∃ x₀ C : ℝ, 0 < x₀ ∧ 0 ≤ C ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ (lam u : ι → ℝ) (mu v : κ → ℝ),
        (∀ j, c ≤ lam j) → (∀ k, c ≤ mu k) → (∀ j, u j ∈ H) → (∀ k, v k ∈ H) →
        |gammaQuotient lam u mu v x -
            exp (gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
                gammaQuotientU u v * log x + gammaQuotientK lam u mu v) *
              ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n| ≤
          exp (gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
              gammaQuotientU u v * log x + gammaQuotientK lam u mu v) * (C / x ^ (M + 1)) := by
  obtain ⟨x₀, C, hx₀, hC, hdiv⟩ :=
    exists_abs_gammaQuotient_div_exp_leading_sub_le ι κ M hH hc
  refine ⟨x₀, C, hx₀, hC, fun x hx lam u mu v hlam hmu hu hv ↦ ?_⟩
  set L : ℝ := exp (gammaQuotientLambda lam mu * x * log x + gammaQuotientTheta lam mu * x +
    gammaQuotientU u v * log x + gammaQuotientK lam u mu v)
  have hL_pos : 0 < L := exp_pos _
  set P : ℝ := ∑ n ∈ Finset.range (M + 1), gammaQuotientMultCoeff lam u mu v n / x ^ n
  have hmul : gammaQuotient lam u mu v x - L * P = L * (gammaQuotient lam u mu v x / L - P) := by
    field_simp [hL_pos.ne']
  rw [hmul, abs_mul, abs_of_pos hL_pos]
  exact mul_le_mul_of_nonneg_left (hdiv x hx lam u mu v hlam hmu hu hv) hL_pos.le

/-- Exact Gamma-quotient representation of `rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m`
in `ℝ` for all `p, m : ℕ`. -/
theorem gueEvenGammaQuotient_eq (p m : ℕ) :
    ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) =
      (gueCenterConst p : ℝ) *
        gammaQuotient (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) (2 * m : ℝ) := by
  rw [rectContentProd_mul_gueEvenBaseDet, Rat.cast_mul, Rat.cast_prod,
    gammaQuotient_def, Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  simp only [gueEvenLam_apply, one_mul, gueEvenU_inl, gueEvenU_inr,
    gueEvenMu_apply, gueEvenV_inl, gueEvenV_inr]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ Gamma (2 * (m : ℝ) + ((j : ℝ) + 1))) p,
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ Gamma (2 * (m : ℝ) + ((p : ℝ) + (j : ℝ) + 1))) p,
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ Gamma (1 / 2 * (2 * (m : ℝ)) + ((j : ℝ) + 1))) p,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : (2 * (m : ℝ) + ((j : ℝ) + 1)) = ((2 * m + j : ℕ) : ℝ) + 1 := by push_cast; ring
  have h2 : (2 * (m : ℝ) + ((p : ℝ) + (j : ℝ) + 1)) = ((2 * m + p + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h3 : (1 / 2 * (2 * (m : ℝ)) + ((j : ℝ) + 1)) = ((m + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, h3, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  push_cast; ring

/-- Exact Gamma-quotient representation of
`rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m` in `ℝ` for all `p, m : ℕ`. -/
theorem gueOddGammaQuotient_eq (p m : ℕ) :
    ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) =
      (-1 : ℝ) ^ p * (gueCenterConst p : ℝ) *
        gammaQuotient (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) (2 * m + 1 : ℝ) := by
  rw [rectContentProd_mul_gueOddBaseDet]
  have hfac_shift :
      ((m ! : ℚ) / ((m + p)! : ℚ)) *
          ∏ j ∈ Finset.range p,
            (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2) =
        ∏ j ∈ Finset.range p,
          (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) /
            (((m + j)! : ℚ) * ((m + 1 + j)! : ℚ))) := by
    have htel :
        (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * (m ! : ℚ) =
          ((m + p)! : ℚ) * ∏ j ∈ Finset.range p, ((m + j)! : ℚ) := by
      induction p with
      | zero => simp
      | succ p ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ]
        calc (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * ((m + 1 + p)! : ℚ) * (m ! : ℚ)
            = ((∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * (m ! : ℚ)) * ((m + 1 + p)! : ℚ) := by
                ring
          _ = (((m + p)! : ℚ) * ∏ j ∈ Finset.range p, ((m + j)! : ℚ)) * ((m + 1 + p)! : ℚ) := by
                rw [ih]
          _ = ((m + (p + 1))! : ℚ) *
                ((∏ j ∈ Finset.range p, ((m + j)! : ℚ)) * ((m + p)! : ℚ)) := by
                rw [show m + 1 + p = m + (p + 1) by omega]; ring
    have hne1 : (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne2 : (∏ j ∈ Finset.range p, ((m + j)! : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne3 : ((m + p)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
    simp_rw [Finset.prod_mul_distrib, Finset.prod_pow]
    field_simp
    linear_combination htel
  rw [show (-1 : ℚ) ^ p * ((m ! : ℚ) / ((m + p)! : ℚ)) * gueCenterConst p *
        ∏ j ∈ Finset.range p,
          (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2) =
      (-1 : ℚ) ^ p * gueCenterConst p *
        (((m ! : ℚ) / ((m + p)! : ℚ)) *
          ∏ j ∈ Finset.range p,
            (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2)) by ring,
    hfac_shift, Rat.cast_mul, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_prod, gammaQuotient_def, Fintype.prod_sum_type, Fintype.prod_sum_type]
  congr 1
  simp only [gueEvenLam_apply, one_mul, gueEvenU_inl, gueEvenU_inr,
    gueEvenMu_apply, gueOddV_inl, gueOddV_inr]
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ Gamma ((2 * (m : ℝ) + 1) + ((j : ℝ) + 1))) p,
    Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ Gamma ((2 * (m : ℝ) + 1) + ((p : ℝ) + (j : ℝ) + 1))) p,
    Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ Gamma (1 / 2 * (2 * (m : ℝ) + 1) + ((j : ℝ) + 1 / 2))) p,
    Fin.prod_univ_eq_prod_range
      (fun j : ℕ ↦ Gamma (1 / 2 * (2 * (m : ℝ) + 1) + ((j : ℝ) + 3 / 2))) p,
    ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 : ((2 * (m : ℝ) + 1) + ((j : ℝ) + 1)) = ((2 * m + 1 + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h2 : ((2 * (m : ℝ) + 1) + ((p : ℝ) + (j : ℝ) + 1)) =
      ((2 * m + 1 + p + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h3 : (1 / 2 * (2 * (m : ℝ) + 1) + ((j : ℝ) + 1 / 2)) = ((m + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  have h4 : (1 / 2 * (2 * (m : ℝ) + 1) + ((j : ℝ) + 3 / 2)) = ((m + 1 + j : ℕ) : ℝ) + 1 := by
    push_cast; ring
  rw [h1, h2, h3, h4, Gamma_nat_eq_factorial, Gamma_nat_eq_factorial,
    Gamma_nat_eq_factorial, Gamma_nat_eq_factorial]
  push_cast; ring

end UnbalancedQuotient

/-! ### Arbitrary-order uniform asymptotics for GUE factorial ratios -/

section GeneralOrderAsymptotics

private lemma gue_compact_bounds (p : ℕ) :
    (∀ j : Fin p ⊕ Fin p, (1 / 2 : ℝ) ≤ gueEvenLam p j) ∧
      (∀ k : Fin p ⊕ Fin p, (1 / 2 : ℝ) ≤ gueEvenMu p k) ∧
      (∀ j : Fin p ⊕ Fin p, gueEvenU p j ∈ Set.Icc (0 : ℝ) (2 * (p : ℝ) + 2)) ∧
      (∀ k : Fin p ⊕ Fin p, gueEvenV p k ∈ Set.Icc (0 : ℝ) (2 * (p : ℝ) + 2)) ∧
      (∀ k : Fin p ⊕ Fin p, gueOddV p k ∈ Set.Icc (0 : ℝ) (2 * (p : ℝ) + 2)) := by
  refine ⟨fun _ ↦ by simp only [gueEvenLam_apply]; norm_num, fun _ ↦ by simp,
    fun j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rcases j with j | j <;> simp only [gueEvenU_inl, gueEvenU_inr, Set.mem_Icc] <;>
      have hj : (j : ℝ) ≤ p := by exact_mod_cast j.isLt.le
    · constructor <;>
        linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    · constructor <;>
        linarith [(Nat.cast_nonneg j.1 : (0 : ℝ) ≤ j), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · rcases k with k | k <;> simp only [gueEvenV_inl, gueEvenV_inr, Set.mem_Icc] <;>
      have hk : (k : ℝ) ≤ p := by exact_mod_cast k.isLt.le
    · constructor <;>
        linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    · constructor <;>
        linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
  · rcases k with k | k <;> simp only [gueOddV_inl, gueOddV_inr, Set.mem_Icc] <;>
      have hk : (k : ℝ) ≤ p := by exact_mod_cast k.isLt.le
    · constructor <;>
        linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    · constructor <;>
        linarith [(Nat.cast_nonneg k.1 : (0 : ℝ) ≤ k), (Nat.cast_nonneg p : (0 : ℝ) ≤ p)]

private lemma gue_leading_at_nat (p N : ℕ) (hN : 0 < N) :
    exp (gammaQuotientLambda (gueEvenLam p) (gueEvenMu p) * (N : ℝ) * log (N : ℝ) +
          gammaQuotientTheta (gueEvenLam p) (gueEvenMu p) * (N : ℝ) +
          (p : ℝ) ^ 2 * log (N : ℝ) + (p : ℝ) ^ 2 * log 2) =
      exp (-((N : ℝ) * (p : ℝ))) * (2 * (N : ℝ)) ^ (N * p + p ^ 2) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [gammaQuotientLambda_gueEven, gammaQuotientTheta_gueEven, exp_gueLeading_eq p hN_pos]
  rw [show (N : ℝ) * (p : ℝ) + (p : ℝ) ^ 2 = ((N * p + p ^ 2 : ℕ) : ℝ) by push_cast; ring,
    rpow_natCast]

/-- Arbitrary-order relative asymptotic expansion for $C_{((2m)^{2p})}(2p)\,D_e(2m)$ with error
$\mathcal{O}(N^{-(M+1)})$ for any fixed $p, M \in \mathbb{N}$. -/
theorem exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le (p M : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
            (exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ)) -
          ∑ n ∈ Finset.range (M + 1), gueEvenAsympCoeff p n / ((2 * m : ℕ) : ℝ) ^ n| ≤
          C / ((2 * m : ℕ) : ℝ) ^ (M + 1) := by
  obtain ⟨x₀, C, hx₀, hC, hbd⟩ :=
    exists_abs_gammaQuotient_div_exp_leading_sub_le (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) M
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (p : ℝ) + 2)) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt x₀
  refine ⟨max N₀ 1, C, lt_of_lt_of_le one_pos (le_max_right _ _), hC, fun m hm ↦ ?_⟩
  have h2m_pos : 0 < 2 * m := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right _ _)) hm
  have hm' : (N₀ : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left N₀ 1).trans hm
  have hx : x₀ ≤ ((2 * m : ℕ) : ℝ) := hN₀.le.trans hm'
  have hb := gue_compact_bounds p
  have hq := hbd ((2 * m : ℕ) : ℝ) hx (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
  have hU := gammaQuotientU_gueEven p
  have hK := gammaQuotientK_gueEven p
  rw [hU, hK, gue_leading_at_nat p (2 * m) h2m_pos] at hq
  have hgamma : (0 : ℝ) < (gueCenterConst p : ℝ) := by exact_mod_cast gueCenterConst_pos p
  have hnum :
      ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
          (exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ)) =
        gammaQuotient (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) (2 * m : ℝ) /
          (exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2)) := by
    rw [gueEvenGammaQuotient_eq]
    push_cast
    field_simp [hgamma.ne']
  rw [hnum]
  simpa only [gueEvenAsympCoeff_def, Nat.cast_mul, Nat.cast_ofNat] using hq

/-- Arbitrary-order absolute asymptotic expansion for $C_{((2m)^{2p})}(2p)\,D_e(2m)$. -/
theorem exists_abs_rectContentProd_mul_gueEvenBaseDet_sub_le (p M : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) -
            exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ) *
              ∑ n ∈ Finset.range (M + 1), gueEvenAsympCoeff p n / ((2 * m : ℕ) : ℝ) ^ n| ≤
          exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ) *
            (C / ((2 * m : ℕ) : ℝ) ^ (M + 1)) := by
  obtain ⟨N₀, C, hN₀, hC, hdiv⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le p M
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast lt_of_lt_of_le hN₀ hm
  have hgamma : (0 : ℝ) < (gueCenterConst p : ℝ) := by exact_mod_cast gueCenterConst_pos p
  set L : ℝ := exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
    (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ)
  have hL_pos : 0 < L := by positivity
  set P : ℝ := ∑ n ∈ Finset.range (M + 1), gueEvenAsympCoeff p n / ((2 * m : ℕ) : ℝ) ^ n
  have hmul :
      ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) - L * P =
        L * (((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) / L - P) := by
    field_simp [hL_pos.ne']
  rw [hmul, abs_mul, abs_of_pos hL_pos]
  exact mul_le_mul_of_nonneg_left (hdiv m hm) hL_pos.le

/-- Arbitrary-order relative asymptotic expansion for $C_{((2m+1)^{2p})}(2p)\,D_o(2m+1)$ with
error $\mathcal{O}(N^{-(M+1)})$ for any fixed $p, M \in \mathbb{N}$. -/
theorem exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le (p M : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
            ((-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
              (gueCenterConst p : ℝ)) -
          ∑ n ∈ Finset.range (M + 1), gueOddAsympCoeff p n / ((2 * m + 1 : ℕ) : ℝ) ^ n| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ (M + 1) := by
  obtain ⟨x₀, C, hx₀, hC, hbd⟩ :=
    exists_abs_gammaQuotient_div_exp_leading_sub_le (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) M
      (isCompact_Icc (a := (0 : ℝ)) (b := 2 * (p : ℝ) + 2)) (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt x₀
  refine ⟨max N₀ 1, C, lt_of_lt_of_le one_pos (le_max_right _ _), hC, fun m hm ↦ ?_⟩
  have hN_pos : 0 < 2 * m + 1 := Nat.succ_pos _
  have hm' : (N₀ : ℝ) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
    exact_mod_cast (le_max_left N₀ 1).trans hm
  have hx : x₀ ≤ ((2 * m + 1 : ℕ) : ℝ) := hN₀.le.trans hm'
  have hb := gue_compact_bounds p
  have hq := hbd ((2 * m + 1 : ℕ) : ℝ) hx (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p)
    hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.2
  have hU := gammaQuotientU_gueOdd p
  have hK := gammaQuotientK_gueOdd p
  rw [hU, hK, gue_leading_at_nat p (2 * m + 1) hN_pos] at hq
  have hgamma : (0 : ℝ) < (gueCenterConst p : ℝ) := by exact_mod_cast gueCenterConst_pos p
  have hsign : ((-1 : ℝ) ^ p) ≠ 0 := pow_ne_zero p (by norm_num)
  have hnum :
      ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
          ((-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
            (gueCenterConst p : ℝ)) =
        gammaQuotient (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) (2 * m + 1 : ℝ) /
          (exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2)) := by
    rw [gueOddGammaQuotient_eq]
    push_cast
    field_simp [hgamma.ne', hsign]
  rw [hnum]
  simpa only [gueOddAsympCoeff_def, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    using hq

/-- Arbitrary-order absolute asymptotic expansion for $C_{((2m+1)^{2p})}(2p)\,D_o(2m+1)$. -/
theorem exists_abs_rectContentProd_mul_gueOddBaseDet_sub_le (p M : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) -
            (-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
              (gueCenterConst p : ℝ) *
              ∑ n ∈ Finset.range (M + 1), gueOddAsympCoeff p n / ((2 * m + 1 : ℕ) : ℝ) ^ n| ≤
          exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
            (gueCenterConst p : ℝ) * (C / ((2 * m + 1 : ℕ) : ℝ) ^ (M + 1)) := by
  obtain ⟨N₀, C, hN₀, hC, hdiv⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p M
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have hN_pos : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have hgamma : (0 : ℝ) < (gueCenterConst p : ℝ) := by exact_mod_cast gueCenterConst_pos p
  set L : ℝ := exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
    (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) * (gueCenterConst p : ℝ)
  have hL_pos : 0 < L := by positivity
  set Lsigned : ℝ := (-1 : ℝ) ^ p * L
  have hLsigned_ne : Lsigned ≠ 0 := by dsimp only [Lsigned]; positivity
  have hLsigned_abs : |Lsigned| = L := by
    dsimp only [Lsigned]
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hL_pos]
  set P : ℝ := ∑ n ∈ Finset.range (M + 1), gueOddAsympCoeff p n / ((2 * m + 1 : ℕ) : ℝ) ^ n
  have hmul :
      ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) - Lsigned * P =
        Lsigned *
          (((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) / Lsigned -
            P) := by
    field_simp [hLsigned_ne]
  have hdiv' := hdiv m hm
  have hLsigned_eq :
      (-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
          (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) * (gueCenterConst p : ℝ) =
        Lsigned := by
    dsimp only [Lsigned, L]; ring
  rw [hLsigned_eq] at hdiv' ⊢
  rw [hmul, abs_mul, hLsigned_abs]
  exact mul_le_mul_of_nonneg_left hdiv' hL_pos.le

end GeneralOrderAsymptotics

/-! ### Explicit order-1, order-6, and $p = 1$ order-9 expansions and witnesses -/

section MainAsymptotics

/-- Even-$N$ asymptotic expansion with explicit $N^{-1}$ term and $\mathcal{O}(N^{-2})$
relative error for every $p \in \mathbb{N}$. -/
theorem rectContentProd_mul_gueEvenBaseDet_asymp_order_one (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
            (exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ)) -
          (1 + (p : ℝ) / (6 * ((2 * m : ℕ) : ℝ)) * (4 * (p : ℝ) ^ 2 + 1))| ≤
          C / ((2 * m : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le p 1
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, div_one, pow_one,
    gueEvenAsympCoeff_zero, gueEvenAsympCoeff_one] at h
  simpa only [show ∀ a b c : ℝ, a / (6 * c) * b = a / 6 * b / c by intros; ring] using h

/-- Odd-$N$ asymptotic expansion with explicit $N^{-1}$ term and $\mathcal{O}(N^{-2})$
relative error for every $p \in \mathbb{N}$. -/
theorem rectContentProd_mul_gueOddBaseDet_asymp_order_one (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
            ((-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
              (gueCenterConst p : ℝ)) -
          (1 + (p : ℝ) / (3 * ((2 * m + 1 : ℕ) : ℝ)) * (2 * (p : ℝ) ^ 2 - 1))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p 1
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  rw [Finset.sum_range_succ, Finset.sum_range_one, pow_zero, div_one, pow_one,
    gueOddAsympCoeff_zero, gueOddAsympCoeff_one] at h
  simpa only [show ∀ a b c : ℝ, a / (3 * c) * b = a / 3 * b / c by intros; ring] using h

/-- Even-$N$ asymptotic expansion through $N^{-6}$ with
$\mathcal{O}(N^{-7})$ relative error for every $p \in \mathbb{N}$. -/
theorem rectContentProd_mul_gueEvenBaseDet_asymp_order_six (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
            (exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) * (gueCenterConst p : ℝ)) -
          (1 +
            (p : ℝ) / (6 * ((2 * m : ℕ) : ℝ)) * (4 * (p : ℝ) ^ 2 + 1) +
            (p : ℝ) ^ 2 / (72 * ((2 * m : ℕ) : ℝ) ^ 2) *
              (16 * (p : ℝ) ^ 4 - 16 * (p : ℝ) ^ 2 - 11) +
            (p : ℝ) / (6480 * ((2 * m : ℕ) : ℝ) ^ 3) *
              (320 * (p : ℝ) ^ 8 - 1200 * (p : ℝ) ^ 6 + 708 * (p : ℝ) ^ 4 +
                1265 * (p : ℝ) ^ 2 - 756) +
            (p : ℝ) ^ 2 / (155520 * ((2 * m : ℕ) : ℝ) ^ 4) *
              (1280 * (p : ℝ) ^ 10 - 10240 * (p : ℝ) ^ 8 + 25248 * (p : ℝ) ^ 6 -
                6400 * (p : ℝ) ^ 4 - 56371 * (p : ℝ) ^ 2 + 51408) +
            (p : ℝ) / (6531840 * ((2 * m : ℕ) : ℝ) ^ 5) *
              (7168 * (p : ℝ) ^ 14 - 98560 * (p : ℝ) ^ 12 + 499072 * (p : ℝ) ^ 10 -
                982688 * (p : ℝ) ^ 8 - 399844 * (p : ℝ) ^ 6 + 4606735 * (p : ℝ) ^ 4 -
                5598936 * (p : ℝ) ^ 2 + 1607040) +
            (p : ℝ) ^ 2 / (1175731200 * ((2 * m : ℕ) : ℝ) ^ 6) *
              (143360 * (p : ℝ) ^ 16 - 3010560 * (p : ℝ) ^ 14 + 25294080 * (p : ℝ) ^ 12 -
                103093760 * (p : ℝ) ^ 10 + 158864016 * (p : ℝ) ^ 8 + 298943760 * (p : ℝ) ^ 6 -
                1697420809 * (p : ℝ) ^ 4 + 2663679600 * (p : ℝ) ^ 2 - 1390123296))| ≤
          C / ((2 * m : ℕ) : ℝ) ^ 7 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le p 6
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    gueEvenAsympCoeff_zero, gueEvenAsympCoeff_one, gueEvenAsympCoeff_two,
    gueEvenAsympCoeff_three, gueEvenAsympCoeff_four, gueEvenAsympCoeff_five,
    gueEvenAsympCoeff_six] at h
  convert h using 3
  ring

/-- Odd-$N$ asymptotic expansion through $N^{-6}$ with
$\mathcal{O}(N^{-7})$ relative error for every $p \in \mathbb{N}$. -/
theorem rectContentProd_mul_gueOddBaseDet_asymp_order_six (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
            ((-1 : ℝ) ^ p * exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
              (gueCenterConst p : ℝ)) -
          (1 +
            (p : ℝ) / (3 * ((2 * m + 1 : ℕ) : ℝ)) * (2 * (p : ℝ) ^ 2 - 1) +
            (p : ℝ) ^ 2 / (18 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) *
              (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) +
            (p : ℝ) / (810 * ((2 * m + 1 : ℕ) : ℝ) ^ 3) *
              (40 * (p : ℝ) ^ 8 - 240 * (p : ℝ) ^ 6 + 516 * (p : ℝ) ^ 4 -
                455 * (p : ℝ) ^ 2 + 108) +
            (p : ℝ) ^ 2 / (9720 * ((2 * m + 1 : ℕ) : ℝ) ^ 4) *
              (80 * (p : ℝ) ^ 10 - 880 * (p : ℝ) ^ 8 + 3828 * (p : ℝ) ^ 6 -
                8356 * (p : ℝ) ^ 4 + 9509 * (p : ℝ) ^ 2 - 4320) +
            (p : ℝ) / (204120 * ((2 * m + 1 : ℕ) : ℝ) ^ 5) *
              (224 * (p : ℝ) ^ 14 - 3920 * (p : ℝ) ^ 12 + 28616 * (p : ℝ) ^ 10 -
                113428 * (p : ℝ) ^ 8 + 266818 * (p : ℝ) ^ 6 - 372127 * (p : ℝ) ^ 4 +
                255528 * (p : ℝ) ^ 2 - 51840) +
            (p : ℝ) ^ 2 / (18370800 * ((2 * m + 1 : ℕ) : ℝ) ^ 6) *
              (2240 * (p : ℝ) ^ 16 - 57120 * (p : ℝ) ^ 14 + 628320 * (p : ℝ) ^ 12 -
                3919160 * (p : ℝ) ^ 10 + 15363624 * (p : ℝ) ^ 8 - 39481170 * (p : ℝ) ^ 6 +
                65605589 * (p : ℝ) ^ 4 - 62864640 * (p : ℝ) ^ 2 + 25046496))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 7 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le p 6
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    gueOddAsympCoeff_zero, gueOddAsympCoeff_one, gueOddAsympCoeff_two,
    gueOddAsympCoeff_three, gueOddAsympCoeff_four, gueOddAsympCoeff_five,
    gueOddAsympCoeff_six] at h
  convert h using 3
  ring

/-- Special ($p = 1$) even-$N$ asymptotic expansion through $N^{-9}$ with
$\mathcal{O}(N^{-10})$ relative error. -/
theorem rectContentProd_mul_gueEvenBaseDet_one_asymp_order_nine :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        |((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℝ) /
            (exp (-((2 * m : ℕ) : ℝ)) * (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m + 1)) -
          (1 + 5 / (6 * ((2 * m : ℕ) : ℝ)) - 11 / (72 * ((2 * m : ℕ) : ℝ) ^ 2) +
            337 / (6480 * ((2 * m : ℕ) : ℝ) ^ 3) + 985 / (31104 * ((2 * m : ℕ) : ℝ) ^ 4) -
            360013 / (6531840 * ((2 * m : ℕ) : ℝ) ^ 5) -
            46723609 / (1175731200 * ((2 * m : ℕ) : ℝ) ^ 6) +
            224766221 / (1410877440 * ((2 * m : ℕ) : ℝ) ^ 7) +
            41757020981 / (338610585600 * ((2 * m : ℕ) : ℝ) ^ 8) -
            889926952101377 / (1005673439232000 * ((2 * m : ℕ) : ℝ) ^ 9))| ≤
          C / ((2 * m : ℕ) : ℝ) ^ 10 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueEvenBaseDet_div_sub_le 1 9
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  have h789 := gueEvenAsympCoeff_one_seven_eight_nine
  have hgc : (gueCenterConst 1 : ℝ) = 1 := by
    rw [gueCenterConst_def, Finset.prod_range_one]; norm_num
  have h1 : gueEvenAsympCoeff 1 1 = 5 / 6 := by rw [gueEvenAsympCoeff_one]; norm_num
  have h2 : gueEvenAsympCoeff 1 2 = -11 / 72 := by rw [gueEvenAsympCoeff_two]; norm_num
  have h3 : gueEvenAsympCoeff 1 3 = 337 / 6480 := by rw [gueEvenAsympCoeff_three]; norm_num
  have h4 : gueEvenAsympCoeff 1 4 = 985 / 31104 := by rw [gueEvenAsympCoeff_four]; norm_num
  have h5 : gueEvenAsympCoeff 1 5 = -360013 / 6531840 := by rw [gueEvenAsympCoeff_five]; norm_num
  have h6 : gueEvenAsympCoeff 1 6 = -46723609 / 1175731200 := by
    rw [gueEvenAsympCoeff_six]; norm_num
  simp only [one_pow, Nat.cast_one, mul_one, hgc] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    gueEvenAsympCoeff_zero, h1, h2, h3, h4, h5, h6, h789.1, h789.2.1, h789.2.2] at h
  convert h using 3
  ring

/-- Special ($p = 1$) odd-$N$ asymptotic expansion through $N^{-9}$ with
$\mathcal{O}(N^{-10})$ relative error. -/
theorem rectContentProd_mul_gueOddBaseDet_one_asymp_order_nine :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        |((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℝ) /
            ((-1 : ℝ) * exp (-((2 * m + 1 : ℕ) : ℝ)) *
              (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) + 1)) -
          (1 + 1 / (3 * ((2 * m + 1 : ℕ) : ℝ)) + 1 / (18 * ((2 * m + 1 : ℕ) : ℝ) ^ 2) -
            31 / (810 * ((2 * m + 1 : ℕ) : ℝ) ^ 3) - 139 / (9720 * ((2 * m + 1 : ℕ) : ℝ) ^ 4) +
            9871 / (204120 * ((2 * m + 1 : ℕ) : ℝ) ^ 5) +
            324179 / (18370800 * ((2 * m + 1 : ℕ) : ℝ) ^ 6) -
            8225671 / (55112400 * ((2 * m + 1 : ℕ) : ℝ) ^ 7) -
            69685339 / (1322697600 * ((2 * m + 1 : ℕ) : ℝ) ^ 8) +
            1674981058019 / (1964205936000 * ((2 * m + 1 : ℕ) : ℝ) ^ 9))| ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 10 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := exists_abs_rectContentProd_mul_gueOddBaseDet_div_sub_le 1 9
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  have h := hbd m hm
  have h789 := gueOddAsympCoeff_one_seven_eight_nine
  have hgc : (gueCenterConst 1 : ℝ) = 1 := by
    rw [gueCenterConst_def, Finset.prod_range_one]; norm_num
  have h1 : gueOddAsympCoeff 1 1 = 1 / 3 := by rw [gueOddAsympCoeff_one]; norm_num
  have h2 : gueOddAsympCoeff 1 2 = 1 / 18 := by rw [gueOddAsympCoeff_two]; norm_num
  have h3 : gueOddAsympCoeff 1 3 = -31 / 810 := by rw [gueOddAsympCoeff_three]; norm_num
  have h4 : gueOddAsympCoeff 1 4 = -139 / 9720 := by rw [gueOddAsympCoeff_four]; norm_num
  have h5 : gueOddAsympCoeff 1 5 = 9871 / 204120 := by rw [gueOddAsympCoeff_five]; norm_num
  have h6 : gueOddAsympCoeff 1 6 = 324179 / 18370800 := by rw [gueOddAsympCoeff_six]; norm_num
  simp only [pow_one, one_pow, Nat.cast_one, mul_one, hgc] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, div_one, pow_one,
    gueOddAsympCoeff_zero, h1, h2, h3, h4, h5, h6, h789.1, h789.2.1, h789.2.2] at h
  convert h using 3
  ring

/-! ### Concrete non-vacuity and sharpness witnesses -/

/-- Concrete evaluation witness at $N = 2, p = 1$: $\gamma_1 = 1$, $C_{(2^2)}(2) = 12$,
$D_e(2) = 1$, $D_{(2^2),0}^{(H)} = 1$, and $D_{(2^2),(1,1)}^{(H)} = -1$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_two_one_witness :
    gueCenterConst 1 = 1 ∧ rectContentProd 2 2 = 12 ∧ gueEvenBaseDet 1 1 = 1 ∧
      rectHermiteBoxDet 2 1 0 = 1 ∧ rectContentProd 2 2 * rectHermiteBoxDet 2 1 0 = 12 ∧
      rectHermiteBoxDet 2 1 (fun _ ↦ 1) = -1 := by
  have hgc : gueCenterConst 1 = 1 := by
    rw [gueCenterConst_def, Finset.prod_range_one]; norm_num
  have hrc : rectContentProd 2 2 = 12 := by
    rw [rectContentProd_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [Nat.factorial]
  have hge : gueEvenBaseDet 1 1 = 1 := by
    rw [gueEvenBaseDet_def, Finset.prod_range_one]; norm_num
  have hr0 : rectHermiteBoxDet 2 1 0 = 1 := by
    simpa [hge] using rectHermiteBoxDet_zero_even 1 1
  have hr1 : rectHermiteBoxDet 2 1 (fun _ ↦ 1) = -1 := by
    have h := rectHermiteBoxDet_one_one_even (p := 1) (by omega) 1
    simp only [Nat.cast_one, mul_one, hge] at h
    convert h using 2
    ext k; fin_cases k <;> simp
  exact ⟨hgc, hrc, hge, hr0, by rw [hrc, hr0, mul_one], hr1⟩

/-- Concrete evaluation witness at $N = 3, p = 2$: $\gamma_2 = 1/12$, $D_o(3) = 1/24$,
$C_{(3^4)}(4) = 1036800$, $C_{(3^4)}(4)\,D_{(3^4),0}^{(H)} = 43200$, and
$D_{(3^4),(2,1,1)}^{(H)} = -1/12$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_three_two_witness :
    gueCenterConst 2 = 1 / 12 ∧ gueOddBaseDet 2 1 = 1 / 24 ∧
      rectHermiteBoxDet 3 2 0 = 1 / 24 ∧ rectContentProd 3 4 = 1036800 ∧
      rectContentProd 3 4 * rectHermiteBoxDet 3 2 0 = 43200 ∧
      rectHermiteBoxDet 3 2 (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) =
        -1 / 12 := by
  have hgc : gueCenterConst 2 = 1 / 12 := by
    rw [gueCenterConst_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [Nat.factorial]
  have hgo : gueOddBaseDet 2 1 = 1 / 24 := by
    rw [gueOddBaseDet_def, Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [Nat.factorial]
  have hr0 : rectHermiteBoxDet 3 2 0 = 1 / 24 := by
    simpa [hgo] using rectHermiteBoxDet_zero_odd 2 1
  have hrc : rectContentProd 3 4 = 1036800 := by
    rw [rectContentProd_def, Finset.prod_range_succ, Finset.prod_range_succ,
      Finset.prod_range_succ, Finset.prod_range_one]
    norm_num [Nat.factorial]
  have h211 :
      rectHermiteBoxDet 3 2 (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) =
        -1 / 12 := by
    have h := rectHermiteBoxDet_two_one_one_odd (p := 2) (by omega) 1
    rw [hgo] at h
    exact h.trans (by norm_num)
  exact ⟨hgc, hgo, hr0, hrc, by rw [hrc, hr0]; norm_num, h211⟩

/-- Vanishing witness for odd weight $|\nu| = 1$: `rectHermiteBoxDet 4 2 ν = 0` when
$\nu = (1, 0, 0, 0)$. -/
theorem rectHermiteBoxDet_odd_sum_vanish_witness :
    Odd (∑ k : Fin (2 * 2), (fun k : Fin (2 * 2) ↦ if k.1 = 0 then 1 else 0) k) ∧
      rectHermiteBoxDet 4 2 (fun k ↦ if k.1 = 0 then 1 else 0) = 0 := by
  have hsum : (∑ k : Fin (2 * 2), (fun k : Fin (2 * 2) ↦ if k.1 = 0 then 1 else 0) k) = 1 := by
    decide
  have hodd : Odd (∑ k : Fin (2 * 2), (fun k : Fin (2 * 2) ↦ if k.1 = 0 then 1 else 0) k) := by
    rw [hsum]; exact odd_one
  exact ⟨hodd, rectHermiteBoxDet_eq_zero_of_odd_sum hodd⟩

/-- Vanishing witness with even weight $|\nu| = 2$ but unbalanced column parity count
(`#(even (k - ν k)) = 0 ≠ 2`): `rectHermiteBoxDet N 2 (1, 0, 1, 0) = 0` for every `N : ℕ`. -/
theorem rectHermiteBoxDet_even_sum_card_ne_vanish_witness (N : ℕ) :
    Even (∑ k : Fin (2 * 2), (fun k : Fin (2 * 2) ↦ if Even k.1 then 1 else 0) k) ∧
      (rectHermiteEvenCols 2 (fun k ↦ if Even k.1 then 1 else 0)).card ≠ 2 ∧
      rectHermiteBoxDet N 2 (fun k ↦ if Even k.1 then 1 else 0) = 0 := by
  let ν : Fin (2 * 2) → ℕ := fun k ↦ if Even k.1 then 1 else 0
  have hev : Even (∑ k : Fin (2 * 2), ν k) := by
    have hsum : ∑ k : Fin (2 * 2), ν k = 2 := by decide
    rw [hsum]; exact even_two
  have hcard : (rectHermiteEvenCols 2 ν).card ≠ 2 := by
    have h0 : rectHermiteEvenCols 2 ν = ∅ := by
      ext k
      simp only [mem_rectHermiteEvenCols, Finset.notMem_empty, iff_false]
      fin_cases k <;> decide
    rw [h0, Finset.card_empty]
    omega
  exact ⟨hev, hcard, rectHermiteBoxDet_eq_zero_of_card_ne hcard⟩

end MainAsymptotics

end Papers.arxiv_2106_11743

-- Roadmap adaptation, December 7, 2026: use the ring_nf normalizer suggested by Lean.

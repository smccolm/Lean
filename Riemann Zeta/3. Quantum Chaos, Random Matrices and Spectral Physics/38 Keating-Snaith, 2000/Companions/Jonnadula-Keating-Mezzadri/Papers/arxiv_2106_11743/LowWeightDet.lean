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

public import Papers.arxiv_2106_11743.RectHermiteDet

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Low-Weight and $p = 1$ Evaluations of Hermite Rectangular Determinants

This module evaluates the rectangular Hermite determinant
`Papers.arxiv_2106_11743.rectHermiteBoxDet N p ν` for:
1. $p = 1$ ($\nu = (\nu_0, \nu_1)$ with both parts even or both odd), explicitly guarding against
   natural-number subtraction underflow and deriving the corresponding products with
   `Papers.arxiv_2106_11743.rectContentProd N 2`;
2. general single-column shifted half-factorial Vandermonde blocks via
   `Papers.arxiv_2106_11743.invEvenHalfFactorial_blockDet_shift_zero`;
3. all seven partition shapes of weight $|\nu| \in \{2, 4\}$ (`(2)`, `(1^2)`, `(4)`, `(3, 1)`,
   `(2^2)` for $p \ge 1$, and `(2, 1^2)`, `(1^4)` for $p \ge 2$) at both even ($N = 2m$) and odd
   ($N = 2m + 1$) matrix dimensions and arbitrary $m \in \mathbb{N}$.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_even_of_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_even_of_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_odd_of_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_odd_of_odd`,
  `Papers.arxiv_2106_11743.rectContentProd_two`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_even`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_odd`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_even`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_odd`:
  explicit $p = 1$ evaluations for $D_{\lambda\nu}^{(H)}$ and $C_\lambda(2)\,D_{\lambda\nu}^{(H)}$.
* `Papers.arxiv_2106_11743.invEvenHalfFactorial_blockDet_shift_zero`: general shifted-column
  $p \times p$ half-factorial block Vandermonde evaluation for arbitrary shift $d \in \mathbb{N}$.
* `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_one_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_one_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_four_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_four_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_three_one_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_three_one_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_two_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_two_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_one_one_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_one_one_odd`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_four_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_four_odd`:
  all weight-$2$ and weight-$4$ evaluations for arbitrary $m, p$.

## Source correspondence

* `moments_v7.tex`:
  - Section 4.2 (`\label{sec:outside center}`, Table 1 `\label{table:D_lambda_nu}`, lines 494–513):
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_one_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_one_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_four_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_four_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_three_one_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_three_one_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_two_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_two_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_one_one_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_two_one_one_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_four_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_one_four_odd`.
  - Appendix B (`\label{app:more about second moment}`,
    lines 868–900):
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_even_of_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_even_of_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_odd_of_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_fin_two_odd_of_odd`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_even`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_odd`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_even`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_odd`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Explicit $p = 1$ evaluations -/

section FinTwo

/-- Exact $p = 1$ evaluation for even $N = 2m$ when $\nu_0$ and $\nu_1$ are both even. -/
theorem rectHermiteBoxDet_fin_two_even_of_even (m : ℕ) {ν : Fin 2 → ℕ}
    (h0e : Even (ν 0)) (h1e : Even (ν 1)) (h0m : ν 0 ≤ 2 * m) (h1m : ν 1 ≤ 2 * m) :
    rectHermiteBoxDet (2 * m) 1 ν =
      ((((m - ν 0 / 2)! * (m - ν 1 / 2)! : ℕ) : ℚ))⁻¹ := by
  rcases h0e with ⟨a, ha0⟩
  rcases h1e with ⟨b, hb0⟩
  rw [rectHermiteBoxDet_def, Matrix.det_fin_two]
  have h00 : (((2 * m : ℕ) : ℤ) - (ν 0 : ℤ) - ((0 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m - a : ℕ) : ℤ) := by simp; omega
  have h01 : (((2 * m : ℕ) : ℤ) - (ν 1 : ℤ) - ((0 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - b) + 1 := by simp; omega
  have h10 : (((2 * m : ℕ) : ℤ) - (ν 0 : ℤ) - ((1 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - a - 1) + 1 := by simp; omega
  have h11 : (((2 * m : ℕ) : ℤ) - (ν 1 : ℤ) - ((1 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m - b : ℕ) : ℤ) := by simp; omega
  simp only [Matrix.of_apply, h00, h01, h10, h11, invEvenHalfFactorial_two_mul_natCast,
    invEvenHalfFactorial_two_mul_add_one, mul_zero, sub_zero]
  rw [show ν 0 / 2 = a by omega, show ν 1 / 2 = b by omega, Nat.cast_mul, mul_inv]

/-- Exact $p = 1$ evaluation for even $N = 2m$ when $\nu_0$ and $\nu_1$ are both odd. -/
theorem rectHermiteBoxDet_fin_two_even_of_odd (m : ℕ) {ν : Fin 2 → ℕ}
    (h0o : Odd (ν 0)) (h1o : Odd (ν 1)) (h0m : ν 0 ≤ 2 * m) (h1m : ν 1 ≤ 2 * m) :
    rectHermiteBoxDet (2 * m) 1 ν =
      -((((m - (ν 0 + 1) / 2)! * (m - (ν 1 - 1) / 2)! : ℕ) : ℚ))⁻¹ := by
  rcases h0o with ⟨a, ha0⟩
  rcases h1o with ⟨b, hb0⟩
  rw [rectHermiteBoxDet_def, Matrix.det_fin_two]
  have h00 : (((2 * m : ℕ) : ℤ) - (ν 0 : ℤ) - ((0 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - a - 1) + 1 := by simp; omega
  have h01 : (((2 * m : ℕ) : ℤ) - (ν 1 : ℤ) - ((0 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m - b : ℕ) : ℤ) := by simp; omega
  have h10 : (((2 * m : ℕ) : ℤ) - (ν 0 : ℤ) - ((1 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m - (a + 1) : ℕ) : ℤ) := by simp; omega
  have h11 : (((2 * m : ℕ) : ℤ) - (ν 1 : ℤ) - ((1 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - b - 1) + 1 := by simp; omega
  simp only [Matrix.of_apply, h00, h01, h10, h11, invEvenHalfFactorial_two_mul_natCast,
    invEvenHalfFactorial_two_mul_add_one, mul_zero, zero_sub]
  rw [show (ν 0 + 1) / 2 = a + 1 by omega, show (ν 1 - 1) / 2 = b by omega,
    Nat.cast_mul, mul_inv, mul_comm]

/-- Exact $p = 1$ evaluation for odd $N = 2m + 1$ when $\nu_0$ and $\nu_1$ are both even. -/
theorem rectHermiteBoxDet_fin_two_odd_of_even (m : ℕ) {ν : Fin 2 → ℕ}
    (h0e : Even (ν 0)) (h1e : Even (ν 1)) (h0m : ν 0 ≤ 2 * m + 1) (h1m : ν 1 ≤ 2 * m + 1) :
    rectHermiteBoxDet (2 * m + 1) 1 ν =
      -((((m - ν 0 / 2)! * (m + 1 - ν 1 / 2)! : ℕ) : ℚ))⁻¹ := by
  rcases h0e with ⟨a, ha0⟩
  rcases h1e with ⟨b, hb0⟩
  rw [rectHermiteBoxDet_def, Matrix.det_fin_two]
  have h00 : (((2 * m + 1 : ℕ) : ℤ) - (ν 0 : ℤ) - ((0 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - a) + 1 := by simp; omega
  have h01 : (((2 * m + 1 : ℕ) : ℤ) - (ν 1 : ℤ) - ((0 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m + 1 - b : ℕ) : ℤ) := by simp; omega
  have h10 : (((2 * m + 1 : ℕ) : ℤ) - (ν 0 : ℤ) - ((1 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m - a : ℕ) : ℤ) := by simp; omega
  have h11 : (((2 * m + 1 : ℕ) : ℤ) - (ν 1 : ℤ) - ((1 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - b) + 1 := by simp; omega
  simp only [Matrix.of_apply, h00, h01, h10, h11, invEvenHalfFactorial_two_mul_natCast,
    invEvenHalfFactorial_two_mul_add_one, mul_zero, zero_sub]
  rw [show ν 0 / 2 = a by omega, show ν 1 / 2 = b by omega, Nat.cast_mul, mul_inv,
    mul_comm]

/-- Exact $p = 1$ evaluation for odd $N = 2m + 1$ when $\nu_0$ and $\nu_1$ are both odd. -/
theorem rectHermiteBoxDet_fin_two_odd_of_odd (m : ℕ) {ν : Fin 2 → ℕ}
    (h0o : Odd (ν 0)) (h1o : Odd (ν 1)) (h0m : ν 0 ≤ 2 * m + 1) (h1m : ν 1 ≤ 2 * m + 1) :
    rectHermiteBoxDet (2 * m + 1) 1 ν =
      ((((m - (ν 0 - 1) / 2)! * (m - (ν 1 - 1) / 2)! : ℕ) : ℚ))⁻¹ := by
  rcases h0o with ⟨a, ha0⟩
  rcases h1o with ⟨b, hb0⟩
  rw [rectHermiteBoxDet_def, Matrix.det_fin_two]
  have h00 : (((2 * m + 1 : ℕ) : ℤ) - (ν 0 : ℤ) - ((0 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m - a : ℕ) : ℤ) := by simp; omega
  have h01 : (((2 * m + 1 : ℕ) : ℤ) - (ν 1 : ℤ) - ((0 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - b) + 1 := by simp; omega
  have h10 : (((2 * m + 1 : ℕ) : ℤ) - (ν 0 : ℤ) - ((1 : Fin 2) : ℤ) + ((0 : Fin 2) : ℤ)) =
      2 * ((m : ℤ) - a - 1) + 1 := by simp; omega
  have h11 : (((2 * m + 1 : ℕ) : ℤ) - (ν 1 : ℤ) - ((1 : Fin 2) : ℤ) + ((1 : Fin 2) : ℤ)) =
      2 * ((m - b : ℕ) : ℤ) := by simp; omega
  simp only [Matrix.of_apply, h00, h01, h10, h11, invEvenHalfFactorial_two_mul_natCast,
    invEvenHalfFactorial_two_mul_add_one, mul_zero, sub_zero]
  rw [show (ν 0 - 1) / 2 = a by omega, show (ν 1 - 1) / 2 = b by omega,
    Nat.cast_mul, mul_inv]

/-- Closed form $C_{(N, N)}(2) = N!\,(N + 1)!$ for the two-row rectangular content product. -/
theorem rectContentProd_two (N : ℕ) :
    rectContentProd N 2 = (N ! : ℚ) * ((N + 1)! : ℚ) := by
  rw [rectContentProd_def, Finset.prod_range_succ, Finset.prod_range_one]
  norm_num

/-- Product $C_{(2m, 2m)}(2)\,D_{(2m, 2m), \nu}^{(H)}$ for even $\nu_0, \nu_1$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_even (m : ℕ) {ν : Fin 2 → ℕ}
    (h0e : Even (ν 0)) (h1e : Even (ν 1)) (h0m : ν 0 ≤ 2 * m) (h1m : ν 1 ≤ 2 * m) :
    rectContentProd (2 * m) 2 * rectHermiteBoxDet (2 * m) 1 ν =
      ((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) /
        (((m - ν 0 / 2)! : ℚ) * ((m - ν 1 / 2)! : ℚ)) := by
  rw [rectContentProd_two, rectHermiteBoxDet_fin_two_even_of_even m h0e h1e h0m h1m,
    Nat.cast_mul, div_eq_mul_inv]

/-- Product $C_{(2m, 2m)}(2)\,D_{(2m, 2m), \nu}^{(H)}$ for odd $\nu_0, \nu_1$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_odd (m : ℕ) {ν : Fin 2 → ℕ}
    (h0o : Odd (ν 0)) (h1o : Odd (ν 1)) (h0m : ν 0 ≤ 2 * m) (h1m : ν 1 ≤ 2 * m) :
    rectContentProd (2 * m) 2 * rectHermiteBoxDet (2 * m) 1 ν =
      -(((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) /
        (((m - (ν 0 + 1) / 2)! : ℚ) * ((m - (ν 1 - 1) / 2)! : ℚ))) := by
  rw [rectContentProd_two, rectHermiteBoxDet_fin_two_even_of_odd m h0o h1o h0m h1m,
    Nat.cast_mul, mul_neg, div_eq_mul_inv]

/-- Product $C_{(2m+1, 2m+1)}(2)\,D_{(2m+1, 2m+1), \nu}^{(H)}$ for even $\nu_0, \nu_1$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_even (m : ℕ) {ν : Fin 2 → ℕ}
    (h0e : Even (ν 0)) (h1e : Even (ν 1)) (h0m : ν 0 ≤ 2 * m + 1) (h1m : ν 1 ≤ 2 * m + 1) :
    rectContentProd (2 * m + 1) 2 * rectHermiteBoxDet (2 * m + 1) 1 ν =
      -(((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) /
        (((m - ν 0 / 2)! : ℚ) * ((m + 1 - ν 1 / 2)! : ℚ))) := by
  rw [rectContentProd_two, rectHermiteBoxDet_fin_two_odd_of_even m h0e h1e h0m h1m,
    Nat.cast_mul, mul_neg, div_eq_mul_inv]

/-- Product $C_{(2m+1, 2m+1)}(2)\,D_{(2m+1, 2m+1), \nu}^{(H)}$ for odd $\nu_0, \nu_1$. -/
theorem rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_odd (m : ℕ) {ν : Fin 2 → ℕ}
    (h0o : Odd (ν 0)) (h1o : Odd (ν 1)) (h0m : ν 0 ≤ 2 * m + 1) (h1m : ν 1 ≤ 2 * m + 1) :
    rectContentProd (2 * m + 1) 2 * rectHermiteBoxDet (2 * m + 1) 1 ν =
      ((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) /
        (((m - (ν 0 - 1) / 2)! : ℚ) * ((m - (ν 1 - 1) / 2)! : ℚ)) := by
  rw [rectContentProd_two, rectHermiteBoxDet_fin_two_odd_of_odd m h0o h1o h0m h1m,
    Nat.cast_mul, div_eq_mul_inv]

end FinTwo

/-! ### Shifted block Vandermonde evaluations -/

section ShiftedBlocks

private lemma prod_fin_eq_factorial (m : ℕ) (g : Fin m → ℚ)
    (hg : ∀ j : Fin m, g j = (j.1 + 1 : ℚ)) :
    ∏ j : Fin m, g j = (m ! : ℚ) := by
  rw [Finset.prod_congr rfl fun j _ ↦ hg j,
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (j + 1 : ℚ)) m]
  exact_mod_cast Finset.prod_range_add_one_eq_factorial m

private lemma det_vandermonde_update_zero {p : ℕ} (v : Fin (p + 1) → ℚ) (x : ℚ) :
    (Matrix.vandermonde (Function.update v 0 x)).det * (∏ j : Fin p, (v j.succ - v 0)) =
      (∏ j : Fin p, (v j.succ - x)) * (Matrix.vandermonde v).det := by
  rw [Matrix.det_vandermonde, Matrix.det_vandermonde, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hIoi0 : Finset.Ioi (0 : Fin (p + 1)) = Finset.univ.map (Fin.succEmb p) := by
    ext j; refine Fin.cases (by simp) (fun j' ↦ by simp) j
  have htail :
      ∏ i : Fin p, ∏ j ∈ Finset.Ioi i.succ,
          (Function.update v 0 x j - Function.update v 0 x i.succ) =
        ∏ i : Fin p, ∏ j ∈ Finset.Ioi i.succ, (v j - v i.succ) := by
    refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    have hji : (0 : Fin (p + 1)) ≠ j := ((Fin.succ_pos i).trans (Finset.mem_Ioi.mp hj)).ne
    rw [Function.update_of_ne hji.symm, Function.update_of_ne (Fin.succ_ne_zero i)]
  rw [hIoi0, Finset.prod_map, Finset.prod_map, htail]
  simp only [Fin.coe_succEmb, Function.update_self,
    Function.update_of_ne (Fin.succ_ne_zero _)]
  ring

private lemma factorial_mul_prod_range_add_succ (d q : ℕ) :
    d ! * ∏ j ∈ Finset.range q, (j + 1 + d) = (q + d)! := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.prod_range_succ, ← mul_assoc, ih, show q + 1 + d = q + d + 1 by omega,
      mul_comm, Nat.factorial_succ]

private lemma prod_range_add_two_eq_factorial (q : ℕ) :
    ∏ j ∈ Finset.range q, (j + 2) = (q + 1)! := by
  simpa using factorial_mul_prod_range_add_succ 1 q

/-- General single-column shifted half-factorial block determinant: shifting column `0` of the
consecutive nodes `a, a + 1, …, a + p - 1` down by `d : ℕ` multiplies the base block determinant
by `(a.descFactorial d : ℚ) * ((p - 1 + d).choose d : ℚ)`, holding unconditionally for all
`a, d : ℕ` and `1 ≤ p` (including when `a < d`). -/
theorem invEvenHalfFactorial_blockDet_shift_zero (a d p : ℕ) (hp : 1 ≤ p) :
    (Matrix.of fun r c : Fin p ↦
        invEvenHalfFactorial
          (2 * ((if c.1 = 0 then (a : ℤ) - d else (a : ℤ) + c.1) - r.1))).det =
      ((a.descFactorial d : ℚ) * ((p - 1 + d).choose d : ℚ)) *
        ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rcases lt_or_ge a d with ha | ha
  · rw [invEvenHalfFactorial_blockDet_of_neg ⟨0, by simp; omega⟩,
      Nat.descFactorial_of_lt ha]
    simp
  · let u : Fin (q + 1) → ℕ := fun c ↦ if c.1 = 0 then a - d else a + c.1
    have hu_eq (c : Fin (q + 1)) :
        (if c.1 = 0 then (a : ℤ) - d else (a : ℤ) + c.1) = (u c : ℤ) := by
      dsimp only [u]; split_ifs <;> omega
    simp_rw [hu_eq]
    rw [invEvenHalfFactorial_blockDet_of_nonneg, ← invEvenHalfFactorial_blockDet_base a (q + 1),
      invEvenHalfFactorial_blockDet_of_nonneg]
    have hupd : (fun b : Fin (q + 1) ↦ (u b : ℚ)) =
        Function.update (fun b : Fin (q + 1) ↦ ((a + b.1 : ℕ) : ℚ)) 0 ((a - d : ℕ) : ℚ) := by
      ext b; rcases b with ⟨_ | b, hb⟩ <;> simp [u]
    have hv_upd := det_vandermonde_update_zero
      (fun b : Fin (q + 1) ↦ ((a + b.1 : ℕ) : ℚ)) ((a - d : ℕ) : ℚ)
    have hden : ∏ j : Fin q, (((a + j.succ.1 : ℕ) : ℚ) - ((a + (0 : Fin (q + 1)).1 : ℕ) : ℚ)) =
        (q ! : ℚ) :=
      prod_fin_eq_factorial q _ fun j ↦ by simp
    have hnum : (d ! : ℚ) * ∏ j : Fin q, (((a + j.succ.1 : ℕ) : ℚ) - ((a - d : ℕ) : ℚ)) =
        ((q + d : ℕ)! : ℚ) := by
      have hprod : ∏ j : Fin q, (((a + j.succ.1 : ℕ) : ℚ) - ((a - d : ℕ) : ℚ)) =
          ∏ j ∈ Finset.range q, ((j + 1 + d : ℕ) : ℚ) := by
        rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((j + 1 + d : ℕ) : ℚ)) q]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        simp only [Fin.val_succ]; push_cast [ha]; ring
      rw [hprod]
      exact_mod_cast factorial_mul_prod_range_add_succ d q
    have hchoose : (((q + d).choose d : ℕ) : ℚ) * (d ! : ℚ) * (q ! : ℚ) = ((q + d)! : ℚ) := by
      have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left d q)
      rw [Nat.add_sub_cancel] at h0
      exact_mod_cast h0
    have hdq_ne : (d ! : ℚ) * (q ! : ℚ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q))
    have hv : (Matrix.vandermonde (fun b : Fin (q + 1) ↦ (u b : ℚ))).det =
        (((q + d).choose d : ℕ) : ℚ) *
          (Matrix.vandermonde (fun b : Fin (q + 1) ↦ ((a + b.1 : ℕ) : ℚ))).det := by
      rw [hupd]
      rw [hden] at hv_upd
      apply mul_right_cancel₀ hdq_ne
      linear_combination (d ! : ℚ) * hv_upd +
        (Matrix.vandermonde (fun b : Fin (q + 1) ↦ ((a + b.1 : ℕ) : ℚ))).det *
          (hnum.trans hchoose.symm)
    have hfac :
        (∏ b : Fin (q + 1), ((u b)! : ℚ)⁻¹) =
          (a.descFactorial d : ℚ) * ∏ b : Fin (q + 1), (((a + b.1)! : ℚ)⁻¹) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : u 0 = a - d := by simp [u]
      have htail :
          ∏ i : Fin q, ((u i.succ)! : ℚ)⁻¹ = ∏ i : Fin q, (((a + i.succ.1)! : ℚ)⁻¹) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [u]
      have hdesc : (a ! : ℚ) = ((a - d)! : ℚ) * (a.descFactorial d : ℚ) := by
        exact_mod_cast (Nat.factorial_mul_descFactorial ha).symm
      have hf_ne : ((a - d)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hd_ne : (a.descFactorial d : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr ha).ne'
      rw [h0, htail, Fin.val_zero, add_zero, hdesc]
      field_simp [hf_ne, hd_ne]
    rw [hfac, hv]; ring

private lemma blockDet_shift_zero_sub_one (a p : ℕ) (hp : 1 ≤ p) :
    (Matrix.of fun r c : Fin p ↦
        invEvenHalfFactorial (2 * ((if c.1 = 0 then (a : ℤ) - 1 else (a : ℤ) + c.1) - r.1))).det =
      ((a : ℚ) * (p : ℚ)) * ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  simpa [show p - 1 + 1 = p by omega] using invEvenHalfFactorial_blockDet_shift_zero a 1 p hp

private lemma blockDet_shift_zero_sub_two (a p : ℕ) (hp : 1 ≤ p) :
    (Matrix.of fun r c : Fin p ↦
        invEvenHalfFactorial (2 * ((if c.1 = 0 then (a : ℤ) - 2 else (a : ℤ) + c.1) - r.1))).det =
      ((1 / 2 : ℚ) * (a : ℚ) * ((a : ℚ) - 1) * (p : ℚ) * ((p : ℚ) + 1)) *
        ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  have h := invEvenHalfFactorial_blockDet_shift_zero a 2 p hp
  have hdesc : (a.descFactorial 2 : ℚ) = (a : ℚ) * ((a : ℚ) - 1) := by
    rcases a with _ | a
    · simp
    · simp [Nat.descFactorial_succ]; ring
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hch_nat : ((q + 2).choose 2 : ℚ) * 2 * (q ! : ℚ) = ((q + 2)! : ℚ) := by
    have h0 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left 2 q)
    rw [Nat.add_sub_cancel] at h0
    exact_mod_cast h0
  have hq2 : ((q + 2)! : ℚ) = ((q : ℚ) + 2) * ((q : ℚ) + 1) * (q ! : ℚ) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hq_ne : (q ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have hch : (((q + 1 - 1 + 2).choose 2 : ℕ) : ℚ) =
      (1 / 2 : ℚ) * ((q + 1 : ℕ) : ℚ) * (((q + 1 : ℕ) : ℚ) + 1) := by
    simp only [Nat.add_sub_cancel]
    have hmul : (((q + 2).choose 2 : ℕ) : ℚ) * 2 = ((q : ℚ) + 2) * ((q : ℚ) + 1) :=
      mul_right_cancel₀ hq_ne (by linear_combination hch_nat.trans hq2)
    push_cast; linarith
  simpa only [Nat.cast_ofNat, hdesc, hch] using
    h.trans (by rw [hdesc, hch]; ring)

private lemma blockDet_shift_pair_sub_one (a p : ℕ) (hp : 2 ≤ p) :
    (Matrix.of fun r c : Fin p ↦
        invEvenHalfFactorial (2 * ((if c.1 = 0 then (a : ℤ) - 1
          else if c.1 = 1 then (a : ℤ) else (a : ℤ) + c.1) - r.1))).det =
      ((1 / 2 : ℚ) * (a : ℚ) * ((a : ℚ) + 1) * (p : ℚ) * ((p : ℚ) - 1)) *
        ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by omega⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [invEvenHalfFactorial_blockDet_of_neg ⟨0, by simp⟩]; simp
  · let u : Fin (q + 2) → ℕ :=
      fun c ↦ if c.1 = 0 then a - 1 else if c.1 = 1 then a else a + c.1
    have hu_eq (c : Fin (q + 2)) :
        (if c.1 = 0 then (a : ℤ) - 1 else if c.1 = 1 then (a : ℤ) else (a : ℤ) + c.1) =
          (u c : ℤ) := by
      dsimp only [u]; split_ifs <;> omega
    simp_rw [hu_eq]
    rw [invEvenHalfFactorial_blockDet_of_nonneg, ← invEvenHalfFactorial_blockDet_base a (q + 2),
      invEvenHalfFactorial_blockDet_of_nonneg]
    let v : Fin (q + 2) → ℚ := fun b ↦ ((a + b.1 : ℕ) : ℚ)
    let w : Fin (q + 2) → ℚ := Function.update v 0 ((a - 1 : ℕ) : ℚ)
    have hv_step1 : (Matrix.vandermonde w).det * ((q + 1 : ℕ)! : ℚ) =
        ((q + 2 : ℕ)! : ℚ) * (Matrix.vandermonde v).det := by
      have hu0 := det_vandermonde_update_zero v ((a - 1 : ℕ) : ℚ)
      have hden : ∏ j : Fin (q + 1), (v j.succ - v 0) = ((q + 1 : ℕ)! : ℚ) :=
        prod_fin_eq_factorial (q + 1) _ fun j ↦ by simp [v]
      have hnum : ∏ j : Fin (q + 1), (v j.succ - ((a - 1 : ℕ) : ℚ)) = ((q + 2 : ℕ)! : ℚ) := by
        have hprod : ∏ j : Fin (q + 1), (v j.succ - ((a - 1 : ℕ) : ℚ)) =
            ∏ j ∈ Finset.range (q + 1), ((j : ℚ) + 2) := by
          rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((j : ℚ) + 2)) (q + 1)]
          refine Finset.prod_congr rfl fun j _ ↦ ?_
          simp only [v, Fin.val_succ, Nat.cast_add, Nat.cast_one]; push_cast [ha]; ring
        rw [hprod]
        exact_mod_cast prod_range_add_two_eq_factorial (q + 1)
      rw [hden, hnum] at hu0
      exact hu0
    let σ : Equiv.Perm (Fin (q + 2)) := Equiv.swap 0 1
    have hu_comp : (fun b : Fin (q + 2) ↦ (u b : ℚ)) ∘ σ =
        Function.update (w ∘ σ) 0 (a : ℚ) := by
      ext b; rcases b with ⟨_ | _ | b, hb⟩ <;> simp [u, w, v, σ, Equiv.swap_apply_def]
    have hv_step2 : (Matrix.vandermonde (fun b : Fin (q + 2) ↦ (u b : ℚ))).det * (q ! : ℚ) =
        (1 / 2 : ℚ) * ((q + 1 : ℕ)! : ℚ) * (Matrix.vandermonde w).det := by
      have hu1 := det_vandermonde_update_zero (w ∘ σ) (a : ℚ)
      have hden : ∏ j : Fin (q + 1), ((w ∘ σ) j.succ - (w ∘ σ) 0) = -2 * (q ! : ℚ) := by
        rw [Fin.prod_univ_succ]
        have h0' : (w ∘ σ) (Fin.succ 0) - (w ∘ σ) 0 = -2 := by
          dsimp only [w, v, σ]
          simp only [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
            Equiv.swap_apply_left, Function.update_self]
          rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this)]
          simp only [Fin.val_one]
          push_cast [ha]; ring
        have htail : ∏ j : Fin q, ((w ∘ σ) j.succ.succ - (w ∘ σ) 0) = (q ! : ℚ) := by
          refine prod_fin_eq_factorial q _ fun j ↦ ?_
          have hne0 : j.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
          have hne1 : j.succ.succ ≠ (1 : Fin (q + 2)) := by
            intro h; have := congrArg Fin.val h; simp at this
          simp [w, v, σ, Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        rw [h0', htail]
      have hnum : ∏ j : Fin (q + 1), ((w ∘ σ) j.succ - (a : ℚ)) = -((q + 1 : ℕ)! : ℚ) := by
        rw [Fin.prod_univ_succ]
        have h0' : (w ∘ σ) (Fin.succ 0) - (a : ℚ) = -1 := by
          dsimp only [w, v, σ]
          simp only [Function.comp_apply, Fin.succ_zero_eq_one, Equiv.swap_apply_right,
            Function.update_self]
          push_cast [ha]; ring
        have htail : ∏ j : Fin q, ((w ∘ σ) j.succ.succ - (a : ℚ)) = ((q + 1 : ℕ)! : ℚ) := by
          have hprod : ∏ j : Fin q, ((w ∘ σ) j.succ.succ - (a : ℚ)) =
              ∏ j ∈ Finset.range q, ((j : ℚ) + 2) := by
            rw [← Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ ((j : ℚ) + 2)) q]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hne0 : j.succ.succ ≠ (0 : Fin (q + 2)) := Fin.succ_ne_zero _
            have hne1 : j.succ.succ ≠ (1 : Fin (q + 2)) := by
              intro h; have := congrArg Fin.val h; simp at this
            simp [w, v, σ, Equiv.swap_apply_of_ne_of_ne hne0 hne1]; ring
          rw [hprod]; exact_mod_cast prod_range_add_two_eq_factorial q
        rw [h0', htail]; ring
      have h01 : (0 : Fin (q + 2)) ≠ 1 := by
        intro h; have := congrArg Fin.val h; simp at this
      have hd1 : (Matrix.vandermonde ((fun b : Fin (q + 2) ↦ (u b : ℚ)) ∘ σ)).det =
          -(Matrix.vandermonde (fun b : Fin (q + 2) ↦ (u b : ℚ))).det := by
        change ((Matrix.vandermonde (fun b : Fin (q + 2) ↦ (u b : ℚ))).submatrix σ id).det = _
        rw [Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
      have hd2 : (Matrix.vandermonde (w ∘ σ)).det = -(Matrix.vandermonde w).det := by
        change ((Matrix.vandermonde w).submatrix σ id).det = _
        rw [Matrix.det_permute, Equiv.Perm.sign_swap h01]; simp
      rw [← hu_comp, hd1, hd2, hden, hnum] at hu1
      linarith
    have hq_ne : (q ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq1_ne : ((q + 1 : ℕ)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hq2 : ((q + 2 : ℕ)! : ℚ) = ((q : ℚ) + 2) * ((q + 1 : ℕ)! : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hq1 : ((q + 1 : ℕ)! : ℚ) = ((q : ℚ) + 1) * (q ! : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hv_w : (Matrix.vandermonde w).det = ((q : ℚ) + 2) * (Matrix.vandermonde v).det := by
      rw [hq2] at hv_step1
      exact mul_right_cancel₀ hq1_ne (by linear_combination hv_step1)
    have hv_u : (Matrix.vandermonde (fun b : Fin (q + 2) ↦ (u b : ℚ))).det =
        ((1 / 2 : ℚ) * ((q : ℚ) + 2) * ((q : ℚ) + 1)) * (Matrix.vandermonde v).det := by
      apply mul_right_cancel₀ hq_ne
      rw [hv_step2, hv_w, hq1]; ring
    have hfac :
        (∏ b : Fin (q + 2), ((u b)! : ℚ)⁻¹) =
          ((a : ℚ) * ((a : ℚ) + 1)) * ∏ b : Fin (q + 2), (((a + b.1)! : ℚ)⁻¹) := by
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
      have h0 : u 0 = a - 1 := by simp [u]
      have h1 : u (Fin.succ 0) = a := by simp [u]
      obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
      have htail :
          ∏ i : Fin q, ((u i.succ.succ)! : ℚ)⁻¹ =
            ∏ i : Fin q, (((a' + 1 + i.succ.succ.1)! : ℚ)⁻¹) :=
        Finset.prod_congr rfl fun i _ ↦ by simp [u]
      rw [h0, h1, Nat.add_sub_cancel, htail]
      simp only [Fin.val_zero, Fin.val_succ, add_zero, zero_add]
      rw [Nat.factorial_succ (a' + 1), Nat.factorial_succ a']
      have hf : (a' ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have ha1' : (a' : ℚ) + 1 ≠ 0 := by positivity
      have ha2' : (a' : ℚ) + 2 ≠ 0 := by positivity
      push_cast; field_simp
    have hv_cast : (fun b : Fin (q + 2) ↦ ((a + b.1 : ℕ) : ℚ)) =
        fun b : Fin (q + 2) ↦ (a : ℚ) + (b : ℚ) := by ext b; push_cast; ring
    dsimp only [v] at hv_u
    rw [hv_cast] at hv_u
    rw [hfac, hv_u]
    push_cast; ring

end ShiftedBlocks

/-! ### Weight-$2$ and weight-$4$ evaluations for $|\nu| \in \{2, 4\}$ and arbitrary $m, p$ -/

section TableOne

private lemma parity_col_perm_of_maps {p : ℕ} {ν : Fin (2 * p) → ℕ}
    (fE fO : Fin p → Fin (2 * p)) (hfE : StrictMono fE) (hfO : StrictMono fO)
    (hEmem : ∀ a : Fin p, fE a ∈ rectHermiteEvenCols p ν)
    (hOmem : ∀ a : Fin p, fO a ∈ rectHermiteOddCols p ν)
    (π : Equiv.Perm (Fin (2 * p)))
    (hπE : ∀ a : Fin p, π (rectHermiteRowEquiv p (Sum.inl a)) = fE a)
    (hπO : ∀ a : Fin p, π (rectHermiteRowEquiv p (Sum.inr a)) = fO a) :
    (rectHermiteEvenCols p ν).card = p ∧
      ∀ he : (rectHermiteEvenCols p ν).card = p,
        ((rectHermiteEvenCols p ν).orderEmbOfFin he : Fin p → Fin (2 * p)) = fE ∧
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
              Fin p → Fin (2 * p)) = fO ∧
          rectHermiteColPerm p ν he = π := by
  have hsubE : Finset.image fE Finset.univ ⊆ rectHermiteEvenCols p ν := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    exact hEmem a
  have hsubO : Finset.image fO Finset.univ ⊆ rectHermiteOddCols p ν := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩
    exact hOmem a
  have hcE : p ≤ (rectHermiteEvenCols p ν).card := by
    simpa [Finset.card_image_of_injective _ hfE.injective] using Finset.card_le_card hsubE
  have hcO : p ≤ (rectHermiteOddCols p ν).card := by
    simpa [Finset.card_image_of_injective _ hfO.injective] using Finset.card_le_card hsubO
  have hsum := rectHermiteEvenCols_card_add_oddCols_card p ν
  have he : (rectHermiteEvenCols p ν).card = p := by omega
  refine ⟨he, fun he' ↦ ?_⟩
  have hEmbE : ((rectHermiteEvenCols p ν).orderEmbOfFin he' : Fin p → Fin (2 * p)) = fE :=
    (Finset.orderEmbOfFin_unique he' hEmem hfE).symm
  have hEmbO :
      ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he') :
          Fin p → Fin (2 * p)) = fO :=
    (Finset.orderEmbOfFin_unique (rectHermiteOddCols_card_eq he') hOmem hfO).symm
  refine ⟨hEmbE, hEmbO, ?_⟩
  ext j
  obtain ⟨x, rfl⟩ := (rectHermiteRowEquiv p).surjective j
  rcases x with a | a
  · rw [rectHermiteColPerm_even, hEmbE, hπE]
  · rw [rectHermiteColPerm_odd, hEmbO, hπO]

private lemma parity_swap_zero_one_cols {p : ℕ} (hp : 1 ≤ p) {ν : Fin (2 * p) → ℕ}
    (h0 : ¬ Even ((0 : ℤ) - (ν ⟨0, by omega⟩ : ℤ)))
    (h1 : Even ((1 : ℤ) - (ν ⟨1, by omega⟩ : ℤ)))
    (hge : ∀ k : Fin (2 * p), 2 ≤ k.1 → (Even ((k : ℤ) - (ν k : ℤ)) ↔ Even k.1)) :
    (rectHermiteEvenCols p ν).card = p ∧
      ∀ he : (rectHermiteEvenCols p ν).card = p,
        ((rectHermiteEvenCols p ν).orderEmbOfFin he : Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨1, by omega⟩ else ⟨2 * a.1, by omega⟩) ∧
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
              Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨0, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩) ∧
          Equiv.Perm.sign (rectHermiteColPerm p ν he) = -1 := by
  let fE : Fin p → Fin (2 * p) :=
    fun a ↦ if a.1 = 0 then ⟨1, by omega⟩ else ⟨2 * a.1, by omega⟩
  let fO : Fin p → Fin (2 * p) :=
    fun a ↦ if a.1 = 0 then ⟨0, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩
  have hfE : StrictMono fE := fun a b hab ↦ by
    simp only [fE]; split_ifs <;> simp_all <;> omega
  have hfO : StrictMono fO := fun a b hab ↦ by
    simp only [fO]; split_ifs <;> simp_all <;> omega
  have hres := parity_col_perm_of_maps fE fO hfE hfO
    (fun a ↦ mem_rectHermiteEvenCols.mpr <| by
      by_cases ha : a.1 = 0
      · simpa [fE, ha] using h1
      · refine (hge _ (by simp [fE, ha]; omega)).mpr ⟨a.1, by simp [fE, ha]; omega⟩)
    (fun a ↦ mem_rectHermiteOddCols.mpr <| by
      by_cases ha : a.1 = 0
      · simpa [fO, ha] using h0
      · rw [hge _ (by simp [fO, ha]; omega)]
        exact Nat.not_even_iff_odd.mpr ⟨a.1, by simp [fO, ha]⟩)
    (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩)
    (fun a ↦ by
      by_cases ha : a.1 = 0
      · have hj : rectHermiteRowEquiv p (Sum.inl a) = ⟨0, by omega⟩ := by ext; simp [ha]
        rw [hj, Equiv.swap_apply_left]; simp [fE, ha]
      · have hne0 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne1 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; ext; simp [fE, ha])
    (fun a ↦ by
      by_cases ha : a.1 = 0
      · have hj : rectHermiteRowEquiv p (Sum.inr a) = ⟨1, by omega⟩ := by ext; simp [ha]
        rw [hj, Equiv.swap_apply_right]; simp [fO, ha]
      · have hne0 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨0, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne1 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; ext; simp [fO, ha])
  rcases hres with ⟨hc, hrest⟩
  refine ⟨hc, fun he ↦ ?_⟩
  rcases hrest he with ⟨h1', h2', hperm⟩
  have h01 : (⟨0, by omega⟩ : Fin (2 * p)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact ⟨h1', h2', by rw [hperm, Equiv.Perm.sign_swap h01]⟩

private lemma parity_two_one_one_cols {p : ℕ} (hp : 2 ≤ p) :
    (rectHermiteEvenCols p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0)).card = p ∧
      ∀ he : (rectHermiteEvenCols p
          (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0)).card = p,
        ((rectHermiteEvenCols p
            (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0)).orderEmbOfFin he :
            Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨0, by omega⟩
              else if a.1 = 1 then ⟨1, by omega⟩ else ⟨2 * a.1, by omega⟩) ∧
          ((rectHermiteOddCols p
              (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0)).orderEmbOfFin
              (rectHermiteOddCols_card_eq he) : Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨2, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩) ∧
          Equiv.Perm.sign (rectHermiteColPerm p
            (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) he) = -1 := by
  let fE : Fin p → Fin (2 * p) := fun a ↦
    if a.1 = 0 then ⟨0, by omega⟩ else if a.1 = 1 then ⟨1, by omega⟩ else ⟨2 * a.1, by omega⟩
  let fO : Fin p → Fin (2 * p) :=
    fun a ↦ if a.1 = 0 then ⟨2, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩
  have hfE : StrictMono fE := fun a b hab ↦ by
    simp only [fE]; split_ifs <;> simp_all <;> omega
  have hfO : StrictMono fO := fun a b hab ↦ by
    simp only [fO]; split_ifs <;> simp_all <;> omega
  have hres := parity_col_perm_of_maps
    (ν := fun k : Fin (2 * p) ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) fE fO hfE hfO
    (fun a ↦ mem_rectHermiteEvenCols.mpr <| by
      by_cases ha0 : a.1 = 0
      · simp [fE, ha0]
      · by_cases ha1 : a.1 = 1
        · simp [fE, ha1]
        · have hlt : ¬ (fE a).1 < 3 := by simp [fE, ha0, ha1]; omega
          have hne0 : (fE a).1 ≠ 0 := by simp [fE, ha0, ha1]
          simp only [hne0, ↓reduceIte, hlt, Nat.cast_zero, sub_zero, Int.even_natCast]
          exact ⟨a.1, by simp [fE, ha0, ha1]; omega⟩)
    (fun a ↦ mem_rectHermiteOddCols.mpr <| by
      by_cases ha0 : a.1 = 0
      · simp [fO, ha0]
      · have hlt : ¬ (fO a).1 < 3 := by simp [fO, ha0]; omega
        have hne0 : (fO a).1 ≠ 0 := by simp [fO, ha0]
        simp only [hne0, ↓reduceIte, hlt, Nat.cast_zero, sub_zero, Int.even_natCast]
        exact Nat.not_even_iff_odd.mpr ⟨a.1, by simp [fO, ha0]⟩)
    (Equiv.swap ⟨1, by omega⟩ ⟨2, by omega⟩)
    (fun a ↦ by
      by_cases ha1 : a.1 = 1
      · have hj : rectHermiteRowEquiv p (Sum.inl a) = ⟨2, by omega⟩ := by ext; simp [ha1]
        rw [hj, Equiv.swap_apply_right]; simp [fE, ha1]
      · have hne1 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        have hne2 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        by_cases ha0 : a.1 = 0 <;> ext <;> simp [fE, ha0, ha1])
    (fun a ↦ by
      by_cases ha0 : a.1 = 0
      · have hj : rectHermiteRowEquiv p (Sum.inr a) = ⟨1, by omega⟩ := by ext; simp [ha0]
        rw [hj, Equiv.swap_apply_left]; simp [fO, ha0]
      · have hne1 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        have hne2 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨2, by omega⟩ := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]; ext; simp [fO, ha0])
  rcases hres with ⟨hc, hrest⟩
  refine ⟨hc, fun he ↦ ?_⟩
  rcases hrest he with ⟨h1', h2', hperm⟩
  have h12 : (⟨1, by omega⟩ : Fin (2 * p)) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  exact ⟨h1', h2', by rw [hperm, Equiv.Perm.sign_swap h12]⟩

private lemma parity_one_four_cols {p : ℕ} (hp : 2 ≤ p) :
    (rectHermiteEvenCols p (fun k ↦ if k.1 < 4 then 1 else 0)).card = p ∧
      ∀ he : (rectHermiteEvenCols p (fun k ↦ if k.1 < 4 then 1 else 0)).card = p,
        ((rectHermiteEvenCols p (fun k ↦ if k.1 < 4 then 1 else 0)).orderEmbOfFin he :
            Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨1, by omega⟩
              else if a.1 = 1 then ⟨3, by omega⟩ else ⟨2 * a.1, by omega⟩) ∧
          ((rectHermiteOddCols p (fun k ↦ if k.1 < 4 then 1 else 0)).orderEmbOfFin
              (rectHermiteOddCols_card_eq he) : Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ if a.1 = 0 then ⟨0, by omega⟩
              else if a.1 = 1 then ⟨2, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩) ∧
          Equiv.Perm.sign (rectHermiteColPerm p (fun k ↦ if k.1 < 4 then 1 else 0) he) = 1 := by
  let fE : Fin p → Fin (2 * p) := fun a ↦
    if a.1 = 0 then ⟨1, by omega⟩ else if a.1 = 1 then ⟨3, by omega⟩ else ⟨2 * a.1, by omega⟩
  let fO : Fin p → Fin (2 * p) := fun a ↦
    if a.1 = 0 then ⟨0, by omega⟩ else if a.1 = 1 then ⟨2, by omega⟩ else ⟨2 * a.1 + 1, by omega⟩
  have hfE : StrictMono fE := fun a b hab ↦ by
    simp only [fE]; split_ifs <;> simp_all <;> omega
  have hfO : StrictMono fO := fun a b hab ↦ by
    simp only [fO]; split_ifs <;> simp_all <;> omega
  have h01 : (⟨0, by omega⟩ : Fin (2 * p)) ≠ ⟨1, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h02 : (⟨0, by omega⟩ : Fin (2 * p)) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h03 : (⟨0, by omega⟩ : Fin (2 * p)) ≠ ⟨3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h12 : (⟨1, by omega⟩ : Fin (2 * p)) ≠ ⟨2, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h13 : (⟨1, by omega⟩ : Fin (2 * p)) ≠ ⟨3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have h23 : (⟨2, by omega⟩ : Fin (2 * p)) ≠ ⟨3, by omega⟩ := by
    intro h; have := congrArg Fin.val h; simp at this
  have hres := parity_col_perm_of_maps (ν := fun k : Fin (2 * p) ↦ if k.1 < 4 then 1 else 0)
    fE fO hfE hfO
    (fun a ↦ mem_rectHermiteEvenCols.mpr <| by
      by_cases ha0 : a.1 = 0
      · simp [fE, ha0]
      · by_cases ha1 : a.1 = 1
        · simp [fE, ha1]
        · have hlt : ¬ (fE a).1 < 4 := by simp [fE, ha0, ha1]; omega
          simp only [hlt, ↓reduceIte, Nat.cast_zero, sub_zero, Int.even_natCast]
          exact ⟨a.1, by simp [fE, ha0, ha1]; omega⟩)
    (fun a ↦ mem_rectHermiteOddCols.mpr <| by
      by_cases ha0 : a.1 = 0
      · simp [fO, ha0]
      · by_cases ha1 : a.1 = 1
        · simp [fO, ha1]
        · have hlt : ¬ (fO a).1 < 4 := by simp [fO, ha0, ha1]; omega
          simp only [hlt, ↓reduceIte, Nat.cast_zero, sub_zero, Int.even_natCast]
          exact Nat.not_even_iff_odd.mpr ⟨a.1, by simp [fO, ha0, ha1]⟩)
    (Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩ * Equiv.swap ⟨2, by omega⟩ ⟨3, by omega⟩)
    (fun a ↦ by
      by_cases ha0 : a.1 = 0
      · have hj : rectHermiteRowEquiv p (Sum.inl a) = ⟨0, by omega⟩ := by ext; simp [ha0]
        rw [hj, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 h03,
          Equiv.swap_apply_left]; simp [fE, ha0]
      · by_cases ha1 : a.1 = 1
        · have hj : rectHermiteRowEquiv p (Sum.inl a) = ⟨2, by omega⟩ := by ext; simp [ha1]
          rw [hj, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne h03.symm h13.symm]; simp [fE, ha1]
        · have hne0 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne1 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne2 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne3 : rectHermiteRowEquiv p (Sum.inl a) ≠ ⟨3, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne2 hne3,
            Equiv.swap_apply_of_ne_of_ne hne0 hne1]; ext; simp [fE, ha0, ha1])
    (fun a ↦ by
      by_cases ha0 : a.1 = 0
      · have hj : rectHermiteRowEquiv p (Sum.inr a) = ⟨1, by omega⟩ := by ext; simp [ha0]
        rw [hj, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 h13,
          Equiv.swap_apply_right]; simp [fO, ha0]
      · by_cases ha1 : a.1 = 1
        · have hj : rectHermiteRowEquiv p (Sum.inr a) = ⟨3, by omega⟩ := by ext; simp [ha1]
          rw [hj, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]; simp [fO, ha1]
        · have hne0 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨0, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne1 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨1, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          have hne2 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨2, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this
          have hne3 : rectHermiteRowEquiv p (Sum.inr a) ≠ ⟨3, by omega⟩ := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne2 hne3,
            Equiv.swap_apply_of_ne_of_ne hne0 hne1]; ext; simp [fO, ha0, ha1])
  rcases hres with ⟨hc, hrest⟩
  refine ⟨hc, fun he ↦ ?_⟩
  rcases hrest he with ⟨h1', h2', hperm⟩
  refine ⟨h1', h2', ?_⟩
  rw [hperm, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h23]; decide

/-- Rectangular Hermite determinant evaluation for $\nu = (2)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_two_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else 0) =
      (m : ℚ) * (p : ℚ) * gueEvenBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 2 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    by_cases hk : k.1 = 0 <;> simp [ν, hk, Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp [ν]; omega),
    blockDet_shift_zero_sub_one m p hp, invEvenHalfFactorial_blockDet_base,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (2)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_two_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else 0) =
      (m : ℚ) * (p : ℚ) * gueOddBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 2 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    by_cases hk : k.1 = 0 <;> simp [ν, hk, Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, mul_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + 1 + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp [ν]; omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    invEvenHalfFactorial_blockDet_base, prod_factorial_div_factorial_add_one,
    blockDet_shift_zero_sub_one m p hp, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (1^2)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_one_one_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 1 else 0) =
      -(m : ℚ) * (p : ℚ) * gueEvenBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 < 2 then 1 else 0
  rcases parity_swap_zero_one_cols hp (ν := ν) (by simp [ν]) (by simp [ν])
    (fun k hk ↦ by
      rw [show ν k = 0 from by simp [ν]; omega]
      simp [Int.even_natCast]) with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    invEvenHalfFactorial_blockDet_base, blockDet_shift_zero_sub_one m p hp,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (1^2)$ and odd $N = 2m + 1$
($1 \le p$). -/
theorem rectHermiteBoxDet_one_one_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 1 else 0) =
      -((m : ℚ) + 1) * (p : ℚ) * gueOddBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 < 2 then 1 else 0
  rcases parity_swap_zero_one_cols hp (ν := ν) (by simp [ν]) (by simp [ν])
    (fun k hk ↦ by
      rw [show ν k = 0 from by simp [ν]; omega]
      simp [Int.even_natCast]) with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then ((m + 1 : ℕ) : ℤ) - 1 else ((m + 1 : ℕ) : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    blockDet_shift_zero_sub_one (m + 1) p hp, prod_factorial_div_factorial_add_one,
    invEvenHalfFactorial_blockDet_base, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  push_cast; ring

/-- Rectangular Hermite determinant evaluation for $\nu = (4)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else 0) =
      (1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) - 1) * (p : ℚ) * ((p : ℚ) + 1) * gueEvenBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 4 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    by_cases hk : k.1 = 0
    · simp only [ν, hk, ↓reduceIte]; decide
    · simp [ν, hk, Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 2 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp [ν]; omega),
    blockDet_shift_zero_sub_two m p hp, invEvenHalfFactorial_blockDet_base,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (4)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else 0) =
      (1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) - 1) * (p : ℚ) * ((p : ℚ) + 1) * gueOddBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 4 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    by_cases hk : k.1 = 0
    · simp only [ν, hk, ↓reduceIte]; decide
    · simp [ν, hk, Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, mul_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + 1 + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp [ν]; omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 2 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    invEvenHalfFactorial_blockDet_base, prod_factorial_div_factorial_add_one,
    blockDet_shift_zero_sub_two m p hp, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (3, 1)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_three_one_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 1 else 0) =
      -(1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) - 1) * (p : ℚ) * ((p : ℚ) + 1) *
        gueEvenBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 1 else 0
  rcases parity_swap_zero_one_cols hp (ν := ν)
    (by simp only [ν, ↓reduceIte, Nat.cast_ofNat, zero_sub, even_neg]; decide)
    (by simp [ν])
    (fun k hk ↦ by
      rw [show ν k = 0 from by simp [ν]; split_ifs <;> omega]
      simp [Int.even_natCast]) with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 2 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    invEvenHalfFactorial_blockDet_base, blockDet_shift_zero_sub_two m p hp,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (3, 1)$ and odd $N = 2m + 1$
($1 \le p$). -/
theorem rectHermiteBoxDet_three_one_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 1 else 0) =
      -(1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) + 1) * (p : ℚ) * ((p : ℚ) + 1) *
        gueOddBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 1 else 0
  rcases parity_swap_zero_one_cols hp (ν := ν)
    (by simp only [ν, ↓reduceIte, Nat.cast_ofNat, zero_sub, even_neg]; decide)
    (by simp [ν])
    (fun k hk ↦ by
      rw [show ν k = 0 from by simp [ν]; split_ifs <;> omega]
      simp [Int.even_natCast]) with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then ((m + 1 : ℕ) : ℤ) - 2 else ((m + 1 : ℕ) : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    blockDet_shift_zero_sub_two (m + 1) p hp, prod_factorial_div_factorial_add_one,
    invEvenHalfFactorial_blockDet_base, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  push_cast; ring

/-- Rectangular Hermite determinant evaluation for $\nu = (2^2)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_two_two_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 2 else 0) =
      (m : ℚ) ^ 2 * (p : ℚ) ^ 2 * gueEvenBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 < 2 then 2 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    dsimp only [ν]; split_ifs <;> simp [Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    blockDet_shift_zero_sub_one m p hp, ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (2^2)$ and odd $N = 2m + 1$
($1 \le p$). -/
theorem rectHermiteBoxDet_two_two_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 2 else 0) =
      (m : ℚ) * ((m : ℚ) + 1) * (p : ℚ) ^ 2 * gueOddBaseDet p m := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ if k.1 < 2 then 2 else 0
  rcases rectHermite_parity_same_cols (ν := ν) fun k ↦ by
    dsimp only [ν]; split_ifs <;> simp [Int.even_natCast] with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, mul_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then ((m + 1 : ℕ) : ℤ) - 1 else ((m + 1 : ℕ) : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ if c.1 = 0 then (m : ℤ) - 1 else (m : ℤ) + c.1)
      (fun r c ↦ by by_cases hc : c.1 = 0 <;> simp [ν, hc] <;> omega),
    blockDet_shift_zero_sub_one (m + 1) p hp, prod_factorial_div_factorial_add_one,
    blockDet_shift_zero_sub_one m p hp, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  push_cast; ring

/-- Rectangular Hermite determinant evaluation for $\nu = (2, 1^2)$ and even $N = 2m$
($2 \le p$). -/
theorem rectHermiteBoxDet_two_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) =
      -(1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) + 1) * (p : ℚ) * ((p : ℚ) - 1) *
        gueEvenBaseDet p m := by
  rcases parity_two_one_one_cols hp with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then (m : ℤ) - 1 else if c.1 = 1 then (m : ℤ) else (m : ℤ) + c.1)
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc0 : c.1 = 0 <;> simp [hc0] <;> omega),
    blockDet_shift_pair_sub_one m p hp, invEvenHalfFactorial_blockDet_base,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (2, 1^2)$ and odd $N = 2m + 1$
($2 \le p$). -/
theorem rectHermiteBoxDet_two_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 3 then 1 else 0) =
      -(1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) + 1) * (p : ℚ) * ((p : ℚ) - 1) *
        gueOddBaseDet p m := by
  rcases parity_two_one_one_cols hp with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hsign, Units.val_neg, Units.val_one,
    Int.cast_neg, Int.cast_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + 1 + c.1 : ℕ) : ℤ))
      (fun r c ↦ by by_cases hc0 : c.1 = 0 <;> simp [hc0] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then (m : ℤ) - 1 else if c.1 = 1 then (m : ℤ) else (m : ℤ) + c.1)
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    invEvenHalfFactorial_blockDet_base, prod_factorial_div_factorial_add_one,
    blockDet_shift_pair_sub_one m p hp, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (1^4)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_one_four_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 4 then 1 else 0) =
      (1 / 2 : ℚ) * (m : ℚ) * ((m : ℚ) + 1) * (p : ℚ) * ((p : ℚ) - 1) *
        gueEvenBaseDet p m := by
  rcases parity_one_four_cols hp with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hsign, Units.val_one, Int.cast_one, one_mul,
    hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then (m : ℤ) - 1 else if c.1 = 1 then (m : ℤ) else (m : ℤ) + c.1)
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    invEvenHalfFactorial_blockDet_base, blockDet_shift_pair_sub_one m p hp,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

/-- Rectangular Hermite determinant evaluation for $\nu = (1^4)$ and odd $N = 2m + 1$
($2 \le p$). -/
theorem rectHermiteBoxDet_one_four_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 4 then 1 else 0) =
      (1 / 2 : ℚ) * ((m : ℚ) + 2) * ((m : ℚ) + 1) * (p : ℚ) * ((p : ℚ) - 1) *
        gueOddBaseDet p m := by
  rcases parity_one_four_cols hp with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hsign⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hsign, Units.val_one, Int.cast_one, mul_one,
    hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦
        if c.1 = 0 then ((m + 1 : ℕ) : ℤ) - 1
        else if c.1 = 1 then ((m + 1 : ℕ) : ℤ) else ((m + 1 : ℕ) : ℤ) + c.1)
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by
        by_cases hc0 : c.1 = 0 <;> [simp [hc0]; by_cases hc1 : c.1 = 1 <;>
          simp [hc0, hc1]] <;> omega),
    blockDet_shift_pair_sub_one (m + 1) p hp, prod_factorial_div_factorial_add_one,
    invEvenHalfFactorial_blockDet_base, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  push_cast; ring

end TableOne

end Papers.arxiv_2106_11743

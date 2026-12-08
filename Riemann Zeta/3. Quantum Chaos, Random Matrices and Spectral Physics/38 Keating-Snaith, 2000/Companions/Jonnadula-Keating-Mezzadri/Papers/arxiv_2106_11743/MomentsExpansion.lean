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
public import Papers.arxiv_2106_11743.Moments
public import Papers.arxiv_2106_11743.WeightSixDet
public import Papers.arxiv_2106_11743.WeightEightDet

import Mathlib.Analysis.Normed.Field.Lemmas
import Mathlib.Tactic.Positivity

/-!
# GUE Characteristic Polynomial Moments: Center Asymptotics and Polynomial Expansion

Formalization of Section 4.1, Section 4.2, and Section 4.2.2 (`Higher moments`) of
*On the moments of characteristic polynomials* (B. Jonnadula, J. P. Keating, and F. Mezzadri,
`arXiv:2106.11743v1`), proved under standard Lean axioms on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main sections

1. **Section 4.1 (`moments_v7.tex:393–395, 479–485`, eqs. (4.3), (4.13))**:
   exact $t = 0$ even/odd evaluations, $\mathcal{O}(N^{-2})$ sub-leading asymptotics, and the
   combined $N \to \infty$ limit matching the Brezin–Hikami formula (eq. (4.1)) at $t = 0$.
2. **Section 4.2 (`moments_v7.tex:527–538`, eq. (4.16) `\label{eq:moments_t_exp}`)**:
   exact finite-$N$ polynomial expansions for even and odd $N$, closed-form normalized
   coefficients through $t^8$ (`gueMomentEvenCoeff`, `gueMomentOddCoeff`) derived from
   `WeightSixDet` and `WeightEightDet`, and the explicit degree-8 + $\mathcal{O}(t^{10})$
   decomposition.
3. **Section 4.2.2 (`moments_v7.tex:581–627`, eqs. (4.22), (4.24)–(4.27))**:
   - Eq. (4.22): $p$-point GUE correlation function `opeCorrelationFun_gue` and its rescaled
     matrix-ensemble bridge `opeCorrelationFun_gue_eq_gaussianMatrixMeasure`.
   - Eqs. (4.24) & (4.26): large-$N$ asymptotics of the normalized $t^0$, $t^2$, and $t^4$
     coefficients for even and odd $N$ via `FactorialAsymptotics`.
   - Eqs. (4.25) & repaired (4.27): exact algebraic factorizations of the formal average
     `(Even + Odd) / 2` into $F_1(N, p, t)\,F_2(p, t)\,F_3(N, p, t)$, repairing the source
     paper's $N^{-1} t^2$ term in $F_3$ from $p(13p^2 - 1)/96$ to $p^3/8$ and supplying the
     missing $N^0 t^4$ term $p^2(p^2 - 1)/192$, together with quantitative Taylor bounds for
     $(\pi \rho_{\mathrm{sc}}(t))^{p^2}$ on $|t| \le 1$.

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

/-! ### Section 4.1: Centre of the semi-circle -/

section CenterAsymptotics

private lemma neg_one_div_pow_even (z : ℂ) (m p : ℕ) :
    (-(1 / z)) ^ (2 * m * p) = 1 / z ^ (2 * m * p) := by
  rw [neg_pow, one_div, inv_pow, show 2 * m * p = 2 * (m * p) by ring, pow_mul, neg_one_sq,
    one_pow, one_mul, one_div]

private lemma neg_one_div_pow_odd (z : ℂ) (m p : ℕ) :
    (-(1 / z)) ^ ((2 * m + 1) * p) = (-1 : ℂ) ^ p / z ^ ((2 * m + 1) * p) := by
  rw [neg_pow, one_div, inv_pow, show (2 * m + 1) * p = 2 * (m * p) + p by ring, pow_add,
    pow_mul, neg_one_sq, one_pow, one_mul, div_eq_mul_inv]

/-- Evaluation of `((0 : ℂ) • 1 - M).det ^ (2 * p)` equals `M.det ^ (2 * p)` under
`gaussianMatrixMeasure N`. -/
theorem integral_zero_smul_sub_det_pow_two_mul (N p : ℕ) :
    ∫ g, ((0 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det ^ (2 * p)
        ∂(gaussianMatrixMeasure N) =
      ∫ g, (gaussianEnsemble 2 N g).det ^ (2 * p) ∂(gaussianMatrixMeasure N) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_); dsimp only
  rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin, mul_pow, ← pow_mul,
    show N * (2 * p) = 2 * (N * p) by ring, pow_mul, neg_one_sq, one_pow, one_mul]

/-- Exact $t = 0$ characteristic-polynomial moment for even $N = 2m$ ($1 \le m$). -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_even {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    ∫ g, (gaussianEnsemble 2 (2 * m) g).det ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m)) =
      ((1 / (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p) *
          ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) : ℝ) : ℂ) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero (by omega) p,
    rectHermiteBoxDet_zero_even p m, neg_one_div_pow_even]
  push_cast; ring

/-- Exact $t = 0$ characteristic-polynomial moment for odd $N = 2m + 1$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd (m p : ℕ) :
    ∫ g, (gaussianEnsemble 2 (2 * m + 1) g).det ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1)) =
      (((-1 : ℝ) ^ p / (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p) *
          ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) : ℝ) : ℂ) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero (by omega) p,
    rectHermiteBoxDet_zero_odd p m, neg_one_div_pow_odd]
  push_cast; ring

/-- Exact identification of the even-$N$ center ratio with the normalized factorial-ratio quotient
from `FactorialAsymptotics`. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_even_ratio {m : ℕ} (hm : 1 ≤ m)
    (p : ℕ) :
    (∫ g, (gaussianEnsemble 2 (2 * m) g).det ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m))) /
        ((Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) =
      ((((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℝ) /
          (Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m : ℕ) : ℝ)) ^ (2 * m * p + p ^ 2) *
            (gueCenterConst p : ℝ)) : ℝ) : ℂ) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero_even hm p, ← Complex.ofReal_div]
  congr 1
  have h2m_pos : (0 : ℝ) < (2 * ((2 * m : ℕ) : ℝ)) := by positivity
  have hexp_ne : Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  have hgc_ne : (gueCenterConst p : ℝ) ≠ 0 := by exact_mod_cast (gueCenterConst_pos p).ne'
  rw [pow_add]; field_simp [h2m_pos.ne', hexp_ne, hgc_ne]

/-- Exact identification of the odd-$N$ center ratio with the normalized factorial-ratio quotient
from `FactorialAsymptotics`, showing that the `(-1)^p` signs cancel. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd_ratio (m p : ℕ) :
    (∫ g, (gaussianEnsemble 2 (2 * m + 1) g).det ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1))) /
        ((Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) =
      ((((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℝ) /
          ((-1 : ℝ) ^ p * Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
            (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ ((2 * m + 1) * p + p ^ 2) *
            (gueCenterConst p : ℝ)) : ℝ) : ℂ) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd m p, ← Complex.ofReal_div]
  congr 1
  have hN_pos : (0 : ℝ) < (2 * ((2 * m + 1 : ℕ) : ℝ)) := by positivity
  have hexp_ne : Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
  have hgc_ne : (gueCenterConst p : ℝ) ≠ 0 := by exact_mod_cast (gueCenterConst_pos p).ne'
  have hsign_ne : (-1 : ℝ) ^ p ≠ 0 := pow_ne_zero p (by norm_num)
  have hsign : ((-1 : ℝ) ^ p) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [pow_add]; field_simp [hN_pos.ne', hexp_ne, hgc_ne, hsign_ne]; rw [hsign, one_mul]

/-- Relative $\mathcal{O}(N^{-2})$ expansion of the centered GUE moment at even dimension
$N = 2m$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_even_asymp (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m →
        ‖(∫ g, (gaussianEnsemble 2 (2 * m) g).det ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m))) /
            ((Real.exp (-(((2 * m : ℕ) : ℝ) * (p : ℝ))) *
                (2 * ((2 * m : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) -
          ((1 + (p : ℝ) / (6 * ((2 * m : ℕ) : ℝ)) * (4 * (p : ℝ) ^ 2 + 1) : ℝ) : ℂ)‖ ≤
          C / ((2 * m : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := rectContentProd_mul_gueEvenBaseDet_asymp_order_one p
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero_even_ratio (by omega) p,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact hbd m hm

/-- Relative $\mathcal{O}(N^{-2})$ expansion of the centered GUE moment at odd dimension
$N = 2m + 1$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd_asymp (p : ℕ) :
    ∃ N₀ : ℕ, ∃ C : ℝ, 0 < N₀ ∧ 0 ≤ C ∧
      ∀ m : ℕ, N₀ ≤ 2 * m + 1 →
        ‖(∫ g, (gaussianEnsemble 2 (2 * m + 1) g).det ^ (2 * p)
              ∂(gaussianMatrixMeasure (2 * m + 1))) /
            ((Real.exp (-(((2 * m + 1 : ℕ) : ℝ) * (p : ℝ))) *
                (2 * ((2 * m + 1 : ℕ) : ℝ)) ^ (p ^ 2) * (gueCenterConst p : ℝ) : ℝ) : ℂ) -
          ((1 + (p : ℝ) / (3 * ((2 * m + 1 : ℕ) : ℝ)) * (2 * (p : ℝ) ^ 2 - 1) : ℝ) : ℂ)‖ ≤
          C / ((2 * m + 1 : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₀, C, hN₀, hC, hbd⟩ := rectContentProd_mul_gueOddBaseDet_asymp_order_one p
  refine ⟨N₀, C, hN₀, hC, fun m hm ↦ ?_⟩
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd_ratio m p, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact hbd m hm

private lemma norm_sub_one_le_of_asymp {z : ℂ} {c C : ℝ} {N : ℕ} (hN : 1 ≤ N) (hC : 0 ≤ C)
    (hz : ‖z - ((1 + c / (N : ℝ) : ℝ) : ℂ)‖ ≤ C / (N : ℝ) ^ 2) :
    ‖z - 1‖ ≤ (C + |c|) / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hterm : ‖((1 + c / (N : ℝ) : ℝ) : ℂ) - 1‖ = |c| / (N : ℝ) := by
    rw [show (1 : ℂ) = ((1 : ℝ) : ℂ) by rfl, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, show (1 + c / (N : ℝ) - 1 : ℝ) = c / (N : ℝ) by ring, abs_div,
      abs_of_pos hN_pos]
  have htri : ‖z - 1‖ ≤ C / (N : ℝ) ^ 2 + |c| / (N : ℝ) := by
    simpa only [sub_add_sub_cancel] using (norm_add_le _ _).trans (add_le_add hz hterm.le)
  have hsq : C / (N : ℝ) ^ 2 ≤ C / (N : ℝ) := by
    rw [sq]; exact div_le_div_of_nonneg_left hC hN_pos
      (le_mul_of_one_le_right hN_pos.le (by exact_mod_cast hN))
  linarith [show (C + |c|) / (N : ℝ) = C / (N : ℝ) + |c| / (N : ℝ) by ring]

/-- Combined large-$N$ limit of the centered GUE characteristic-polynomial moment for every
$p \in \mathbb{N}$. -/
theorem tendsto_integral_det_pow_two_mul_gaussianEnsemble_two_zero (p : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ g, (gaussianEnsemble 2 N g).det ^ (2 * p) ∂(gaussianMatrixMeasure N)) /
          ((Real.exp (-((N : ℝ) * (p : ℝ))) * (2 * (N : ℝ)) ^ (p ^ 2) *
              (gueCenterConst p : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds 1) := by
  obtain ⟨Ne, Ce, hNe, hCe, hbe⟩ :=
    integral_det_pow_two_mul_gaussianEnsemble_two_zero_even_asymp p
  obtain ⟨No, Co, hNo, hCo, hbo⟩ :=
    integral_det_pow_two_mul_gaussianEnsemble_two_zero_odd_asymp p
  let ce : ℝ := (p : ℝ) / 6 * (4 * (p : ℝ) ^ 2 + 1)
  let co : ℝ := (p : ℝ) / 3 * (2 * (p : ℝ) ^ 2 - 1)
  have hbound : ∀ N : ℕ, max Ne No ≤ N →
      ‖(∫ g, (gaussianEnsemble 2 N g).det ^ (2 * p) ∂(gaussianMatrixMeasure N)) /
          ((Real.exp (-((N : ℝ) * (p : ℝ))) * (2 * (N : ℝ)) ^ (p ^ 2) *
              (gueCenterConst p : ℝ) : ℝ) : ℂ) - 1‖ ≤ max (Ce + |ce|) (Co + |co|) / (N : ℝ) := by
    intro N hN
    have hN1 : 1 ≤ N := by have := le_trans hNe (le_max_left Ne No); omega
    rcases Nat.even_or_odd N with ⟨m, hm⟩ | ⟨m, rfl⟩
    · obtain rfl : N = 2 * m := by omega
      have hsub := hbe m ((le_max_left Ne No).trans hN)
      rw [show (p : ℝ) / (6 * ((2 * m : ℕ) : ℝ)) * (4 * (p : ℝ) ^ 2 + 1) =
        ce / ((2 * m : ℕ) : ℝ) by dsimp [ce]; ring] at hsub
      exact (norm_sub_one_le_of_asymp hN1 hCe hsub).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _))
    · have hsub := hbo m ((le_max_right Ne No).trans hN)
      rw [show (p : ℝ) / (3 * ((2 * m + 1 : ℕ) : ℝ)) * (2 * (p : ℝ) ^ 2 - 1) =
        co / ((2 * m + 1 : ℕ) : ℝ) by dsimp [co]; ring] at hsub
      exact (norm_sub_one_le_of_asymp hN1 hCo hsub).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (Nat.cast_nonneg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
    (Filter.eventually_atTop.mpr ⟨max Ne No, hbound⟩)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

/-- Identification `2 * π * N * stdSemicircleDensity 0 = 2 * N` matching the prefactor at the
center of the semicircle. -/
theorem two_mul_pi_mul_stdSemicircleDensity_zero (N : ℝ) :
    2 * Real.pi * N * stdSemicircleDensity 0 = 2 * N := by
  rw [stdSemicircleDensity_zero]; field_simp [Real.pi_ne_zero]

/-- Combined large-$N$ limit written in the Brezin–Hikami form with
`2 * π * N * stdSemicircleDensity 0`. -/
theorem tendsto_integral_det_pow_two_mul_gaussianEnsemble_two_zero_brezinHikami (p : ℕ) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (∫ g, (gaussianEnsemble 2 N g).det ^ (2 * p) ∂(gaussianMatrixMeasure N)) /
          ((Real.exp (-((N : ℝ) * (p : ℝ))) *
              (2 * Real.pi * (N : ℝ) * stdSemicircleDensity 0) ^ (p ^ 2) *
              (gueCenterConst p : ℝ) : ℝ) : ℂ))
      Filter.atTop (nhds 1) := by
  simpa only [two_mul_pi_mul_stdSemicircleDensity_zero] using
    tendsto_integral_det_pow_two_mul_gaussianEnsemble_two_zero p

end CenterAsymptotics

/-! ### Section 4.2: Exact polynomial expansion through `t⁸` -/

section PolynomialExpansion

/-- Nonvanishing of `gueOddBaseDet p m` for all `p, m : ℕ`. -/
theorem gueOddBaseDet_ne_zero (p m : ℕ) : gueOddBaseDet p m ≠ 0 := by
  rw [gueOddBaseDet_eq_mul_gueEvenBaseDet]
  exact mul_ne_zero (div_ne_zero (mul_ne_zero (pow_ne_zero p (by norm_num))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + p)))) (gueEvenBaseDet_pos p m).ne'

/-- Normalized coefficient of $t^{2k}$ in the even-dimensional GUE moment expansion. -/
noncomputable def gueMomentEvenCoeff (m p k : ℕ) : ℚ :=
  (-2 * ((2 * m : ℕ) : ℚ)) ^ k *
    (∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 2 * k),
      ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
        rectHermiteBoxDet (2 * m) p (fun i ↦ ν.rowLen i)) /
    gueEvenBaseDet p m

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentEvenCoeff`. -/
theorem gueMomentEvenCoeff_def (m p k : ℕ) :
    gueMomentEvenCoeff m p k =
      (-2 * ((2 * m : ℕ) : ℚ)) ^ k *
        (∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 2 * k),
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
            rectHermiteBoxDet (2 * m) p (fun i ↦ ν.rowLen i)) /
        gueEvenBaseDet p m := by rfl

/-- Normalized coefficient of $t^{2k}$ in the odd-dimensional GUE moment expansion. -/
noncomputable def gueMomentOddCoeff (m p k : ℕ) : ℚ :=
  (-2 * ((2 * m + 1 : ℕ) : ℚ)) ^ k *
    (∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 2 * k),
      ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
        rectHermiteBoxDet (2 * m + 1) p (fun i ↦ ν.rowLen i)) /
    gueOddBaseDet p m

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentOddCoeff`. -/
theorem gueMomentOddCoeff_def (m p k : ℕ) :
    gueMomentOddCoeff m p k =
      (-2 * ((2 * m + 1 : ℕ) : ℚ)) ^ k *
        (∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 2 * k),
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
            rectHermiteBoxDet (2 * m + 1) p (fun i ↦ ν.rowLen i)) /
        gueOddBaseDet p m := by rfl

private lemma card_eq_sum_fin_rowLen_of_mem_rectangle {q N : ℕ} {ν : YoungDiagram}
    (hν : ν ∈ (YoungDiagram.rectangle q N).subdiagrams) :
    ν.card = ∑ i : Fin q, ν.rowLen i := by
  have hcol : ν.colLen 0 ≤ q := by
    by_contra hgt
    have := YoungDiagram.mem_subdiagrams.mp hν
      (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt))
    simp at this
  rw [YoungDiagram.card_eq_sum_range_rowLen ν hcol, Fin.sum_univ_eq_sum_range]

private lemma card_le_of_mem_rectangle {q N : ℕ} {ν : YoungDiagram}
    (hν : ν ∈ (YoungDiagram.rectangle q N).subdiagrams) : ν.card ≤ q * N :=
  (Finset.card_le_card (YoungDiagram.mem_subdiagrams.mp hν)).trans_eq
    (YoungDiagram.card_rectangle q N)

private lemma integral_det_pow_two_mul_eq_weight_sum {N : ℕ} (hN : 1 ≤ N) (p : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det) ^ (2 * p)
        ∂(gaussianMatrixMeasure N) =
      (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (rectContentProd N (2 * p) : ℂ) *
        ∑ k ∈ Finset.range (N * p + 1), (-2 * (N : ℂ)) ^ k *
          ((∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = 2 * k),
              ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
                  (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
                rectHermiteBoxDet N p (fun i ↦ ν.rowLen i) : ℚ) : ℂ) * t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_eq_sum hN p t]
  let wsum : ℕ → ℂ := fun w ↦
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = w),
      (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) *
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
        (rectHermiteBoxDet N p (fun k ↦ ν.rowLen k) : ℂ) * t ^ ν.card
  have hfib : (∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams,
        (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) *
          ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
            (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
          (rectHermiteBoxDet N p (fun k ↦ ν.rowLen k) : ℂ) * t ^ ν.card) =
      ∑ w ∈ Finset.range (2 * (N * p) + 1), wsum w := by
    symm; refine Finset.sum_fiberwise_of_maps_to (fun ν hν ↦ Finset.mem_range.mpr
      (Nat.lt_succ_of_le ((card_le_of_mem_rectangle hν).trans_eq (by ring)))) _
  have hw_term : ∀ w ∈ Finset.range (2 * (N * p) + 1), wsum w =
      if Even w then (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (-2 * (N : ℂ)) ^ (w / 2) *
        ((∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = w),
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
                (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
              rectHermiteBoxDet N p (fun i ↦ ν.rowLen i) : ℚ) : ℂ) * t ^ w else 0 := by
    intro w hw
    have hw_le : w ≤ 2 * (N * p) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hw)
    dsimp only [wsum]; split_ifs with hev
    · rcases hev with ⟨k, rfl⟩
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hpow : (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - (k + k)) / 2) =
          (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (-2 * (N : ℂ)) ^ k := by
        have hmul : 2 * p * N = 2 * (N * p) := by ring
        rw [show (2 * p * N - (k + k)) / 2 = N * p - k by rw [hmul]; omega,
          show (-(1 / (2 * (N : ℂ)))) ^ (N * p) =
            (-(1 / (2 * (N : ℂ)))) ^ ((N * p - k) + k) by congr 1; omega,
          pow_add, mul_assoc, ← mul_pow,
          show (-(1 / (2 * (N : ℂ)))) * (-2 * (N : ℂ)) = 1 by field_simp [hN0], one_pow, mul_one]
      rw [show (k + k) / 2 = k by omega]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν hν ↦ ?_
      have hc : ν.card = k + k := (Finset.mem_filter.mp hν).2
      rw [show (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) =
        (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (-2 * (N : ℂ)) ^ k from hc ▸ hpow,
        show t ^ ν.card = t ^ (k + k) from hc ▸ rfl]; ring
    · refine Finset.sum_eq_zero fun ν hν ↦ ?_
      rcases Finset.mem_filter.mp hν with ⟨hν_mem, hcard⟩
      have hodd : Odd (∑ i : Fin (2 * p), ν.rowLen i) := by
        rw [← card_eq_sum_fin_rowLen_of_mem_rectangle hν_mem, hcard]
        exact Nat.not_even_iff_odd.mp hev
      rw [rectHermiteBoxDet_eq_zero_of_odd_sum hodd, Rat.cast_zero, mul_zero, zero_mul]
  rw [hfib, Finset.sum_congr rfl hw_term, ← Finset.sum_filter]
  have heven :
      (∑ w ∈ (Finset.range (2 * (N * p) + 1)).filter Even,
        (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (-2 * (N : ℂ)) ^ (w / 2) *
          ((∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = w),
              ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
                  (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
                rectHermiteBoxDet N p (fun i ↦ ν.rowLen i) : ℚ) : ℂ) * t ^ w) =
      ∑ k ∈ Finset.range (N * p + 1), (-(1 / (2 * (N : ℂ)))) ^ (N * p) *
        (-2 * (N : ℂ)) ^ k *
        ((∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = 2 * k),
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
                (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
              rectHermiteBoxDet N p (fun i ↦ ν.rowLen i) : ℚ) : ℂ) * t ^ (2 * k) :=
    (Finset.sum_bij (fun k _ ↦ 2 * k)
      (fun k hk ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), ⟨k, by omega⟩⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun w hw ↦ by
        rcases Finset.mem_filter.mp hw with ⟨hw_lt, ⟨k, rfl⟩⟩
        exact ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hw_lt; omega), by omega⟩)
      (fun k _ ↦ by rw [show (2 * k) / 2 = k by omega])).symm
  rw [heven]; simp_rw [mul_assoc ((-(1 / (2 * (N : ℂ)))) ^ (N * p))]; rw [← Finset.mul_sum]; ring

/-- Exact finite-$N$ polynomial expansion of $\mathbb{E}_{2m}^{(H)}[\det(t - M)^{2p}]$ for every
$1 \le m$, $p \in \mathbb{N}$, and $t \in \mathbb{C}$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_even {m : ℕ} (hm : 1 ≤ m) (p : ℕ)
    (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
        gaussianEnsemble 2 (2 * m) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m)) =
      (-(1 / (2 * ((2 * m : ℕ) : ℂ)))) ^ (2 * m * p) *
        ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range (2 * m * p + 1), (gueMomentEvenCoeff m p k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_eq_weight_sum (by omega) p t, mul_assoc (_ ^ _), mul_assoc (_ ^ _)]
  congr 1
  have hD : (gueEvenBaseDet p m : ℂ) ≠ 0 := by exact_mod_cast (gueEvenBaseDet_pos p m).ne'
  push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gueMomentEvenCoeff_def]; push_cast; field_simp [hD]

/-- Exact finite-$N$ polynomial expansion of $\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^{2p}]$ for
every $m, p \in \mathbb{N}$ and $t \in \mathbb{C}$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_odd (m p : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
        gaussianEnsemble 2 (2 * m + 1) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1)) =
      (-(1 / (2 * ((2 * m + 1 : ℕ) : ℂ)))) ^ ((2 * m + 1) * p) *
        ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range ((2 * m + 1) * p + 1),
          (gueMomentOddCoeff m p k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_eq_weight_sum (by omega) p t, mul_assoc (_ ^ _), mul_assoc (_ ^ _)]
  congr 1
  have hD : (gueOddBaseDet p m : ℂ) ≠ 0 := by exact_mod_cast gueOddBaseDet_ne_zero p m
  push_cast; rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [gueMomentOddCoeff_def]; push_cast; field_simp [hD]

/-- Constant normalized coefficient at even dimension. -/
@[simp]
theorem gueMomentEvenCoeff_zero (m p : ℕ) : gueMomentEvenCoeff m p 0 = 1 := by
  rw [gueMomentEvenCoeff_def, pow_zero, one_mul, Nat.mul_zero,
    rectHermiteBoxDet_weight_zero_sum_even, div_self (gueEvenBaseDet_pos p m).ne']

/-- Vanishing normalized coefficient of $t^2$ at even dimension. -/
@[simp]
theorem gueMomentEvenCoeff_one (m p : ℕ) : gueMomentEvenCoeff m p 1 = 0 := by
  rw [gueMomentEvenCoeff_def, show 2 * 1 = 2 by rfl,
    rectHermiteBoxDet_weight_two_sum_even, mul_zero, zero_div]

/-- Exact normalized coefficient of $t^4$ at even dimension. -/
theorem gueMomentEvenCoeff_two (m p : ℕ) :
    gueMomentEvenCoeff m p 2 =
      (2 ^ 2 * ((2 * m : ℕ) : ℚ) ^ 2 / (Nat.factorial 4 : ℚ)) * ((2 * m : ℕ) : ℚ) * (p : ℚ) := by
  have hD : gueEvenBaseDet p m ≠ 0 := (gueEvenBaseDet_pos p m).ne'
  rw [gueMomentEvenCoeff_def, show 2 * 2 = 4 by rfl, rectHermiteBoxDet_weight_four_sum_even]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Exact normalized coefficient of $t^6$ at even dimension. -/
theorem gueMomentEvenCoeff_three (m p : ℕ) :
    gueMomentEvenCoeff m p 3 =
      (2 ^ 3 * ((2 * m : ℕ) : ℚ) ^ 3 / (Nat.factorial 6 : ℚ)) *
        (2 * ((2 * m : ℕ) : ℚ) * (p : ℚ) * (2 * (p : ℚ) - ((2 * m : ℕ) : ℚ))) := by
  have hD : gueEvenBaseDet p m ≠ 0 := (gueEvenBaseDet_pos p m).ne'
  rw [gueMomentEvenCoeff_def, show 2 * 3 = 6 by rfl, rectHermiteBoxDet_weight_six_sum_even]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Exact normalized coefficient of $t^8$ at even dimension (eq. (4.16)). -/
theorem gueMomentEvenCoeff_four (m p : ℕ) :
    gueMomentEvenCoeff m p 4 =
      (2 ^ 4 * ((2 * m : ℕ) : ℚ) ^ 4 / (Nat.factorial 8 : ℚ)) *
        (((2 * m : ℕ) : ℚ) * (p : ℚ) *
          (4 * ((2 * m : ℕ) : ℚ) ^ 2 - 17 * ((2 * m : ℕ) : ℚ) * (p : ℚ) +
            16 * (p : ℚ) ^ 2 + 2)) := by
  have hD : gueEvenBaseDet p m ≠ 0 := (gueEvenBaseDet_pos p m).ne'
  rw [gueMomentEvenCoeff_def, show 2 * 4 = 8 by rfl, rectHermiteBoxDet_weight_eight_sum_even]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Constant normalized coefficient at odd dimension. -/
@[simp]
theorem gueMomentOddCoeff_zero (m p : ℕ) : gueMomentOddCoeff m p 0 = 1 := by
  rw [gueMomentOddCoeff_def, pow_zero, one_mul, Nat.mul_zero, rectHermiteBoxDet_weight_zero_sum_odd,
    div_self (gueOddBaseDet_ne_zero p m)]

/-- Exact normalized coefficient of $t^2$ at odd dimension. -/
theorem gueMomentOddCoeff_one (m p : ℕ) :
    gueMomentOddCoeff m p 1 =
      (2 * ((2 * m + 1 : ℕ) : ℚ) / (Nat.factorial 2 : ℚ)) * (p : ℚ) := by
  have hD : gueOddBaseDet p m ≠ 0 := gueOddBaseDet_ne_zero p m
  rw [gueMomentOddCoeff_def, show 2 * 1 = 2 by rfl, rectHermiteBoxDet_weight_two_sum_odd]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]

/-- Exact normalized coefficient of $t^4$ at odd dimension. -/
theorem gueMomentOddCoeff_two (m p : ℕ) :
    gueMomentOddCoeff m p 2 =
      (2 ^ 2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 / (Nat.factorial 4 : ℚ)) *
        ((p : ℚ) ^ 2 - ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ)) := by
  have hD : gueOddBaseDet p m ≠ 0 := gueOddBaseDet_ne_zero p m
  rw [gueMomentOddCoeff_def, show 2 * 2 = 4 by rfl, rectHermiteBoxDet_weight_four_sum_odd]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Exact normalized coefficient of $t^6$ at odd dimension. -/
theorem gueMomentOddCoeff_three (m p : ℕ) :
    gueMomentOddCoeff m p 3 =
      (2 ^ 3 * ((2 * m + 1 : ℕ) : ℚ) ^ 3 / (Nat.factorial 6 : ℚ)) *
        ((p : ℚ) * (2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 -
          3 * ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ) + (p : ℚ) ^ 2)) := by
  have hD : gueOddBaseDet p m ≠ 0 := gueOddBaseDet_ne_zero p m
  rw [gueMomentOddCoeff_def, show 2 * 3 = 6 by rfl, rectHermiteBoxDet_weight_six_sum_odd]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Exact normalized coefficient of $t^8$ at odd dimension (eq. (4.16)). -/
theorem gueMomentOddCoeff_four (m p : ℕ) :
    gueMomentOddCoeff m p 4 =
      (2 ^ 4 * ((2 * m + 1 : ℕ) : ℚ) ^ 4 / (Nat.factorial 8 : ℚ)) *
        ((p : ℚ) * (-4 * ((2 * m + 1 : ℕ) : ℚ) ^ 3 +
          15 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) -
          6 * ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ) ^ 2 - 2 * ((2 * m + 1 : ℕ) : ℚ) +
          (p : ℚ) ^ 3 - 4 * (p : ℚ))) := by
  have hD : gueOddBaseDet p m ≠ 0 := gueOddBaseDet_ne_zero p m
  rw [gueMomentOddCoeff_def, show 2 * 4 = 8 by rfl, rectHermiteBoxDet_weight_eight_sum_odd]
  push_cast; norm_num [Nat.factorial]; field_simp [hD]; ring

/-- Explicit degree-8 normalized moment polynomial at even dimension. -/
noncomputable def gueMomentEvenPolyEight (N p : ℂ) (t : ℂ) : ℂ :=
  1 + ((2 ^ 2 * N ^ 2 / (Nat.factorial 4 : ℂ)) * N * p) * t ^ 4 +
    ((2 ^ 3 * N ^ 3 / (Nat.factorial 6 : ℂ)) * (2 * N * p * (2 * p - N))) * t ^ 6 +
    ((2 ^ 4 * N ^ 4 / (Nat.factorial 8 : ℂ)) *
      (N * p * (4 * N ^ 2 - 17 * N * p + 16 * p ^ 2 + 2))) * t ^ 8

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentEvenPolyEight`. -/
theorem gueMomentEvenPolyEight_def (N p t : ℂ) :
    gueMomentEvenPolyEight N p t =
      1 + ((2 ^ 2 * N ^ 2 / (Nat.factorial 4 : ℂ)) * N * p) * t ^ 4 +
        ((2 ^ 3 * N ^ 3 / (Nat.factorial 6 : ℂ)) * (2 * N * p * (2 * p - N))) * t ^ 6 +
        ((2 ^ 4 * N ^ 4 / (Nat.factorial 8 : ℂ)) *
          (N * p * (4 * N ^ 2 - 17 * N * p + 16 * p ^ 2 + 2))) * t ^ 8 := by rfl

/-- Explicit degree-8 normalized moment polynomial at odd dimension. -/
noncomputable def gueMomentOddPolyEight (N p : ℂ) (t : ℂ) : ℂ :=
  1 + ((2 * N / (Nat.factorial 2 : ℂ)) * p) * t ^ 2 +
    ((2 ^ 2 * N ^ 2 / (Nat.factorial 4 : ℂ)) * (p ^ 2 - N * p)) * t ^ 4 +
    ((2 ^ 3 * N ^ 3 / (Nat.factorial 6 : ℂ)) * (p * (2 * N ^ 2 - 3 * N * p + p ^ 2))) *
      t ^ 6 +
    ((2 ^ 4 * N ^ 4 / (Nat.factorial 8 : ℂ)) *
      (p * (-4 * N ^ 3 + 15 * N ^ 2 * p - 6 * N * p ^ 2 - 2 * N + p ^ 3 - 4 * p))) * t ^ 8

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentOddPolyEight`. -/
theorem gueMomentOddPolyEight_def (N p t : ℂ) :
    gueMomentOddPolyEight N p t =
      1 + ((2 * N / (Nat.factorial 2 : ℂ)) * p) * t ^ 2 +
        ((2 ^ 2 * N ^ 2 / (Nat.factorial 4 : ℂ)) * (p ^ 2 - N * p)) * t ^ 4 +
        ((2 ^ 3 * N ^ 3 / (Nat.factorial 6 : ℂ)) * (p * (2 * N ^ 2 - 3 * N * p + p ^ 2))) *
          t ^ 6 +
        ((2 ^ 4 * N ^ 4 / (Nat.factorial 8 : ℂ)) *
          (p * (-4 * N ^ 3 + 15 * N ^ 2 * p - 6 * N * p ^ 2 - 2 * N + p ^ 3 - 4 * p))) *
          t ^ 8 := by rfl

/-- Explicit `t^{10}` remainder factor in the normalized even-$N$ moment expansion. -/
noncomputable def gueMomentEvenRemainderTen (m p : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (2 * m * p - 4), (gueMomentEvenCoeff m p (j + 5) : ℂ) * t ^ (2 * j)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentEvenRemainderTen`. -/
theorem gueMomentEvenRemainderTen_def (m p : ℕ) (t : ℂ) :
    gueMomentEvenRemainderTen m p t =
      ∑ j ∈ Finset.range (2 * m * p - 4), (gueMomentEvenCoeff m p (j + 5) : ℂ) * t ^ (2 * j) := by
  rfl

/-- Explicit `t^{10}` remainder factor in the normalized odd-$N$ moment expansion. -/
noncomputable def gueMomentOddRemainderTen (m p : ℕ) (t : ℂ) : ℂ :=
  ∑ j ∈ Finset.range ((2 * m + 1) * p - 4), (gueMomentOddCoeff m p (j + 5) : ℂ) * t ^ (2 * j)

/-- Definitional expansion of `Papers.arxiv_2106_11743.gueMomentOddRemainderTen`. -/
theorem gueMomentOddRemainderTen_def (m p : ℕ) (t : ℂ) :
    gueMomentOddRemainderTen m p t =
      ∑ j ∈ Finset.range ((2 * m + 1) * p - 4),
        (gueMomentOddCoeff m p (j + 5) : ℂ) * t ^ (2 * j) := by rfl

private lemma sum_range_split_five (M : ℕ) (c : ℕ → ℚ) (P t : ℂ)
    (hP : P = ∑ k ∈ Finset.range 5, (c k : ℂ) * t ^ (2 * k))
    (hvan : M < 4 → ∀ k, M + 1 ≤ k → k < 5 → c k = 0) :
    (∑ k ∈ Finset.range (M + 1), (c k : ℂ) * t ^ (2 * k)) =
      P + t ^ 10 * ∑ j ∈ Finset.range (M - 4), (c (j + 5) : ℂ) * t ^ (2 * j) := by
  rw [hP]; by_cases h4 : 4 ≤ M
  · rw [show M + 1 = 5 + (M - 4) by omega, Finset.sum_range_add]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show 2 * (5 + j) = 10 + 2 * j by omega, pow_add, show 5 + j = j + 5 by omega]; ring
  · rw [show M - 4 = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      ← Finset.sum_subset (Finset.range_mono (by omega : M + 1 ≤ 5))]
    intro k hk hnot; have hk5 : k < 5 := Finset.mem_range.mp hk
    have hkM : M + 1 ≤ k := by rw [Finset.mem_range, not_lt] at hnot; omega
    rw [hvan (not_le.mp h4) k hkM hk5, Rat.cast_zero, zero_mul]

private lemma even_sum_range_split_five_aux {m p : ℕ} (hm : 1 ≤ m) (t : ℂ)
    (h4eq : gueMomentEvenCoeff m p 4 =
      (2 ^ 4 * ((2 * m : ℕ) : ℚ) ^ 4 / (Nat.factorial 8 : ℚ)) *
        (((2 * m : ℕ) : ℚ) * (p : ℚ) *
          (4 * ((2 * m : ℕ) : ℚ) ^ 2 - 17 * ((2 * m : ℕ) : ℚ) * (p : ℚ) +
            16 * (p : ℚ) ^ 2 + 2))) :
    (∑ k ∈ Finset.range (2 * m * p + 1), (gueMomentEvenCoeff m p k : ℂ) * t ^ (2 * k)) =
      gueMomentEvenPolyEight (2 * m : ℕ) p t + t ^ 10 * gueMomentEvenRemainderTen m p t := by
  refine sum_range_split_five (2 * m * p) (gueMomentEvenCoeff m p) _ t ?_ ?_
  · simp only [Finset.sum_range_succ, gueMomentEvenCoeff_zero,
      gueMomentEvenCoeff_one, gueMomentEvenCoeff_two, gueMomentEvenCoeff_three, h4eq,
      gueMomentEvenPolyEight_def]; push_cast; ring
  · intro hlt k hk1 hk5
    have hcases : p = 0 ∨ (m = 1 ∧ p = 1) := by
      rcases p with _ | p; · exact Or.inl rfl
      · exact Or.inr ⟨by nlinarith, by nlinarith⟩
    rcases hcases with rfl | ⟨rfl, rfl⟩
    · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        simp [gueMomentEvenCoeff_one, gueMomentEvenCoeff_two, gueMomentEvenCoeff_three, h4eq]
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl
      · rw [gueMomentEvenCoeff_three]; norm_num
      · rw [h4eq]; norm_num

private lemma odd_sum_range_split_five_aux (m p : ℕ) (t : ℂ)
    (h4eq : gueMomentOddCoeff m p 4 =
      (2 ^ 4 * ((2 * m + 1 : ℕ) : ℚ) ^ 4 / (Nat.factorial 8 : ℚ)) *
        ((p : ℚ) *
          (-4 * ((2 * m + 1 : ℕ) : ℚ) ^ 3 + 15 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) -
            6 * ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ) ^ 2 - 2 * ((2 * m + 1 : ℕ) : ℚ) +
            (p : ℚ) ^ 3 - 4 * (p : ℚ)))) :
    (∑ k ∈ Finset.range ((2 * m + 1) * p + 1), (gueMomentOddCoeff m p k : ℂ) * t ^ (2 * k)) =
      gueMomentOddPolyEight (2 * m + 1 : ℕ) p t + t ^ 10 * gueMomentOddRemainderTen m p t := by
  refine sum_range_split_five ((2 * m + 1) * p) (gueMomentOddCoeff m p) _ t ?_ ?_
  · simp only [Finset.sum_range_succ, gueMomentOddCoeff_zero,
      gueMomentOddCoeff_one, gueMomentOddCoeff_two, gueMomentOddCoeff_three, h4eq,
      gueMomentOddPolyEight_def]; push_cast; ring
  · intro hlt k hk1 hk5
    have hcases : p = 0 ∨ (m = 0 ∧ (p = 1 ∨ p = 2 ∨ p = 3)) ∨ (m = 1 ∧ p = 1) := by
      rcases p with _ | p; · exact Or.inl rfl
      · rcases m with _ | m
        · have : p = 0 ∨ p = 1 ∨ p = 2 := by omega
          rcases this with rfl | rfl | rfl <;> exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · exact Or.inr (Or.inr ⟨by nlinarith, by nlinarith⟩)
    rcases hcases with rfl | ⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, rfl⟩
    · rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl <;>
        simp [gueMomentOddCoeff_one, gueMomentOddCoeff_two, gueMomentOddCoeff_three, h4eq]
    · rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl <;>
        simp [gueMomentOddCoeff_two, gueMomentOddCoeff_three, h4eq] <;> norm_num
    · rcases (by omega : k = 3 ∨ k = 4) with rfl | rfl <;>
        simp [gueMomentOddCoeff_three, h4eq] <;> norm_num
    · rw [show k = 4 by omega, h4eq]; norm_num
    · rw [show k = 4 by omega, h4eq]; norm_num

private lemma asymp_t_eight_aux {N M p : ℕ} (hN : 1 ≤ N) (I : ℂ) (c : ℕ → ℚ) (P R t : ℂ)
    (D : ℚ) (hD : D ≠ 0) (ht : ‖t‖ ≤ 1)
    (hI : I = (-(1 / (2 * (N : ℂ)))) ^ (N * p) * ((rectContentProd N (2 * p) * D : ℚ) : ℂ) *
      (P + t ^ 10 * R))
    (hR : R = ∑ j ∈ Finset.range (M - 4), (c (j + 5) : ℂ) * t ^ (2 * j)) :
    ‖I / ((-(1 / (2 * (N : ℂ)))) ^ (N * p) * ((rectContentProd N (2 * p) * D : ℚ) : ℂ)) - P‖ ≤
      (∑ j ∈ Finset.range (M - 4), ‖(c (j + 5) : ℂ)‖) * ‖t‖ ^ 10 := by
  have hN0 : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (by omega))
  have hpref : (-(1 / (2 * (N : ℂ)))) ^ (N * p) * ((rectContentProd N (2 * p) * D : ℚ) : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr (one_div_ne_zero hN0)))
      (by exact_mod_cast mul_ne_zero (rectContentProd_pos N (2 * p)).ne' hD)
  rw [hI, mul_div_cancel_left₀ _ hpref, add_sub_cancel_left, norm_mul, norm_pow, hR,
    mul_comm (‖t‖ ^ 10)]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
    (pow_nonneg (norm_nonneg _) 10)
  rw [norm_mul, norm_pow]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) ht)

/-- **Eq. (4.16) (`\label{eq:moments_t_exp}`, even $N$)**: exact degree-8 polynomial plus
$t^{10}$ remainder decomposition of $\mathbb{E}_{2m}^{(H)}[\det(t - M)^{2p}]$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_even_degree_eight {m : ℕ} (hm : 1 ≤ m)
    (p : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
        gaussianEnsemble 2 (2 * m) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m)) =
      (-(1 / (2 * ((2 * m : ℕ) : ℂ)))) ^ (2 * m * p) *
        ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℂ) *
        (gueMomentEvenPolyEight (2 * m : ℕ) p t + t ^ 10 * gueMomentEvenRemainderTen m p t) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_even hm p t,
    even_sum_range_split_five_aux hm t (gueMomentEvenCoeff_four m p)]

/-- **Eq. (4.16) (`\label{eq:moments_t_exp}`, odd $N$)**: exact degree-8 polynomial plus
$t^{10}$ remainder decomposition of $\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^{2p}]$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_odd_degree_eight (m p : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
        gaussianEnsemble 2 (2 * m + 1) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1)) =
      (-(1 / (2 * ((2 * m + 1 : ℕ) : ℂ)))) ^ ((2 * m + 1) * p) *
        ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℂ) *
        (gueMomentOddPolyEight (2 * m + 1 : ℕ) p t + t ^ 10 * gueMomentOddRemainderTen m p t) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_odd m p t,
    odd_sum_range_split_five_aux m p t (gueMomentOddCoeff_four m p)]

/-- Quantitative $\mathcal{O}(t^{10})$ remainder bound for eq. (4.16) at even $N = 2m$ on
`‖t‖ ≤ 1`. -/
theorem exists_norm_integral_det_pow_two_mul_even_sub_polyEight_le {m : ℕ} (hm : 1 ≤ m) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖(∫ g, ((t • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
          gaussianEnsemble 2 (2 * m) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m))) /
          ((-(1 / (2 * ((2 * m : ℕ) : ℂ)))) ^ (2 * m * p) *
            ((rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m : ℚ) : ℂ)) -
        gueMomentEvenPolyEight (2 * m : ℕ) p t‖ ≤ C * ‖t‖ ^ 10 := by
  refine ⟨∑ j ∈ Finset.range (2 * m * p - 4), ‖(gueMomentEvenCoeff m p (j + 5) : ℂ)‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun t ht ↦ ?_⟩
  exact asymp_t_eight_aux (N := 2 * m) (M := 2 * m * p) (by omega) _ (gueMomentEvenCoeff m p) _
    (gueMomentEvenRemainderTen m p t) t (gueEvenBaseDet p m) (gueEvenBaseDet_pos p m).ne' ht
    (integral_det_pow_two_mul_gaussianEnsemble_two_even_degree_eight hm p t)
    (gueMomentEvenRemainderTen_def m p t)

/-- Quantitative $\mathcal{O}(t^{10})$ remainder bound for eq. (4.16) at odd $N = 2m + 1$ on
`‖t‖ ≤ 1`. -/
theorem exists_norm_integral_det_pow_two_mul_odd_sub_polyEight_le (m p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 →
      ‖(∫ g, ((t • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
          gaussianEnsemble 2 (2 * m + 1) g).det) ^ (2 * p) ∂(gaussianMatrixMeasure (2 * m + 1))) /
          ((-(1 / (2 * ((2 * m + 1 : ℕ) : ℂ)))) ^ ((2 * m + 1) * p) *
            ((rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m : ℚ) : ℂ)) -
        gueMomentOddPolyEight (2 * m + 1 : ℕ) p t‖ ≤ C * ‖t‖ ^ 10 := by
  refine ⟨∑ j ∈ Finset.range ((2 * m + 1) * p - 4), ‖(gueMomentOddCoeff m p (j + 5) : ℂ)‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun t ht ↦ ?_⟩
  exact asymp_t_eight_aux (N := 2 * m + 1) (M := (2 * m + 1) * p) (by omega) _
    (gueMomentOddCoeff m p) _ (gueMomentOddRemainderTen m p t) t (gueOddBaseDet p m)
    (gueOddBaseDet_ne_zero p m) ht
    (integral_det_pow_two_mul_gaussianEnsemble_two_odd_degree_eight m p t)
    (gueMomentOddRemainderTen_def m p t)

end PolynomialExpansion

end Papers.arxiv_2106_11743

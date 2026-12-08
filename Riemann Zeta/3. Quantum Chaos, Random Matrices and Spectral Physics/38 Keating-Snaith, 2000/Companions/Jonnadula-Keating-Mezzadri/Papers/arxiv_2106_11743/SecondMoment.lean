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

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Univariate
public import Papers.arxiv_2106_11743.LowWeightDet
public import Papers.arxiv_2106_11743.Moments

import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity

/-!
# Second Moment of GUE Characteristic Polynomials: Finite-N Formulas

Formalization of the finite-$N$ second-moment identities in Section 4.2.1 and Appendix B of
Jonnadula, Keating, and Mezzadri (`arXiv:2106.11743v1`):
1. Eq. (4.18): one-point GUE eigenvalue correlation
   function via the $(N-1)$-matrix second moment and variance rescaling.
2. Eq. (B.6): two-row Specht module dimension ratio
   $\frac{1}{|\nu|!} \dim V_\nu$.
3. Eqs. (B.1)–(B.5), (B.7)–(B.8), and exact low-degree finite-$N$ coefficients ($r \le 5$), with
   repaired odd-$N$ diagonal indicator `Odd k` and range guards `k ≤ m + j`, `k ≤ m + 1 + j`,
   `k ≤ m`.

The large-$N$ expansions and semicircle Taylor comparison (Eqs. (4.19)–(4.21) & (B.9)–(B.12)) are
formalized in `Papers.arxiv_2106_11743.SecondMomentAsymptotics`.

All declarations are proved under standard Lean axioms.

## Formalization Notes

* Appendix B, eq. (B.8) (`moments_v7.tex:921`): the diagonal indicator written as
  $\mathbbm{1}_{k \equiv 0 \bmod 1}$ is formalized as `Odd k`, with range guards preventing
  factorial underflow for $k > N / 2$.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Eq. (4.18): One-point correlation and the second moment -/

section CorrelationSecondMoment

/-- **Eq. (4.18)**: one-point eigenvalue correlation
function of the GUE expressed via the `(N - 1)`-eigenvalue second moment with weight `gueWeight N`.
-/
theorem opeCorrelationFun_one_gue {N : ℕ} (hN : 1 ≤ N) (t : ℝ) :
    opeCorrelationFun Set.univ (gueWeight N) N 1 hN (fun _ ↦ t) =
      (N : ℝ) *
        (opePartition Set.univ (gueWeight N) (N - 1) / opePartition Set.univ (gueWeight N) N) *
        gueWeight N t *
        ∫ y : Fin (N - 1) → ℝ, (∏ b : Fin (N - 1), (t - y b) ^ 2)
          ∂(opeEigenMeasure Set.univ (gueWeight N) (N - 1)) := by
  rw [opeCorrelationFun_eq_charpoly_sq MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
    (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) hN (fun _ ↦ t)]
  have hfac : (N.factorial : ℝ) / ((N - 1).factorial : ℝ) = (N : ℝ) := by
    have hm : (N.factorial : ℝ) = (N : ℝ) * ((N - 1).factorial : ℝ) := by
      exact_mod_cast (Nat.mul_factorial_pred (by omega)).symm
    rw [hm, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
  rw [hfac, show vandermondeProd (fun _ : Fin 1 ↦ t) = 1 by rw [vandermondeProd_def]; simp,
    one_pow, mul_one]
  simp only [Fin.prod_univ_one]

/-- Matrix-ensemble expectation bridge for the squared characteristic polynomial at real `t` and
`1 ≤ n`. -/
theorem integral_prod_sub_sq_opeEigenMeasure_gue_eq_gaussianMatrixMeasure {n : ℕ} (hn : 1 ≤ n)
    (t : ℝ) :
    ((∫ x : Fin n → ℝ, (∏ b : Fin n, (t - x b) ^ 2)
        ∂(opeEigenMeasure Set.univ (gueWeight n) n) : ℝ) : ℂ) =
      ∫ g, ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        gaussianEnsemble 2 n g).det ^ 2 ∂(gaussianMatrixMeasure n) := by
  have hbr := integral_prod_det_gaussianEnsemble_two hn (fun _ : Fin 2 ↦ (t : ℂ))
  have hlhs :
      (∫ g, (∏ _j : Fin 2, ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          gaussianEnsemble 2 n g).det) ∂(gaussianMatrixMeasure n)) =
        ∫ g, ((t : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          gaussianEnsemble 2 n g).det ^ 2 ∂(gaussianMatrixMeasure n) :=
    integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only; rw [Fin.prod_univ_two, sq])
  have hrhs :
      (∫ x : Fin n → ℝ, (∏ _j : Fin 2, ∏ i : Fin n, ((t : ℂ) - (x i : ℂ)))
          ∂(opeEigenMeasure Set.univ (gueWeight n) n)) =
        ∫ x : Fin n → ℝ, ((∏ b : Fin n, (t - x b) ^ 2 : ℝ) : ℂ)
          ∂(opeEigenMeasure Set.univ (gueWeight n) n) :=
    integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
      dsimp only; rw [Fin.prod_univ_two, ← Finset.prod_mul_distrib]; push_cast
      exact Finset.prod_congr rfl fun b _ ↦ by ring)
  let P : MvPolynomial (Fin n) ℝ := ∏ b : Fin n, (MvPolynomial.C t - MvPolynomial.X b) ^ 2
  have hint : Integrable (fun x : Fin n → ℝ ↦ ∏ b : Fin n, (t - x b) ^ 2)
      (opeEigenMeasure Set.univ (gueWeight n) n) :=
    (integrable_eval_mvPolynomial_opeEigenMeasure MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg n x) (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hn))
      (N := n) P).congr (Filter.Eventually.of_forall fun x ↦ by simp [P])
  rw [← hlhs, hbr, hrhs]; exact (Complex.ofRealCLM.integral_comp_comm hint).symm

private lemma vandermondeProd_smul {n : ℕ} (R : ℝ) (u : Fin n → ℝ) :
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

/-- Variance rescaling relating the `(N - 1)`-eigenvalue integral under `gueWeight N` to
`gueWeight ((N - 1 : ℕ) : ℝ)` for `2 ≤ N`. -/
theorem opeEigenMeasure_gue_integral_rescaled {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    ∫ y : Fin (N - 1) → ℝ, (∏ b : Fin (N - 1), (t - y b) ^ 2)
        ∂(opeEigenMeasure Set.univ (gueWeight N) (N - 1)) =
      (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1) *
        ∫ u : Fin (N - 1) → ℝ,
          (∏ b : Fin (N - 1), (Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) * t - u b) ^ 2)
          ∂(opeEigenMeasure Set.univ (gueWeight ((N - 1 : ℕ) : ℝ)) (N - 1)) := by
  let n : ℕ := N - 1
  have hn : 1 ≤ n := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let R : ℝ := Real.sqrt ((n : ℝ) / (N : ℝ))
  have hRpos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR2 : R ^ 2 = (n : ℝ) / (N : ℝ) := Real.sq_sqrt (by positivity)
  have hRinv : R⁻¹ = Real.sqrt ((N : ℝ) / (n : ℝ)) := by
    dsimp only [R]; rw [Real.sqrt_div hnpos.le, inv_div, Real.sqrt_div hNpos.le]
  let f : (Fin n → ℝ) → ℝ := fun y ↦ opeWeight (gueWeight N) n y * ∏ b : Fin n, (t - y b) ^ 2
  have hsmul := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure (Fin n → ℝ)))
    f R (hR := hRpos.le)
  rw [Module.finrank_fin_fun ℝ, smul_eq_mul] at hsmul
  have hcomp : (fun u : Fin n → ℝ ↦ f (R • u)) = fun u : Fin n → ℝ ↦
      R ^ (n * (n - 1) + 2 * n) *
        (opeWeight (gueWeight n) n u * ∏ b : Fin n, (R⁻¹ * t - u b) ^ 2) := by
    ext u; dsimp only [f]
    rw [opeWeight_apply, opeWeight_apply, vandermondeProd_smul, mul_pow, ← pow_mul,
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self n))]
    have hw : (∏ j : Fin n, gueWeight N ((R • u) j)) = ∏ j : Fin n, gueWeight n (u j) :=
      Finset.prod_congr rfl fun j _ ↦ by
        simp only [gueWeight_apply, Pi.smul_apply, smul_eq_mul, mul_pow, hR2]
        congr 2; field_simp [hNpos.ne']
    have hpoly : (∏ b : Fin n, (t - (R • u) b) ^ 2) =
        R ^ (2 * n) * ∏ b : Fin n, (R⁻¹ * t - u b) ^ 2 := by
      have ht : ∀ b : Fin n, (t - (R • u) b) ^ 2 = R ^ 2 * (R⁻¹ * t - u b) ^ 2 := fun b ↦ by
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [show t - R * u b = R * (R⁻¹ * t - u b) by field_simp [hRpos.ne'], mul_pow]
      simp_rw [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_mul]
    rw [hw, hpoly, pow_add]; ring
  have hint_y : (∫ y : Fin n → ℝ, f y) = R ^ (n ^ 2 + 2 * n) *
      ∫ u : Fin n → ℝ, opeWeight (gueWeight n) n u * ∏ b : Fin n, (R⁻¹ * t - u b) ^ 2 := by
    have h1 : R ^ n * (∫ u : Fin n → ℝ, f (R • u)) = ∫ y : Fin n → ℝ, f y := by
      rw [hsmul, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hRpos.ne'), one_mul]
    rw [← h1, hcomp, integral_const_mul, ← mul_assoc, ← pow_add]; congr 2; zify [hn]; ring
  have hpart : opePartition Set.univ (gueWeight N) n =
      R ^ (n ^ 2) * opePartition Set.univ (gueWeight n) n := by
    rw [opePartition_gue hNpos n, opePartition_gue hnpos n]
    have hpowR : R ^ (n ^ 2) = ((n : ℝ) / (N : ℝ)) ^ ((n : ℝ) ^ 2 / 2) := by
      rw [← Real.rpow_natCast R (n ^ 2),
        show R = ((n : ℝ) / (N : ℝ)) ^ (1 / 2 : ℝ) from Real.sqrt_eq_rpow _,
        ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hpowR, Real.div_rpow hnpos.le hNpos.le]; field_simp [hNpos.ne', hnpos.ne']
  rw [integral_opeEigenMeasure MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue hNpos) n,
    integral_opeEigenMeasure MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg n x)
      (isMonicOrthogonalOn_gue hnpos) n]
  simp only [Set.pi_univ, Measure.restrict_univ, smul_eq_mul]
  rw [show Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) = R⁻¹ from hRinv.symm]
  change (opePartition Set.univ (gueWeight N) n)⁻¹ * (∫ y : Fin n → ℝ, f y) =
    ((n : ℝ) / (N : ℝ)) ^ n * ((opePartition Set.univ (gueWeight n) n)⁻¹ *
      ∫ u : Fin n → ℝ, opeWeight (gueWeight n) n u * ∏ b : Fin n, (R⁻¹ * t - u b) ^ 2)
  rw [hint_y, hpart, pow_add, ← hR2, ← pow_mul, mul_comm 2 n]
  field_simp [(opePartition_pos (isMonicOrthogonalOn_gue hnpos) n).ne',
    pow_ne_zero (n ^ 2) hRpos.ne']

/-- Combined matrix-expectation identity for `opeCorrelationFun Set.univ (gueWeight N) N 1` when
`2 ≤ N`. -/
theorem opeCorrelationFun_one_gue_eq_gaussianMatrixMeasure {N : ℕ} (hN : 2 ≤ N) (t : ℝ) :
    ((opeCorrelationFun Set.univ (gueWeight N) N 1 (by omega) (fun _ ↦ t) : ℝ) : ℂ) =
      (((N : ℝ) *
          (opePartition Set.univ (gueWeight N) (N - 1) / opePartition Set.univ (gueWeight N) N) *
          gueWeight N t * (((N - 1 : ℕ) : ℝ) / (N : ℝ)) ^ (N - 1) : ℝ) : ℂ) *
        ∫ g, (((Real.sqrt ((N : ℝ) / ((N - 1 : ℕ) : ℝ)) * t : ℝ) : ℂ) •
            (1 : Matrix (Fin (N - 1)) (Fin (N - 1)) ℂ) -
          gaussianEnsemble 2 (N - 1) g).det ^ 2 ∂(gaussianMatrixMeasure (N - 1)) := by
  rw [opeCorrelationFun_one_gue (by omega) t, opeEigenMeasure_gue_integral_rescaled hN t,
    ← mul_assoc _ _
      (∫ u, _ ∂(opeEigenMeasure Set.univ (gueWeight ((N - 1 : ℕ) : ℝ)) (N - 1))),
    Complex.ofReal_mul, integral_prod_sub_sq_opeEigenMeasure_gue_eq_gaussianMatrixMeasure
      (n := N - 1) (by omega)]

end CorrelationSecondMoment

/-! ### Eq. (B.6): Two-row Specht module dimension formula -/

section TwoRowSpecht

private lemma finrank_spechtModule_partition_div_factorial_le_two {m : ℕ} (μ : m.Partition)
    (hcol : μ.parts.card ≤ 2) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) / (m.factorial : ℚ) =
      (((YoungDiagram.ofPartition μ).rowLen 0 : ℚ) -
          ((YoungDiagram.ofPartition μ).rowLen 1 : ℚ) + 1) /
        ((((YoungDiagram.ofPartition μ).rowLen 0 + 1).factorial : ℚ) *
          (((YoungDiagram.ofPartition μ).rowLen 1).factorial : ℚ)) := by
  have hdim := Nat.Partition.cast_finrank_spechtModule_eq_factorial_mul_prod_div μ hcol
  have hnum : (∏ j ∈ Finset.range 2, ∏ k ∈ Finset.Ico (j + 1) 2,
      (((YoungDiagram.ofPartition μ).rowLen j : ℚ) -
        ((YoungDiagram.ofPartition μ).rowLen k : ℚ) - (j : ℚ) + (k : ℚ))) =
      ((YoungDiagram.ofPartition μ).rowLen 0 : ℚ) -
        ((YoungDiagram.ofPartition μ).rowLen 1 : ℚ) + 1 := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]
    simp only [Finset.Ico_self, Finset.prod_empty, mul_one, zero_add]
    rw [show Finset.Ico 1 2 = {1} by decide, Finset.prod_singleton]; norm_num
  have hden : (∏ j ∈ Finset.range 2,
      (((YoungDiagram.ofPartition μ).rowLen j + 2 - 1 - j).factorial : ℚ)) =
      (((YoungDiagram.ofPartition μ).rowLen 0 + 1).factorial : ℚ) *
        (((YoungDiagram.ofPartition μ).rowLen 1).factorial : ℚ) := by
    rw [Finset.prod_range_succ, Finset.prod_range_one]; simp
  rw [hdim, hnum, hden, mul_div_assoc, mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

/-- **Eq. (B.6)** for any Young diagram `ν` with at most two rows:
`dim V_ν / |ν|! = (ν₀ - ν₁ + 1) / ((ν₀ + 1)! * ν₁!)`. -/
theorem finrank_spechtModule_shapePartition_div_factorial {ν : YoungDiagram}
    (hν : ν.colLen 0 ≤ 2) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition ν)) : ℚ) /
        (ν.card.factorial : ℚ) =
      ((ν.rowLen 0 : ℚ) - (ν.rowLen 1 : ℚ) + 1) /
        (((ν.rowLen 0 + 1).factorial : ℚ) * ((ν.rowLen 1).factorial : ℚ)) := by
  have hcol : (TauCeti.shapePartition ν).parts.card ≤ 2 := by
    rw [← YoungDiagram.colLen_zero_ofPartition (TauCeti.shapePartition ν),
      TauCeti.ofPartition_shapePartition]; exact hν
  simpa only [TauCeti.ofPartition_shapePartition] using
    finrank_spechtModule_partition_div_factorial_le_two (TauCeti.shapePartition ν) hcol

/-- **Eq. (B.6)** for a two-row integer partition `μ` with nonzero parts
matching `{ν₁, ν₂}` (`ν₂ ≤ ν₁`). -/
theorem finrank_spechtModule_two_row_div_factorial {ν₁ ν₂ : ℕ} (hν : ν₂ ≤ ν₁)
    (μ : (ν₁ + ν₂).Partition) (hμ : μ.parts = ({ν₁, ν₂} : Multiset ℕ).filter (· ≠ 0)) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℚ) / ((ν₁ + ν₂).factorial : ℚ) =
      ((ν₁ : ℚ) - (ν₂ : ℚ) + 1) / (((ν₁ + 1).factorial : ℚ) * ((ν₂).factorial : ℚ)) := by
  have hcol : μ.parts.card ≤ 2 := by
    rw [hμ]; exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans (by simp)
  have hpart : μ.parts = (if ν₁ = 0 then 0 else {ν₁}) + (if ν₂ = 0 then 0 else {ν₂}) := by
    rw [hμ, Multiset.insert_eq_cons, Multiset.filter_cons, Multiset.filter_singleton]
    by_cases h1 : ν₁ = 0 <;> by_cases h2 : ν₂ = 0 <;> simp [h1, h2]
  have hsort : μ.parts.sort (· ≥ ·) =
      if ν₁ = 0 then [] else if ν₂ = 0 then [ν₁] else [ν₁, ν₂] := by
    split_ifs with h1 h2
    · simp [hpart, h1, (by omega : ν₂ = 0)]
    · simp [hpart, h1, h2]
    · have hp : μ.parts = {ν₁, ν₂} := by
        rw [hpart, ite_eq_right (c := ν₁ = 0) h1, ite_eq_right (c := ν₂ = 0) h2]; rfl
      have hperm : (μ.parts.sort (· ≥ ·)).Perm [ν₁, ν₂] := by
        rw [← Multiset.coe_eq_coe, Multiset.sort_eq, hp]; rfl
      have hsorted := μ.parts.pairwise_sort (fun a b : ℕ ↦ a ≥ b)
      rcases List.length_eq_two.mp hperm.length_eq with ⟨x, y, hxy⟩
      rw [hxy] at hperm hsorted
      have hmem := (List.pairwise_cons.mp hsorted).1 y (by simp)
      rcases List.perm_pair.mp hperm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hxy
      · obtain rfl : ν₁ = ν₂ := by omega
        exact hxy
  have hr0 : (YoungDiagram.ofPartition μ).rowLen 0 = ν₁ := by
    rw [YoungDiagram.rowLen_ofPartition, hsort]; split_ifs <;> simp [*]
  have hr1 : (YoungDiagram.ofPartition μ).rowLen 1 = ν₂ := by
    rw [YoungDiagram.rowLen_ofPartition, hsort]; split_ifs <;> simp [*]; omega
  have h := finrank_spechtModule_partition_div_factorial_le_two μ hcol
  rwa [hr0, hr1] at h

end TwoRowSpecht

/-! ### Eqs. (B.1)–(B.5), (B.7)–(B.8), and low-degree finite-$N$ coefficients -/

section ExactFiniteN

private def twoRowDiagram (a b : ℕ) (hba : b ≤ a) : YoungDiagram :=
  YoungDiagram.ofRowLens [a, b] (List.sortedGE_cons.mpr
    ⟨by simp [hba], List.sortedGE_cons.mpr ⟨by simp, List.sortedGE_nil⟩⟩)

private lemma mem_twoRowDiagram_iff {a b : ℕ} (hba : b ≤ a) (c : ℕ × ℕ) :
    c ∈ twoRowDiagram a b hba ↔ (c.1 = 0 ∧ c.2 < a) ∨ (c.1 = 1 ∧ c.2 < b) := by
  rw [twoRowDiagram, YoungDiagram.mem_ofRowLens]
  constructor
  · rintro ⟨hc1, hc2⟩
    have hc1' : c.1 < 2 := by simpa using hc1
    obtain h0 | h1 : c.1 = 0 ∨ c.1 = 1 := by omega
    · exact Or.inl ⟨h0, by simpa [h0] using hc2⟩
    · exact Or.inr ⟨h1, by simpa [h1] using hc2⟩
  · rintro (⟨h0, ha⟩ | ⟨h1, hb⟩) <;> refine ⟨by simp [*], by simp [*]⟩

private lemma rowLen_twoRowDiagram_zero {a b : ℕ} (hba : b ≤ a) :
    (twoRowDiagram a b hba).rowLen 0 = a := by
  simpa [twoRowDiagram] using YoungDiagram.rowLen_ofRowLens (w := [a, b]) (hw := _) ⟨0, by simp⟩

private lemma rowLen_twoRowDiagram_one {a b : ℕ} (hba : b ≤ a) :
    (twoRowDiagram a b hba).rowLen 1 = b := by
  simpa [twoRowDiagram] using YoungDiagram.rowLen_ofRowLens (w := [a, b]) (hw := _) ⟨1, by simp⟩

private lemma colLen_twoRowDiagram_le {a b : ℕ} (hba : b ≤ a) :
    (twoRowDiagram a b hba).colLen 0 ≤ 2 := by
  by_contra hgt
  have hmem := YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
  rw [mem_twoRowDiagram_iff] at hmem; omega

private lemma card_twoRowDiagram {a b : ℕ} (hba : b ≤ a) :
    (twoRowDiagram a b hba).card = a + b := by
  rw [YoungDiagram.card_eq_sum_range_rowLen _ (colLen_twoRowDiagram_le hba),
    Finset.sum_range_succ, Finset.sum_range_one, rowLen_twoRowDiagram_zero,
    rowLen_twoRowDiagram_one]

private lemma twoRowDiagram_rowLen_eq {ν : YoungDiagram} (hν : ν.colLen 0 ≤ 2) :
    twoRowDiagram (ν.rowLen 0) (ν.rowLen 1) (ν.rowLen_anti 0 1 (by omega)) = ν := by
  apply YoungDiagram.ext; ext ⟨r, c⟩
  change (r, c) ∈ twoRowDiagram (ν.rowLen 0) (ν.rowLen 1) _ ↔ (r, c) ∈ ν
  rw [mem_twoRowDiagram_iff]
  rcases r with _ | _ | r
  · simp [YoungDiagram.mem_iff_lt_rowLen]
  · simp [YoungDiagram.mem_iff_lt_rowLen]
  · have hzero : ν.rowLen (r + 2) = 0 :=
      YoungDiagram.rowLen_eq_zero_of_colLen_le (hν.trans (by omega))
    simp [YoungDiagram.mem_iff_lt_rowLen, hzero]

private lemma mem_rectangle_two_subdiagrams_iff {N : ℕ} {ν : YoungDiagram} :
    ν ∈ (YoungDiagram.rectangle 2 N).subdiagrams ↔ ν.colLen 0 ≤ 2 ∧ ν.rowLen 0 ≤ N := by
  rw [YoungDiagram.mem_subdiagrams]
  constructor
  · intro hle; refine ⟨?_, ?_⟩ <;> by_contra hgt
    · simpa using hle (YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt))
    · simpa using hle (YoungDiagram.mem_iff_lt_rowLen.mpr (Nat.lt_of_not_ge hgt))
  · rintro ⟨hc, hr⟩ ⟨r, c⟩ hmem
    rw [YoungDiagram.mem_rectangle_iff]
    exact ⟨(YoungDiagram.lt_colLen_zero_of_mem hmem).trans_le hc,
      (YoungDiagram.mem_iff_lt_rowLen.mp hmem).trans_le
        ((ν.rowLen_anti 0 r (Nat.zero_le r)).trans hr)⟩

private lemma rectContentProd_mul_hermiteTransDet_two_of_odd {N : ℕ} {ν : YoungDiagram}
    (hodd : Odd (ν.rowLen 0 + ν.rowLen 1)) :
    (rectContentProd N 2 : ℚ) *
        MvPolynomial.hermiteTransDet (YoungDiagram.rectangle 2 N) ν 2 = 0 := by
  rw [← rectHermiteBoxDet_eq_hermiteTransDet N 1 ν,
    rectHermiteBoxDet_eq_zero_of_odd_sum (by simpa [Fin.sum_univ_two] using hodd), mul_zero]

/-- **Eqs. (B.2)–(B.3)**: two-row rectangular content-times-determinant
product at even `N = 2 * m` for any `ν ∈ (YoungDiagram.rectangle 2 (2 * m)).subdiagrams`. -/
theorem rectContentProd_mul_hermiteTransDet_two_even {m : ℕ} {ν : YoungDiagram}
    (hν : ν ∈ (YoungDiagram.rectangle 2 (2 * m)).subdiagrams) :
    (rectContentProd (2 * m) 2 : ℚ) *
        MvPolynomial.hermiteTransDet (YoungDiagram.rectangle 2 (2 * m)) ν 2 =
      if Even (ν.rowLen 0) ∧ Even (ν.rowLen 1) then
        ((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) /
          (((m - ν.rowLen 0 / 2)! : ℚ) * ((m - ν.rowLen 1 / 2)! : ℚ))
      else if Odd (ν.rowLen 0) ∧ Odd (ν.rowLen 1) then
        -(((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) /
          (((m - (ν.rowLen 0 + 1) / 2)! : ℚ) * ((m - (ν.rowLen 1 - 1) / 2)! : ℚ)))
      else 0 := by
  have h0m : ν.rowLen 0 ≤ 2 * m := (mem_rectangle_two_subdiagrams_iff.mp hν).2
  have h1m : ν.rowLen 1 ≤ 2 * m := (ν.rowLen_anti 0 1 (by omega)).trans h0m
  rcases Nat.even_or_odd (ν.rowLen 0) with h0e | h0o <;>
    rcases Nat.even_or_odd (ν.rowLen 1) with h1e | h1o
  · rw [ite_eq_left ⟨h0e, h1e⟩, ← rectHermiteBoxDet_eq_hermiteTransDet (2 * m) 1 ν]
    exact rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_even m h0e h1e h0m h1m
  · simp only [Nat.not_even_iff_odd.mpr h1o, Nat.not_odd_iff_even.mpr h0e, and_false, false_and,
      ite_false]
    exact rectContentProd_mul_hermiteTransDet_two_of_odd (h0e.add_odd h1o)
  · simp only [Nat.not_even_iff_odd.mpr h0o, Nat.not_odd_iff_even.mpr h1e, false_and, and_false,
      ite_false]
    exact rectContentProd_mul_hermiteTransDet_two_of_odd (h0o.add_even h1e)
  · rw [ite_eq_right fun h ↦ absurd h.1 (Nat.not_even_iff_odd.mpr h0o), ite_eq_left ⟨h0o, h1o⟩,
      ← rectHermiteBoxDet_eq_hermiteTransDet (2 * m) 1 ν]
    exact rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_odd m h0o h1o h0m h1m

/-- **Eqs. (B.4)–(B.5)**: two-row rectangular content-times-determinant
product at odd `N = 2 * m + 1` for any `ν ∈ (YoungDiagram.rectangle 2 (2 * m + 1)).subdiagrams`. -/
theorem rectContentProd_mul_hermiteTransDet_two_odd {m : ℕ} {ν : YoungDiagram}
    (hν : ν ∈ (YoungDiagram.rectangle 2 (2 * m + 1)).subdiagrams) :
    (rectContentProd (2 * m + 1) 2 : ℚ) *
        MvPolynomial.hermiteTransDet (YoungDiagram.rectangle 2 (2 * m + 1)) ν 2 =
      if Even (ν.rowLen 0) ∧ Even (ν.rowLen 1) then
        -(((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) /
          (((m - ν.rowLen 0 / 2)! : ℚ) * ((m + 1 - ν.rowLen 1 / 2)! : ℚ)))
      else if Odd (ν.rowLen 0) ∧ Odd (ν.rowLen 1) then
        ((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) /
          (((m - (ν.rowLen 0 - 1) / 2)! : ℚ) * ((m - (ν.rowLen 1 - 1) / 2)! : ℚ))
      else 0 := by
  have h0m : ν.rowLen 0 ≤ 2 * m + 1 := (mem_rectangle_two_subdiagrams_iff.mp hν).2
  have h1m : ν.rowLen 1 ≤ 2 * m + 1 := (ν.rowLen_anti 0 1 (by omega)).trans h0m
  rcases Nat.even_or_odd (ν.rowLen 0) with h0e | h0o <;>
    rcases Nat.even_or_odd (ν.rowLen 1) with h1e | h1o
  · rw [ite_eq_left ⟨h0e, h1e⟩, ← rectHermiteBoxDet_eq_hermiteTransDet (2 * m + 1) 1 ν]
    exact rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_even m h0e h1e h0m h1m
  · simp only [Nat.not_even_iff_odd.mpr h1o, Nat.not_odd_iff_even.mpr h0e, and_false, false_and,
      ite_false]
    exact rectContentProd_mul_hermiteTransDet_two_of_odd (h0e.add_odd h1o)
  · simp only [Nat.not_even_iff_odd.mpr h0o, Nat.not_odd_iff_even.mpr h1e, false_and, and_false,
      ite_false]
    exact rectContentProd_mul_hermiteTransDet_two_of_odd (h0o.add_even h1e)
  · rw [ite_eq_right fun h ↦ absurd h.1 (Nat.not_even_iff_odd.mpr h0o), ite_eq_left ⟨h0o, h1o⟩,
      ← rectHermiteBoxDet_eq_hermiteTransDet (2 * m + 1) 1 ν]
    exact rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_odd m h0o h1o h0m h1m

/-- Inner normalized bracket at index `k` for the even-$N$ ($N = 2m$) second-moment expansion in
eq. (B.7), guarded against factorial underflow via `k ≤ m + j`. -/
def secondMomentEvenTerm (m k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range ((k + 1) / 2),
    if k ≤ m + j then
      (((2 * (k : ℚ) + 1 - 4 * (j : ℚ)) / (((2 * k + 1 - 2 * j)! : ℚ) * ((2 * j)! : ℚ))) -
        ((2 * (k : ℚ) - 1 - 4 * (j : ℚ)) / (((2 * k - 2 * j)! : ℚ) * ((2 * j + 1)! : ℚ)))) *
        (((m ! : ℚ) ^ 2) / (((m + j - k)! : ℚ) * ((m - j)! : ℚ)))
    else 0) +
  if Even k then
    ((k ! : ℚ) * ((k + 1)! : ℚ))⁻¹ * (((m ! : ℚ) ^ 2) / (((m - k / 2)! : ℚ) ^ 2))
  else 0

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentEvenTerm`. -/
theorem secondMomentEvenTerm_def (m k : ℕ) :
    secondMomentEvenTerm m k =
      (∑ j ∈ Finset.range ((k + 1) / 2),
        if k ≤ m + j then
          (((2 * (k : ℚ) + 1 - 4 * (j : ℚ)) / (((2 * k + 1 - 2 * j)! : ℚ) * ((2 * j)! : ℚ))) -
            ((2 * (k : ℚ) - 1 - 4 * (j : ℚ)) /
              (((2 * k - 2 * j)! : ℚ) * ((2 * j + 1)! : ℚ)))) *
            (((m ! : ℚ) ^ 2) / (((m + j - k)! : ℚ) * ((m - j)! : ℚ)))
        else 0) +
      if Even k then
        ((k ! : ℚ) * ((k + 1)! : ℚ))⁻¹ * (((m ! : ℚ) ^ 2) / (((m - k / 2)! : ℚ) ^ 2))
      else 0 := by rfl

/-- Inner normalized bracket at index `k` for the odd-$N$ ($N = 2m + 1$) second-moment expansion
in eq. (B.8), with repaired diagonal indicator `Odd k` and range guards `k ≤ m + 1 + j`,
`k ≤ m`. -/
def secondMomentOddTerm (m k : ℕ) : ℚ :=
  (∑ j ∈ Finset.range (k / 2),
    if k ≤ m + 1 + j then
      (-((2 * (k : ℚ) - 1 - 4 * (j : ℚ)) / (((2 * k - 2 * j)! : ℚ) * ((2 * j + 1)! : ℚ))) +
        ((2 * (k : ℚ) - 3 - 4 * (j : ℚ)) /
          (((2 * k - 2 * j - 1)! : ℚ) * ((2 * j + 2)! : ℚ)))) *
        (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m + 1 + j - k)! : ℚ) * ((m - j)! : ℚ)))
    else 0) +
  (if k ≤ m then ((2 * k)! : ℚ)⁻¹ * ((m ! : ℚ) / ((m - k)! : ℚ)) else 0) -
  if Odd k then
    ((k ! : ℚ) * ((k + 1)! : ℚ))⁻¹ *
      (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m - (k - 1) / 2)! : ℚ) ^ 2))
  else 0

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentOddTerm`. -/
theorem secondMomentOddTerm_def (m k : ℕ) :
    secondMomentOddTerm m k =
      (∑ j ∈ Finset.range (k / 2),
        if k ≤ m + 1 + j then
          (-((2 * (k : ℚ) - 1 - 4 * (j : ℚ)) / (((2 * k - 2 * j)! : ℚ) * ((2 * j + 1)! : ℚ))) +
            ((2 * (k : ℚ) - 3 - 4 * (j : ℚ)) /
              (((2 * k - 2 * j - 1)! : ℚ) * ((2 * j + 2)! : ℚ)))) *
            (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m + 1 + j - k)! : ℚ) * ((m - j)! : ℚ)))
        else 0) +
      (if k ≤ m then ((2 * k)! : ℚ)⁻¹ * ((m ! : ℚ) / ((m - k)! : ℚ)) else 0) -
      if Odd k then
        ((k ! : ℚ) * ((k + 1)! : ℚ))⁻¹ *
          (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m - (k - 1) / 2)! : ℚ) ^ 2))
      else 0 := by rfl

/-- Normalized coefficient of $t^{2k}$ in $\mathbb{E}_{2m}^{(H)}[\det(t - M)^2] /
((-1/(4m))^{2m} C_{((2m)^2)}(2) D_e(2m))$. -/
def secondMomentEvenNormCoeff (m k : ℕ) : ℚ :=
  (-2 * ((2 * m : ℕ) : ℚ)) ^ k * secondMomentEvenTerm m k

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentEvenNormCoeff`. -/
theorem secondMomentEvenNormCoeff_def (m k : ℕ) :
    secondMomentEvenNormCoeff m k =
      (-2 * ((2 * m : ℕ) : ℚ)) ^ k * secondMomentEvenTerm m k := by rfl

/-- Normalized coefficient of $t^{2k}$ in $\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^2] /
((-1/(2(2m+1)))^{2m+1} C_{((2m+1)^2)}(2) D_o(2m+1))$. -/
def secondMomentOddNormCoeff (m k : ℕ) : ℚ :=
  (-2 * ((2 * m + 1 : ℕ) : ℚ)) ^ k * secondMomentOddTerm m k

/-- Definitional expansion of `Papers.arxiv_2106_11743.secondMomentOddNormCoeff`. -/
theorem secondMomentOddNormCoeff_def (m k : ℕ) :
    secondMomentOddNormCoeff m k =
      (-2 * ((2 * m + 1 : ℕ) : ℚ)) ^ k * secondMomentOddTerm m k := by rfl

private lemma sum_pair_parity_fiber {N k p : ℕ} (hp : p < 2) (hkN : k ≤ N) (G : ℕ → ℕ → ℚ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      if b ≤ a ∧ a + b = 2 * k then if b % 2 = p then G a b else 0 else 0) =
      ∑ j ∈ Finset.range ((k + 2 - p) / 2),
        if 2 * k - (2 * j + p) ≤ N then G (2 * k - (2 * j + p)) (2 * j + p) else 0 := by
  have hsplit_b : ∀ a ∈ Finset.range (N + 1),
      (∑ b ∈ Finset.range (N + 1),
        if b ≤ a ∧ a + b = 2 * k then if b % 2 = p then G a b else 0 else 0) =
        ∑ j ∈ Finset.range ((k + 2 - p) / 2),
          if 2 * j + p ≤ a ∧ a + (2 * j + p) = 2 * k then G a (2 * j + p) else 0 := by
    intro a _; symm
    refine Finset.sum_of_injOn (fun j ↦ 2 * j + p) (fun _ _ _ _ h ↦ by dsimp only at h; omega)
      (fun j hj ↦ Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hj; dsimp only; omega))) ?_ ?_
    · intro b _ hnot; by_cases hcond : b ≤ a ∧ a + b = 2 * k
      · rw [ite_eq_left hcond]; by_cases hbp : b % 2 = p
        · exact absurd ⟨b / 2, Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega)),
            by dsimp only; omega⟩ hnot
        · exact ite_eq_right hbp
      · exact ite_eq_right hcond
    · intro j _; by_cases hc : 2 * j + p ≤ a ∧ a + (2 * j + p) = 2 * k <;>
        simp [hc, (by omega : (2 * j + p) % 2 = p)]
  rw [Finset.sum_congr rfl hsplit_b, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_; have hj_lt := Finset.mem_range.mp hj
  by_cases haN : 2 * k - (2 * j + p) ≤ N
  · rw [ite_eq_left haN, Finset.sum_eq_single (2 * k - (2 * j + p))]
    · rw [ite_eq_left ⟨by omega, by omega⟩]
    · exact fun a _ ha_ne ↦ ite_eq_right fun h ↦ absurd (by omega) ha_ne
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le haN)) hnot
  · rw [ite_eq_right haN]; exact Finset.sum_eq_zero fun a ha ↦ ite_eq_right fun h ↦
      absurd (by have := Finset.mem_range.mp ha; omega : 2 * k - (2 * j + p) ≤ N) haN

private lemma sum_pair_even_odd_fiber {N k : ℕ} (hkN : k ≤ N) (G : ℕ → ℕ → ℚ) :
    (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      if b ≤ a ∧ a + b = 2 * k then G a b else 0) =
      (∑ j ∈ Finset.range (k / 2 + 1),
        if 2 * (k - j) ≤ N then G (2 * (k - j)) (2 * j) else 0) +
      ∑ j ∈ Finset.range ((k + 1) / 2),
        if 2 * (k - j) - 1 ≤ N then G (2 * (k - j) - 1) (2 * j + 1) else 0 := by
  have he := sum_pair_parity_fiber (N := N) (k := k) (p := 0) (by omega) hkN G
  have ho := sum_pair_parity_fiber (N := N) (k := k) (p := 1) (by omega) hkN G
  rw [show (k + 2 - 0) / 2 = k / 2 + 1 by omega] at he
  rw [show (k + 2 - 1) / 2 = (k + 1) / 2 by omega] at ho
  have he' := he.trans (Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj
    rw [show 2 * j + 0 = 2 * j by rfl, show 2 * k - 2 * j = 2 * (k - j) by omega])
  have ho' := ho.trans (Finset.sum_congr rfl fun j hj ↦ by
    have := Finset.mem_range.mp hj; rw [show 2 * k - (2 * j + 1) = 2 * (k - j) - 1 by omega])
  rw [← he', ← ho', ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ ↦ ?_
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb <;> split_ifs <;> simp_all

private def twoRowWeight (N a b : ℕ) : ℚ :=
  if b ≤ a ∧ a ≤ N then
    ((a : ℚ) - (b : ℚ) + 1) / (((a + 1)! : ℚ) * (b ! : ℚ)) *
      (rectContentProd N 2 * rectHermiteBoxDet N 1 ![a, b])
  else 0

private lemma integral_det_sq_eq_fiber_sum (N : ℕ) (hN : 1 ≤ N) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin N) (Fin N) ℂ) -
        gaussianEnsemble 2 N g).det) ^ 2 ∂(gaussianMatrixMeasure N) =
      (-(1 / (2 * (N : ℂ)))) ^ N *
        ∑ k ∈ Finset.range (N + 1),
          (-2 * (N : ℂ)) ^ k *
            ((((∑ j ∈ Finset.range (k / 2 + 1),
                  if 2 * (k - j) ≤ N then twoRowWeight N (2 * (k - j)) (2 * j) else 0) +
                ∑ j ∈ Finset.range ((k + 1) / 2),
                  if 2 * (k - j) - 1 ≤ N then
                    twoRowWeight N (2 * (k - j) - 1) (2 * j + 1) else 0 : ℚ)) : ℂ) *
            t ^ (2 * k) := by
  rw [integral_det_pow_two_mul_gaussianEnsemble_two_eq_sum hN 1 t]; simp only [mul_one]
  have hrew : ((rectContentProd N 2 : ℂ) * ∑ ν ∈ (YoungDiagram.rectangle 2 N).subdiagrams,
      (-(1 / (2 * (N : ℂ)))) ^ ((2 * N - ν.card) / 2) *
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition ν)) : ℂ) /
          (ν.card.factorial : ℂ)) *
        (rectHermiteBoxDet N 1 (fun k ↦ ν.rowLen k) : ℂ) * t ^ ν.card) =
      ∑ ν ∈ (YoungDiagram.rectangle 2 N).subdiagrams,
        (-(1 / (2 * (N : ℂ)))) ^ ((2 * N - ν.card) / 2) *
          (if Even ν.card then (twoRowWeight N (ν.rowLen 0) (ν.rowLen 1) : ℂ) else 0) *
          t ^ ν.card := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ν hν ↦ ?_
    have hle := mem_rectangle_two_subdiagrams_iff.mp hν
    have hba : ν.rowLen 1 ≤ ν.rowLen 0 := ν.rowLen_anti 0 1 (by omega)
    have hrow : (fun k : Fin 2 ↦ ν.rowLen k) = ![ν.rowLen 0, ν.rowLen 1] := by
      ext k; fin_cases k <;> rfl
    by_cases hev : Even ν.card
    · rw [ite_eq_left hev]
      have hspC : ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) =
          ((((ν.rowLen 0 : ℚ) - (ν.rowLen 1 : ℚ) + 1) /
            (((ν.rowLen 0 + 1)! : ℚ) * ((ν.rowLen 1)! : ℚ)) : ℚ) : ℂ) := by
        simpa using congrArg (Rat.cast (K := ℂ))
          (finrank_spechtModule_shapePartition_div_factorial hle.1)
      dsimp only [twoRowWeight]
      rw [ite_eq_left (c := ν.rowLen 1 ≤ ν.rowLen 0 ∧ ν.rowLen 0 ≤ N) ⟨hba, hle.2⟩, hrow, hspC]
      push_cast; ring
    · have hcard_eq : ν.card = ν.rowLen 0 + ν.rowLen 1 := by
        have := card_twoRowDiagram hba; rwa [twoRowDiagram_rowLen_eq hle.1] at this
      have hodd_sum : Odd (∑ k : Fin 2, ν.rowLen k) := by
        rw [Fin.sum_univ_two]; simp only [Fin.val_zero, Fin.val_one, ← hcard_eq]
        exact Nat.not_even_iff_odd.mp hev
      rw [ite_eq_right hev, rectHermiteBoxDet_eq_zero_of_odd_sum hodd_sum]; simp
  let S : Finset (ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).filter fun p ↦ p.2 ≤ p.1
  have hbij : (∑ ν ∈ (YoungDiagram.rectangle 2 N).subdiagrams,
      (-(1 / (2 * (N : ℂ)))) ^ ((2 * N - ν.card) / 2) *
        (if Even ν.card then (twoRowWeight N (ν.rowLen 0) (ν.rowLen 1) : ℂ) else 0) *
        t ^ ν.card) =
      ∑ p ∈ S, (-(1 / (2 * (N : ℂ)))) ^ ((2 * N - (p.1 + p.2)) / 2) *
        (if Even (p.1 + p.2) then (twoRowWeight N p.1 p.2 : ℂ) else 0) * t ^ (p.1 + p.2) := by
    refine (Finset.sum_bij (fun p hp ↦ twoRowDiagram p.1 p.2 (Finset.mem_filter.mp hp).2)
      ?_ ?_ ?_ ?_).symm
    · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hp12, hba⟩
      rw [mem_rectangle_two_subdiagrams_iff, rowLen_twoRowDiagram_zero]
      exact ⟨colLen_twoRowDiagram_le hba,
        Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp12).1)⟩
    · exact fun p _ q _ hEq ↦ Prod.ext
        (by simpa [rowLen_twoRowDiagram_zero] using congrArg (·.rowLen 0) hEq)
        (by simpa [rowLen_twoRowDiagram_one] using congrArg (·.rowLen 1) hEq)
    · intro ν hν; have hle := mem_rectangle_two_subdiagrams_iff.mp hν
      exact ⟨(ν.rowLen 0, ν.rowLen 1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle.2),
         Finset.mem_range.mpr (Nat.lt_succ_of_le ((ν.rowLen_anti 0 1 (by omega)).trans hle.2))⟩,
        ν.rowLen_anti 0 1 (by omega)⟩, twoRowDiagram_rowLen_eq hle.1⟩
    · intro p hp; rw [card_twoRowDiagram (Finset.mem_filter.mp hp).2,
        rowLen_twoRowDiagram_zero, rowLen_twoRowDiagram_one]
  have hS : (∑ p ∈ S, (-(1 / (2 * (N : ℂ)))) ^ ((2 * N - (p.1 + p.2)) / 2) *
        (if Even (p.1 + p.2) then (twoRowWeight N p.1 p.2 : ℂ) else 0) * t ^ (p.1 + p.2)) =
      ∑ p ∈ Finset.range (N + 1) ×ˢ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
        if p.2 ≤ p.1 ∧ p.1 + p.2 = 2 * k then
          (-(1 / (2 * (N : ℂ)))) ^ (N - k) * (twoRowWeight N p.1 p.2 : ℂ) * t ^ (2 * k)
        else 0 := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun p hp ↦ ?_
    have haN : p.1 ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hp).1)
    by_cases hba : p.2 ≤ p.1
    · by_cases hev : Even (p.1 + p.2)
      · rcases hev with ⟨k, hk⟩
        rw [ite_eq_left hba, ite_eq_left ⟨k, hk⟩]; symm; rw [Finset.sum_eq_single k]
        · rw [ite_eq_left ⟨hba, by omega⟩, show p.1 + p.2 = 2 * k by omega,
            show (2 * N - 2 * k) / 2 = N - k by omega]
        · exact fun k' _ hk' ↦ ite_eq_right fun h ↦ absurd (by omega : k' = k) hk'
        · exact fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot
      · simp only [ite_eq_left hba, ite_eq_right hev, mul_zero, zero_mul]; symm
        exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ absurd ⟨k, by omega⟩ hev
    · rw [ite_eq_right hba]; symm
      exact Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ absurd h.1 hba
  rw [hrew, hbij, hS, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2N : (-(1 / (2 * (N : ℂ)))) ^ (N - k) =
      (-(1 / (2 * (N : ℂ)))) ^ N * (-2 * (N : ℂ)) ^ k := by
    rw [show (-(1 / (2 * (N : ℂ)))) ^ N = (-(1 / (2 * (N : ℂ)))) ^ ((N - k) + k) by congr 1; omega,
      pow_add, mul_assoc, ← mul_pow,
      show (-(1 / (2 * (N : ℂ)))) * (-2 * (N : ℂ)) = 1 by field_simp [hN0], one_pow, mul_one]
  rw [Finset.sum_product, ← sum_pair_even_odd_fiber hkN (twoRowWeight N)]
  have hsum_push : (∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
      if b ≤ a ∧ a + b = 2 * k then
        (-(1 / (2 * (N : ℂ)))) ^ (N - k) * (twoRowWeight N a b : ℂ) * t ^ (2 * k) else 0) =
      (-(1 / (2 * (N : ℂ)))) ^ (N - k) * ((∑ a ∈ Finset.range (N + 1), ∑ b ∈ Finset.range (N + 1),
        if b ≤ a ∧ a + b = 2 * k then twoRowWeight N a b else 0 : ℚ) : ℂ) * t ^ (2 * k) := by
    symm; push_cast; rw [mul_right_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
  rw [hsum_push, h2N]; ring

private lemma rcp_even_ee {m a b : ℕ} (ha : 2 * a ≤ 2 * m) (hb : 2 * b ≤ 2 * m) :
    rectContentProd (2 * m) 2 * rectHermiteBoxDet (2 * m) 1 ![2 * a, 2 * b] =
      ((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) / (((m - a)! : ℚ) * ((m - b)! : ℚ)) := by
  simpa [show (2 * a) / 2 = a by omega, show (2 * b) / 2 = b by omega] using
    rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_even m (ν := ![2 * a, 2 * b])
      (even_two_mul a) (even_two_mul b) ha hb

private lemma rcp_even_oo {m a b : ℕ} (ha : 2 * a + 1 ≤ 2 * m) (hb : 2 * b + 1 ≤ 2 * m) :
    rectContentProd (2 * m) 2 * rectHermiteBoxDet (2 * m) 1 ![2 * a + 1, 2 * b + 1] =
      -(((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ) / (((m - (a + 1))! : ℚ) * ((m - b)! : ℚ))) := by
  simpa [show (2 * a + 1 + 1) / 2 = a + 1 by omega, show (2 * b + 1 - 1) / 2 = b by omega] using
    rectContentProd_mul_rectHermiteBoxDet_fin_two_even_of_odd m (ν := ![2 * a + 1, 2 * b + 1])
      ⟨a, rfl⟩ ⟨b, rfl⟩ ha hb

private lemma rcp_odd_ee {m a b : ℕ} (ha : 2 * a ≤ 2 * m + 1) (hb : 2 * b ≤ 2 * m + 1) :
    rectContentProd (2 * m + 1) 2 * rectHermiteBoxDet (2 * m + 1) 1 ![2 * a, 2 * b] =
      -(((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) / (((m - a)! : ℚ) * ((m + 1 - b)! : ℚ))) := by
  simpa [show (2 * a) / 2 = a by omega, show (2 * b) / 2 = b by omega] using
    rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_even m (ν := ![2 * a, 2 * b])
      (even_two_mul a) (even_two_mul b) ha hb

private lemma rcp_odd_oo {m a b : ℕ} (ha : 2 * a + 1 ≤ 2 * m + 1) (hb : 2 * b + 1 ≤ 2 * m + 1) :
    rectContentProd (2 * m + 1) 2 * rectHermiteBoxDet (2 * m + 1) 1 ![2 * a + 1, 2 * b + 1] =
      ((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ) / (((m - a)! : ℚ) * ((m - b)! : ℚ)) := by
  simpa [show (2 * a + 1 - 1) / 2 = a by omega, show (2 * b + 1 - 1) / 2 = b by omega] using
    rectContentProd_mul_rectHermiteBoxDet_fin_two_odd_of_odd m (ν := ![2 * a + 1, 2 * b + 1])
      ⟨a, rfl⟩ ⟨b, rfl⟩ ha hb

/-- **Eq. (B.7)**: exact finite-$N$ expansion of
$\mathbb{E}_{2m}^{(H)}[\det(t - M)^2]$ for every $1 \le m$ and $t \in \mathbb{C}$. -/
theorem integral_det_sq_gaussianEnsemble_two_even {m : ℕ} (hm : 1 ≤ m) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ) -
        gaussianEnsemble 2 (2 * m) g).det) ^ 2 ∂(gaussianMatrixMeasure (2 * m)) =
      (-(1 / (2 * ((2 * m : ℕ) : ℂ)))) ^ (2 * m) *
        ((rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range (2 * m + 1),
          (-2 * ((2 * m : ℕ) : ℂ)) ^ k * (secondMomentEvenTerm m k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_sq_eq_fiber_sum (2 * m) (by omega) t, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm0 : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hB_eq : rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m =
      (((2 * m)! : ℚ) * ((2 * m + 1)! : ℚ)) / ((m ! : ℚ) ^ 2) := by
    rw [rectContentProd_two, gueEvenBaseDet_def, Finset.prod_range_one]; simp; ring
  have hsplit_e : (∑ j ∈ Finset.range (k / 2 + 1),
        if 2 * (k - j) ≤ 2 * m then twoRowWeight (2 * m) (2 * (k - j)) (2 * j) else 0) =
      (∑ j ∈ Finset.range ((k + 1) / 2),
        if k ≤ m + j then twoRowWeight (2 * m) (2 * (k - j)) (2 * j) else 0) +
      (if Even k then twoRowWeight (2 * m) k k else 0) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r) / 2 + 1 = r + 1 by omega, show (r + r + 1) / 2 = r by omega,
        Finset.sum_range_succ, show 2 * (r + r - r) = r + r by omega,
        show 2 * r = r + r by omega, ite_eq_left (c := r + r ≤ 2 * m) hkN,
        ite_eq_left (c := Even _) ⟨r, rfl⟩]
      exact congrArg (· + twoRowWeight (2 * m) (r + r) (r + r)) (Finset.sum_congr rfl fun j _ ↦
        by simp only [(by omega : 2 * (r + r - j) ≤ 2 * m ↔ r + r ≤ m + j)])
    · rw [show (2 * r + 1) / 2 + 1 = r + 1 by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega,
        ite_eq_right (c := Even _) (by simp : ¬Even (2 * r + 1)), add_zero]
      exact Finset.sum_congr rfl fun j _ ↦
        by simp only [(by omega : 2 * (2 * r + 1 - j) ≤ 2 * m ↔ 2 * r + 1 ≤ m + j)]
  have hterm : ((∑ j ∈ Finset.range (k / 2 + 1),
          if 2 * (k - j) ≤ 2 * m then twoRowWeight (2 * m) (2 * (k - j)) (2 * j) else 0) +
        ∑ j ∈ Finset.range ((k + 1) / 2),
          if 2 * (k - j) - 1 ≤ 2 * m then
            twoRowWeight (2 * m) (2 * (k - j) - 1) (2 * j + 1) else 0) =
        (rectContentProd (2 * m) 2 * gueEvenBaseDet 1 m) * secondMomentEvenTerm m k := by
    rw [hsplit_e, secondMomentEvenTerm_def, mul_add,
      show ∀ A B C : ℚ, (A + B) + C = (A + C) + B from fun _ _ _ ↦ by ring,
      ← Finset.sum_add_distrib]
    congr 1
    · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      by_cases hkmj : k ≤ m + j
      · have hkmj' : 2 * (k - j) - 1 ≤ 2 * m := by omega
        simp only [hkmj, hkmj', ite_true]; dsimp [twoRowWeight]
        rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
          rcp_even_ee (by omega) (by omega),
          show 2 * (k - j) - 1 = 2 * (k - j - 1) + 1 by omega,
          rcp_even_oo (by omega) (by omega), show k - j - 1 + 1 = k - j by omega,
          show m - (k - j) = m + j - k by omega, show 2 * (k - j) + 1 = 2 * k + 1 - 2 * j by omega,
          show 2 * (k - j - 1) + 1 + 1 = 2 * k - 2 * j by omega,
          show ((2 * (k - j) : ℕ) : ℚ) - ((2 * j : ℕ) : ℚ) + 1 = 2 * (k : ℚ) + 1 - 4 * (j : ℚ) by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : j ≤ k)]; push_cast; ring,
          show ((2 * (k - j - 1) + 1 : ℕ) : ℚ) - ((2 * j + 1 : ℕ) : ℚ) + 1 =
              2 * (k : ℚ) - 1 - 4 * (j : ℚ) by
            rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k - j),
              Nat.cast_sub (by omega : j ≤ k)]; push_cast; ring, hB_eq]
        field_simp [hm0]; ring
      · have hkmj' : ¬(2 * (k - j) - 1 ≤ 2 * m) := by omega
        simp only [hkmj, hkmj', ite_false, add_zero, mul_zero]
    · by_cases hev : Even k
      · rcases hev with ⟨r, rfl⟩
        simp only [show Even (r + r) from ⟨r, rfl⟩, ite_true]; dsimp [twoRowWeight]
        rw [ite_eq_left ⟨le_rfl, hkN⟩, show r + r = 2 * r by omega,
          rcp_even_ee (m := m) (a := r) (b := r) (by omega) (by omega),
          show (2 * r) / 2 = r by omega, hB_eq]
        push_cast; field_simp [hm0]; ring
      · simp only [hev, ite_false, mul_zero]
  rw [hterm]; push_cast; ring

/-- **Eq. (B.8) (`\label{eq:appc.5}`, repaired diagonal indicator `Odd k` and range guards)**:
exact finite-$N$ expansion of $\mathbb{E}_{2m+1}^{(H)}[\det(t - M)^2]$ for every $m \in \mathbb{N}$
and $t \in \mathbb{C}$. -/
theorem integral_det_sq_gaussianEnsemble_two_odd (m : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℂ) -
        gaussianEnsemble 2 (2 * m + 1) g).det) ^ 2 ∂(gaussianMatrixMeasure (2 * m + 1)) =
      (-(1 / (2 * ((2 * m + 1 : ℕ) : ℂ)))) ^ (2 * m + 1) *
        ((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m : ℚ) : ℂ) *
        ∑ k ∈ Finset.range (2 * m + 2),
          (-2 * ((2 * m + 1 : ℕ) : ℂ)) ^ k * (secondMomentOddTerm m k : ℂ) * t ^ (2 * k) := by
  rw [integral_det_sq_eq_fiber_sum (2 * m + 1) (by omega) t,
    show (2 * m + 1) + 1 = 2 * m + 2 by omega, mul_assoc]
  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkN : k ≤ 2 * m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hm0 : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hm1 : ((m + 1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
  have hB_eq : rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m =
      -(((2 * m + 1)! : ℚ) * ((2 * m + 2)! : ℚ)) / ((m ! : ℚ) * ((m + 1)! : ℚ)) := by
    rw [rectContentProd_two, gueOddBaseDet_def, Finset.prod_range_one]; simp; field_simp [hm0]
  have hsplit_e : (∑ j ∈ Finset.range (k / 2 + 1),
        if 2 * (k - j) ≤ 2 * m + 1 then
          twoRowWeight (2 * m + 1) (2 * (k - j)) (2 * j) else 0) =
      (if k ≤ m then twoRowWeight (2 * m + 1) (2 * k) 0 else 0) +
        ∑ j ∈ Finset.range (k / 2), if k ≤ m + 1 + j then
          twoRowWeight (2 * m + 1) (2 * (k - j - 1)) (2 * j + 2) else 0 := by
    rw [Finset.sum_range_succ']; simp only [Nat.sub_zero, mul_zero]; rw [add_comm]
    congr 1
    · by_cases hkm : k ≤ m <;> simp [hkm, (by omega : 2 * k ≤ 2 * m + 1 ↔ k ≤ m)]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k - (j + 1) = k - j - 1 by omega, show 2 * (j + 1) = 2 * j + 2 by omega]
      simp only [(by omega : 2 * (k - j - 1) ≤ 2 * m + 1 ↔ k ≤ m + 1 + j)]
  have hsplit_o : (∑ j ∈ Finset.range ((k + 1) / 2),
        if 2 * (k - j) - 1 ≤ 2 * m + 1 then
          twoRowWeight (2 * m + 1) (2 * (k - j) - 1) (2 * j + 1) else 0) =
      (∑ j ∈ Finset.range (k / 2), if k ≤ m + 1 + j then
        twoRowWeight (2 * m + 1) (2 * (k - j) - 1) (2 * j + 1) else 0) +
      (if Odd k then twoRowWeight (2 * m + 1) k k else 0) := by
    rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
    · rw [show (r + r + 1) / 2 = r by omega, show (r + r) / 2 = r by omega,
        ite_eq_right (c := Odd _) (by simp : ¬Odd (r + r)), add_zero]
      exact Finset.sum_congr rfl fun j _ ↦
        by simp only [(by omega : 2 * (r + r - j) - 1 ≤ 2 * m + 1 ↔ r + r ≤ m + 1 + j)]
    · rw [show (2 * r + 1 + 1) / 2 = r + 1 by omega, show (2 * r + 1) / 2 = r by omega,
        Finset.sum_range_succ, show 2 * (2 * r + 1 - r) - 1 = 2 * r + 1 by omega,
        ite_eq_left (c := 2 * r + 1 ≤ 2 * m + 1) hkN, ite_eq_left (c := Odd _) ⟨r, rfl⟩]
      exact congrArg (· + twoRowWeight (2 * m + 1) (2 * r + 1) (2 * r + 1))
        (Finset.sum_congr rfl fun j _ ↦
          by simp only [(by omega : 2 * (2 * r + 1 - j) - 1 ≤ 2 * m + 1 ↔ 2 * r + 1 ≤ m + 1 + j)])
  have hterm : ((∑ j ∈ Finset.range (k / 2 + 1),
          if 2 * (k - j) ≤ 2 * m + 1 then
            twoRowWeight (2 * m + 1) (2 * (k - j)) (2 * j) else 0) +
        ∑ j ∈ Finset.range ((k + 1) / 2),
          if 2 * (k - j) - 1 ≤ 2 * m + 1 then
            twoRowWeight (2 * m + 1) (2 * (k - j) - 1) (2 * j + 1) else 0) =
        (rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m) * secondMomentOddTerm m k := by
    rw [hsplit_e, hsplit_o, secondMomentOddTerm_def, mul_sub, mul_add,
      show ∀ A B C D : ℚ, (A + B) + (C + D) = (C + B) + A + D from fun _ _ _ _ ↦ by ring,
      ← Finset.sum_add_distrib]
    have hmain_j : (∑ j ∈ Finset.range (k / 2),
          ((if k ≤ m + 1 + j then twoRowWeight (2 * m + 1) (2 * (k - j) - 1) (2 * j + 1) else 0) +
            if k ≤ m + 1 + j then
              twoRowWeight (2 * m + 1) (2 * (k - j - 1)) (2 * j + 2) else 0)) =
        (rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m) * ∑ j ∈ Finset.range (k / 2),
          if k ≤ m + 1 + j then
            (-((2 * (k : ℚ) - 1 - 4 * (j : ℚ)) / (((2 * k - 2 * j)! : ℚ) * ((2 * j + 1)! : ℚ))) +
              ((2 * (k : ℚ) - 3 - 4 * (j : ℚ)) /
                (((2 * k - 2 * j - 1)! : ℚ) * ((2 * j + 2)! : ℚ)))) *
              (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m + 1 + j - k)! : ℚ) * ((m - j)! : ℚ)))
          else 0 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt := Finset.mem_range.mp hj
      by_cases hcond : k ≤ m + 1 + j
      · simp only [hcond, ite_true]; dsimp [twoRowWeight]
        rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_left ⟨by omega, by omega⟩,
          show 2 * (k - j) - 1 = 2 * (k - j - 1) + 1 by omega,
          show 2 * j + 2 = 2 * (j + 1) by omega,
          rcp_odd_oo (by omega) (by omega), rcp_odd_ee (by omega) (by omega),
          show m - (k - j - 1) = m + 1 + j - k by omega, show m + 1 - (j + 1) = m - j by omega,
          show 2 * (k - j - 1) + 1 + 1 = 2 * k - 2 * j by omega,
          show 2 * (k - j - 1) + 1 = 2 * k - 2 * j - 1 by omega,
          show ((2 * k - 2 * j - 1 : ℕ) : ℚ) - ((2 * j + 1 : ℕ) : ℚ) + 1 =
              2 * (k : ℚ) - 1 - 4 * (j : ℚ) by
            rw [Nat.cast_sub (by omega : 1 ≤ 2 * k - 2 * j),
              Nat.cast_sub (by omega : 2 * j ≤ 2 * k)]; push_cast; ring,
          show ((2 * (k - j - 1) : ℕ) : ℚ) - ((2 * (j + 1) : ℕ) : ℚ) + 1 =
              2 * (k : ℚ) - 3 - 4 * (j : ℚ) by
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ k - j),
              Nat.cast_sub (by omega : j ≤ k)]; push_cast; ring, hB_eq]
        field_simp [hm0, hm1]; ring
      · simp only [hcond, ite_false, add_zero, mul_zero]
    have hmain_zero : (if k ≤ m then twoRowWeight (2 * m + 1) (2 * k) 0 else 0) =
        (rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m) *
          (if k ≤ m then ((2 * k)! : ℚ)⁻¹ * ((m ! : ℚ) / ((m - k)! : ℚ)) else 0) := by
      by_cases hkm : k ≤ m
      · simp only [hkm, ite_true]; dsimp [twoRowWeight]
        have hrcp := rcp_odd_ee (m := m) (a := k) (b := 0) (by omega) (by omega)
        simp only [Nat.mul_zero] at hrcp
        rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, hrcp, Nat.sub_zero, mul_one, hB_eq,
          show ((2 * k + 1)! : ℚ) = (2 * (k : ℚ) + 1) * ((2 * k)! : ℚ) by
            rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring]
        have hk0 : (2 * (k : ℚ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hk0, hm0, hm1]; ring
      · simp only [hkm, ite_false, mul_zero]
    have hmain_odd : (if Odd k then twoRowWeight (2 * m + 1) k k else 0) =
        -((rectContentProd (2 * m + 1) 2 * gueOddBaseDet 1 m) * if Odd k then
          ((k ! : ℚ) * ((k + 1)! : ℚ))⁻¹ *
            (((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m - (k - 1) / 2)! : ℚ) ^ 2)) else 0) := by
      by_cases hok : Odd k
      · rcases hok with ⟨r, rfl⟩
        simp only [show Odd (2 * r + 1) from ⟨r, rfl⟩, ite_true]; dsimp [twoRowWeight]
        rw [ite_eq_left ⟨le_rfl, hkN⟩, rcp_odd_oo (m := m) (a := r) (b := r) hkN hkN,
          show 2 * r / 2 = r by omega, hB_eq]
        push_cast; field_simp [hm0, hm1]; ring
      · simp only [hok, ite_false, mul_zero, neg_zero]
    rw [hmain_j, hmain_zero, hmain_odd]; ring
  rw [hterm]; push_cast; ring

/-! ### Low-degree finite-$N$ polynomials for $t^{2r}$ ($r \le 5$) -/

section LowDegreeFiniteN

private lemma factorial_div_sub_eq_desc {a d : ℕ} (hda : d ≤ a) :
    (a ! : ℚ) / ((a - d)! : ℚ) = (a.descFactorial d : ℚ) := by
  have hfac : (a ! : ℚ) = ((a - d)! : ℚ) * (a.descFactorial d : ℚ) := by
    exact_mod_cast (Nat.factorial_mul_descFactorial hda).symm
  rw [hfac, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]

private lemma desc1 (a : ℕ) : (a.descFactorial 1 : ℚ) = a := by simp
private lemma desc2 {a : ℕ} (h : 2 ≤ a) : (a.descFactorial 2 : ℚ) = a * (a - 1) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, desc1, Nat.cast_sub (by omega)]; push_cast; ring
private lemma desc3 {a : ℕ} (h : 3 ≤ a) :
    (a.descFactorial 3 : ℚ) = a * (a - 1) * (a - 2) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, desc2 (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
private lemma desc4 {a : ℕ} (h : 4 ≤ a) :
    (a.descFactorial 4 : ℚ) = a * (a - 1) * (a - 2) * (a - 3) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, desc3 (by omega), Nat.cast_sub (by omega)]
  push_cast; ring
private lemma desc5 {a : ℕ} (h : 5 ≤ a) :
    (a.descFactorial 5 : ℚ) = a * (a - 1) * (a - 2) * (a - 3) * (a - 4) := by
  rw [Nat.descFactorial_succ, Nat.cast_mul, desc4 (by omega), Nat.cast_sub (by omega)]
  push_cast; ring

private lemma sq_factorial_div_mul_even {m r j : ℕ} (hrm : r ≤ m) (hjr : j ≤ r) :
    ((m ! : ℚ) ^ 2) / (((m + j - r)! : ℚ) * ((m - j)! : ℚ)) =
      (m.descFactorial (r - j) : ℚ) * (m.descFactorial j : ℚ) := by
  rw [show m + j - r = m - (r - j) by omega,
    show ((m ! : ℚ) ^ 2) / (((m - (r - j))! : ℚ) * ((m - j)! : ℚ)) =
      ((m ! : ℚ) / ((m - (r - j))! : ℚ)) * ((m ! : ℚ) / ((m - j)! : ℚ)) by ring,
    factorial_div_sub_eq_desc (by omega), factorial_div_sub_eq_desc (by omega)]

private lemma mul_factorial_div_odd {m r j : ℕ} (hrm : r ≤ m) (hj : j ≤ m) (hjr : j ≤ r) :
    ((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m + 1 + j - r)! : ℚ) * ((m - j)! : ℚ)) =
      ((m + 1).descFactorial (r - j) : ℚ) * (m.descFactorial j : ℚ) := by
  rw [show m + 1 + j - r = (m + 1) - (r - j) by omega,
    show ((m ! : ℚ) * ((m + 1)! : ℚ)) / ((((m + 1) - (r - j))! : ℚ) * ((m - j)! : ℚ)) =
      (((m + 1)! : ℚ) / (((m + 1) - (r - j))! : ℚ)) * ((m ! : ℚ) / ((m - j)! : ℚ)) by ring,
    factorial_div_sub_eq_desc (by omega), factorial_div_sub_eq_desc hj]

private lemma even_diag_fac {m d : ℕ} (hd : d ≤ m) :
    ((m ! : ℚ) ^ 2) / (((m - d)! : ℚ) ^ 2) = (m.descFactorial d : ℚ) ^ 2 := by
  rw [← div_pow, factorial_div_sub_eq_desc hd]

private lemma odd_diag_fac {m d : ℕ} (hd : d ≤ m) :
    ((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m - d)! : ℚ) ^ 2) =
      ((m + 1).descFactorial (d + 1) : ℚ) * (m.descFactorial d : ℚ) := by
  rw [show ((m ! : ℚ) * ((m + 1)! : ℚ)) / (((m - d)! : ℚ) ^ 2) =
      (((m + 1)! : ℚ) / (((m + 1) - (d + 1))! : ℚ)) * ((m ! : ℚ) / ((m - d)! : ℚ)) by
    rw [show (m + 1) - (d + 1) = m - d by omega]; ring,
    factorial_div_sub_eq_desc (by omega), factorial_div_sub_eq_desc hd]

/-- Constant normalized coefficient at `k = 0` for even $N = 2m$. -/
@[simp] theorem secondMomentEvenNormCoeff_zero (m : ℕ) : secondMomentEvenNormCoeff m 0 = 1 := by
  have hne : (m ! : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
  simp [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def, div_self hne]

/-- Exact normalized $t^2$ coefficient for even $N = 2m$ ($1 \le m$). -/
theorem secondMomentEvenNormCoeff_one {m : ℕ} (hm : 1 ≤ m) :
    secondMomentEvenNormCoeff m 1 = 0 := by
  simp only [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def, pow_one]
  rw [show (1 + 1) / 2 = 1 by decide, Finset.sum_range_one, ite_eq_left (by omega),
    ite_eq_right (by decide), add_zero]; norm_num [Nat.factorial]

/-- Exact normalized $t^4$ coefficient for even $N = 2m$ ($2 \le m$). -/
theorem secondMomentEvenNormCoeff_two {m : ℕ} (hm : 2 ≤ m) :
    secondMomentEvenNormCoeff m 2 = ((2 * m : ℕ) : ℚ) ^ 3 / 6 := by
  simp only [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def]
  rw [show (2 + 1) / 2 = 1 by decide, Finset.sum_range_one, ite_eq_left (by omega),
    ite_eq_left (by decide), sq_factorial_div_mul_even hm (by omega),
    even_diag_fac (by omega : 1 ≤ m),
    Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one, desc2 hm, desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^6$ coefficient for even $N = 2m$ ($3 \le m$). -/
theorem secondMomentEvenNormCoeff_three {m : ℕ} (hm : 3 ≤ m) :
    secondMomentEvenNormCoeff m 3 =
      2 * ((2 * m : ℕ) : ℚ) ^ 4 / 45 - ((2 * m : ℕ) : ℚ) ^ 5 / 45 := by
  simp only [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def]
  rw [show (3 + 1) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by decide), add_zero,
    sq_factorial_div_mul_even hm (by omega), sq_factorial_div_mul_even hm (by omega),
    Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one,
    show (3 : ℕ) - 1 = 2 by decide, desc3 hm, desc2 (by omega), desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^8$ coefficient for even $N = 2m$ ($4 \le m$). -/
theorem secondMomentEvenNormCoeff_four {m : ℕ} (hm : 4 ≤ m) :
    secondMomentEvenNormCoeff m 4 =
      ((2 * m : ℕ) : ℚ) ^ 5 / 140 - 17 * ((2 * m : ℕ) : ℚ) ^ 6 / 2520 +
        ((2 * m : ℕ) : ℚ) ^ 7 / 630 := by
  simp only [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def]
  rw [show (4 + 1) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by decide),
    sq_factorial_div_mul_even hm (by omega), sq_factorial_div_mul_even hm (by omega),
    even_diag_fac (by omega : 2 ≤ m),
    Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one,
    show (4 : ℕ) - 1 = 3 by decide, desc4 hm, desc3 (by omega), desc2 (by omega), desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^{10}$ coefficient for even $N = 2m$ ($5 \le m$). -/
theorem secondMomentEvenNormCoeff_five {m : ℕ} (hm : 5 ≤ m) :
    secondMomentEvenNormCoeff m 5 =
      4 * ((2 * m : ℕ) : ℚ) ^ 6 / 4725 - 17 * ((2 * m : ℕ) : ℚ) ^ 7 / 14175 +
        ((2 * m : ℕ) : ℚ) ^ 8 / 1890 - ((2 * m : ℕ) : ℚ) ^ 9 / 14175 := by
  simp only [secondMomentEvenNormCoeff_def, secondMomentEvenTerm_def]
  rw [show (5 + 1) / 2 = 3 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_left (by omega), ite_eq_right (by decide), add_zero,
    sq_factorial_div_mul_even hm (by omega), sq_factorial_div_mul_even hm (by omega),
    sq_factorial_div_mul_even hm (by omega), Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one,
    mul_one, show (5 : ℕ) - 1 = 4 by decide, show (5 : ℕ) - 2 = 3 by decide,
    desc5 hm, desc4 (by omega), desc3 (by omega), desc2 (by omega), desc1]
  norm_num [Nat.factorial]; ring

/-- Constant normalized coefficient at `k = 0` for odd $N = 2m + 1$. -/
@[simp] theorem secondMomentOddNormCoeff_zero (m : ℕ) : secondMomentOddNormCoeff m 0 = 1 := by
  have hne : (m ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [secondMomentOddNormCoeff_def, secondMomentOddTerm_def, div_self hne]

/-- Exact normalized $t^2$ coefficient for odd $N = 2m + 1$ ($1 \le m$). -/
theorem secondMomentOddNormCoeff_one {m : ℕ} (hm : 1 ≤ m) :
    secondMomentOddNormCoeff m 1 = ((2 * m + 1 : ℕ) : ℚ) := by
  simp only [secondMomentOddNormCoeff_def, secondMomentOddTerm_def]
  rw [show (1 : ℕ) / 2 = 0 by decide, Finset.sum_range_zero, zero_add, ite_eq_left hm,
    ite_eq_left (by decide), factorial_div_sub_eq_desc hm,
    odd_diag_fac (Nat.zero_le m), Nat.descFactorial_zero, Nat.cast_one, mul_one, desc1, desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^4$ coefficient for odd $N = 2m + 1$ ($2 \le m$). -/
theorem secondMomentOddNormCoeff_two {m : ℕ} (hm : 2 ≤ m) :
    secondMomentOddNormCoeff m 2 =
      ((2 * m + 1 : ℕ) : ℚ) ^ 2 / 6 - ((2 * m + 1 : ℕ) : ℚ) ^ 3 / 6 := by
  simp only [secondMomentOddNormCoeff_def, secondMomentOddTerm_def]
  rw [show (2 : ℕ) / 2 = 1 by decide, Finset.sum_range_one, ite_eq_left (by omega),
    ite_eq_left hm, ite_eq_right (by decide), sub_zero,
    mul_factorial_div_odd hm (by omega) (by omega), factorial_div_sub_eq_desc hm, Nat.sub_zero,
    Nat.descFactorial_zero, Nat.cast_one, mul_one, desc2 (by omega), desc2 hm]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^6$ coefficient for odd $N = 2m + 1$ ($3 \le m$). -/
theorem secondMomentOddNormCoeff_three {m : ℕ} (hm : 3 ≤ m) :
    secondMomentOddNormCoeff m 3 =
      ((2 * m + 1 : ℕ) : ℚ) ^ 3 / 90 - ((2 * m + 1 : ℕ) : ℚ) ^ 4 / 30 +
        ((2 * m + 1 : ℕ) : ℚ) ^ 5 / 45 := by
  simp only [secondMomentOddNormCoeff_def, secondMomentOddTerm_def]
  rw [show (3 : ℕ) / 2 = 1 by decide, Finset.sum_range_one, ite_eq_left (by omega),
    ite_eq_left hm, ite_eq_left (by decide), mul_factorial_div_odd hm (by omega) (by omega),
    factorial_div_sub_eq_desc hm, Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one,
    odd_diag_fac (by omega : 1 ≤ m),
    desc3 (by omega), desc2 (by omega), desc3 hm, desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^8$ coefficient for odd $N = 2m + 1$ ($4 \le m$). -/
theorem secondMomentOddNormCoeff_four {m : ℕ} (hm : 4 ≤ m) :
    secondMomentOddNormCoeff m 4 =
      -((2 * m + 1 : ℕ) : ℚ) ^ 4 / 840 - ((2 * m + 1 : ℕ) : ℚ) ^ 5 / 315 +
        ((2 * m + 1 : ℕ) : ℚ) ^ 6 / 168 - ((2 * m + 1 : ℕ) : ℚ) ^ 7 / 630 := by
  simp only [secondMomentOddNormCoeff_def, secondMomentOddTerm_def]
  rw [show (4 : ℕ) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hm, ite_eq_right (by decide),
    sub_zero, mul_factorial_div_odd hm (by omega) (by omega),
    mul_factorial_div_odd hm (by omega) (by omega), factorial_div_sub_eq_desc hm,
    Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one, show (4 : ℕ) - 1 = 3 by decide,
    desc4 (by omega), desc3 (by omega), desc4 hm, desc1]
  norm_num [Nat.factorial]; ring

/-- Exact normalized $t^{10}$ coefficient for odd $N = 2m + 1$ ($5 \le m$). -/
theorem secondMomentOddNormCoeff_five {m : ℕ} (hm : 5 ≤ m) :
    secondMomentOddNormCoeff m 5 =
      -17 * ((2 * m + 1 : ℕ) : ℚ) ^ 5 / 37800 - ((2 * m + 1 : ℕ) : ℚ) ^ 6 / 28350 +
        103 * ((2 * m + 1 : ℕ) : ℚ) ^ 7 / 113400 - ((2 * m + 1 : ℕ) : ℚ) ^ 8 / 2025 +
        ((2 * m + 1 : ℕ) : ℚ) ^ 9 / 14175 := by
  simp only [secondMomentOddNormCoeff_def, secondMomentOddTerm_def]
  rw [show (5 : ℕ) / 2 = 2 by decide, Finset.sum_range_succ, Finset.sum_range_one,
    ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left hm, ite_eq_left (by decide),
    mul_factorial_div_odd hm (by omega) (by omega),
    mul_factorial_div_odd hm (by omega) (by omega), factorial_div_sub_eq_desc hm,
    Nat.sub_zero, Nat.descFactorial_zero, Nat.cast_one, mul_one, show (5 : ℕ) - 1 = 4 by decide,
    odd_diag_fac (by omega : 2 ≤ m),
    desc5 (by omega), desc4 (by omega), desc3 (by omega), desc5 hm, desc2 (by omega), desc1]
  norm_num [Nat.factorial]; ring

end LowDegreeFiniteN

end ExactFiniteN

end Papers.arxiv_2106_11743

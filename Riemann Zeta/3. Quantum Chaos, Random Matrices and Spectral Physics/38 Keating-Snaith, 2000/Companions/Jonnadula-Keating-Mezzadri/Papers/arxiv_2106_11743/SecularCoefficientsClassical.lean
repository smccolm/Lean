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

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.UnivariateJacobi
public import Papers.arxiv_2106_11743.SecularCoefficients

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# LUE and JUE Secular Coefficients

This module formalizes the LUE and JUE secular coefficient results of Section 5
(`\label{sec:secular coeff}`, eqs. (5.16)–(5.22) and repaired Proposition 5.2) of *On the moments
of characteristic polynomials* (B. Jonnadula, J. P. Keating, and F. Mezzadri,
`arXiv:2106.11743v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved
under standard Lean axioms.

## Main declarations

- **LUE secular coefficients (eqs. (5.16)–(5.20), repaired Prop. 5.2)**:
  `laguerrePsiCoeff_ones_ones`, `esymm_eq_sum_multivariateLaguerre_explicit`,
  `integral_esymm_opeEigenMeasure_lue`, `integral_prod_sub_opeEigenMeasure_lue_one_eq_sum`,
  `integral_prod_sub_opeEigenMeasure_lue_one_eq_eval_monicScaledLaguerre`,
  `spechtCharValue_ones_right`, `integral_prod_parts_esymm_opeEigenMeasure_lue`.
- **JUE secular coefficients (eqs. (5.21)–(5.22))**:
  `jacobiPsiCoeff_ones_ones`, `jacobiPsiCoeff_ones_ones_eq_gamma_div`,
  `esymm_eq_sum_multivariateJacobi_ones`, `integral_esymm_opeEigenMeasure_jue`,
  `integral_esymm_opeEigenMeasure_jue_eq_gamma_div`,
  `integral_prod_sub_opeEigenMeasure_jue_one_eq_sum`,
  `integral_prod_sub_opeEigenMeasure_jue_one_eq_eval_monicUnitJacobi`.
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory ProbabilityTheory
open scoped Polynomial

/-! ### LUE Secular Coefficients (Sec. 5, eqs. (5.16)–(5.20) & Repaired Prop. 5.2) -/

section LUESecular

/-- Exact evaluation of `MvPolynomial.laguerrePsiCoeff` between single-column shapes `(1^r)` and
`(1^s)` for `s ≤ r ≤ n` and `-1 < γ` (eq. (5.17)). -/
theorem laguerrePsiCoeff_ones_ones {N γ : ℝ} (hγ : -1 < γ) {s r n : ℕ}
    (hsr : s ≤ r) (hrn : r ≤ n) :
    MvPolynomial.laguerrePsiCoeff N γ n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) =
      (1 / (2 * N) ^ (r - s)) *
        ((((r - s).factorial : ℝ))⁻¹ *
          (((n - s).factorial : ℝ) / ((n - r).factorial : ℝ)) *
          (Real.Gamma ((n - s : ℕ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1))) := by
  have hμ_col : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 ≤ n := by
    rw [colLen_zero_ofPartition_ones]; exact hrn
  rw [MvPolynomial.laguerrePsiCoeff_def, YoungDiagram.card_ofPartition,
    YoungDiagram.card_ofPartition,
    MvPolynomial.laguerreTransDet_eq_of_colLen_le (ofPartition_ones_le_iff.mpr hsr) hμ_col,
    colLen_zero_ofPartition_ones, laguerreTransDet_ones_ones hsr, mul_div_mul_comm,
    shiftedGammaProd_ofPartition_ones_div hsr hrn hγ,
    shiftedGammaProd_ofPartition_ones_div hsr hrn (by norm_num : (-1 : ℝ) < 0)]
  have hg_rs : Real.Gamma ((n - s : ℕ) + (0 : ℝ) + 1) /
      Real.Gamma ((n - r : ℕ) + (0 : ℝ) + 1) =
      ((n - s).factorial : ℝ) / ((n - r).factorial : ℝ) := by
    simp [Real.Gamma_nat_eq_factorial]
  rw [hg_rs, zpow_neg, zpow_natCast, one_div]
  push_cast
  ring

/-- Expansion of `MvPolynomial.esymm (Fin n) ℝ r` in single-column multivariate Laguerre
polynomials (Sec. 5, eqs. (5.16)–(5.17)). -/
theorem esymm_eq_sum_multivariateLaguerre_explicit {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ)
    {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.esymm (Fin n) ℝ r =
      ∑ j ∈ range (r + 1),
        ((1 / (2 * N) ^ (r - j)) *
          ((((r - j).factorial : ℝ))⁻¹ *
            (((n - j).factorial : ℝ) / ((n - r).factorial : ℝ)) *
            (Real.Gamma ((n - j : ℕ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1)))) •
          MvPolynomial.multivariateLaguerre N γ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)) := by
  rw [MvPolynomial.esymm_eq_sum_multivariateLaguerre_ones hN hγ hr,
    sum_subdiagrams_ofPartition_ones]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [laguerrePsiCoeff_ones_ones hγ (Nat.lt_succ_iff.mp (mem_range.mp hj)) hr]

private lemma integral_prod_sub_ope_eq_sum {S : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]}
    {normSq : ℕ → ℝ} (hs : MeasurableSet S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ho : Polynomial.IsMonicOrthogonalOn S w φ normSq) (n : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, ∏ i : Fin n, (t - (x i : ℂ)) ∂(opeEigenMeasure S w n) =
      ∑ j ∈ range (n + 1), (-1 : ℂ) ^ j *
        (∫ x : Fin n → ℝ,
          MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j)
          ∂(opeEigenMeasure S w n)) * t ^ (n - j) := by
  have hdet : ∀ x : Fin n → ℝ, (∏ i : Fin n, (t - (x i : ℂ))) =
      ∑ j ∈ range (n + 1), (-1 : ℂ) ^ j *
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j) *
        t ^ (n - j) := fun x ↦ by
    rw [← det_smul_one_sub_diagReal, det_smul_one_sub_eq_sum_secularCoeff]
    exact sum_congr rfl fun j _ ↦ by rw [secularCoeff_diagReal_eq_esymm]
  simp_rw [hdet]
  rw [integral_finsetSum _ fun j _ ↦ ((integrable_aeval_mvPolynomial_opeEigenMeasure hs hw ho
    (N := n) (MvPolynomial.esymm (Fin n) ℂ j)).const_mul ((-1 : ℂ) ^ j * t ^ (n - j))).congr
    (Filter.Eventually.of_forall fun x ↦ by ring)]
  refine sum_congr rfl fun j _ ↦ ?_
  have hre : (fun x : Fin n → ℝ ↦ (-1 : ℂ) ^ j *
      MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j) * t ^ (n - j)) =
      fun x : Fin n → ℝ ↦ ((-1 : ℂ) ^ j * t ^ (n - j)) *
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j) := by
    ext x; ring
  rw [hre, integral_const_mul]; ring

private lemma integral_eval_multivariateLaguerre_lue_bot {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    {n : ℕ} {ν : YoungDiagram} [Decidable (ν = ⊥)] (hν : ν.colLen 0 ≤ n) :
    ∫ x : Fin n → ℝ, (MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n ν) : ℂ)
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      if ν = ⊥ then 1 else 0 := by
  have hreal := integral_multivariateLaguerre_mul_opeEigenMeasure hN hγ hν
    (by simp : (⊥ : YoungDiagram).colLen 0 ≤ n)
  have hbot : ∀ x : Fin n → ℝ,
      MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n ⊥) = 1 :=
    fun x ↦ by rw [MvPolynomial.multivariateLaguerre_bot hN.ne', map_one]
  simp_rw [hbot, mul_one] at hreal
  have hfn : (fun x : Fin n → ℝ ↦
      (MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n ν) : ℂ)) =
      fun x ↦ RCLike.ofReal (K := ℂ)
        (MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n ν)) := rfl
  rw [hfn, integral_ofReal, hreal]
  change ((if ν = ⊥ then _ else 0 : ℝ) : ℂ) = _
  split_ifs with h
  · subst h
    have hcard : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    have hgp : (⊥ : YoungDiagram).shiftedGammaProd n γ ≠ 0 :=
      (YoungDiagram.shiftedGammaProd_pos n hγ ⊥).ne'
    simp [hcard, hgp]
  · simp

/-- Expectation of a single LUE secular coefficient `𝔼_N^{(L)}[e_r(x)]` (eq. (5.18)). -/
theorem integral_esymm_opeEigenMeasure_lue {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) (n r : ℕ) :
    ∫ x : Fin n → ℝ, MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r)
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      if r ≤ n then
        (((1 / (2 * N) ^ r) *
          ((r.factorial : ℝ)⁻¹ * ((n.factorial : ℝ) / ((n - r).factorial : ℝ)) *
            (Real.Gamma ((n : ℝ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1))) : ℝ) : ℂ)
      else 0 := by
  classical
  by_cases hrn : r ≤ n
  · rw [ite_eq_left hrn]
    have he := congrArg (MvPolynomial.map Complex.ofRealHom)
      (esymm_eq_sum_multivariateLaguerre_explicit hN.ne' hγ hrn)
    rw [MvPolynomial.map_esymm] at he
    let c : ℕ → ℝ := fun j ↦ (1 / (2 * N) ^ (r - j)) *
      ((((r - j).factorial : ℝ))⁻¹ * (((n - j).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        (Real.Gamma ((n - j : ℕ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1)))
    have hfn : ∀ x : Fin n → ℝ,
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) =
        ∑ j ∈ range (r + 1), (c j : ℂ) *
          (MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))) : ℂ) := by
      intro x
      rw [he, map_sum, map_sum]
      refine sum_congr rfl fun j _ ↦ aeval_ofReal_smul x (c j) _
    simp_rw [hfn]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_ope measurableSet_Ioi
      (fun _ hx ↦ lueWeight_nonneg hx.le) (isMonicOrthogonalOn_lue hN hγ) n _).const_mul _]
    have hterm : ∀ j ∈ range (r + 1),
        (∫ x : Fin n → ℝ, (c j : ℂ) *
          (MvPolynomial.eval x (MvPolynomial.multivariateLaguerre N γ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))) : ℂ)
          ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n)) =
        if j = 0 then (c 0 : ℂ) else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [integral_const_mul, integral_eval_multivariateLaguerre_lue_bot hN hγ
        (by rw [colLen_zero_ofPartition_ones]; omega), ofPartition_ones_eq_bot_iff]
      split_ifs with h <;> simp [h]
    rw [sum_congr rfl hterm, sum_eq_single 0 (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ absurd (mem_range.mpr (Nat.zero_lt_succ r)) h), ite_eq_left rfl]
    simp [c]
  · rw [ite_eq_right hrn, MvPolynomial.esymm_eq_sum_monomial,
      powersetCard_eq_empty.mpr (by simpa using not_le.mp hrn), sum_empty]
    simp only [map_zero, integral_zero]

/-- LUE characteristic polynomial expectation expanded in elementary symmetric polynomials
(eq. (5.19)). -/
theorem integral_prod_sub_opeEigenMeasure_lue_one_eq_sum {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    (n : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, ∏ i : Fin n, (t - (x i : ℂ))
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j *
          (∫ x : Fin n → ℝ,
            MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j)
            ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n)) *
          t ^ (n - j) :=
  integral_prod_sub_ope_eq_sum measurableSet_Ioi (fun _ hx ↦ lueWeight_nonneg hx.le)
    (isMonicOrthogonalOn_lue hN hγ) n t

/-- LUE characteristic polynomial expectation equals
`Polynomial.aeval t (Polynomial.monicScaledLaguerre N γ n)` (eq. (5.19)). -/
theorem integral_prod_sub_opeEigenMeasure_lue_one_eq_eval_monicScaledLaguerre
    {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) (n : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, ∏ i : Fin n, (t - (x i : ℂ))
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      Polynomial.aeval t (Polynomial.monicScaledLaguerre N γ n) := by
  rw [integral_prod_sub_opeEigenMeasure_lue_one_eq_sum hN hγ n t, Polynomial.aeval_def,
    Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_monicScaledLaguerre hN.ne' γ n,
    ← sum_range_reflect
      (fun k ↦ (algebraMap ℝ ℂ ((Polynomial.monicScaledLaguerre N γ n).coeff k)) * t ^ k) (n + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega,
    Polynomial.coeff_monicScaledLaguerre_real hN.ne' hγ n (n - j), ite_eq_left (by omega),
    integral_esymm_opeEigenMeasure_lue hN hγ n j, ite_eq_left hjn,
    show n - (n - j) = j by omega]
  push_cast
  have h2N : (2 * (N : ℂ)) ^ j ≠ 0 :=
    pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hN.ne'))
  have hgam : (Real.Gamma ((n - j : ℕ) + γ + 1) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos
      (by linarith [Nat.cast_nonneg (α := ℝ) (n - j)])).ne'
  simp only [Complex.coe_algebraMap]
  field_simp [h2N, hgam, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

/-- Equality
`TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones w) = finrank ℚ (spechtModule μ)`. -/
theorem spechtCharValue_ones_right {w : ℕ} (μ : w.Partition) :
    TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones w) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) μ) : ℤ) := by
  have h1 : ConjClasses.mk (1 : Equiv.Perm (Fin w)) =
      TauCeti.partitionEquivConjClasses w (TauCeti.Nat.Partition.ones w) := by
    apply (TauCeti.partitionEquivConjClasses w).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Nat.Partition.ext
    rw [TauCeti.parts_partitionEquivConjClasses_symm_mk, Equiv.Perm.parts_partition_one,
      Fintype.card_fin, TauCeti.Nat.Partition.ones_parts]
  rw [TauCeti.spechtCharValue_eq_spechtChar μ _ h1, TauCeti.spechtChar_one]

/-- **Repaired Proposition 5.2 (LUE secular product expectation, eq. (5.20))**:
fixing the Kostka index from `K_{λ', μ}` to `K_{μ', λ}`. -/
theorem integral_prod_parts_esymm_opeEigenMeasure_lue {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    {n w : ℕ} (lam : w.Partition) :
    ∫ x : Fin n → ℝ,
        (lam.parts.map fun a ↦
          MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ a)).prod
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      ∑ μ : w.Partition,
        (1 / (2 * (N : ℂ)) ^ w) *
          ((((YoungDiagram.ofPartition μ).shiftedGammaProd n γ /
            (⊥ : YoungDiagram).shiftedGammaProd n γ : ℝ) : ℂ) *
            (((YoungDiagram.ofPartition μ).shiftedContentProd n : ℤ) : ℂ)) *
          ((TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones w) : ℂ) / (w.factorial : ℂ)) *
          (TauCeti.kostkaNumber μ.conjugate lam : ℂ) := by
  classical
  rw [integral_prod_parts_esymm_ope_bridge measurableSet_Ioi (fun _ hx ↦ lueWeight_nonneg hx.le)
    (isMonicOrthogonalOn_lue hN hγ) lam]
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ n
  · rw [integral_diagramSchurPoly_bot_coeff measurableSet_Ioi (fun _ hx ↦ lueWeight_nonneg hx.le)
      (isMonicOrthogonalOn_lue hN hγ)
      (MvPolynomial.multivariateLaguerre N γ n)
      (MvPolynomial.laguerrePsiCoeff N γ n (YoungDiagram.ofPartition μ))
      (MvPolynomial.diagramSchurPoly_eq_sum_multivariateLaguerre hN.ne' hγ hμ)
      (by
        have h0 := integral_eval_multivariateLaguerre_lue_bot hN hγ
          (by simp : (⊥ : YoungDiagram).colLen 0 ≤ n)
        simpa only [ite_true] using h0)
      (fun ν hν hne ↦ by
        rw [integral_eval_multivariateLaguerre_lue_bot hN hγ
          ((YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hν) 0).trans hμ),
          ite_eq_right hne]),
      MvPolynomial.laguerrePsiCoeff_bot N γ μ hμ, spechtCharValue_ones_right μ]
    push_cast
    rw [zpow_neg, zpow_natCast, one_div]
    ring
  · have hlt : n < (YoungDiagram.ofPartition μ).colLen 0 := not_le.mp hμ
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt,
      YoungDiagram.shiftedContentProd_eq_zero_of_lt_colLen hlt]
    simp

end LUESecular

/-! ### JUE Secular Coefficients via `B̃ = L * V` LU Factorization (Sec. 5, eqs. (5.21)–(5.22)) -/

section JUESecular

private lemma gamma_add_nat_eq_prod_mul {z : ℝ} (hz : 0 < z) (u : ℕ) :
    Real.Gamma (z + u) = (∏ t ∈ range u, (z + t)) * Real.Gamma z := by
  induction u with
  | zero => simp
  | succ u ih =>
    rw [prod_range_succ, Nat.cast_succ, show z + (u + 1 : ℝ) = (z + u) + 1 by ring,
      Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) u]), ih]
    ring

private lemma prod_sub_range_mul_factorial (l a : ℕ) (ha : a ≤ l) :
    (∏ j ∈ range a, ((l - j : ℕ) : ℝ)) * ((l - a).factorial : ℝ) = (l.factorial : ℝ) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [prod_range_succ, mul_assoc,
      show ((l - a : ℕ) : ℝ) * ((l - (a + 1)).factorial : ℝ) = ((l - a).factorial : ℝ) by
        rw [show l - a = (l - (a + 1)) + 1 by omega, Nat.factorial_succ]; push_cast; ring,
      ih (Nat.le_of_succ_le ha)]

private lemma prod_range_mul_inv_telescope (g : ℕ → ℝ) (d : ℕ) (hg : ∀ i ≤ d, g i ≠ 0) :
    ∏ i ∈ range d, g i * (g (i + 1))⁻¹ = g 0 / g d := by
  induction d with
  | zero => simp [div_self (hg 0 le_rfl)]
  | succ d ih =>
    rw [prod_range_succ, ih (fun i hi ↦ hg i (Nat.le_succ_of_le hi))]
    have hd : g d ≠ 0 := hg d (Nat.le_succ d)
    have hd1 : g (d + 1) ≠ 0 := hg (d + 1) le_rfl
    field_simp [hd, hd1]

private lemma jacobi_lu_block_det {d : ℕ} {z : ℝ} (hz_low : ∀ l : Fin d, 0 < z - 2 * (l : ℝ)) :
    (Matrix.of fun j l : Fin d ↦
      if (j : ℕ) ≤ (l : ℕ) + 1 then
        Real.Gamma (z - 2 * (l : ℝ)) /
          (((l + 1 - j : ℕ).factorial : ℝ) * Real.Gamma (z + 1 - j - l))
      else 0).det =
    ∏ l ∈ range d, (((l + 1 : ℕ) : ℝ) * (z - l))⁻¹ := by
  let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j l : Fin d ↦
    if (j : ℕ) ≤ (l : ℕ) + 1 then
      Real.Gamma (z - 2 * (l : ℝ)) /
        (((l + 1 - j : ℕ).factorial : ℝ) * Real.Gamma (z + 1 - j - l))
    else 0
  let L : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i k : Fin d ↦
    if i = k then (((k : ℕ) + 1 : ℝ) * (z - k))⁻¹
    else if (i : ℕ) = (k : ℕ) + 1 then 1 else 0
  let V : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun k l : Fin d ↦
    if (k : ℕ) ≤ (l : ℕ) then
      ((((k : ℕ) + 1 : ℝ) * (z - k) * ∏ j ∈ range k, ((l - j : ℕ) : ℝ))) /
        ((((l + 1 : ℕ).factorial : ℝ) * (z - l) *
          ∏ t ∈ range (l - k), (z - 2 * (l : ℝ) + t)))
    else 0
  have hz_k : ∀ k : Fin d, 0 < z - k := fun k ↦ by
    have := hz_low k; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hB_eq : B = L * V := by
    ext i l
    have hzk_l : z - l ≠ 0 := (hz_k l).ne'
    have hzl_fac : ((l + 1 : ℕ).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hprod_t : ∀ u, ∏ t ∈ range u, (z - 2 * (l : ℝ) + t) ≠ 0 := fun u ↦
      prod_ne_zero_iff.mpr fun t _ ↦ by linarith [hz_low l, Nat.cast_nonneg (α := ℝ) t]
    have hB_entry : B i l = if (i : ℕ) ≤ (l : ℕ) + 1 then
        (((l + 1 - i : ℕ).factorial : ℝ) * ∏ t ∈ range (l + 1 - i), (z - 2 * (l : ℝ) + t))⁻¹
      else 0 := by
      simp only [B, Matrix.of_apply]
      split_ifs with hle
      · rw [show z + 1 - (i : ℝ) - l = (z - 2 * (l : ℝ)) + ((l + 1 - i : ℕ) : ℝ) by
            rw [Nat.cast_sub hle]; push_cast; ring,
          gamma_add_nat_eq_prod_mul (hz_low l)]
        have hgl : Real.Gamma (z - 2 * (l : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (hz_low l)).ne'
        field_simp [hgl, hprod_t _, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
      · rfl
    rw [hB_entry, Matrix.mul_apply]
    by_cases hilt : (l : ℕ) + 1 < i
    · rw [ite_eq_right (not_le.mpr hilt)]
      symm
      refine sum_eq_zero fun k _ ↦ ?_
      simp only [L, V, Matrix.of_apply]; split_ifs <;> simp_all <;> omega
    · have hle : (i : ℕ) ≤ (l : ℕ) + 1 := not_lt.mp hilt
      rw [ite_eq_left hle]
      rcases eq_or_lt_of_le (Nat.zero_le (i : ℕ)) with hi0 | hipos
      · have h0d : 0 < d := by have := i.isLt; omega
        obtain rfl : i = ⟨0, h0d⟩ := Fin.ext hi0.symm
        rw [sum_eq_single ⟨0, h0d⟩]
        · simp only [L, V, Matrix.of_apply, ite_true]
          rw [ite_eq_left (Nat.zero_le _)]
          simp only [Nat.cast_zero, sub_zero, range_zero, prod_empty, mul_one, Nat.sub_zero]
          rw [show ∏ t ∈ range (l + 1), (z - 2 * (l : ℝ) + t) =
              (∏ t ∈ range l, (z - 2 * (l : ℝ) + t)) * (z - l) by rw [prod_range_succ]; ring_nf]
          have hz0 : z ≠ 0 := by simpa using (hz_k ⟨0, h0d⟩).ne'
          field_simp [hzl_fac, hzk_l, hprod_t l, hz0]
        · intro k _ hkne
          simp only [L, Matrix.of_apply]
          rw [ite_eq_right hkne.symm, ite_eq_right (by intro h; simp at h), zero_mul]
        · intro h; exact absurd (mem_univ _) h
      · rcases eq_or_lt_of_le hle with hil | hilt'
        · let k₀ : Fin d := ⟨l, l.isLt⟩
          rw [sum_eq_single k₀]
          · simp only [L, V, Matrix.of_apply]
            have hne : i ≠ k₀ := fun h ↦ by simp [k₀] at h; omega
            have hpf : (∏ j ∈ range l, ((l - j : ℕ) : ℝ)) = ((l : ℕ).factorial : ℝ) := by
              simpa using prod_sub_range_mul_factorial l l le_rfl
            rw [ite_eq_right hne, ite_eq_left hil, ite_eq_left (le_refl (l : ℕ)),
              Nat.sub_self, range_zero, prod_empty, mul_one, hpf, Nat.factorial_succ,
              show (l : ℕ) + 1 - i = 0 by omega, Nat.factorial_zero, Nat.cast_one, range_zero,
              prod_empty, mul_one, inv_one, one_mul]
            simp only [k₀]; push_cast; field_simp [hzk_l, hzl_fac]
          · intro k _ hkne
            simp only [L, V, Matrix.of_apply]
            by_cases h1 : i = k
            · rw [ite_eq_left h1]; subst h1; rw [ite_eq_right (by omega), mul_zero]
            · rw [ite_eq_right h1,
                ite_eq_right (fun h ↦ hkne (Fin.ext (by simp [k₀]; omega))), zero_mul]
          · intro h; exact absurd (mem_univ _) h
        · have hil_le : (i : ℕ) ≤ l := Nat.lt_succ_iff.mp hilt'
          let a := (i : ℕ) - 1
          have ha_lt : a < l := by omega
          have hi_eq : (i : ℕ) = a + 1 := by omega
          let k₁ : Fin d := ⟨a, by omega⟩
          have hsum2 : (∑ k : Fin d, L i k * V k l) = L i k₁ * V k₁ l + L i i * V i l := by
            rw [← add_sum_erase univ _ (mem_univ k₁),
              ← add_sum_erase (univ.erase k₁) _
                (mem_erase.mpr ⟨Fin.ne_of_val_ne (by simp [k₁]; omega), mem_univ i⟩)]
            have h0 : ∑ k ∈ (univ.erase k₁).erase i, L i k * V k l = 0 :=
              sum_eq_zero fun k hk ↦ by
                have hne1 : k ≠ k₁ := (mem_erase.mp (mem_erase.mp hk).2).1
                have hne2 : k ≠ i := (mem_erase.mp hk).1
                simp only [L, Matrix.of_apply]
                rw [ite_eq_right hne2.symm,
                  ite_eq_right (fun h ↦ hne1 (Fin.ext (by simp [k₁]; omega))), zero_mul]
            rw [h0, add_zero]
          rw [hsum2]; simp only [L, V, Matrix.of_apply, ite_true]
          rw [ite_eq_right (Fin.ne_of_val_ne (by simp [k₁]; omega)), ite_eq_left hi_eq,
            ite_eq_left (by simp [k₁]; omega), ite_eq_left hil_le, one_mul,
            show (l : ℕ) + 1 - i = l - a by omega]
          simp only [k₁]
          have hpt_a : (∏ t ∈ range (l - a), (z - 2 * (l : ℝ) + t)) =
              (∏ t ∈ range (l - i), (z - 2 * (l : ℝ) + t)) * (z - l - a - 1) := by
            rw [show (l : ℕ) - a = (l - i) + 1 by omega, prod_range_succ,
              Nat.cast_sub hil_le, hi_eq]
            push_cast; ring_nf
          have hpa_i : (∏ j ∈ range i, ((l - j : ℕ) : ℝ)) =
              (∏ j ∈ range a, ((l - j : ℕ) : ℝ)) * ((l - a : ℕ) : ℝ) := by
            rw [hi_eq, prod_range_succ]
          have hfp_a : ((a : ℕ) + 1 : ℝ) * (z - a) + ((l - a : ℕ) : ℝ) * (z - l - a - 1) =
              ((l : ℕ) + 1 : ℝ) * (z - l) := by rw [Nat.cast_sub ha_lt.le]; ring
          have hfl_a : ((l + 1 : ℕ).factorial : ℝ) =
              ((l : ℕ) + 1 : ℝ) * ((l : ℕ).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hl1_ne : ((l : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          have hi1_ne : ((i : ℕ) + 1 : ℝ) ≠ 0 := by positivity
          have hfac : ∀ m : ℕ, (m.factorial : ℝ) ≠ 0 := fun m ↦
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          have hpa_ne : (∏ j ∈ range a, ((l - j : ℕ) : ℝ)) ≠ 0 :=
            prod_ne_zero_iff.mpr fun j hj ↦ Nat.cast_ne_zero.mpr (by have := mem_range.mp hj; omega)
          have hcancel1 : (∏ j ∈ range a, ((l - j : ℕ) : ℝ)) / ((l + 1 : ℕ).factorial : ℝ) =
              (((l : ℕ) + 1 : ℝ) * ((l - a : ℕ).factorial : ℝ))⁻¹ := by
            rw [hfl_a, ← prod_sub_range_mul_factorial l a ha_lt.le]
            field_simp [hl1_ne, hfac, hpa_ne]
          have hzla : z - l - a - 1 ≠ 0 := by
            have : (a : ℝ) + 1 ≤ l := by exact_mod_cast ha_lt
            linarith [hz_low l]
          rw [hpa_i, hpt_a]
          symm
          calc _ = ((∏ j ∈ range a, ((l - j : ℕ) : ℝ)) / ((l + 1 : ℕ).factorial : ℝ)) *
                ((((a : ℕ) + 1 : ℝ) * (z - a) + ((l - a : ℕ) : ℝ) * (z - l - a - 1)) /
                  ((z - l) * ((∏ t ∈ range (l - i), (z - 2 * (l : ℝ) + t)) *
                    (z - l - a - 1)))) := by
                field_simp [hzl_fac, hzk_l, hprod_t (l - i), hi1_ne, (hz_k i).ne', hzla]
            _ = (((l : ℕ) + 1 : ℝ) * ((l - a : ℕ).factorial : ℝ))⁻¹ *
                ((((l : ℕ) + 1 : ℝ) * (z - l)) /
                  ((z - l) * ∏ t ∈ range (l - a), (z - 2 * (l : ℝ) + t))) := by
                rw [hcancel1, hfp_a, hpt_a]
            _ = _ := by rw [hpt_a]; field_simp [hl1_ne, hfac, hzk_l, hprod_t (l - i), hzla]
  have hL_det : L.det = ∏ l ∈ range d, (((l + 1 : ℕ) : ℝ) * (z - l))⁻¹ := by
    rw [Matrix.det_of_isLowerTriangular L fun i k hik ↦ by
      simp only [L, Matrix.of_apply]
      have hlt : (i : ℕ) < k := OrderDual.toDual_lt_toDual.mp hik
      rw [ite_eq_right (Fin.ne_of_val_ne (by omega)), ite_eq_right (by omega)]]
    trans ∏ i : Fin d, (((i.1 + 1 : ℕ) : ℝ) * (z - i.1))⁻¹
    · exact prod_congr rfl fun i _ ↦ by
        simp only [L, Matrix.of_apply, ite_true, Nat.cast_add, Nat.cast_one]
    · exact Fin.prod_univ_eq_prod_range (fun l ↦ (((l + 1 : ℕ) : ℝ) * (z - l))⁻¹) d
  have hV_det : V.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := V) fun k l hlk ↦ by
      simp only [V, Matrix.of_apply]
      exact ite_eq_right (not_le.mpr (Fin.lt_def.mp hlk))]
    refine prod_eq_one fun l _ ↦ ?_
    simp only [V, Matrix.of_apply]
    have hpf : (∏ j ∈ range l, ((l - j : ℕ) : ℝ)) = ((l : ℕ).factorial : ℝ) := by
      simpa using prod_sub_range_mul_factorial l l le_rfl
    rw [ite_eq_left (le_refl (l : ℕ)), Nat.sub_self, range_zero, prod_empty, mul_one, hpf,
      Nat.factorial_succ]
    push_cast
    have hl1 : ((l : ℕ) + 1 : ℝ) ≠ 0 := by positivity
    field_simp [(hz_k l).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _), hl1]
  change B.det = _
  rw [hB_eq, Matrix.det_mul, hL_det, hV_det, mul_one]

private noncomputable def jacobiT (γ₁ γ₂ : ℝ) (m r : ℕ) : ℝ :=
  if r ≤ m then
    ((Real.Gamma (m + γ₁ + 1) * (m.factorial : ℝ)) /
        (Real.Gamma (r + γ₁ + 1) * (r.factorial : ℝ))) *
      Real.Gamma (2 * r + γ₁ + γ₂ + 2) /
      ((Nat.factorial (m - r) : ℝ) * Real.Gamma (m + r + γ₁ + γ₂ + 2))
  else 0

private lemma jacobiT_self {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (m : ℕ) :
    jacobiT γ₁ γ₂ m m = 1 := by
  simp only [jacobiT, ite_eq_left (le_refl m), Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
    one_mul]
  have hg1 : Real.Gamma ((m : ℝ) + γ₁ + 1) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hg2 : Real.Gamma (2 * (m : ℝ) + γ₁ + γ₂ + 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) m])).ne'
  have hmf : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [div_self (mul_ne_zero hg1 hmf), one_mul,
    show (m : ℝ) + (m : ℝ) + γ₁ + γ₂ + 2 = 2 * (m : ℝ) + γ₁ + γ₂ + 2 by ring, div_self hg2]

private lemma jacobiPsiCoeff_eq_det_T {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n : ℕ} {μ ν₀ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hν₀ : ν₀ ∈ μ.subdiagrams) :
    MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν₀ =
      (Matrix.of fun j k : Fin n ↦ jacobiT γ₁ γ₂ (μ.betaNumber n j) (ν₀.betaNumber n k)).det := by
  classical
  let coeffT : YoungDiagram → ℝ := fun ν ↦
    (Matrix.of fun j k : Fin n ↦ jacobiT γ₁ γ₂ (μ.betaNumber n j) (ν.betaNumber n k)).det
  have hT : ∀ m, (Polynomial.X : ℝ[X]) ^ m =
      ∑ r ∈ range (m + 1),
        Polynomial.C (jacobiT γ₁ γ₂ m r) * Polynomial.monicUnitJacobi γ₁ γ₂ r := by
    intro m
    rw [Polynomial.X_pow_eq_sum_monicUnitJacobi hγ₁ hγ₂ m]
    exact sum_congr rfl fun r hr ↦ by
      simp [jacobiT, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  have h1 := MvPolynomial.diagramSchurPoly_eq_sum_multivariateJacobi hγ₁ hγ₂ hμ
  have h2 := MvPolynomial.diagramSchurPoly_eq_sum_multivariateMonicPoly
    (Polynomial.monicUnitJacobi γ₁ γ₂)
    (fun k ↦ (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k).le) (jacobiT γ₁ γ₂) hT
    (fun m r h ↦ ite_eq_right (not_le.mpr h)) hμ
  simp_rw [← MvPolynomial.multivariateJacobi_def] at h2
  have hdiff : ∑ ν ∈ μ.subdiagrams,
      (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν) •
        MvPolynomial.multivariateJacobi γ₁ γ₂ n ν = 0 := by
    simp_rw [sub_smul, sum_sub_distrib, ← h1]
    change TauCeti.diagramSchurPoly n ℝ μ -
      ∑ ν ∈ μ.subdiagrams,
        (Matrix.of fun j k : Fin n ↦ jacobiT γ₁ γ₂ (μ.betaNumber n j) (ν.betaNumber n k)).det •
          MvPolynomial.multivariateJacobi γ₁ γ₂ n ν = 0
    rw [← h2, sub_self]
  let μJ := opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n
  have hint : ∀ ν : YoungDiagram, Integrable (fun x : Fin n → ℝ ↦
      (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν) *
        (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) *
         MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀))) μJ := fun ν ↦
    ((integrable_eval_ope_real measurableSet_Icc (fun _ hx ↦ jueWeight_nonneg hx)
      (isMonicOrthogonalOn_jue hγ₁ hγ₂) n
      (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν *
        MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀)).const_mul
        (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hzero_int : ∫ x : Fin n → ℝ, ∑ ν ∈ μ.subdiagrams,
      (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν) *
        (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) *
         MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀)) ∂μJ = 0 := by
    have h : ∀ x : Fin n → ℝ,
        ∑ ν ∈ μ.subdiagrams, (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν) *
          (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) *
           MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀)) = 0 := by
      intro x
      have hx := congrArg (fun p ↦ MvPolynomial.eval x p *
        MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀)) hdiff
      simpa [map_sum, Algebra.smul_def, sum_mul, mul_assoc] using hx
    simp [h]
  rw [integral_finsetSum _ fun ν _ ↦ hint ν] at hzero_int
  have hν₀_col : ν₀.colLen 0 ≤ n :=
    (YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hν₀) 0).trans hμ
  have hterm : ∀ ν ∈ μ.subdiagrams,
      (∫ x : Fin n → ℝ, (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν - coeffT ν) *
        (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) *
         MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν₀)) ∂μJ) =
      if ν = ν₀ then (MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n μ ν₀ - coeffT ν₀) *
        ∏ j : Fin n, jueNormSq γ₁ γ₂ (ν₀.betaNumber n j) / jueNormSq γ₁ γ₂ (n - 1 - j)
      else 0 := by
    intro ν hν
    have hν_col := (YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hν) 0).trans hμ
    rw [integral_const_mul, integral_multivariateJacobi_mul_opeEigenMeasure hγ₁ hγ₂ hν_col hν₀_col]
    split_ifs with h <;> simp [h]
  rw [sum_congr rfl hterm, sum_eq_single ν₀ (fun _ _ h ↦ ite_eq_right h) (fun h ↦ absurd hν₀ h),
    ite_eq_left rfl] at hzero_int
  have hnorm_pos : 0 < ∏ j : Fin n,
      jueNormSq γ₁ γ₂ (ν₀.betaNumber n j) / jueNormSq γ₁ γ₂ (n - 1 - j) :=
    prod_pos fun j _ ↦ div_pos
      (by
        rw [jueNormSq_def]
        exact Polynomial.monicShiftedJacobiNormSq_pos (by linarith) (by linarith) _)
      (by
        rw [jueNormSq_def]
        exact Polynomial.monicShiftedJacobiNormSq_pos (by linarith) (by linarith) _)
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero_int).resolve_right hnorm_pos.ne')

/-- Exact evaluation of `MvPolynomial.jacobiPsiCoeff` between single-column shapes `(1^r)` and
`(1^s)` for `s ≤ r ≤ n`, `-1 < γ₁`, `-1 < γ₂` (pole-free finite-product form). -/
theorem jacobiPsiCoeff_ones_ones {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {s r n : ℕ}
    (hsr : s ≤ r) (hrn : r ≤ n) :
    MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) =
      (((n - s).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        (Real.Gamma ((n - s : ℕ) + γ₁ + 1) / Real.Gamma ((n - r : ℕ) + γ₁ + 1)) *
        (((r - s).factorial : ℝ)⁻¹ *
          ∏ l ∈ range (r - s), (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ - l)⁻¹) := by
  let μ := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)
  let ν := YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)
  have hμ_col : μ.colLen 0 ≤ n := by rw [colLen_zero_ofPartition_ones]; exact hrn
  have hν_mem : ν ∈ μ.subdiagrams :=
    YoungDiagram.mem_subdiagrams.mpr (ofPartition_ones_le_iff.mpr hsr)
  rw [jacobiPsiCoeff_eq_det_T hγ₁ hγ₂ hμ_col hν_mem]
  have hbeta_μ : ∀ j : Fin n, μ.betaNumber n j = if (j : ℕ) < r then n - j else n - 1 - j :=
    fun j ↦ by rw [YoungDiagram.betaNumber_def, rowLen_ofPartition_ones]; split_ifs <;> omega
  have hbeta_ν : ∀ k : Fin n, ν.betaNumber n k = if (k : ℕ) < s then n - k else n - 1 - k :=
    fun k ↦ by rw [YoungDiagram.betaNumber_def, rowLen_ofPartition_ones]; split_ifs <;> omega
  let e : Fin s ⊕ (Fin (r - s) ⊕ Fin (n - r)) ≃ Fin n :=
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans
      (finSumFinEquiv.trans (finCongr (by omega)))
  rw [← Matrix.det_submatrix_equiv_self e]
  let M : Matrix (Fin s ⊕ (Fin (r - s) ⊕ Fin (n - r)))
      (Fin s ⊕ (Fin (r - s) ⊕ Fin (n - r))) ℝ :=
    (Matrix.of fun j k : Fin n ↦ jacobiT γ₁ γ₂ (μ.betaNumber n j) (ν.betaNumber n k)).submatrix e e
  have hM21 : M.submatrix Sum.inr Sum.inl = 0 := by
    ext (j₂ | j₃) k₁
    · simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply, hbeta_μ, hbeta_ν,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, Sum.map_inr, id_eq,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [ite_eq_left k₁.isLt, ite_eq_left (show s + j₂ < r by omega)]
      exact ite_eq_right (by have := k₁.isLt; omega)
    · simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply, hbeta_μ, hbeta_ν,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, Sum.map_inr, id_eq,
        finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, finCongr_apply, Fin.val_cast,
        Fin.val_castAdd, Fin.val_natAdd]
      rw [ite_eq_left k₁.isLt, ite_eq_right (show ¬ (s + (r - s + j₃) < r) by omega)]
      exact ite_eq_right (by have := k₁.isLt; omega)
  have hM11 : (M.submatrix Sum.inl Sum.inl).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun j₁ k₁ hjk ↦ by
      simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, hbeta_μ, hbeta_ν,
        Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, id_eq,
        finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
      rw [ite_eq_left k₁.isLt, ite_eq_left (j₁.isLt.trans_le hsr)]
      exact ite_eq_right (by have h := Fin.lt_def.mp hjk; dsimp only [id] at h; omega)]
    refine prod_eq_one fun j₁ _ ↦ ?_
    simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, hbeta_μ, hbeta_ν,
      Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl, id_eq,
      finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    rw [ite_eq_left j₁.isLt, ite_eq_left (j₁.isLt.trans_le hsr)]
    exact jacobiT_self hγ₁ hγ₂ _
  have hM_split : M = Matrix.fromBlocks (M.submatrix Sum.inl Sum.inl)
      (M.submatrix Sum.inl Sum.inr) 0 (M.submatrix Sum.inr Sum.inr) := by
    ext (j | j) (k | k) <;> simp [← hM21]
  let M22 := M.submatrix Sum.inr Sum.inr
  have hM22_21 : M22.submatrix Sum.inr Sum.inl = 0 := by
    ext j₃ k₂
    simp only [M22, M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.zero_apply,
      hbeta_μ, hbeta_ν, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, Fin.val_castAdd]
    rw [ite_eq_right (show ¬ (s + (r - s + j₃) < r) by omega),
      ite_eq_right (show ¬ (s + k₂ < s) by omega)]
    exact ite_eq_right (by have := k₂.isLt; omega)
  have hM22_33 : (M22.submatrix Sum.inr Sum.inr).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular fun j₃ k₃ hjk ↦ by
      simp only [M22, M, e, Matrix.submatrix_apply, Matrix.of_apply, hbeta_μ, hbeta_ν,
        Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      rw [ite_eq_right (show ¬ (s + (r - s + j₃) < r) by omega),
        ite_eq_right (show ¬ (s + (r - s + k₃) < s) by omega)]
      exact ite_eq_right (by have h := Fin.lt_def.mp hjk; dsimp only [id] at h; omega)]
    refine prod_eq_one fun j₃ _ ↦ ?_
    simp only [M22, M, e, Matrix.submatrix_apply, Matrix.of_apply, hbeta_μ, hbeta_ν,
      Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right,
      finCongr_apply, Fin.val_cast, Fin.val_natAdd]
    rw [ite_eq_right (show ¬ (s + (r - s + j₃) < r) by omega),
      ite_eq_right (show ¬ (s + (r - s + j₃) < s) by omega)]
    exact jacobiT_self hγ₁ hγ₂ _
  have hM22_split : M22 = Matrix.fromBlocks (M22.submatrix Sum.inl Sum.inl)
      (M22.submatrix Sum.inl Sum.inr) 0 (M22.submatrix Sum.inr Sum.inr) := by
    ext (j | j) (k | k) <;> simp [← hM22_21]
  change M.det = _
  rw [hM_split, Matrix.det_fromBlocks_zero₂₁, hM11, one_mul]
  change M22.det = _
  rw [hM22_split, Matrix.det_fromBlocks_zero₂₁, hM22_33, mul_one]
  let d := r - s
  let f : ℕ → ℝ := fun m ↦ Real.Gamma ((m : ℝ) + γ₁ + 1) * (m.factorial : ℝ)
  let rowW : Fin d → ℝ := fun j ↦ f (n - s - j)
  let colW : Fin d → ℝ := fun l ↦ (f (n - s - 1 - l))⁻¹
  let z : ℝ := 2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂
  let B₀ : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j l : Fin d ↦
    if (j : ℕ) ≤ (l : ℕ) + 1 then Real.Gamma (z - 2 * (l : ℝ)) /
      (((l + 1 - j : ℕ).factorial : ℝ) * Real.Gamma (z + 1 - j - l))
    else 0
  have hB_fac :
      M22.submatrix Sum.inl Sum.inl = Matrix.diagonal rowW * B₀ * Matrix.diagonal colW := by
    ext j l
    simp only [M22, M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.mul_diagonal,
      Matrix.diagonal_mul, hbeta_μ, hbeta_ν, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, finCongr_apply, Fin.val_cast,
      Fin.val_natAdd, Fin.val_castAdd]
    rw [ite_eq_left (show s + j < r by omega), ite_eq_right (show ¬ (s + l < s) by omega)]
    have hj_ns : (j : ℕ) ≤ n - s := by omega
    have hl_ns : (l : ℕ) + 1 ≤ n - s := by omega
    have hle_iff : n - 1 - (s + l) ≤ n - (s + j) ↔ (j : ℕ) ≤ (l : ℕ) + 1 := by omega
    by_cases hjl : (j : ℕ) ≤ (l : ℕ) + 1
    · simp only [jacobiT, B₀, Matrix.of_apply, rowW, colW, f]
      rw [ite_eq_left (hle_iff.mpr hjl), ite_eq_left hjl,
        show n - (s + j) = n - s - j by omega, show n - 1 - (s + l) = n - s - 1 - l by omega,
        show n - s - j - (n - s - 1 - l) = l + 1 - j by omega]
      have hhl : ((n - s - 1 - l : ℕ) : ℝ) = ((n - s : ℕ) : ℝ) - l - 1 := by
        rw [show n - s - 1 - l = n - s - (l + 1) by omega, Nat.cast_sub hl_ns]; push_cast; ring
      have harg1 : (2 * ((n - s - 1 - l : ℕ) : ℝ) + γ₁ + γ₂ + 2) = z - 2 * (l : ℝ) := by
        rw [hhl]; dsimp only [z]; ring
      have harg2 : ((n - s - j : ℕ) : ℝ) + ((n - s - 1 - l : ℕ) : ℝ) + γ₁ + γ₂ + 2 =
          z + 1 - j - l := by
        rw [hhl, Nat.cast_sub hj_ns]; dsimp only [z]; ring
      rw [harg1, harg2]; ring
    · simp only [jacobiT, B₀, Matrix.of_apply]
      rw [ite_eq_right (mt hle_iff.mp hjl), ite_eq_right hjl, mul_zero, zero_mul]
  rw [hB_fac, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  have htel : (∏ j : Fin d, rowW j) * (∏ l : Fin d, colW l) =
      (((n - s).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        (Real.Gamma ((n - s : ℕ) + γ₁ + 1) / Real.Gamma ((n - r : ℕ) + γ₁ + 1)) := by
    have hprod_eq : (∏ j : Fin d, rowW j) * (∏ l : Fin d, colW l) =
        ∏ i ∈ range d, f (n - s - i) * (f (n - s - (i + 1)))⁻¹ := by
      rw [← prod_mul_distrib]
      simp only [rowW, colW]
      rw [Fin.prod_univ_eq_prod_range (fun i ↦ f (n - s - i) * (f (n - s - 1 - i))⁻¹) d]
      exact prod_congr rfl fun i _ ↦ by rw [show n - s - 1 - i = n - s - (i + 1) by omega]
    have hfne : ∀ i ≤ d, f (n - s - i) ≠ 0 := fun i _ ↦
      mul_ne_zero
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - s - i)])).ne'
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    rw [hprod_eq, prod_range_mul_inv_telescope (fun i ↦ f (n - s - i)) d hfne,
      show n - s - d = n - r by omega, Nat.sub_zero]
    simp only [f]
    have hg1 : Real.Gamma ((n - r : ℕ) + γ₁ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - r)])).ne'
    field_simp [hg1, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]
  have hz_low : ∀ l : Fin d, 0 < z - 2 * (l : ℝ) := fun l ↦ by
    have : (l : ℝ) + 1 ≤ ((n - s : ℕ) : ℝ) := by
      exact_mod_cast (by omega : (l : ℕ) + 1 ≤ n - s)
    dsimp [z]; linarith
  rw [mul_assoc, mul_comm B₀.det, ← mul_assoc, htel, jacobi_lu_block_det hz_low]
  simp_rw [mul_inv]
  rw [prod_mul_distrib, prod_inv_distrib, ← Finset.prod_natCast,
    Finset.prod_range_add_one_eq_factorial]

/-- Gamma-ratio form of `jacobiPsiCoeff_ones_ones` when
`s < r ∨ r < n ∨ γ₁ + γ₂ + 1 ≠ 0`. -/
theorem jacobiPsiCoeff_ones_ones_eq_gamma_div {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {s r n : ℕ} (hsr : s ≤ r) (hrn : r ≤ n) (hcond : s < r ∨ r < n ∨ γ₁ + γ₂ + 1 ≠ 0) :
    MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) =
      (((n - s).factorial : ℝ) / ((n - r).factorial : ℝ)) *
        (Real.Gamma ((n - s : ℕ) + γ₁ + 1) / Real.Gamma ((n - r : ℕ) + γ₁ + 1)) *
        (((r - s).factorial : ℝ)⁻¹ *
          (Real.Gamma (2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1) /
            Real.Gamma (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1))) := by
  rw [jacobiPsiCoeff_ones_ones hγ₁ hγ₂ hsr hrn]
  congr 2
  rcases eq_or_lt_of_le hsr with rfl | hlt
  · simp only [Nat.sub_self, range_zero, prod_empty]
    have hx : 2 * (n : ℝ) - s - s + γ₁ + γ₂ + 1 = 2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1 := by
      rw [Nat.cast_sub hrn]; ring
    have hne : 2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
      rcases hcond with h1 | h2 | h3
      · omega
      · have hle : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - s)
        linarith
      · rcases eq_or_lt_of_le hrn with rfl | hlt'
        · simpa using h3
        · have hle : (1 : ℝ) ≤ ((n - s : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - s)
          linarith
    have hgp : 0 < Real.Gamma (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 2) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - s)])
    have hrec : Real.Gamma (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 2) =
        (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1) *
          Real.Gamma (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1) := by
      rw [show 2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 2 =
        (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1) + 1 by ring]
      exact Real.Gamma_add_one hne
    have hgne : Real.Gamma (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := fun h ↦ by
      rw [h, mul_zero] at hrec; linarith
    rw [hx, div_self hgne]
  · have hpos : 0 < 2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1 := by
      have h1 : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h2 : (s : ℝ) + 1 ≤ r := by exact_mod_cast hlt
      linarith
    have hsum : 2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ + 1 =
        (2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1) + ((r - s : ℕ) : ℝ) := by
      rw [Nat.cast_sub (hsr.trans hrn), Nat.cast_sub hsr]; ring
    rw [hsum, gamma_add_nat_eq_prod_mul hpos (r - s),
      ← Finset.prod_range_reflect (fun t ↦ 2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1 + t) (r - s)]
    have hprod_eq : (∏ l ∈ range (r - s),
        (2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1 + ((r - s - 1 - l : ℕ) : ℝ))) =
        ∏ l ∈ range (r - s), (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ - l) := by
      refine prod_congr rfl fun l hl ↦ ?_
      have hlr : l + 1 ≤ r - s := mem_range.mp hl
      rw [show r - s - 1 - l = r - s - (l + 1) by omega,
        Nat.cast_sub hlr, Nat.cast_sub (hsr.trans hrn), Nat.cast_sub hsr]
      push_cast; ring
    have hprod_ne : (∏ l ∈ range (r - s), (2 * ((n - s : ℕ) : ℝ) + γ₁ + γ₂ - l)) ≠ 0 :=
      prod_ne_zero_iff.mpr fun l hl ↦ by
        have : (l : ℝ) + 1 ≤ ((n - s : ℕ) : ℝ) := by
          exact_mod_cast (by have := mem_range.mp hl; omega : l + 1 ≤ n - s)
        linarith
    have hgne : Real.Gamma (2 * (n : ℝ) - r - s + γ₁ + γ₂ + 1) ≠ 0 :=
      (Real.Gamma_pos_of_pos hpos).ne'
    rw [hprod_eq, prod_inv_distrib]
    field_simp [hprod_ne, hgne]

/-- Expansion of `MvPolynomial.esymm (Fin n) ℝ r` in single-column multivariate Jacobi
polynomials (Sec. 5, eq. (5.21)). -/
theorem esymm_eq_sum_multivariateJacobi_ones {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.esymm (Fin n) ℝ r =
      ∑ j ∈ range (r + 1),
        MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)) •
          MvPolynomial.multivariateJacobi γ₁ γ₂ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j)) := by
  have hcol : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 ≤ n := by
    rw [colLen_zero_ofPartition_ones]; exact hr
  have hsch := MvPolynomial.diagramSchurPoly_eq_sum_multivariateJacobi hγ₁ hγ₂ hcol
  rw [TauCeti.diagramSchurPoly_eq_esymm_of_rowLen_le_one
      (YoungDiagram.rowLen_ofPartition_ones_le_one r 0),
    YoungDiagram.card_ofPartition] at hsch
  simpa [sum_subdiagrams_ofPartition_ones] using hsch

private lemma integral_eval_multivariateJacobi_jue_bot {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    {n : ℕ} {ν : YoungDiagram} [Decidable (ν = ⊥)] (hν : ν.colLen 0 ≤ n) :
    ∫ x : Fin n → ℝ, (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) : ℂ)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      if ν = ⊥ then 1 else 0 := by
  have hreal := integral_multivariateJacobi_mul_opeEigenMeasure hγ₁ hγ₂ hν
    (by simp : (⊥ : YoungDiagram).colLen 0 ≤ n)
  have hbot : ∀ x : Fin n → ℝ,
      MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ⊥) = 1 := fun x ↦ by
    rw [MvPolynomial.multivariateJacobi_bot hγ₁ hγ₂ n, map_one]
  simp_rw [hbot, mul_one] at hreal
  have hdiv1 : (∏ j : Fin n,
      jueNormSq γ₁ γ₂ ((⊥ : YoungDiagram).betaNumber n j) / jueNormSq γ₁ γ₂ (n - 1 - j)) = 1 :=
    prod_eq_one fun j _ ↦ by
      rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_bot, zero_add]
      exact div_self (by
        rw [jueNormSq_def]
        exact (Polynomial.monicShiftedJacobiNormSq_pos (by linarith) (by linarith) _).ne')
  have hfn : (fun x : Fin n → ℝ ↦
      (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν) : ℂ)) =
      fun x ↦ RCLike.ofReal (K := ℂ)
        (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν)) := rfl
  rw [hfn, integral_ofReal, hreal]
  change ((if ν = ⊥ then _ else 0 : ℝ) : ℂ) = _
  split_ifs with h
  · subst h; rw [hdiv1, Complex.ofReal_one]
  · simp

/-- Expectation of a single JUE secular coefficient `𝔼_N^{(J)}[e_r(x)]`
(pole-free product form). -/
theorem integral_esymm_opeEigenMeasure_jue {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    (n r : ℕ) :
    ∫ x : Fin n → ℝ, MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      if r ≤ n then
        ((((n.factorial : ℝ) / ((n - r).factorial : ℝ)) *
          (Real.Gamma ((n : ℝ) + γ₁ + 1) / Real.Gamma ((n - r : ℕ) + γ₁ + 1)) *
          ((r.factorial : ℝ)⁻¹ *
            ∏ l ∈ range r, (2 * (n : ℝ) + γ₁ + γ₂ - l)⁻¹) : ℝ) : ℂ)
      else 0 := by
  classical
  by_cases hrn : r ≤ n
  · rw [ite_eq_left hrn]
    have he := congrArg (MvPolynomial.map Complex.ofRealHom)
      (esymm_eq_sum_multivariateJacobi_ones hγ₁ hγ₂ hrn)
    rw [MvPolynomial.map_esymm] at he
    let c (j : ℕ) : ℝ := MvPolynomial.jacobiPsiCoeff γ₁ γ₂ n
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))
    have hfn : ∀ x : Fin n → ℝ,
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r) =
        ∑ j ∈ range (r + 1), (c j : ℂ) *
          (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))) : ℂ) := by
      intro x
      rw [he, map_sum, map_sum]
      exact sum_congr rfl fun j _ ↦ aeval_ofReal_smul x (c j) _
    simp_rw [hfn]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_ope measurableSet_Icc
      (fun _ hx ↦ jueWeight_nonneg hx) (isMonicOrthogonalOn_jue hγ₁ hγ₂) n _).const_mul _]
    have hterm : ∀ j ∈ range (r + 1),
        (∫ x : Fin n → ℝ, (c j : ℂ) *
          (MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones j))) : ℂ)
          ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n)) =
        if j = 0 then (c 0 : ℂ) else 0 := by
      intro j hj
      have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [integral_const_mul, integral_eval_multivariateJacobi_jue_bot hγ₁ hγ₂
        (by rw [colLen_zero_ofPartition_ones]; omega), ofPartition_ones_eq_bot_iff]
      split_ifs with h
      · subst h; simp
      · simp
    rw [sum_congr rfl hterm, sum_eq_single 0 (fun _ _ h ↦ ite_eq_right h)
      (fun h ↦ absurd (mem_range.mpr (Nat.zero_lt_succ r)) h), ite_eq_left rfl]
    simp only [c, jacobiPsiCoeff_ones_ones hγ₁ hγ₂ (Nat.zero_le r) hrn, Nat.sub_zero]
  · rw [ite_eq_right hrn, MvPolynomial.esymm_eq_sum_monomial,
      powersetCard_eq_empty.mpr (by simpa using not_le.mp hrn), sum_empty]
    simp only [map_zero, integral_zero]

/-- Gamma-ratio form of `integral_esymm_opeEigenMeasure_jue` when `r ≤ n` and
`1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0` (eq. (5.22)). -/
theorem integral_esymm_opeEigenMeasure_jue_eq_gamma_div {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) {n r : ℕ} (hr : r ≤ n) (hcond : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0) :
    ∫ x : Fin n → ℝ, MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ r)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      ((((n.factorial : ℝ) / ((n - r).factorial : ℝ)) *
        (Real.Gamma ((n : ℝ) + γ₁ + 1) / Real.Gamma ((n - r : ℕ) + γ₁ + 1)) *
        ((r.factorial : ℝ)⁻¹ *
          (Real.Gamma (2 * (n : ℝ) - r + γ₁ + γ₂ + 1) /
            Real.Gamma (2 * (n : ℝ) + γ₁ + γ₂ + 1))) : ℝ) : ℂ) := by
  have hcond' : 0 < r ∨ r < n ∨ γ₁ + γ₂ + 1 ≠ 0 := by
    rcases hcond with hn | hc
    · by_cases hr0 : r = 0
      · right; left; omega
      · left; omega
    · right; right; exact hc
  have hgam := jacobiPsiCoeff_ones_ones_eq_gamma_div hγ₁ hγ₂ (Nat.zero_le r) hr hcond'
  have hprod := jacobiPsiCoeff_ones_ones hγ₁ hγ₂ (Nat.zero_le r) hr
  rw [integral_esymm_opeEigenMeasure_jue hγ₁ hγ₂ n r, ite_eq_left hr]
  congr 1
  simpa [Nat.sub_zero] using hprod.symm.trans hgam

/-- JUE characteristic polynomial expectation expanded in elementary symmetric polynomials
(eq. (5.22)). -/
theorem integral_prod_sub_opeEigenMeasure_jue_one_eq_sum {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) (n : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, ∏ i : Fin n, (t - (x i : ℂ))
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j *
          (∫ x : Fin n → ℝ,
            MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ j)
            ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n)) *
          t ^ (n - j) :=
  integral_prod_sub_ope_eq_sum measurableSet_Icc (fun _ hx ↦ jueWeight_nonneg hx)
    (isMonicOrthogonalOn_jue hγ₁ hγ₂) n t

/-- JUE characteristic polynomial expectation equals
`Polynomial.aeval t (Polynomial.monicUnitJacobi γ₁ γ₂ n)` (eq. (5.22)). -/
theorem integral_prod_sub_opeEigenMeasure_jue_one_eq_eval_monicUnitJacobi
    {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (n : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, ∏ i : Fin n, (t - (x i : ℂ))
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      Polynomial.aeval t (Polynomial.monicUnitJacobi γ₁ γ₂ n) := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hbot := integral_eval_multivariateJacobi_jue_bot hγ₁ hγ₂
      (by simp : (⊥ : YoungDiagram).colLen 0 ≤ 0)
    rw [ite_eq_left rfl, MvPolynomial.multivariateJacobi_bot hγ₁ hγ₂ 0] at hbot
    have h1 : (∫ x : Fin 0 → ℝ, ∏ i : Fin 0, (t - (x i : ℂ))
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) 0)) = 1 := by simpa using hbot
    have hp1 : Polynomial.monicUnitJacobi γ₁ γ₂ 0 = 1 :=
      Polynomial.eq_one_of_monic_natDegree_zero (Polynomial.monic_monicUnitJacobi hγ₁ hγ₂ 0)
        (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ 0)
    rw [h1, hp1, map_one]
  · rw [integral_prod_sub_opeEigenMeasure_jue_one_eq_sum hγ₁ hγ₂ n t, Polynomial.aeval_def,
      Polynomial.eval₂_eq_sum_range, Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ n,
      ← sum_range_reflect
        (fun k ↦ (algebraMap ℝ ℂ ((Polynomial.monicUnitJacobi γ₁ γ₂ n).coeff k)) * t ^ k) (n + 1)]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [show n + 1 - 1 - j = n - j by omega,
      Polynomial.coeff_monicUnitJacobi hγ₁ hγ₂ (Nat.sub_le n j) (Or.inl hn),
      integral_esymm_opeEigenMeasure_jue_eq_gamma_div hγ₁ hγ₂ hjn (Or.inl hn),
      show n - (n - j) = j by omega]
    push_cast
    have hgam1 : (Real.Gamma ((n - j : ℕ) + γ₁ + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) (n - j)])).ne'
    have hgam2 : (Real.Gamma (2 * (n : ℝ) + γ₁ + γ₂ + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)).ne'
    have harg1 : ((n : ℝ) + ((n - j : ℕ) : ℝ) + γ₁ + γ₂ + 1) =
        2 * (n : ℝ) - j + γ₁ + γ₂ + 1 := by rw [Nat.cast_sub hjn]; ring
    simp only [Complex.coe_algebraMap]
    rw [harg1]
    field_simp [hgam1, hgam2, Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)]

end JUESecular

end Papers.arxiv_2106_11743

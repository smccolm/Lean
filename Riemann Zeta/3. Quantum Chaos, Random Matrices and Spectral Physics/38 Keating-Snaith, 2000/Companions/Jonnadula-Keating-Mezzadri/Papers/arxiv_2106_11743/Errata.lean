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

public import PaperLib.Combinatorics.Young.DominanceKostka
public import Papers.arxiv_2106_11743.HigherMoments
public import Papers.arxiv_2106_11743.JacobiEnsemble
public import Papers.arxiv_2106_11743.SecularCoefficientsClassical

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import PaperLib.RepresentationTheory.Symmetric.Alternating
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Monomial

/-!
# Verified Source Discrepancy Counterexamples

Concrete counterexamples (all proved under standard Lean axioms on canonical carriers) refuting
the five literal printed discrepancies documented in `## Formalization Notes` of
`Papers/arxiv_2106_11743/README.md` for *On the moments of characteristic polynomials*
(B. Jonnadula, J. P. Keating, and F. Mezzadri, `arXiv:2106.11743v1`):

1. **Eq. (2.18) (`moments_v7.tex:256–259`)**: JUE multivariate orthogonality RHS indexing
   (`N`, `2 λ_j`, `δ_{λ,μ}` in place of `n`, `2 μ_j`, `δ_{μ,ν}`).
2. **Eq. (3.6) (`moments_v7.tex:335–343`)**: Wronskian prefactor
   `(-1)^{p(p-1)/2} / ∏_{j=1}^{p-1} (j - 1)!` in place of `1 / ∏_{j=0}^{p-1} j!`.
3. **Eq. (4.27) (`moments_v7.tex:620–625`)**: higher-moment sub-leading factorization
   `N⁻¹ t²` coefficient `p(13p² - 1)/96` in place of `p³/8` and missing `N⁰ t⁴` term
   `p²(p² - 1)/192` for `p ≥ 2`.
4. **Propositions 5.1 & 5.2 (`moments_v7.tex:699–709, 757–762`)**: Kostka index order
   `K_{λ', μ}` in place of `K_{μ', λ}` under Footnote 1.
5. **Appendix B, Eq. (B.8) (`moments_v7.tex:916–923`)**: odd-`N` second
   moment diagonal indicator `1_{k ≡ 0 mod 1}` in place of `Odd k`.
-/

public section

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Erratum 1: Eq. (2.18) JUE multivariate orthogonality RHS indexing -/

section ErratumJUEOrtho

/-- **Erratum 1 (`moments_v7.tex:256–259`, eq. (2.18))**: for `n = 1`, `γ₁ = γ₂ = 0`, and
`μ = ν = (1)` (`YoungDiagram.rectangle 1 1`), we have `⊥ ≠ μ` (so the literal RHS with `δ_{λ, μ}`
at `λ = ⊥` vanishes), the true normalized JUE multivariate orthogonality integral equals `1 / 12`
(nonzero), and even after fixing `δ_{λ, μ} ↦ δ_{μ, ν}`, retaining `2 λ_j` at `λ = ⊥` yields
`1 ≠ 1 / 12`. -/
theorem erratum_jue_ortho_rhs_counterexample :
    let μ : YoungDiagram := YoungDiagram.rectangle 1 1
    let lam : YoungDiagram := ⊥
    let trueIntegral : ℝ :=
      ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateJacobi 0 0 1 μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateJacobi 0 0 1 μ)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight 0 0) 1)
    let printedWithWrongLambdaFactor : ℝ :=
      (∏ j : Fin 1,
        (Real.Gamma (2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 1) *
            Real.Gamma (2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 2)) /
          (Real.Gamma (2 * (lam.rowLen j : ℝ) + 2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 1) *
            Real.Gamma (2 * (lam.rowLen j : ℝ) + 2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 2))) *
        ((μ.shiftedGammaProd 1 (0 + 0) * μ.shiftedGammaProd 1 0 * μ.shiftedGammaProd 1 0) /
          ((⊥ : YoungDiagram).shiftedGammaProd 1 (0 + 0) *
            (⊥ : YoungDiagram).shiftedGammaProd 1 0 *
            (⊥ : YoungDiagram).shiftedGammaProd 1 0)) *
        (μ.shiftedContentProd 1 : ℝ)
    lam ≠ μ ∧ trueIntegral = 1 / 12 ∧ trueIntegral ≠ 0 ∧
      trueIntegral ≠ printedWithWrongLambdaFactor := by
  classical
  dsimp only
  let μ : YoungDiagram := YoungDiagram.rectangle 1 1
  have hcol : μ.colLen 0 ≤ 1 := by
    simp [μ, YoungDiagram.colLen_rectangle]
  have hrow0 : μ.rowLen 0 = 1 := by
    simp [μ, YoungDiagram.rowLen_rectangle]
  have hcells : μ.cells = {(0, 0)} := by
    ext ⟨i, j⟩
    simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_singleton,
      Prod.mk.injEq]
    rcases i with _ | i
    · rw [hrow0]; omega
    · have h0 : μ.rowLen (i + 1) = 0 := by simp [μ, YoungDiagram.rowLen_rectangle]
      rw [h0]; omega
  have hsc : μ.shiftedContentProd 1 = 1 := by
    rw [YoungDiagram.shiftedContentProd_def, hcells]
    simp [YoungDiagram.cellContent_mk]
  have hne : (⊥ : YoungDiagram) ≠ μ := by
    intro h
    have hmem : (0, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr (by rw [hrow0]; omega)
    rw [← h] at hmem
    exact YoungDiagram.notMem_bot _ hmem
  have htrue :
      ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateJacobi 0 0 1 μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateJacobi 0 0 1 μ)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight 0 0) 1) = 1 / 12 := by
    rw [integral_multivariateJacobi_mul_opeEigenMeasure_eq_gamma_prod (by norm_num) (by norm_num)
      (fun _ ↦ by norm_num) hcol hcol, ite_eq_left rfl, hsc]
    simp only [Fin.prod_univ_one, Fin.val_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add,
      add_zero, hrow0, Nat.cast_one, mul_one, YoungDiagram.shiftedGammaProd_def,
      YoungDiagram.rowLen_bot]
    rw [show (2 + 1 : ℝ) = (3 : ℕ) by norm_num, show (2 + 2 : ℝ) = (4 : ℕ) by norm_num,
      show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, show (1 : ℝ) = (1 : ℕ) by norm_num]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hwrong2 :
      (∏ j : Fin 1,
        (Real.Gamma (2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 1) *
            Real.Gamma (2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 2)) /
          (Real.Gamma (2 * ((⊥ : YoungDiagram).rowLen j : ℝ) +
              2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 1) *
            Real.Gamma (2 * ((⊥ : YoungDiagram).rowLen j : ℝ) +
              2 * ((1 - 1 - j.1 : ℕ) : ℝ) + 0 + 0 + 2))) *
        ((μ.shiftedGammaProd 1 (0 + 0) * μ.shiftedGammaProd 1 0 * μ.shiftedGammaProd 1 0) /
          ((⊥ : YoungDiagram).shiftedGammaProd 1 (0 + 0) *
            (⊥ : YoungDiagram).shiftedGammaProd 1 0 *
            (⊥ : YoungDiagram).shiftedGammaProd 1 0)) *
        (μ.shiftedContentProd 1 : ℝ) = 1 := by
    rw [hsc]
    simp only [Fin.prod_univ_one, Fin.val_zero, Nat.sub_self, Nat.cast_zero, mul_zero, zero_add,
      add_zero, hrow0, Nat.cast_one, YoungDiagram.shiftedGammaProd_def, YoungDiagram.rowLen_bot]
    rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, show (1 : ℝ) = (1 : ℕ) by norm_num]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  exact ⟨hne, htrue, by rw [htrue]; norm_num, by rw [htrue, hwrong2]; norm_num⟩

end ErratumJUEOrtho

/-! ### Erratum 2: Eq. (3.6) Wronskian prefactor -/

section ErratumWronskian

private lemma monicScaledHermite_one_eq :
    Polynomial.monicScaledHermite (1 : ℂ) 1 = Polynomial.X := by
  rw [Polynomial.monicScaledHermite_def]
  simp

private lemma monicScaledHermite_two_eq :
    Polynomial.monicScaledHermite (1 : ℂ) 2 = Polynomial.X ^ 2 - 1 := by
  rw [Polynomial.monicScaledHermite_def]
  simp only [show 2 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial]
  norm_num
  ring

private lemma monicScaledHermite_three_eq :
    Polynomial.monicScaledHermite (1 : ℂ) 3 = Polynomial.X ^ 3 - 3 * Polynomial.X := by
  rw [Polynomial.monicScaledHermite_def]
  simp only [show 3 / 2 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.factorial]
  norm_num [Polynomial.C_ofNat]
  ring

/-- **Erratum 2a (`moments_v7.tex:335–343`, eq. (3.6), sign error at `p = 2`)**: for `N = 1`,
`p = 2`, `t = 0`, the true GUE second moment equals `1` while the printed Wronskian prefactor
`(-1)^{p(p-1)/2} / ∏_{j=1}^{p-1} (j - 1)!` times the Wronskian determinant evaluates to `-1`. -/
theorem erratum_wronskian_prefactor_sign_counterexample :
    let W : ℂ := (Matrix.of fun j k : Fin 2 ↦
      (Polynomial.derivative^[j]
        (Polynomial.monicScaledHermite (1 : ℂ) (1 + k))).eval 0).det
    let printedPrefactor : ℂ :=
      (-1 : ℂ) ^ (2 * (2 - 1) / 2) /
        (∏ j ∈ Finset.Icc 1 (2 - 1), ((j - 1).factorial : ℂ))
    ∫ g, (((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        gaussianEnsemble 2 1 g).det) ^ 2 ∂(gaussianMatrixMeasure 1) = 1 ∧
      W = 1 ∧ printedPrefactor * W = -1 ∧
      ∫ g, (((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          gaussianEnsemble 2 1 g).det) ^ 2 ∂(gaussianMatrixMeasure 1) ≠
        printedPrefactor * W := by
  dsimp only
  have hW : (Matrix.of fun j k : Fin 2 ↦
      (Polynomial.derivative^[j]
        (Polynomial.monicScaledHermite (1 : ℂ) (1 + k))).eval 0).det = 1 := by
    rw [Matrix.det_fin_two]
    simp [monicScaledHermite_one_eq, monicScaledHermite_two_eq]
  have htrue : ∫ g, (((0 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      gaussianEnsemble 2 1 g).det) ^ 2 ∂(gaussianMatrixMeasure 1) = 1 := by
    have h := integral_det_pow_gaussianEnsemble_two_eq_wronskian (n := 1) (p := 2) le_rfl 0
    simp only [Nat.cast_one] at h
    rw [h, hW]
    simp [Finset.prod_range_succ]
  have hpref : ((-1 : ℂ) ^ (2 * (2 - 1) / 2) /
      (∏ j ∈ Finset.Icc 1 (2 - 1), ((j - 1).factorial : ℂ))) * 1 = -1 := by
    norm_num [Finset.Icc_self]
  refine ⟨htrue, hW, by rw [hW, hpref], ?_⟩
  rw [htrue, hW, hpref]; norm_num

/-- **Erratum 2b (`moments_v7.tex:335–343`, eq. (3.6), sign and denominator magnitude error at
`p = 3`)**: for `N = 1`, `p = 3`, `t = 1`, the true GUE third moment equals `4` while the Wronskian
determinant equals `8` and the printed prefactor `(-1)^3 / (0! 1!) = -1` produces `-8`. -/
theorem erratum_wronskian_prefactor_magnitude_counterexample :
    let W : ℂ := (Matrix.of fun j k : Fin 3 ↦
      (Polynomial.derivative^[j]
        (Polynomial.monicScaledHermite (1 : ℂ) (1 + k))).eval 1).det
    let printedPrefactor : ℂ :=
      (-1 : ℂ) ^ (3 * (3 - 1) / 2) /
        (∏ j ∈ Finset.Icc 1 (3 - 1), ((j - 1).factorial : ℂ))
    ∫ g, (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
        gaussianEnsemble 2 1 g).det) ^ 3 ∂(gaussianMatrixMeasure 1) = 4 ∧
      W = 8 ∧ printedPrefactor * W = -8 ∧
      ‖∫ g, (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
          gaussianEnsemble 2 1 g).det) ^ 3 ∂(gaussianMatrixMeasure 1)‖ ≠
        ‖printedPrefactor * W‖ := by
  dsimp only
  have hW : (Matrix.of fun j k : Fin 3 ↦
      (Polynomial.derivative^[j]
        (Polynomial.monicScaledHermite (1 : ℂ) (1 + k))).eval 1).det = 8 := by
    rw [Matrix.det_fin_three]
    simp [monicScaledHermite_one_eq, monicScaledHermite_two_eq, monicScaledHermite_three_eq,
      Function.iterate_succ_apply']
    norm_num
  have htrue : ∫ g, (((1 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      gaussianEnsemble 2 1 g).det) ^ 3 ∂(gaussianMatrixMeasure 1) = 4 := by
    have h := integral_det_pow_gaussianEnsemble_two_eq_wronskian (n := 1) (p := 3) le_rfl 1
    simp only [Nat.cast_one] at h
    rw [h, hW]
    norm_num [Finset.prod_range_succ, Nat.factorial]
  have hpref : ((-1 : ℂ) ^ (3 * (3 - 1) / 2) /
      (∏ j ∈ Finset.Icc 1 (3 - 1), ((j - 1).factorial : ℂ))) * 8 = -8 := by
    have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
    rw [show 3 - 1 = 2 by rfl, hIcc]
    norm_num [Nat.factorial]
  refine ⟨htrue, hW, by rw [hW, hpref], ?_⟩
  rw [htrue, hW, hpref]; norm_num

end ErratumWronskian

/-! ### Erratum 3: Eq. (4.27) higher-moment sub-leading factorization -/

section ErratumHigherFactorization

/-- **Erratum 3 (`moments_v7.tex:620–625`, eq. (4.27))**: at `p = 2`, the true sub-leading factor
`gueFactorThree` has unique `N⁻¹ t²` coefficient `1` (`= p³ / 8`) and nonzero `N⁰ t⁴` coefficient
`1 / 16` (`= p²(p² - 1)/192`), refuting the printed values `17 / 16` (`= p(13p² - 1)/96`) and `0`.
-/
theorem erratum_higher_moment_factorization_counterexample :
    ((2 : ℝ) * (13 * (2 : ℝ) ^ 2 - 1) / 96 ≠ (2 : ℝ) ^ 3 / 8) ∧
      ((2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2 - 1) / 192 ≠ 0) ∧
      ¬ (∀ N : ℝ, N ≠ 0 →
        gueHigherAvgTwo N 2 =
          (2 : ℝ) / 2 * N +
            ((-(2 : ℝ) ^ 2 / 8) + ((2 : ℝ) / 2) * (2 * (8 * 2 ^ 2 - 1) / 12)) +
            ((-(2 : ℝ) ^ 2 / 8) * (2 * (8 * 2 ^ 2 - 1) / 12) +
              ((2 : ℝ) / 2) * (2 ^ 2 * (32 * 2 ^ 4 - 56 * 2 ^ 2 + 17) / 144) +
              (2 * (13 * 2 ^ 2 - 1) / 96)) / N) := by
  have h1 : (2 : ℝ) * (13 * (2 : ℝ) ^ 2 - 1) / 96 ≠ (2 : ℝ) ^ 3 / 8 := by norm_num
  have h2 : (2 : ℝ) ^ 2 * ((2 : ℝ) ^ 2 - 1) / 192 ≠ 0 := by norm_num
  refine ⟨h1, h2, fun h ↦ ?_⟩
  have hval := h 1 one_ne_zero
  rw [gueHigherAvgTwo_def] at hval
  norm_num at hval

end ErratumHigherFactorization

/-! ### Erratum 4: Propositions 5.1 & 5.2 Kostka index ordering -/

section ErratumKostkaOrder

private def part3_21 : Nat.Partition 3 :=
  Nat.Partition.twoRow 3 1 (by decide)

private lemma part3_21_parts : part3_21.parts = {2, 1} := by
  rw [part3_21, Nat.Partition.twoRow_parts]; simp

private lemma indiscrete3_parts : (Nat.Partition.indiscrete 3).parts = {3} := by
  rw [← Nat.Partition.twoRow_zero 3, Nat.Partition.twoRow_parts]; simp

private lemma part3_list (μ : Nat.Partition 3) :
    μ = Nat.Partition.indiscrete 3 ∨ μ = part3_21 ∨ μ = TauCeti.Nat.Partition.ones 3 := by
  have hcard : ∀ μ : Nat.Partition 3, μ.parts = {3} ∨ μ.parts = {2, 1} ∨ μ.parts = {1, 1, 1} := by
    intro μ
    have hsum := μ.parts_sum
    have hpos : ∀ a ∈ μ.parts, 1 ≤ a := fun a ha ↦ μ.parts_pos ha
    have hle : ∀ a ∈ μ.parts, a ≤ 3 := fun a ha ↦ by
      rw [← hsum]; exact Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a ha
    by_cases h3 : (3 : ℕ) ∈ μ.parts
    · left
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h3
      rw [hs, Multiset.sum_cons] at hsum
      have hs0 : s = 0 := by
        by_contra hne
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        have ha1 : 1 ≤ a := hpos a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)
        have : a ≤ s.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) a ha
        omega
      simp [hs, hs0]
    · by_cases h2 : (2 : ℕ) ∈ μ.parts
      · right; left
        obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem h2
        rw [hs, Multiset.sum_cons] at hsum
        have hs1 : s.sum = 1 := by omega
        have hne : s ≠ 0 := fun h ↦ by simp [h] at hs1
        obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
        obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
        rw [ht, Multiset.sum_cons] at hs1
        have ha1 : 1 ≤ a := hpos a (by rw [hs, ht]; simp)
        have ht0 : t = 0 := by
          by_contra htne
          obtain ⟨b, hb⟩ := Multiset.exists_mem_of_ne_zero htne
          have hb1 : 1 ≤ b := hpos b (by rw [hs, ht]; simp [hb])
          have : b ≤ t.sum := Multiset.single_le_sum (fun _ _ ↦ Nat.zero_le _) b hb
          omega
        have haeq : a = 1 := by simp [ht0] at hs1; omega
        simp [hs, ht, ht0, haeq]
      · right; right
        have hall1 : ∀ a ∈ μ.parts, a = 1 := fun a ha ↦ by
          have := hpos a ha; have := hle a ha
          have : a ≠ 2 := fun h ↦ h2 (h ▸ ha)
          have : a ≠ 3 := fun h ↦ h3 (h ▸ ha)
          omega
        have hrep : μ.parts = Multiset.replicate (Multiset.card μ.parts) 1 :=
          Multiset.eq_replicate_card.mpr hall1
        have hc : Multiset.card μ.parts = 3 := by
          rw [hrep, Multiset.sum_replicate, smul_eq_mul, mul_one] at hsum
          exact hsum
        rw [hrep, hc]; rfl
  rcases hcard μ with h | h | h
  · left; apply Nat.Partition.ext; rw [h, indiscrete3_parts]
  · right; left; apply Nat.Partition.ext; rw [h, part3_21_parts]
  · right; right; apply Nat.Partition.ext; rw [h, TauCeti.Nat.Partition.ones_parts]; rfl

private lemma part3_ne12 : Nat.Partition.indiscrete 3 ≠ part3_21 := by
  intro h
  have := congrArg Nat.Partition.parts h
  rw [indiscrete3_parts, part3_21_parts] at this
  revert this; decide

private lemma part3_ne13 : Nat.Partition.indiscrete 3 ≠ TauCeti.Nat.Partition.ones 3 := by
  intro h
  have := congrArg Nat.Partition.parts h
  rw [indiscrete3_parts, TauCeti.Nat.Partition.ones_parts] at this
  revert this; decide

private lemma part3_ne23 : part3_21 ≠ TauCeti.Nat.Partition.ones 3 := by
  intro h
  have := congrArg Nat.Partition.parts h
  rw [part3_21_parts, TauCeti.Nat.Partition.ones_parts] at this
  revert this; decide

private lemma ones3_conjugate :
    (TauCeti.Nat.Partition.ones 3).conjugate = Nat.Partition.indiscrete 3 := by
  rw [← TauCeti.conjugate_indiscrete 3, Nat.Partition.conjugate_conjugate]

private lemma kostka_ind3_21 :
    TauCeti.kostkaNumber (Nat.Partition.indiscrete 3) part3_21 = 1 := by
  rw [← Nat.Partition.twoRow_zero 3 (by decide : 2 * 0 ≤ 3)]
  exact TauCeti.kostkaNumber_twoRow_of_le (n := 3) (j := 0) (r := 1) (by decide) (by decide)

private lemma kostka_3_21_ones :
    TauCeti.kostkaNumber part3_21.conjugate (TauCeti.Nat.Partition.ones 3) = 2 := by
  have hpoly := TauCeti.esymmPart_eq_sum_kostkaNumber_smul_schurPoly (R := ℚ) (Fin 2)
    (TauCeti.Nat.Partition.ones 3)
  let d : Fin 2 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1
  have hcoeff := congrArg (fun p ↦ p.coeff d) hpoly
  have h1 : (MvPolynomial.esymmPart (Fin 2) ℚ (TauCeti.Nat.Partition.ones 3)).coeff d = 3 := by
    simp only [MvPolynomial.esymmPart, TauCeti.Nat.Partition.ones_parts, Multiset.map_replicate,
      Multiset.prod_replicate]
    rw [MvPolynomial.esymm_one]
    simp only [Fin.sum_univ_two, pow_succ, pow_zero, one_mul]
    rw [show (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) *
        (MvPolynomial.X 0 + MvPolynomial.X 1) * (MvPolynomial.X 0 + MvPolynomial.X 1) =
        MvPolynomial.X 0 ^ 3 + 3 * (MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1) +
        3 * (MvPolynomial.X 0 * MvPolynomial.X 1 ^ 2) + MvPolynomial.X 1 ^ 3 by ring]
    simp only [d, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_C_mul,
      show (3 : MvPolynomial (Fin 2) ℚ) = MvPolynomial.C 3 by rfl]
    have hmon (a b : ℕ) : (MvPolynomial.X (0 : Fin 2) ^ a * MvPolynomial.X (1 : Fin 2) ^ b :
        MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
      simp [MvPolynomial.X_pow_eq_monomial]
    rw [show (MvPolynomial.X (0 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 3) 1 by simp [MvPolynomial.X_pow_eq_monomial],
      show (MvPolynomial.X (1 : Fin 2) ^ 3 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 1 3) 1 by simp [MvPolynomial.X_pow_eq_monomial],
      show (MvPolynomial.X (0 : Fin 2) ^ 2 * MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 2 + Finsupp.single 1 1) 1 by
          simpa using hmon 2 1,
      show (MvPolynomial.X (0 : Fin 2) * MvPolynomial.X 1 ^ 2 : MvPolynomial (Fin 2) ℚ) =
        MvPolynomial.monomial (Finsupp.single 0 1 + Finsupp.single 1 2) 1 by
          simpa using hmon 1 2]
    simp only [MvPolynomial.coeff_monomial]
    have hne1 : Finsupp.single (0 : Fin 2) 3 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f ↦ f 0) h; simp at this
    have hne2 : Finsupp.single (1 : Fin 2) 3 ≠ Finsupp.single 0 2 + Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f ↦ f 0) h; simp at this
    have hne3 : Finsupp.single (0 : Fin 2) 1 + Finsupp.single 1 2 ≠
        Finsupp.single 0 2 + Finsupp.single 1 1 := by
      intro h; have := congrArg (fun f ↦ f 0) h; simp at this
    simp [hne1, hne2, hne3]
  have hdeg : d.degree = 3 := by
    simp [d, Finsupp.degree_single]
  have hwp : TauCeti.weightPartition d hdeg = part3_21 := by
    apply Nat.Partition.ext
    rw [TauCeti.weightPartition_parts, part3_21_parts]
    have hsupp : d.support = {0, 1} := by
      ext i; fin_cases i <;> simp [d]
    rw [hsupp]
    simp [d]
  have hschur : ∀ lam : Nat.Partition 3,
      (TauCeti.schurPoly (Fin 2) ℚ lam).coeff d = (TauCeti.kostkaNumber lam part3_21 : ℚ) :=
    fun lam ↦ by
      rw [TauCeti.coeff_schurPoly_eq_kostkaNumber (σ := Fin 2) (R := ℚ) (μ := lam) (h := hdeg),
        hwp]
  have hsum : ∑ lam : Nat.Partition 3,
      (TauCeti.kostkaNumber lam.conjugate (TauCeti.Nat.Partition.ones 3) : ℚ) *
        (TauCeti.kostkaNumber lam part3_21 : ℚ) = 3 := by
    calc
      ∑ lam : Nat.Partition 3,
          (TauCeti.kostkaNumber lam.conjugate (TauCeti.Nat.Partition.ones 3) : ℚ) *
            (TauCeti.kostkaNumber lam part3_21 : ℚ)
        = (∑ lam : Nat.Partition 3,
            (TauCeti.kostkaNumber lam.conjugate (TauCeti.Nat.Partition.ones 3) : ℚ) •
              TauCeti.schurPoly (Fin 2) ℚ lam).coeff d := by
            rw [MvPolynomial.coeff_sum]
            refine Finset.sum_congr rfl fun lam _ ↦ ?_
            rw [MvPolynomial.coeff_smul, smul_eq_mul, hschur]
      _ = (MvPolynomial.esymmPart (Fin 2) ℚ (TauCeti.Nat.Partition.ones 3)).coeff d := hcoeff.symm
      _ = 3 := h1
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) =
      {Nat.Partition.indiscrete 3, part3_21, TauCeti.Nat.Partition.ones 3} := by
    ext μ; simp [part3_list μ]
  rw [huniv, Finset.sum_insert (by simp [part3_ne12, part3_ne13]),
    Finset.sum_insert (by simp [part3_ne23]), Finset.sum_singleton] at hsum
  have hk11 : TauCeti.kostkaNumber (Nat.Partition.indiscrete 3).conjugate
      (TauCeti.Nat.Partition.ones 3) = 1 := by
    rw [TauCeti.conjugate_indiscrete 3, TauCeti.kostkaNumber_self]
  have hk22 : TauCeti.kostkaNumber part3_21 part3_21 = 1 := TauCeti.kostkaNumber_self _
  have hk32 : TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3) part3_21 = 0 := by
    refine TauCeti.kostkaNumber_eq_zero_of_not_dominates ?_
    intro hdom
    have h1 := (Nat.Partition.dominates_iff.mp hdom) 1
    have hs1 : (TauCeti.Nat.Partition.ones 3).parts.sort (· ≥ ·) = [1, 1, 1] := by
      rw [TauCeti.Nat.Partition.ones_parts]
      change (Multiset.replicate 3 1).sort (· ≥ ·) = List.replicate 3 1
      have hcoe : (((Multiset.replicate 3 1).sort (· ≥ ·) : List ℕ) : Multiset ℕ) =
          Multiset.replicate 3 1 := by rw [Multiset.sort_eq]
      refine List.eq_replicate_iff.mpr ⟨?_, fun a ha ↦ ?_⟩
      · simp
      · have ha' : a ∈ Multiset.replicate 3 1 := hcoe ▸ Multiset.mem_coe.mpr ha
        exact (Multiset.mem_replicate.mp ha').2
    have hs2 : part3_21.parts.sort (· ≥ ·) = [2, 1] := by
      rw [part3_21, Nat.Partition.sort_parts_twoRow]; simp
    rw [hs1, hs2] at h1
    norm_num at h1
  rw [hk11, kostka_ind3_21, hk22, hk32] at hsum
  push_cast at hsum
  have hq : (TauCeti.kostkaNumber part3_21.conjugate (TauCeti.Nat.Partition.ones 3) : ℚ) = 2 := by
    linarith
  exact_mod_cast hq

/-- **Erratum 4a (`moments_v7.tex:716–718`, Kostka index order in `e_λ = ∑_μ K_{μ', λ} S_μ`)**:
for `w = 3`, `λ = (1, 1, 1)`, and `μ = (2, 1)`, `K_{μ', λ} = 2 ≠ 1 = K_{λ', μ}` under Footnote 1
(`TauCeti.kostkaNumber`). -/
theorem erratum_kostka_index_order_counterexample :
    let lam : Nat.Partition 3 := TauCeti.Nat.Partition.ones 3
    let μ : Nat.Partition 3 := Nat.Partition.twoRow 3 1 (by decide)
    TauCeti.kostkaNumber μ.conjugate lam = 2 ∧
      TauCeti.kostkaNumber lam.conjugate μ = 1 ∧
      TauCeti.kostkaNumber μ.conjugate lam ≠ TauCeti.kostkaNumber lam.conjugate μ := by
  dsimp only
  have h1 : TauCeti.kostkaNumber part3_21.conjugate (TauCeti.Nat.Partition.ones 3) = 2 :=
    kostka_3_21_ones
  have h2 : TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3).conjugate part3_21 = 1 := by
    rw [ones3_conjugate]
    exact kostka_ind3_21
  refine ⟨h1, h2, ?_⟩
  change TauCeti.kostkaNumber part3_21.conjugate (TauCeti.Nat.Partition.ones 3) ≠
    TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3).conjugate part3_21
  omega

/-- **Erratum 4b (`moments_v7.tex:757–762`, Prop. 5.2, LUE)**: for `n = 2`, `N = 2`, `γ = 0`,
and `λ = (1, 1, 1)`, the true LUE secular product expectation equals `15 / 8`, whereas replacing
`K_{μ', λ}` with the printed `K_{λ', μ}` yields `27 / 16 ≠ 15 / 8`. -/
theorem erratum_prop5_2_lue_kostka_counterexample :
    let lam : Nat.Partition 3 := TauCeti.Nat.Partition.ones 3
    let trueVal : ℂ :=
      ∫ x : Fin 2 → ℝ,
        (lam.parts.map fun a ↦
          MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin 2) ℂ a)).prod
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight 2 0) 2)
    let printedVal : ℂ :=
      ∑ μ : Nat.Partition 3,
        (1 / (2 * (2 : ℂ)) ^ 3) *
          ((((YoungDiagram.ofPartition μ).shiftedGammaProd 2 0 /
            (⊥ : YoungDiagram).shiftedGammaProd 2 0 : ℝ) : ℂ) *
            (((YoungDiagram.ofPartition μ).shiftedContentProd 2 : ℤ) : ℂ)) *
          ((TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones 3) : ℂ) /
            ((3 : ℕ).factorial : ℂ)) *
          (TauCeti.kostkaNumber lam.conjugate μ : ℂ)
    trueVal = 15 / 8 ∧ printedVal = 27 / 16 ∧ trueVal ≠ printedVal := by
  dsimp only
  have htrue_sum := integral_prod_parts_esymm_opeEigenMeasure_lue (N := 2) (γ := 0)
    (by norm_num) (by norm_num) (n := 2) (TauCeti.Nat.Partition.ones 3)
  have huniv : (Finset.univ : Finset (Nat.Partition 3)) =
      {Nat.Partition.indiscrete 3, part3_21, TauCeti.Nat.Partition.ones 3} := by
    ext μ; simp [part3_list μ]
  have hrow_ind0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen 0 = 3 := by
    rw [← Nat.Partition.twoRow_zero 3 (by decide : 2 * 0 ≤ 3),
      YoungDiagram.rowLen_ofPartition_twoRow_zero]
  have hrow_ind1 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen 1 = 0 := by
    rw [← Nat.Partition.twoRow_zero 3 (by decide : 2 * 0 ≤ 3),
      YoungDiagram.rowLen_ofPartition_twoRow_one]
  have hrow_210 : (YoungDiagram.ofPartition part3_21).rowLen 0 = 2 := by
    rw [part3_21, YoungDiagram.rowLen_ofPartition_twoRow_zero]
  have hrow_211 : (YoungDiagram.ofPartition part3_21).rowLen 1 = 1 := by
    rw [part3_21, YoungDiagram.rowLen_ofPartition_twoRow_one]
  have hsc_ones : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones 3)).shiftedContentProd 2 =
      0 := by
    apply YoungDiagram.shiftedContentProd_eq_zero_of_lt_colLen
    rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts]
    simp
  have hsc_ind : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).shiftedContentProd 2 =
      24 := by
    have hcells : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).cells =
        {(0, 0), (0, 1), (0, 2)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rcases i with _ | _ | i
      · rw [hrow_ind0]; omega
      · rw [hrow_ind1]; omega
      · have h0 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).rowLen (i + 2) = 0 := by
          rw [← Nat.Partition.twoRow_zero 3 (by decide : 2 * 0 ≤ 3),
            YoungDiagram.rowLen_ofPartition_twoRow_add_two]
        rw [h0]; omega
    rw [YoungDiagram.shiftedContentProd_def, hcells]
    simp only [Finset.prod_insert (by decide : (0, 0) ∉ ({(0, 1), (0, 2)} : Finset (ℕ × ℕ))),
      Finset.prod_insert (by decide : (0, 1) ∉ ({(0, 2)} : Finset (ℕ × ℕ))),
      Finset.prod_singleton, YoungDiagram.cellContent_mk]
    norm_num
  have hsc_21 : (YoungDiagram.ofPartition part3_21).shiftedContentProd 2 = 6 := by
    have hcells : (YoungDiagram.ofPartition part3_21).cells = {(0, 0), (0, 1), (1, 0)} := by
      ext ⟨i, j⟩
      simp only [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      rcases i with _ | _ | i
      · rw [hrow_210]; omega
      · rw [hrow_211]; omega
      · have h0 : (YoungDiagram.ofPartition part3_21).rowLen (i + 2) = 0 :=
          YoungDiagram.rowLen_ofPartition_twoRow_add_two 3 1 (by decide) i
        rw [h0]; omega
    rw [YoungDiagram.shiftedContentProd_def, hcells]
    simp only [Finset.prod_insert (by decide : (0, 0) ∉ ({(0, 1), (1, 0)} : Finset (ℕ × ℕ))),
      Finset.prod_insert (by decide : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
      Finset.prod_singleton, YoungDiagram.cellContent_mk]
    norm_num
  have hgp_bot : (⊥ : YoungDiagram).shiftedGammaProd 2 0 = 1 := by
    rw [YoungDiagram.shiftedGammaProd_def, Fin.prod_univ_two]
    simp only [YoungDiagram.rowLen_bot, Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_add,
      add_zero]
    rw [show ((2 : ℕ) : ℝ) - 1 - 0 + 1 = ((2 : ℕ) : ℝ) by norm_num,
      show ((2 : ℕ) : ℝ) - 1 - ((1 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) by norm_num]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hgp_ind : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 3)).shiftedGammaProd 2 0 =
      24 := by
    rw [YoungDiagram.shiftedGammaProd_def, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hrow_ind0, hrow_ind1, add_zero]
    rw [show ((3 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - ((0 : ℕ) : ℝ) + 1 = ((5 : ℕ) : ℝ) by norm_num,
      show ((0 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - ((1 : ℕ) : ℝ) + 1 = ((1 : ℕ) : ℝ) by norm_num]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hgp_21 : (YoungDiagram.ofPartition part3_21).shiftedGammaProd 2 0 = 6 := by
    rw [YoungDiagram.shiftedGammaProd_def, Fin.prod_univ_two]
    simp only [Fin.val_zero, Fin.val_one, hrow_210, hrow_211, add_zero]
    rw [show ((2 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - ((0 : ℕ) : ℝ) + 1 = ((4 : ℕ) : ℝ) by norm_num,
      show ((1 : ℕ) : ℝ) + ((2 : ℕ) : ℝ) - 1 - ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num]
    norm_num [Real.Gamma_nat_eq_factorial, Nat.factorial]
  have hch_ind : TauCeti.spechtCharValue (Nat.Partition.indiscrete 3)
      (TauCeti.Nat.Partition.ones 3) = 1 := by
    rw [spechtCharValue_ones_right]
    have h1 := finrank_spechtModule_two_row_div_factorial (ν₁ := 3) (ν₂ := 0) (by omega)
      (Nat.Partition.indiscrete 3) (by rw [indiscrete3_parts]; decide)
    norm_num [Nat.factorial] at h1
    exact_mod_cast h1
  have hch_21 : TauCeti.spechtCharValue part3_21 (TauCeti.Nat.Partition.ones 3) = 2 := by
    rw [spechtCharValue_ones_right]
    have h1 := finrank_spechtModule_two_row_div_factorial (ν₁ := 2) (ν₂ := 1) (by omega)
      part3_21 (by rw [part3_21_parts]; decide)
    norm_num [Nat.factorial] at h1
    have hq : (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) part3_21) : ℚ) = 2 := by
      linarith
    exact_mod_cast hq
  have hk_ind_true : TauCeti.kostkaNumber (Nat.Partition.indiscrete 3).conjugate
      (TauCeti.Nat.Partition.ones 3) = 1 := by
    rw [TauCeti.conjugate_indiscrete 3, TauCeti.kostkaNumber_self]
  have hk_ind_printed : TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3).conjugate
      (Nat.Partition.indiscrete 3) = 1 := by
    rw [ones3_conjugate, TauCeti.kostkaNumber_self]
  have hk_21_printed : TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3).conjugate part3_21 =
      1 := by
    rw [ones3_conjugate]; exact kostka_ind3_21
  have htrue : ∫ x : Fin 2 → ℝ,
      ((TauCeti.Nat.Partition.ones 3).parts.map fun a ↦
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin 2) ℂ a)).prod
      ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight 2 0) 2) = 15 / 8 := by
    rw [htrue_sum, huniv, Finset.sum_insert (by simp [part3_ne12, part3_ne13]),
      Finset.sum_insert (by simp [part3_ne23]), Finset.sum_singleton, hsc_ones, hsc_ind, hsc_21,
      hgp_bot, hgp_ind, hgp_21, hch_ind, hch_21, hk_ind_true, kostka_3_21_ones]
    norm_num [Nat.factorial]
  have hprinted : ∑ μ : Nat.Partition 3,
      (1 / (2 * (2 : ℂ)) ^ 3) *
        ((((YoungDiagram.ofPartition μ).shiftedGammaProd 2 0 /
          (⊥ : YoungDiagram).shiftedGammaProd 2 0 : ℝ) : ℂ) *
          (((YoungDiagram.ofPartition μ).shiftedContentProd 2 : ℤ) : ℂ)) *
        ((TauCeti.spechtCharValue μ (TauCeti.Nat.Partition.ones 3) : ℂ) /
          ((3 : ℕ).factorial : ℂ)) *
        (TauCeti.kostkaNumber (TauCeti.Nat.Partition.ones 3).conjugate μ : ℂ) = 27 / 16 := by
    rw [huniv, Finset.sum_insert (by simp [part3_ne12, part3_ne13]),
      Finset.sum_insert (by simp [part3_ne23]), Finset.sum_singleton, hsc_ones, hsc_ind, hsc_21,
      hgp_bot, hgp_ind, hgp_21, hch_ind, hch_21, hk_ind_printed, hk_21_printed]
    norm_num [Nat.factorial]
  exact ⟨htrue, hprinted, by rw [htrue, hprinted]; norm_num⟩

end ErratumKostkaOrder

/-! ### Erratum 5: Appendix B, Eq. (B.8) odd-`N` second moment diagonal indicator -/

section ErratumSecondMomentOddIndicator

/-- **Erratum 5 (`moments_v7.tex:916–923`, App. B eq. (B.8))**: for odd `N = 3` (`m = 1`) and
even `k = 0`, the true normalized `t^0` coefficient `secondMomentOddNormCoeff 1 0` equals `1`.
Including the diagonal term under the printed indicator `1_{k ≡ 0 mod 1} = 1` produces a strictly
different value both under the real Gamma interpretation (`1 - 32 / (9 π) ≠ 1`) and under the
`ℕ`-division interpretation (`1 - 2 = -1 ≠ 1`). -/
theorem erratum_second_moment_odd_indicator_counterexample :
    let trueCoeff : ℝ := (secondMomentOddNormCoeff 1 0 : ℝ)
    let diagGamma : ℝ :=
      (1 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ))) *
        (((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ)) /
          (Real.Gamma (1 - ((0 : ℝ) - 1) / 2 + 1)) ^ 2)
    let diagNatDiv : ℚ :=
      (1 / ((Nat.factorial 0 : ℚ) * (Nat.factorial 1 : ℚ))) *
        (((Nat.factorial 1 : ℚ) * (Nat.factorial 2 : ℚ)) /
          (((1 - (0 - 1) / 2 : ℕ).factorial : ℚ)) ^ 2)
    trueCoeff = 1 ∧ trueCoeff - diagGamma ≠ trueCoeff ∧
      secondMomentOddNormCoeff 1 0 - diagNatDiv ≠ secondMomentOddNormCoeff 1 0 := by
  dsimp only
  have htrue : secondMomentOddNormCoeff 1 0 = 1 := secondMomentOddNormCoeff_zero 1
  have hpos_gam : 0 < Real.Gamma (1 - ((0 : ℝ) - 1) / 2 + 1) :=
    Real.Gamma_pos_of_pos (by norm_num)
  have hdiag_pos :
      0 < (1 / ((Nat.factorial 0 : ℝ) * (Nat.factorial 1 : ℝ))) *
        (((Nat.factorial 1 : ℝ) * (Nat.factorial 2 : ℝ)) /
          (Real.Gamma (1 - ((0 : ℝ) - 1) / 2 + 1)) ^ 2) := by
    norm_num [Nat.factorial]
    positivity
  refine ⟨by norm_cast, by linarith, ?_⟩
  rw [htrue]
  norm_num [Nat.factorial]

end ErratumSecondMomentOddIndicator

end Papers.arxiv_2106_11743

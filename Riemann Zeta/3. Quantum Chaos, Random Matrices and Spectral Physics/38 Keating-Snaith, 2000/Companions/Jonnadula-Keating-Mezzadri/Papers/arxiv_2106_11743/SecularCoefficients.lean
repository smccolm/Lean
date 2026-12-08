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

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.BottomEval
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Univariate
public import Papers.arxiv_2106_11743.Moments

import PaperLib.Combinatorics.SymmetricFunction.DualCauchy
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Positivity
import TauCeti.GroupTheory.Perm.Partition
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# GUE Secular Coefficients and Shared Single-Column Transition Helpers

This module formalizes the single-column transition determinants, shared orthogonal polynomial
ensemble (OPE) Schur-expansion helpers, and the GUE secular coefficient results of Section 5
(`\label{sec:secular coeff}`, eqs. (5.4)–(5.15) and repaired Proposition 5.1) of *On the moments
of characteristic polynomials* (B. Jonnadula, J. P. Keating, and F. Mezzadri,
`arXiv:2106.11743v1`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, proved
under standard Lean axioms. The companion module
`Papers.arxiv_2106_11743.SecularCoefficientsClassical` formalizes the LUE and JUE secular
coefficients (eqs. (5.16)–(5.22) and repaired Proposition 5.2).

## Main declarations

- **Single-column transition determinants**: `hermiteTransDet_ones_ones`,
  `laguerreTransDet_ones_ones`.
- **GUE secular coefficients (eqs. (5.4)–(5.15), repaired Prop. 5.1)**:
  `hermitePsiCoeff_ones_ones`, `esymm_eq_sum_multivariateHermite_explicit`,
  `esymm_two_mul_eq_sum_multivariateHermite`,
  `esymm_two_mul_add_one_eq_sum_multivariateHermite`,
  `integral_secularCoeff_gaussianEnsemble_two`,
  `integral_det_smul_one_sub_gaussianEnsemble_two_eq_sum_even`,
  `integral_det_smul_one_sub_gaussianEnsemble_two_eq_eval_monicScaledHermite`,
  `integral_secularCoeff_even_mul_odd_gaussianEnsemble_two`,
  `integral_secularCoeff_even_mul_even_gaussianEnsemble_two`,
  `integral_secularCoeff_odd_mul_odd_gaussianEnsemble_two`,
  `integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_even`,
  `integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_odd`,
  `integral_prod_parts_secularCoeff_gaussianEnsemble_two`.
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Polynomial

/-! ### Single-column diagrams `(1^r)` and block-triangular transitions -/

section ColumnDiagrams

/-- Column `0` of the single-column Young diagram `(1^r)` has length `r`. -/
lemma colLen_zero_ofPartition_ones (r : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 = r := by
  rw [YoungDiagram.colLen_zero_ofPartition, TauCeti.Nat.Partition.ones_parts,
    Multiset.card_replicate]

/-- Row `i` of the single-column Young diagram `(1^r)` has length `1` if `i < r` and `0`
otherwise. -/
lemma rowLen_ofPartition_ones (r i : ℕ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen i =
      if i < r then 1 else 0 := by
  by_cases hi : i < r
  · rw [ite_eq_left hi]
    have hlt : i < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 := by
      rwa [colLen_zero_ofPartition_ones]
    have h0 : 0 < (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen i :=
      YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hlt)
    have h1 := YoungDiagram.rowLen_ofPartition_ones_le_one r i
    omega
  · rw [ite_eq_right hi]
    exact YoungDiagram.rowLen_eq_zero_of_colLen_le
      (by rw [colLen_zero_ofPartition_ones]; omega)

/-- The single-column Young diagram `(1^r)` is empty if and only if `r = 0`. -/
lemma ofPartition_ones_eq_bot_iff {r : ℕ} :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r) = ⊥ ↔ r = 0 := by
  constructor
  · intro h
    have hc := congrArg (fun d : YoungDiagram ↦ d.colLen 0) h
    rwa [colLen_zero_ofPartition_ones, YoungDiagram.colLen_bot] at hc
  · intro h
    subst h
    refine YoungDiagram.ext (Finset.ext fun c ↦ ?_)
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_ones, YoungDiagram.rowLen_bot]
    simp

private lemma ofPartition_ones_inj {a b : ℕ}
    (h : YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones a) =
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones b)) : a = b := by
  have hc := congrArg (fun d : YoungDiagram ↦ d.colLen 0) h
  rwa [colLen_zero_ofPartition_ones, colLen_zero_ofPartition_ones] at hc

/-- Containment of single-column Young diagrams `(1^s) ≤ (1^r)` is equivalent to `s ≤ r`. -/
lemma ofPartition_ones_le_iff {s r : ℕ} :
    YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s) ≤
      YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r) ↔ s ≤ r := by
  constructor
  · intro h
    have hc := YoungDiagram.colLen_le_of_le h 0
    rwa [colLen_zero_ofPartition_ones, colLen_zero_ofPartition_ones] at hc
  · intro hsr c hc
    rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_ones] at hc ⊢
    split_ifs at hc ⊢ <;> omega

private lemma eq_ofPartition_ones_of_le {r : ℕ} {ν : YoungDiagram}
    (hν : ν ≤ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)) :
    ∃ s ≤ r, ν = YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s) := by
  refine ⟨ν.colLen 0, ?_, YoungDiagram.ext (Finset.ext fun c ↦ ?_)⟩
  · have hc := YoungDiagram.colLen_le_of_le hν 0
    rwa [colLen_zero_ofPartition_ones] at hc
  · rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, rowLen_ofPartition_ones]
    have hrle : ν.rowLen c.1 ≤ 1 :=
      (YoungDiagram.rowLen_le_of_le hν c.1).trans
        (YoungDiagram.rowLen_ofPartition_ones_le_one r c.1)
    by_cases hc1 : c.1 < ν.colLen 0
    · have hpos : 0 < ν.rowLen c.1 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hc1)
      rw [ite_eq_left hc1, show ν.rowLen c.1 = 1 by omega]
    · rw [ite_eq_right hc1, YoungDiagram.rowLen_eq_zero_of_colLen_le (not_lt.mp hc1)]

/-- Reindex a sum over all subdiagrams of `(1^r)` as a sum over `s ∈ range (r + 1)`. -/
lemma sum_subdiagrams_ofPartition_ones {M : Type*} [AddCommMonoid M] (r : ℕ)
    (f : YoungDiagram → M) :
    ∑ ν ∈ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).subdiagrams, f ν =
      ∑ s ∈ range (r + 1), f (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) := by
  refine Finset.sum_bij (fun ν _ ↦ ν.colLen 0) ?_ ?_ ?_ ?_
  · intro ν hν
    rcases eq_ofPartition_ones_of_le (YoungDiagram.mem_subdiagrams.mp hν) with ⟨s, hs, rfl⟩
    rw [colLen_zero_ofPartition_ones]
    exact mem_range.mpr (Nat.lt_succ_of_le hs)
  · intro ν₁ hν₁ ν₂ hν₂ heq
    rcases eq_ofPartition_ones_of_le (YoungDiagram.mem_subdiagrams.mp hν₁) with ⟨s₁, _, rfl⟩
    rcases eq_ofPartition_ones_of_le (YoungDiagram.mem_subdiagrams.mp hν₂) with ⟨s₂, _, rfl⟩
    rw [colLen_zero_ofPartition_ones, colLen_zero_ofPartition_ones] at heq
    rw [heq]
  · intro s hs
    exact ⟨YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s),
      YoungDiagram.mem_subdiagrams.mpr
        (ofPartition_ones_le_iff.mpr (Nat.lt_succ_iff.mp (mem_range.mp hs))),
      colLen_zero_ofPartition_ones s⟩
  · intro ν hν
    rcases eq_ofPartition_ones_of_le (YoungDiagram.mem_subdiagrams.mp hν) with ⟨s, _, rfl⟩
    rw [colLen_zero_ofPartition_ones]

private lemma shiftedContentProd_ofPartition_ones {K : Type*} [Field K] [CharZero K]
    {s n : ℕ} (hsn : s ≤ n) :
    ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).shiftedContentProd n : K) =
      (n.factorial : K) / ((n - s).factorial : K) := by
  have hq :
      ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).shiftedContentProd n : ℚ) =
        (n.factorial : ℚ) / ((n - s).factorial : ℚ) := by
    rw [YoungDiagram.cast_shiftedContentProd_eq_prod_range
      (by rw [colLen_zero_ofPartition_ones]; exact hsn), colLen_zero_ofPartition_ones]
    have hcongr :
        (∏ j ∈ range s,
          (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).rowLen j +
              n - 1 - j).factorial : ℚ) / ((n - 1 - j).factorial : ℚ)) =
        ∏ j ∈ range s, (((1 + n - 1 - j).factorial : ℚ) / ((n - 1 - j).factorial : ℚ)) := by
      refine prod_congr rfl fun j hj ↦ ?_
      rw [rowLen_ofPartition_ones, ite_eq_left (mem_range.mp hj)]
    rw [hcongr]
    clear hcongr
    induction s with
    | zero => simp [Nat.factorial_ne_zero]
    | succ s ih =>
      rw [prod_range_succ, ih (Nat.le_of_succ_le hsn),
        show 1 + n - 1 - s = (n - 1 - s) + 1 by omega,
        show n - s = (n - 1 - s) + 1 by omega,
        show n - (s + 1) = n - 1 - s by omega, Nat.factorial_succ]
      push_cast
      have h1 : ((n - 1 - s).factorial : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((n - 1 - s : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      field_simp [h1, h2]
  simpa [map_intCast, map_div₀, map_natCast] using congrArg (algebraMap ℚ K) hq

private lemma shiftedContentProd_ofPartition_ones_div {K : Type*} [Field K] [CharZero K]
    {s r n : ℕ} (hsr : s ≤ r) (hrn : r ≤ n) :
    ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).shiftedContentProd n : K) /
        ((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).shiftedContentProd n : K) =
      ((n - s).factorial : K) / ((n - r).factorial : K) := by
  rw [shiftedContentProd_ofPartition_ones hrn,
    shiftedContentProd_ofPartition_ones (hsr.trans hrn)]
  have h1 : (n.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2 : ((n - s).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h3 : ((n - r).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [h1, h2, h3]

/-- Ratio of shifted Gamma products between single-column shapes `(1^r)` and `(1^s)` for
`s ≤ r ≤ n` and `-1 < γ`. -/
lemma shiftedGammaProd_ofPartition_ones_div {s r n : ℕ} (hsr : s ≤ r) (hrn : r ≤ n)
    {γ : ℝ} (hγ : -1 < γ) :
    (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).shiftedGammaProd n γ /
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).shiftedGammaProd n γ =
      Real.Gamma ((n - s : ℕ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1) := by
  have hstep : ∀ k, k + 1 ≤ n →
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (k + 1))).shiftedGammaProd n γ /
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).shiftedGammaProd n γ =
      Real.Gamma ((n - k : ℕ) + γ + 1) / Real.Gamma ((n - (k + 1) : ℕ) + γ + 1) := by
    intro k hkn
    let j₀ : Fin n := ⟨k, hkn⟩
    have hsp : ∀ ν : YoungDiagram, ν.shiftedGammaProd n γ =
        Real.Gamma ((ν.rowLen j₀ : ℝ) + n - 1 - j₀ + γ + 1) *
          ∏ j ∈ univ.erase j₀, Real.Gamma ((ν.rowLen j : ℝ) + n - 1 - j + γ + 1) := fun ν ↦ by
      rw [YoungDiagram.shiftedGammaProd_def, ← mul_prod_erase univ _ (mem_univ j₀)]
    rw [hsp, hsp]
    have hrest :
        (∏ j ∈ univ.erase j₀, Real.Gamma (((YoungDiagram.ofPartition
          (TauCeti.Nat.Partition.ones (k + 1))).rowLen j : ℝ) + n - 1 - j + γ + 1)) =
        ∏ j ∈ univ.erase j₀, Real.Gamma (((YoungDiagram.ofPartition
          (TauCeti.Nat.Partition.ones k)).rowLen j : ℝ) + n - 1 - j + γ + 1) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hne : j.1 ≠ k := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      by_cases hjk : j.1 < k
      · rw [rowLen_ofPartition_ones, rowLen_ofPartition_ones,
          ite_eq_left (show j.1 < k + 1 by omega), ite_eq_left hjk]
      · rw [rowLen_ofPartition_ones, rowLen_ofPartition_ones,
          ite_eq_right (show ¬ (j.1 < k + 1) by omega), ite_eq_right hjk]
    have hpne :
        (∏ j ∈ univ.erase j₀, Real.Gamma (((YoungDiagram.ofPartition
          (TauCeti.Nat.Partition.ones k)).rowLen j : ℝ) + n - 1 - j + γ + 1)) ≠ 0 := by
      refine prod_ne_zero_iff.mpr fun j _ ↦ (Real.Gamma_pos_of_pos ?_).ne'
      have h1 : (j.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast j.isLt
      have hr0 : (0 : ℝ) ≤ (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).rowLen j :=
        Nat.cast_nonneg _
      linarith
    have hr1 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (k + 1))).rowLen j₀ = 1 := by
      rw [rowLen_ofPartition_ones, ite_eq_left (by simp [j₀])]
    have hr0 : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).rowLen j₀ = 0 := by
      rw [rowLen_ofPartition_ones, ite_eq_right (by simp [j₀])]
    rw [hrest, hr1, hr0]
    simp only [j₀, Nat.cast_sub (Nat.le_of_succ_le hkn), Nat.cast_sub hkn]
    push_cast
    rw [show (1 : ℝ) + (n : ℝ) - 1 - k + γ + 1 = (n : ℝ) - k + γ + 1 by ring,
      show (0 : ℝ) + (n : ℝ) - 1 - k + γ + 1 = (n : ℝ) - (k + 1) + γ + 1 by ring,
      mul_div_mul_right _ _ hpne]
  let sp (k : ℕ) := (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones k)).shiftedGammaProd n γ
  have hsp_ne : ∀ k, sp k ≠ 0 := fun k ↦ (YoungDiagram.shiftedGammaProd_pos n hγ _).ne'
  have hg_ne : ∀ k, Real.Gamma ((n - k : ℕ) + γ + 1) ≠ 0 := fun k ↦
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) (n - k)])).ne'
  induction r with
  | zero =>
    obtain rfl : s = 0 := by omega
    rw [div_self (hsp_ne 0), div_self (hg_ne 0)]
  | succ r ih =>
    rcases eq_or_lt_of_le hsr with rfl | hlt
    · rw [div_self (hsp_ne (r + 1)), div_self (hg_ne (r + 1))]
    · have ih' := ih (Nat.lt_succ_iff.mp hlt) (Nat.le_of_succ_le hrn)
      calc sp (r + 1) / sp s = (sp (r + 1) / sp r) * (sp r / sp s) := by
            field_simp [hsp_ne s, hsp_ne r]
        _ = (Real.Gamma ((n - r : ℕ) + γ + 1) / Real.Gamma ((n - (r + 1) : ℕ) + γ + 1)) *
            (Real.Gamma ((n - s : ℕ) + γ + 1) / Real.Gamma ((n - r : ℕ) + γ + 1)) := by
            rw [hstep r hrn, ih']
        _ = _ := by field_simp [hg_ne r]

private theorem det_betaNumber_ones_reduce {F : ℤ → ℚ} (hF_neg : ∀ d < 0, F d = 0)
    (hF_zero : F 0 = 1) {s r : ℕ} (hsr : s ≤ r) :
    (Matrix.of fun j k : Fin r ↦
        F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen j : ℤ) -
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).rowLen k - j + k)).det =
      (Matrix.of fun j k : Fin (r - s) ↦
        F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))).rowLen j : ℤ) -
          j + k)).det := by
  let e : Fin s ⊕ Fin (r - s) ≃ Fin r :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' hsr))
  rw [← Matrix.det_submatrix_equiv_self e]
  let M : Matrix (Fin s ⊕ Fin (r - s)) (Fin s ⊕ Fin (r - s)) ℚ :=
    (Matrix.of fun j k : Fin r ↦
      F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen j : ℤ) -
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).rowLen k - j + k)).submatrix e e
  have hM : M = Matrix.fromBlocks (Matrix.of fun j k : Fin s ↦ F ((k : ℤ) - j))
      (M.submatrix Sum.inl Sum.inr) 0 (Matrix.of fun j k : Fin (r - s) ↦
        F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))).rowLen j : ℤ) -
          j + k)) := by
    ext (j₁ | j₂) (k₁ | k₂)
    · simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_left,
        Fin.val_castAdd, rowLen_ofPartition_ones]
      rw [ite_eq_left (j₁.isLt.trans_le hsr), ite_eq_left k₁.isLt]
      congr 1; omega
    · rfl
    · simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
        finSumFinEquiv_apply_right, finSumFinEquiv_apply_left, Fin.val_natAdd, Fin.val_castAdd,
        rowLen_ofPartition_ones]
      rw [ite_eq_left (show s + j₂ < r by omega), ite_eq_left k₁.isLt]
      exact hF_neg _ (by have := k₁.isLt; omega)
    · simp only [M, e, Matrix.submatrix_apply, Matrix.of_apply, Matrix.fromBlocks_apply₂₂,
        Equiv.trans_apply, finCongr_apply, Fin.val_cast, finSumFinEquiv_apply_right,
        Fin.val_natAdd, rowLen_ofPartition_ones]
      rw [ite_eq_left (show s + j₂ < r by omega), ite_eq_right (show ¬ (s + k₂ < s) by omega),
        ite_eq_left j₂.isLt]
      congr 1; omega
  have hU : (Matrix.of fun j k : Fin s ↦ F ((k : ℤ) - j)).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (M := Matrix.of fun j k : Fin s ↦ F ((k : ℤ) - j))
      fun j k hkj ↦ hF_neg _ (by have h := Fin.lt_def.mp hkj; dsimp only [id] at h; omega)]
    exact prod_eq_one fun j _ ↦ by simp [hF_zero]
  change M.det = _
  rw [hM, Matrix.det_fromBlocks_zero₂₁, hU, one_mul]

/-- Hermite transition determinant between single-column diagrams `(1^r)` and `(1^s)` (`s ≤ r`):
`D_{(1^r),(1^s)}^{(H)}(r) = (-1)^{(r-s)/2} / ((r-s)/2)!` if `Even (r - s)`, and `0` otherwise. -/
theorem hermiteTransDet_ones_ones {s r : ℕ} (hsr : s ≤ r) :
    MvPolynomial.hermiteTransDet
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) r =
      if Even (r - s) then (-1 : ℚ) ^ ((r - s) / 2) / (((r - s) / 2).factorial : ℚ) else 0 := by
  let F : ℤ → ℚ := fun d ↦
    if 0 ≤ d ∧ Even d.toNat then ((Nat.factorial (d.toNat / 2) : ℚ))⁻¹ else 0
  have hF_neg : ∀ d < 0, F d = 0 := fun d hd ↦ ite_eq_right (fun h ↦ (not_le.mpr hd) h.1)
  have hL : MvPolynomial.hermiteTransDet
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) r =
      (Matrix.of fun j k : Fin r ↦
        F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen j : ℤ) -
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).rowLen k - j + k)).det := by
    rw [MvPolynomial.hermiteTransDet_def]; congr 1; ext j k
    simp only [Matrix.of_apply, F]
    exact if_congr (and_congr (by omega) Iff.rfl) rfl rfl
  have hR : (Matrix.of fun j k : Fin (r - s) ↦
      F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))).rowLen j : ℤ) -
        j + k)).det =
      MvPolynomial.hermiteTransDet
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))) ⊥ (r - s) := by
    rw [MvPolynomial.hermiteTransDet_def]; congr 1; ext j k
    simp only [Matrix.of_apply, YoungDiagram.rowLen_bot, Nat.cast_zero, sub_zero, F]
    exact if_congr (and_congr (by omega) Iff.rfl) rfl rfl
  rw [hL, det_betaNumber_ones_reduce (F := F) hF_neg (by simp [F]) hsr, hR]
  by_cases hev : Even (r - s)
  · rw [ite_eq_left hev]
    set d := (r - s) / 2
    have hmul : r - s = 2 * d := (Nat.mul_div_cancel' (even_iff_two_dvd.mp hev)).symm
    rw [hmul, MvPolynomial.hermiteTransDet_bot_of_even (TauCeti.Nat.Partition.ones (2 * d))
        (by rw [colLen_zero_ofPartition_ones]),
      TauCeti.spechtCharValue_ones, Nat.Partition.replicateTwo_parts, Multiset.card_replicate,
      show (-1 : ℤ) ^ (2 * d + d) = (-1 : ℤ) ^ d by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]]
    simp
  · rw [ite_eq_right hev]
    exact MvPolynomial.hermiteTransDet_bot_of_odd
      (by rw [colLen_zero_ofPartition_ones])
      (by rw [YoungDiagram.card_ofPartition]; exact Nat.not_even_iff_odd.mp hev)

/-- Laguerre transition determinant between single-column diagrams `(1^r)` and `(1^s)` (`s ≤ r`):
`D_{(1^r),(1^s)}^{(L)}(r) = 1 / (r - s)!`. -/
theorem laguerreTransDet_ones_ones {s r : ℕ} (hsr : s ≤ r) :
    MvPolynomial.laguerreTransDet
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) r =
      (((r - s).factorial : ℚ))⁻¹ := by
  let F : ℤ → ℚ := fun d ↦ if 0 ≤ d then ((Nat.factorial d.toNat : ℚ))⁻¹ else 0
  have hL : MvPolynomial.laguerreTransDet
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) r =
      (Matrix.of fun j k : Fin r ↦
        F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).rowLen j : ℤ) -
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)).rowLen k - j + k)).det := by
    rw [MvPolynomial.laguerreTransDet_def]; congr 1; ext j k
    simp only [Matrix.of_apply, F]
    exact if_congr (by omega) rfl rfl
  have hR : (Matrix.of fun j k : Fin (r - s) ↦
      F (((YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))).rowLen j : ℤ) -
        j + k)).det =
      MvPolynomial.laguerreTransDet
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - s))) ⊥ (r - s) := by
    rw [MvPolynomial.laguerreTransDet_def]; congr 1; ext j k
    simp only [Matrix.of_apply, YoungDiagram.rowLen_bot, Nat.cast_zero, sub_zero, F]
    exact if_congr (by omega) rfl rfl
  rw [hL, det_betaNumber_ones_reduce (F := F) (fun d hd ↦ ite_eq_right (not_le.mpr hd))
      (by simp [F]) hsr, hR,
    MvPolynomial.laguerreTransDet_bot (TauCeti.Nat.Partition.ones (r - s))
      (by rw [colLen_zero_ofPartition_ones]),
    TauCeti.finrank_spechtModule_ones, Nat.cast_one, one_div]

end ColumnDiagrams

/-! ### Shared OPE Evaluation and Schur-Product Helpers -/

section OPEHelpers

/-- Evaluating the complexified real multivariate polynomial `P` at `(x i : ℂ)` agrees with
coercing `MvPolynomial.eval x P` to `ℂ`. -/
lemma aeval_ofReal_eq_coe_eval {n : ℕ} (x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom P) =
      (MvPolynomial.eval x P : ℂ) := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial d c =>
    simp [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod]

/-- Complexified evaluation of a real scalar multiple `c • P` at `(x i : ℂ)`. -/
lemma aeval_ofReal_smul {n : ℕ} (x : Fin n → ℝ) (c : ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.map Complex.ofRealHom (c • P)) =
      (c : ℂ) * (MvPolynomial.eval x P : ℂ) := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.map_C, map_mul, MvPolynomial.aeval_C,
    aeval_ofReal_eq_coe_eval]
  rfl

/-- Complexified real multivariate polynomials are integrable with respect to `opeEigenMeasure`. -/
lemma integrable_eval_ope {S : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {normSq : ℕ → ℝ}
    (hs : MeasurableSet S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ho : Polynomial.IsMonicOrthogonalOn S w φ normSq) (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ (MvPolynomial.eval x P : ℂ))
      (opeEigenMeasure S w n) := by
  have h := integrable_aeval_mvPolynomial_opeEigenMeasure hs hw ho (N := n)
    (MvPolynomial.map Complex.ofRealHom P)
  exact h.congr (Filter.Eventually.of_forall fun x ↦ aeval_ofReal_eq_coe_eval x P)

/-- Real multivariate polynomials are integrable with respect to `opeEigenMeasure`. -/
lemma integrable_eval_ope_real {S : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {normSq : ℕ → ℝ}
    (hs : MeasurableSet S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ho : Polynomial.IsMonicOrthogonalOn S w φ normSq) (n : ℕ) (P : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x : Fin n → ℝ ↦ MvPolynomial.eval x P) (opeEigenMeasure S w n) := by
  have h := (integrable_eval_ope hs hw ho n P).re
  simpa [RCLike.re_to_complex, Complex.ofReal_re] using h

/-- Dual Kostka expansion of an OPE expectation of a product of elementary symmetric polynomials
into Schur-polynomial expectations with coefficients `K_{μ', λ}`. -/
lemma integral_prod_parts_esymm_ope_bridge {S : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]}
    {normSq : ℕ → ℝ} (hs : MeasurableSet S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ho : Polynomial.IsMonicOrthogonalOn S w φ normSq) {n wdeg : ℕ} (lam : wdeg.Partition) :
    ∫ x : Fin n → ℝ, (lam.parts.map fun a ↦
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ a)).prod
        ∂(opeEigenMeasure S w n) =
      ∑ μ : wdeg.Partition, (TauCeti.kostkaNumber μ.conjugate lam : ℂ) *
        ∫ x : Fin n → ℝ,
          (MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ (YoungDiagram.ofPartition μ)) : ℂ)
          ∂(opeEigenMeasure S w n) := by
  have hes : ∀ x : Fin n → ℝ,
      (lam.parts.map fun a ↦
        MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin n) ℂ a)).prod =
      MvPolynomial.aeval (fun i ↦ (x i : ℂ))
        (MvPolynomial.map Complex.ofRealHom (MvPolynomial.esymmPart (Fin n) ℝ lam)) := by
    intro x
    rw [MvPolynomial.esymmPart, map_multiset_prod, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun a _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [MvPolynomial.map_esymm]
  have hesp := congrArg (MvPolynomial.map Complex.ofRealHom)
    (TauCeti.esymmPart_eq_sum_kostkaNumber_smul_schurPoly (Fin n) (R := ℝ) lam)
  rw [map_sum] at hesp
  have hterm : ∀ x : Fin n → ℝ,
      MvPolynomial.aeval (fun i ↦ (x i : ℂ))
        (MvPolynomial.map Complex.ofRealHom (MvPolynomial.esymmPart (Fin n) ℝ lam)) =
      ∑ μ : wdeg.Partition, (TauCeti.kostkaNumber μ.conjugate lam : ℂ) *
        (MvPolynomial.eval x
          (TauCeti.diagramSchurPoly n ℝ (YoungDiagram.ofPartition μ)) : ℂ) := by
    intro x
    rw [hesp, map_sum]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [aeval_ofReal_smul, TauCeti.schurPoly_eq_rename, MvPolynomial.eval_rename]
    have heq : ∀ (m : ℕ) (hm : m = n) (e : Fin m ≃ Fin n),
        MvPolynomial.eval (x ∘ e) (TauCeti.diagramSchurPoly m ℝ (YoungDiagram.ofPartition μ)) =
          MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ (YoungDiagram.ofPartition μ)) := by
      rintro m rfl e
      rw [← MvPolynomial.eval_rename,
        TauCeti.isSymmetric_diagramSchurPoly m ℝ (YoungDiagram.ofPartition μ) e]
    rw [heq (Fintype.card (Fin n)) (Fintype.card_fin n) (Fintype.equivFin (Fin n)).symm,
      Complex.ofReal_natCast]
  simp_rw [hes, hterm]
  rw [integral_finsetSum _ fun μ _ ↦ (integrable_eval_ope hs hw ho n _).const_mul _]
  exact sum_congr rfl fun μ _ ↦ integral_const_mul _ _

/-- Integrating a Schur polynomial expanded in an orthogonal multivariate polynomial basis
extracts the `⊥` coefficient. -/
lemma integral_diagramSchurPoly_bot_coeff {S : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]}
    {normSq : ℕ → ℝ} (hs : MeasurableSet S) (hw : ∀ x ∈ S, 0 ≤ w x)
    (ho : Polynomial.IsMonicOrthogonalOn S w φ normSq) {n : ℕ} {μ : YoungDiagram}
    (basis : YoungDiagram → MvPolynomial (Fin n) ℝ) (coeff : YoungDiagram → ℝ)
    (hexp : TauCeti.diagramSchurPoly n ℝ μ = ∑ ν ∈ μ.subdiagrams, coeff ν • basis ν)
    (hbot : ∫ x : Fin n → ℝ, (MvPolynomial.eval x (basis ⊥) : ℂ) ∂(opeEigenMeasure S w n) = 1)
    (hne : ∀ ν ∈ μ.subdiagrams, ν ≠ ⊥ →
      ∫ x : Fin n → ℝ, (MvPolynomial.eval x (basis ν) : ℂ) ∂(opeEigenMeasure S w n) = 0) :
    ∫ x : Fin n → ℝ, (MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ) : ℂ)
        ∂(opeEigenMeasure S w n) = (coeff ⊥ : ℂ) := by
  classical
  have hfn : ∀ x : Fin n → ℝ,
      (MvPolynomial.eval x (TauCeti.diagramSchurPoly n ℝ μ) : ℂ) =
      ∑ ν ∈ μ.subdiagrams, (coeff ν : ℂ) * (MvPolynomial.eval x (basis ν) : ℂ) := by
    intro x
    rw [hexp, map_sum]
    push_cast
    refine sum_congr rfl fun ν _ ↦ ?_
    simp [Algebra.smul_def]
  simp_rw [hfn]
  rw [integral_finsetSum _ fun ν _ ↦ (integrable_eval_ope hs hw ho n (basis ν)).const_mul _]
  have hterm : ∀ ν ∈ μ.subdiagrams,
      (∫ x : Fin n → ℝ, (coeff ν : ℂ) * (MvPolynomial.eval x (basis ν) : ℂ)
        ∂(opeEigenMeasure S w n)) = if ν = ⊥ then (coeff ⊥ : ℂ) else 0 := by
    intro ν hν
    rw [integral_const_mul]
    split_ifs with h
    · subst h; rw [hbot, mul_one]
    · rw [hne ν hν h, mul_zero]
  rw [sum_congr rfl hterm, sum_eq_single ⊥ (fun _ _ h ↦ ite_eq_right h)
    (fun h ↦ absurd (YoungDiagram.mem_subdiagrams.mpr bot_le) h), ite_eq_left rfl]

private lemma continuous_eval_mvPolynomial_complex {n : ℕ} (P : MvPolynomial (Fin n) ℂ) :
    Continuous fun x : Fin n → ℝ ↦ MvPolynomial.aeval (fun k ↦ (x k : ℂ)) P := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb =>
    simp only [map_add]
    exact ha.add hb
  | monomial d c =>
    simp only [MvPolynomial.aeval_monomial, Finsupp.prod]
    fun_prop

private lemma prod_parts_secularCoeff_eq_fin {n w : ℕ} (lam : w.Partition)
    (M : Matrix (Fin n) (Fin n) ℂ) :
    (lam.parts.map fun a ↦ secularCoeff M a).prod =
      ∏ j : Fin lam.parts.toList.length, secularCoeff M (lam.parts.toList[j]) := by
  conv_lhs => rw [← Multiset.coe_toList lam.parts, Multiset.map_coe, Multiset.prod_coe]
  exact (Fin.prod_univ_fun_getElem lam.parts.toList (fun a ↦ secularCoeff M a)).symm

end OPEHelpers

/-! ### GUE Secular Coefficients (Sec. 5, eqs. (5.4)–(5.15) & Repaired Prop. 5.1) -/

section GUESecular

/-- Exact evaluation of `MvPolynomial.hermitePsiCoeff` between single-column shapes `(1^r)` and
`(1^s)` for `s ≤ r ≤ n` (eq. (5.5)). -/
theorem hermitePsiCoeff_ones_ones {K : Type*} [Field K] [CharZero K] {N : K} (hN : N ≠ 0)
    {s r n : ℕ} (hsr : s ≤ r) (hrn : r ≤ n) :
    MvPolynomial.hermitePsiCoeff N n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) =
      if Even (r - s) then
        (-1 : K) ^ ((r - s) / 2) *
          (((n - s).factorial : K) /
            ((2 * N) ^ ((r - s) / 2) * (((r - s) / 2).factorial : K) *
              ((n - r).factorial : K)))
      else 0 := by
  have hμ_col : (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r)).colLen 0 ≤ n := by
    rw [colLen_zero_ofPartition_ones]; exact hrn
  rw [MvPolynomial.hermitePsiCoeff_def, YoungDiagram.card_ofPartition,
    YoungDiagram.card_ofPartition,
    MvPolynomial.hermiteTransDet_eq_of_colLen_le (ofPartition_ones_le_iff.mpr hsr) hμ_col,
    colLen_zero_ofPartition_ones, hermiteTransDet_ones_ones hsr]
  by_cases hev : Even (r - s)
  · rw [ite_eq_left hev, ite_eq_left hev, ite_eq_left hev,
      shiftedContentProd_ofPartition_ones_div hsr hrn, zpow_neg, zpow_natCast]
    push_cast
    have hpow : (2 * N) ^ ((r - s) / 2) ≠ 0 := pow_ne_zero _ (mul_ne_zero two_ne_zero hN)
    have hf1 : (((r - s) / 2).factorial : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hf2 : ((n - r).factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [hpow, hf1, hf2]
  · rw [ite_eq_right hev, ite_eq_right hev]

/-- Expansion of `MvPolynomial.esymm (Fin n) K r` in single-column multivariate Hermite
polynomials (Sec. 5, eqs. (5.4)–(5.5)) for `r ≤ n` and `N ≠ 0`. -/
theorem esymm_eq_sum_multivariateHermite_explicit {K : Type*} [Field K] [CharZero K] {N : K}
    (hN : N ≠ 0) {n r : ℕ} (hr : r ≤ n) :
    MvPolynomial.esymm (Fin n) K r =
      ∑ j ∈ range (r / 2 + 1),
        ((-1 : K) ^ j * (((n - r + 2 * j).factorial : K) /
            ((2 * N) ^ j * (j.factorial : K) * ((n - r).factorial : K)))) •
          MvPolynomial.multivariateHermite N n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - 2 * j))) := by
  rw [MvPolynomial.esymm_eq_sum_multivariateHermite_ones hN hr, sum_subdiagrams_ofPartition_ones]
  let term (s : ℕ) : MvPolynomial (Fin n) K :=
    MvPolynomial.hermitePsiCoeff N n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones r))
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s)) •
      MvPolynomial.multivariateHermite N n
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones s))
  change ∑ s ∈ range (r + 1), term s = _
  have hfilt : ∑ s ∈ range (r + 1), term s =
      ∑ s ∈ (range (r + 1)).filter (fun s ↦ Even (r - s)), term s := by
    refine (Finset.sum_filter_of_ne fun s hs hne ↦ ?_).symm
    by_contra hodd; apply hne
    simp only [term, hermitePsiCoeff_ones_ones hN (Nat.lt_succ_iff.mp (mem_range.mp hs)) hr,
      ite_eq_right hodd, zero_smul]
  have hbij : ∑ s ∈ (range (r + 1)).filter (fun s ↦ Even (r - s)), term s =
      ∑ j ∈ range (r / 2 + 1), term (r - 2 * j) := by
    refine sum_bij (fun s _ ↦ (r - s) / 2) ?_ ?_ ?_ ?_
    · intro s hs; rw [mem_filter, mem_range] at hs; exact mem_range.mpr (by omega)
    · intro s₁ hs₁ s₂ hs₂ heq
      rw [mem_filter, mem_range] at hs₁ hs₂
      obtain ⟨k₁, hk₁⟩ := hs₁.2; obtain ⟨k₂, hk₂⟩ := hs₂.2; omega
    · intro j hj
      have hj' : 2 * j ≤ r := by rw [mem_range] at hj; omega
      exact ⟨r - 2 * j, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨j, by omega⟩⟩, by omega⟩
    · intro s hs
      rw [mem_filter, mem_range] at hs; obtain ⟨k, hk⟩ := hs.2
      rw [show r - 2 * ((r - s) / 2) = s by omega]
  rw [hfilt, hbij]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjle : 2 * j ≤ r := by rw [mem_range] at hj; omega
  simp only [term]
  rw [hermitePsiCoeff_ones_ones hN (by omega) hr, ite_eq_left ⟨j, by omega⟩,
    show (r - (r - 2 * j)) / 2 = j by omega, show n - (r - 2 * j) = n - r + 2 * j by omega]

/-- Even-degree Hermite expansion of `e_{2r}` for `2 * r ≤ n` (eq. (5.6)). -/
theorem esymm_two_mul_eq_sum_multivariateHermite {K : Type*} [Field K] [CharZero K] {N : K}
    (hN : N ≠ 0) {n r : ℕ} (hr : 2 * r ≤ n) :
    MvPolynomial.esymm (Fin n) K (2 * r) =
      ∑ j ∈ range (r + 1),
        ((-1 : K) ^ (r - j) * (((n - 2 * j).factorial : K) /
            ((2 * N) ^ (r - j) * ((r - j).factorial : K) *
              ((n - 2 * r).factorial : K)))) •
          MvPolynomial.multivariateHermite N n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * j))) := by
  rw [esymm_eq_sum_multivariateHermite_explicit hN hr, show (2 * r) / 2 = r by omega]
  rw [← sum_range_reflect (fun j ↦ ((-1 : K) ^ j * (((n - 2 * r + 2 * j).factorial : K) /
      ((2 * N) ^ j * (j.factorial : K) * ((n - 2 * r).factorial : K)))) •
    MvPolynomial.multivariateHermite N n
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * r - 2 * j)))) (r + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show r + 1 - 1 - j = r - j by omega, show 2 * r - 2 * (r - j) = 2 * j by omega,
    show n - 2 * r + 2 * (r - j) = n - 2 * j by omega]

/-- Odd-degree Hermite expansion of `e_{2r+1}` for `2 * r + 1 ≤ n` (eq. (5.7)). -/
theorem esymm_two_mul_add_one_eq_sum_multivariateHermite {K : Type*} [Field K] [CharZero K]
    {N : K} (hN : N ≠ 0) {n r : ℕ} (hr : 2 * r + 1 ≤ n) :
    MvPolynomial.esymm (Fin n) K (2 * r + 1) =
      ∑ j ∈ range (r + 1),
        ((-1 : K) ^ (r - j) * (((n - 2 * j - 1).factorial : K) /
            ((2 * N) ^ (r - j) * ((r - j).factorial : K) *
              ((n - 2 * r - 1).factorial : K)))) •
          MvPolynomial.multivariateHermite N n
            (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * j + 1))) := by
  rw [esymm_eq_sum_multivariateHermite_explicit hN hr, show (2 * r + 1) / 2 = r by omega]
  rw [← sum_range_reflect (fun j ↦ ((-1 : K) ^ j * (((n - (2 * r + 1) + 2 * j).factorial : K) /
      ((2 * N) ^ j * (j.factorial : K) * ((n - (2 * r + 1)).factorial : K)))) •
    MvPolynomial.multivariateHermite N n
      (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * r + 1 - 2 * j)))) (r + 1)]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjr : j ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show r + 1 - 1 - j = r - j by omega, show 2 * r + 1 - 2 * (r - j) = 2 * j + 1 by omega,
    show n - (2 * r + 1) + 2 * (r - j) = n - 2 * j - 1 by omega,
    show n - (2 * r + 1) = n - 2 * r - 1 by omega]

private lemma integral_eval_multivariateHermite_mul_gue {N : ℕ} (hN : 1 ≤ N)
    {μ ν : YoungDiagram} [Decidable (μ = ν)] (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) :
    ∫ x : Fin N → ℝ,
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N μ) : ℂ) *
          (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N ν) : ℂ)
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) =
      if μ = ν then ((N : ℂ) ^ (-(μ.card : ℤ)) * (μ.shiftedContentProd N : ℂ)) else 0 := by
  have hreal := integral_multivariateHermite_mul_opeEigenMeasure (Nat.cast_pos.mpr hN) hμ hν
  have hfn : (fun x : Fin N → ℝ ↦
      (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N μ) : ℂ) *
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N ν) : ℂ)) =
      fun x ↦ RCLike.ofReal (K := ℂ)
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N μ) *
          MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N ν)) := by
    ext x; exact (Complex.ofReal_mul _ _).symm
  rw [hfn, integral_ofReal, hreal]
  change ((if μ = ν then _ else 0 : ℝ) : ℂ) = _
  split_ifs with h
  · push_cast; rfl
  · simp

private lemma integral_eval_multivariateHermite_gue_bot {N : ℕ} (hN : 1 ≤ N)
    {ν : YoungDiagram} [Decidable (ν = ⊥)] (hν : ν.colLen 0 ≤ N) :
    ∫ x : Fin N → ℝ,
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N ν) : ℂ)
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) =
      if ν = ⊥ then 1 else 0 := by
  have hbot : ∀ x : Fin N → ℝ,
      (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N ⊥) : ℂ) = 1 :=
    fun x ↦ by
      rw [MvPolynomial.multivariateHermite_bot (N := (N : ℝ)) N, map_one, Complex.ofReal_one]
  have h := integral_eval_multivariateHermite_mul_gue hN hν
    (by simp : (⊥ : YoungDiagram).colLen 0 ≤ N)
  simp_rw [hbot, mul_one] at h
  rw [h]
  split_ifs with hb
  · subst hb
    have hcard : (⊥ : YoungDiagram).card = 0 := by simp [YoungDiagram.card]
    simp [hcard]
  · rfl

/-- Expectation of a single GUE secular coefficient `𝔼_N^{(H)}[Sc_r(M)]` (eq. (5.8)),
with `r ≤ N` guard against `ℕ` subtraction underflow. -/
theorem integral_secularCoeff_gaussianEnsemble_two {N : ℕ} (hN : 1 ≤ N) (r : ℕ) :
    ∫ g, secularCoeff (gaussianEnsemble 2 N g) r ∂(gaussianMatrixMeasure N) =
      if Even r ∧ r ≤ N then
        (-1 : ℂ) ^ (r / 2) *
          (1 / ((2 * (N : ℂ)) ^ (r / 2) * ((r / 2).factorial : ℂ))) *
          ((N.factorial : ℂ) / ((N - r).factorial : ℂ))
      else 0 := by
  classical
  have hbr := integral_prod_secularCoeff_gaussianEnsemble_two hN (fun _ : Fin 1 ↦ r)
  simp only [Fin.prod_univ_one] at hbr
  rw [hbr]
  by_cases hrN : r ≤ N
  · have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have he := congrArg (MvPolynomial.map Complex.ofRealHom)
      (esymm_eq_sum_multivariateHermite_explicit hNc hrN)
    rw [MvPolynomial.map_esymm] at he
    let c : ℕ → ℝ := fun j ↦ (-1 : ℝ) ^ j * (((N - r + 2 * j).factorial : ℝ) /
      ((2 * (N : ℝ)) ^ j * (j.factorial : ℝ) * ((N - r).factorial : ℝ)))
    have hint : ∀ x : Fin N → ℝ,
        MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ r) =
          ∑ j ∈ range (r / 2 + 1), (c j : ℂ) *
            (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - 2 * j)))) : ℂ) := by
      intro x
      rw [he, map_sum, map_sum]
      refine sum_congr rfl fun j _ ↦ ?_
      exact aeval_ofReal_smul x (c j) _
    simp_rw [hint]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_eval_ope MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) N _).const_mul _]
    have hbot : ∀ j ∈ range (r / 2 + 1),
        (∫ x : Fin N → ℝ, (c j : ℂ) * (MvPolynomial.eval x (MvPolynomial.multivariateHermite
            (N : ℝ) N (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (r - 2 * j)))) : ℂ)
          ∂(opeEigenMeasure Set.univ (gueWeight N) N)) =
        if r = 2 * j then (-1 : ℂ) ^ (r / 2) *
          (1 / ((2 * (N : ℂ)) ^ (r / 2) * ((r / 2).factorial : ℂ))) *
          ((N.factorial : ℂ) / ((N - r).factorial : ℂ)) else 0 := by
      intro j hj
      have hjle : 2 * j ≤ r := by rw [mem_range] at hj; omega
      rw [integral_const_mul, integral_eval_multivariateHermite_gue_bot hN
        (by rw [colLen_zero_ofPartition_ones]; omega), ofPartition_ones_eq_bot_iff]
      split_ifs with hb h2
      · obtain rfl : j = r / 2 := by omega
        have hNeq : N - r + 2 * (r / 2) = N := by omega
        simp only [c, hNeq, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
          Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_natCast,
          Complex.ofReal_ofNat, mul_one]
        ring
      · omega
      · omega
      · simp
    rw [sum_congr rfl hbot]
    by_cases hev : Even r
    · rw [ite_eq_left ⟨hev, hrN⟩]
      obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hev
      rw [sum_eq_single k (fun _ _ h ↦ ite_eq_right (fun h2 ↦ h (by omega)))
        (fun hk ↦ absurd (mem_range.mpr (by omega)) hk), ite_eq_left rfl]
    · rw [ite_eq_right (fun h ↦ hev h.1)]
      exact sum_eq_zero fun j _ ↦ ite_eq_right (fun h ↦ hev ⟨j, by omega⟩)
  · rw [ite_eq_right (fun h ↦ hrN h.2), MvPolynomial.esymm_eq_sum_monomial,
      powersetCard_eq_empty.mpr (by simpa using not_le.mp hrN), sum_empty]
    simp only [map_zero, integral_zero]

/-- Characteristic polynomial expectation expanded in even secular coefficients (eq. (5.9)). -/
theorem integral_det_smul_one_sub_gaussianEnsemble_two_eq_sum_even {N : ℕ} (hN : 1 ≤ N)
    (t : ℂ) :
    ∫ g, (t • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det
        ∂(gaussianMatrixMeasure N) =
      ∑ j ∈ range (N / 2 + 1),
        (∫ g, secularCoeff (gaussianEnsemble 2 N g) (2 * j) ∂(gaussianMatrixMeasure N)) *
          t ^ (N - 2 * j) := by
  have hint : ∀ r : ℕ, Integrable
      (fun g ↦ (-1 : ℂ) ^ r * secularCoeff (gaussianEnsemble 2 N g) r * t ^ (N - r))
      (gaussianMatrixMeasure N) := by
    intro r
    have hbr := integral_gaussianEnsemble_two_eigenvalues hN
      (F := fun x : Fin N → ℝ ↦ MvPolynomial.aeval (fun k ↦ (x k : ℂ))
        (MvPolynomial.esymm (Fin N) ℂ r))
      (Continuous.measurable (continuous_eval_mvPolynomial_complex _))
      (fun σ x ↦ by
        simpa [MvPolynomial.aeval_rename, Function.comp_def] using
          congrArg (MvPolynomial.aeval (fun k ↦ (x k : ℂ)))
            (MvPolynomial.esymm_isSymmetric (Fin N) ℂ r σ))
      (integrable_aeval_mvPolynomial_opeEigenMeasure MeasurableSet.univ
        (fun x _ ↦ gueWeight_nonneg N x)
        (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) _)
    have heq :
        (fun g ↦ (-1 : ℂ) ^ r * secularCoeff (gaussianEnsemble 2 N g) r * t ^ (N - r)) =
        fun g ↦ ((-1 : ℂ) ^ r * t ^ (N - r)) *
          MvPolynomial.aeval (fun k ↦ ((isHermitian_gaussianEnsemble 2 N g).eigenvalues k : ℂ))
            (MvPolynomial.esymm (Fin N) ℂ r) := by
      ext g
      rw [secularCoeff_eq_esymm_eigenvalues (isHermitian_gaussianEnsemble 2 N g) r]
      ring
    rw [heq]; exact hbr.1.const_mul _
  simp_rw [det_smul_one_sub_eq_sum_secularCoeff]
  rw [integral_finsetSum _ fun r _ ↦ hint r]
  have hterm : ∀ r ∈ range (N + 1),
      (∫ g, (-1 : ℂ) ^ r * secularCoeff (gaussianEnsemble 2 N g) r * t ^ (N - r)
        ∂(gaussianMatrixMeasure N)) =
      if Even r then
        (∫ g, secularCoeff (gaussianEnsemble 2 N g) r ∂(gaussianMatrixMeasure N)) * t ^ (N - r)
      else 0 := by
    intro r _
    have hre :
        (fun g ↦ (-1 : ℂ) ^ r * secularCoeff (gaussianEnsemble 2 N g) r * t ^ (N - r)) =
        fun g ↦ ((-1 : ℂ) ^ r * t ^ (N - r)) * secularCoeff (gaussianEnsemble 2 N g) r := by
      ext g; ring
    rw [hre, integral_const_mul, integral_secularCoeff_gaussianEnsemble_two hN r]
    by_cases hev : Even r
    · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hev
      rw [ite_eq_left hev, pow_mul, neg_one_sq, one_pow, one_mul, mul_comm]
    · rw [ite_eq_right hev, ite_eq_right (fun h ↦ hev h.1), mul_zero]
  rw [sum_congr rfl hterm, ← Finset.sum_filter_of_ne (p := Even)
    (fun _ _ hne ↦ by by_contra h; exact hne (ite_eq_right h))]
  refine sum_bij (fun r _ ↦ r / 2) ?_ ?_ ?_ ?_
  · intro r hr; rw [mem_filter, mem_range] at hr; exact mem_range.mpr (by omega)
  · intro r₁ hr₁ r₂ hr₂ heq
    rw [mem_filter] at hr₁ hr₂
    obtain ⟨k₁, hk₁⟩ := hr₁.2; obtain ⟨k₂, hk₂⟩ := hr₂.2; omega
  · intro j hj
    have hj' : 2 * j ≤ N := by rw [mem_range] at hj; omega
    exact ⟨2 * j, mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨j, two_mul j⟩⟩, by omega⟩
  · intro r hr
    rw [mem_filter] at hr; obtain ⟨k, hk⟩ := hr.2
    rw [ite_eq_left hr.2, show 2 * (r / 2) = r by omega]

/-- Characteristic polynomial expectation equals `(Polynomial.monicScaledHermite (N : ℂ) N).eval t`
(eq. (5.9)). -/
theorem integral_det_smul_one_sub_gaussianEnsemble_two_eq_eval_monicScaledHermite
    {N : ℕ} (hN : 1 ≤ N) (t : ℂ) :
    ∫ g, (t • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det
        ∂(gaussianMatrixMeasure N) =
      (Polynomial.monicScaledHermite (N : ℂ) N).eval t := by
  rw [integral_det_smul_one_sub_gaussianEnsemble_two_eq_sum_even hN t,
    Polynomial.monicScaledHermite_def]
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjN : 2 * j ≤ N := by rw [mem_range] at hj; omega
  rw [integral_secularCoeff_gaussianEnsemble_two hN (2 * j),
    ite_eq_left ⟨⟨j, by omega⟩, hjN⟩, show (2 * j) / 2 = j by omega]
  ring

private lemma integral_double_sum_hermite_gue {N a b : ℕ} (hN : 1 ≤ N)
    (f g : ℕ → ℕ) (hf : ∀ p ≤ a, f p ≤ N) (hg : ∀ q ≤ b, g q ≤ N) (c₁ c₂ : ℕ → ℝ) :
    ∫ x : Fin N → ℝ,
        (∑ p ∈ range (a + 1), (c₁ p : ℂ) * (MvPolynomial.eval x (MvPolynomial.multivariateHermite
          (N : ℝ) N (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (f p)))) : ℂ)) *
        (∑ q ∈ range (b + 1), (c₂ q : ℂ) * (MvPolynomial.eval x (MvPolynomial.multivariateHermite
          (N : ℝ) N (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (g q)))) : ℂ))
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) =
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1),
        if f p = g q then ((c₁ p * c₂ q : ℝ) : ℂ) *
          ((N : ℂ) ^ (-(f p : ℤ)) * ((N.factorial : ℂ) / ((N - f p).factorial : ℂ)))
        else 0 := by
  classical
  have hfn : ∀ x : Fin N → ℝ,
      (∑ p ∈ range (a + 1), (c₁ p : ℂ) * (MvPolynomial.eval x (MvPolynomial.multivariateHermite
          (N : ℝ) N (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (f p)))) : ℂ)) *
        (∑ q ∈ range (b + 1), (c₂ q : ℂ) * (MvPolynomial.eval x (MvPolynomial.multivariateHermite
          (N : ℝ) N (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (g q)))) : ℂ)) =
      ∑ p ∈ range (a + 1), ∑ q ∈ range (b + 1), ((c₁ p * c₂ q : ℝ) : ℂ) *
        ((MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (f p)))) : ℂ) *
         (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (g q)))) : ℂ)) := by
    intro x; rw [sum_mul]; refine sum_congr rfl fun p _ ↦ ?_
    rw [mul_sum]; refine sum_congr rfl fun q _ ↦ ?_; push_cast; ring
  have hint : ∀ p q, Integrable (fun x : Fin N → ℝ ↦ ((c₁ p * c₂ q : ℝ) : ℂ) *
      ((MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (f p)))) : ℂ) *
       (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
        (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (g q)))) : ℂ)))
      (opeEigenMeasure Set.univ (gueWeight N) N) := fun p q ↦
    ((integrable_eval_ope MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) N
      (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (f p))) *
        MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (g q))))).const_mul
        ((c₁ p * c₂ q : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)
  simp_rw [hfn]
  rw [integral_finsetSum _ fun p _ ↦ integrable_finsetSum _ fun q _ ↦ hint p q]
  refine sum_congr rfl fun p hp ↦ ?_
  rw [integral_finsetSum _ fun q _ ↦ hint p q]
  refine sum_congr rfl fun q hq ↦ ?_
  have hfp := hf p (Nat.lt_succ_iff.mp (mem_range.mp hp))
  have hgq := hg q (Nat.lt_succ_iff.mp (mem_range.mp hq))
  rw [integral_const_mul, integral_eval_multivariateHermite_mul_gue hN
    (by rw [colLen_zero_ofPartition_ones]; exact hfp)
    (by rw [colLen_zero_ofPartition_ones]; exact hgq)]
  by_cases hfg : f p = g q
  · rw [ite_eq_left hfg,
      ite_eq_left (congrArg (fun d ↦ YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones d)) hfg),
      YoungDiagram.card_ofPartition, shiftedContentProd_ofPartition_ones hfp]
  · rw [ite_eq_right hfg, ite_eq_right (fun heq ↦ hfg (ofPartition_ones_inj heq)), mul_zero]

private lemma integral_secularCoeff_mul_eq {N : ℕ} (hN : 1 ≤ N) (a b : ℕ) :
    ∫ g, secularCoeff (gaussianEnsemble 2 N g) a * secularCoeff (gaussianEnsemble 2 N g) b
        ∂(gaussianMatrixMeasure N) =
      ∫ x : Fin N → ℝ,
        MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ a) *
          MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ b)
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) := by
  have hbr := integral_prod_secularCoeff_gaussianEnsemble_two hN
    (fun i : Fin 2 ↦ if i = 0 then a else b)
  simpa [Fin.prod_univ_two] using hbr

/-- Mixed even-odd correlation of GUE secular coefficients vanishes:
`𝔼_N^{(H)}[Sc_{2j}(M) Sc_{2k+1}(M)] = 0` (eq. (5.10)). -/
theorem integral_secularCoeff_even_mul_odd_gaussianEnsemble_two {N : ℕ} (hN : 1 ≤ N) (j k : ℕ) :
    ∫ g, secularCoeff (gaussianEnsemble 2 N g) (2 * j) *
        secularCoeff (gaussianEnsemble 2 N g) (2 * k + 1) ∂(gaussianMatrixMeasure N) = 0 := by
  rw [integral_secularCoeff_mul_eq hN]
  by_cases hjN : 2 * j ≤ N
  · by_cases hkN : 2 * k + 1 ≤ N
    · have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have he1 := congrArg (MvPolynomial.map Complex.ofRealHom)
        (esymm_two_mul_eq_sum_multivariateHermite hNc hjN)
      have he2 := congrArg (MvPolynomial.map Complex.ofRealHom)
        (esymm_two_mul_add_one_eq_sum_multivariateHermite hNc hkN)
      rw [MvPolynomial.map_esymm] at he1 he2
      have hfn : ∀ x : Fin N → ℝ,
          MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * j)) *
            MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * k + 1)) =
          (∑ p ∈ range (j + 1), (((-1 : ℝ) ^ (j - p) * (((N - 2 * p).factorial : ℝ) /
              ((2 * (N : ℝ)) ^ (j - p) * ((j - p).factorial : ℝ) *
                ((N - 2 * j).factorial : ℝ))) : ℝ) : ℂ) *
            (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * p)))) : ℂ)) *
          (∑ q ∈ range (k + 1), (((-1 : ℝ) ^ (k - q) * (((N - 2 * q - 1).factorial : ℝ) /
              ((2 * (N : ℝ)) ^ (k - q) * ((k - q).factorial : ℝ) *
                ((N - 2 * k - 1).factorial : ℝ))) : ℝ) : ℂ) *
            (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
              (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * q + 1)))) : ℂ)) := by
        intro x
        simp only [he1, he2, map_sum]
        congr 1 <;> refine sum_congr rfl fun _ _ ↦ aeval_ofReal_smul x _ _
      simp_rw [hfn]
      rw [integral_double_sum_hermite_gue hN (fun p ↦ 2 * p) (fun q ↦ 2 * q + 1)
        (fun p hp ↦ by omega) (fun q hq ↦ by omega)]
      exact sum_eq_zero fun p _ ↦ sum_eq_zero fun q _ ↦ ite_eq_right (by omega)
    · have h0 : MvPolynomial.esymm (Fin N) ℂ (2 * k + 1) = 0 := by
        rw [MvPolynomial.esymm_eq_sum_monomial,
          powersetCard_eq_empty.mpr (by rw [card_univ, Fintype.card_fin]; omega), sum_empty]
      simp [h0]
  · have h0 : MvPolynomial.esymm (Fin N) ℂ (2 * j) = 0 := by
      rw [MvPolynomial.esymm_eq_sum_monomial,
        powersetCard_eq_empty.mpr (by rw [card_univ, Fintype.card_fin]; omega), sum_empty]
    simp [h0]

private lemma gue_corr_term_algebra {N r s p : ℕ} (hN : 1 ≤ N) (hpr : p ≤ r) (hps : p ≤ s)
    {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((-1 : ℂ) ^ (r - p) * (a / ((2 * (N : ℂ)) ^ (r - p) * ((r - p).factorial : ℂ) * b)) *
      ((-1 : ℂ) ^ (s - p) * (a / ((2 * (N : ℂ)) ^ (s - p) * ((s - p).factorial : ℂ) * c)))) *
      (((N : ℂ) ^ (2 * p))⁻¹ * (d / a)) =
    (-1 / (2 * (N : ℂ))) ^ (r + s) *
      ((2 : ℂ) ^ (2 * p) / (((r - p).factorial : ℂ) * ((s - p).factorial : ℂ)) *
        (d * a / (b * c))) := by
  rw [div_pow]
  have hsign : (-1 : ℂ) ^ (r - p) * (-1 : ℂ) ^ (s - p) = (-1 : ℂ) ^ (r + s) := by
    rw [← pow_add, show r - p + (s - p) = r + s - 2 * p by omega]
    calc (-1 : ℂ) ^ (r + s - 2 * p)
        = (-1 : ℂ) ^ (r + s - 2 * p) * ((-1 : ℂ) ^ 2) ^ p := by simp
      _ = (-1 : ℂ) ^ (r + s) := by
          rw [← pow_mul, ← pow_add, show r + s - 2 * p + 2 * p = r + s by omega]
  have hpow :
      (2 : ℂ) ^ (r + s) = (2 : ℂ) ^ (r - p) * (2 : ℂ) ^ (s - p) * (2 : ℂ) ^ (2 * p) := by
    rw [← pow_add, ← pow_add, show r - p + (s - p) + 2 * p = r + s by omega]
  have hNpow :
      (N : ℂ) ^ (r + s) = (N : ℂ) ^ (r - p) * (N : ℂ) ^ (s - p) * (N : ℂ) ^ (2 * p) := by
    rw [← pow_add, ← pow_add, show r - p + (s - p) + 2 * p = r + s by omega]
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac : ∀ m : ℕ, (m.factorial : ℂ) ≠ 0 := fun m ↦
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [mul_pow, mul_pow, mul_pow, hpow, hNpow, ← hsign]
  field_simp [ha, hb, hc, hfac, pow_ne_zero _ two_ne_zero, pow_ne_zero _ hNc]

/-- Even-even correlation of GUE secular coefficients `𝔼_N^{(H)}[Sc_{2r}(M) Sc_{2s}(M)]`
for `1 ≤ N`, `2 * r ≤ N`, `2 * s ≤ N` (eq. (5.11)). -/
theorem integral_secularCoeff_even_mul_even_gaussianEnsemble_two {N r s : ℕ} (hN : 1 ≤ N)
    (hr : 2 * r ≤ N) (hs : 2 * s ≤ N) :
    ∫ g, secularCoeff (gaussianEnsemble 2 N g) (2 * r) *
        secularCoeff (gaussianEnsemble 2 N g) (2 * s) ∂(gaussianMatrixMeasure N) =
      (-1 / (2 * (N : ℂ))) ^ (r + s) *
        ∑ j ∈ range (min r s + 1),
          (2 : ℂ) ^ (2 * j) / (((r - j).factorial : ℂ) * ((s - j).factorial : ℂ)) *
            ((N.factorial : ℂ) * ((N - 2 * j).factorial : ℂ) /
              (((N - 2 * r).factorial : ℂ) * ((N - 2 * s).factorial : ℂ))) := by
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 := congrArg (MvPolynomial.map Complex.ofRealHom)
    (esymm_two_mul_eq_sum_multivariateHermite hNc hr)
  have hs1 := congrArg (MvPolynomial.map Complex.ofRealHom)
    (esymm_two_mul_eq_sum_multivariateHermite hNc hs)
  rw [MvPolynomial.map_esymm] at hr1 hs1
  rw [integral_secularCoeff_mul_eq hN]
  have hfn : ∀ x : Fin N → ℝ,
      MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * r)) *
        MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * s)) =
      (∑ p ∈ range (r + 1), (((-1 : ℝ) ^ (r - p) * (((N - 2 * p).factorial : ℝ) /
          ((2 * (N : ℝ)) ^ (r - p) * ((r - p).factorial : ℝ) *
            ((N - 2 * r).factorial : ℝ))) : ℝ) : ℂ) *
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * p)))) : ℂ)) *
      (∑ q ∈ range (s + 1), (((-1 : ℝ) ^ (s - q) * (((N - 2 * q).factorial : ℝ) /
          ((2 * (N : ℝ)) ^ (s - q) * ((s - q).factorial : ℝ) *
            ((N - 2 * s).factorial : ℝ))) : ℝ) : ℂ) *
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * q)))) : ℂ)) := by
    intro x
    simp only [hr1, hs1, map_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ ↦ aeval_ofReal_smul x _ _
  simp_rw [hfn]
  rw [integral_double_sum_hermite_gue hN (fun p ↦ 2 * p) (fun q ↦ 2 * q)
    (fun p hp ↦ by omega) (fun q hq ↦ by omega)]
  trans ∑ p ∈ range (r + 1),
      if p ≤ s then (-1 / (2 * (N : ℂ))) ^ (r + s) * ((2 : ℂ) ^ (2 * p) /
        (((r - p).factorial : ℂ) * ((s - p).factorial : ℂ)) * ((N.factorial : ℂ) *
        ((N - 2 * p).factorial : ℂ) /
          (((N - 2 * r).factorial : ℂ) * ((N - 2 * s).factorial : ℂ))))
      else 0
  · refine sum_congr rfl fun p hp ↦ ?_
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hp)
    by_cases hps : p ≤ s
    · rw [ite_eq_left hps, sum_eq_single p (fun _ _ h ↦ ite_eq_right (fun h2 ↦ h (by omega)))
        (fun h ↦ absurd (mem_range.mpr (by omega)) h), ite_eq_left rfl,
        zpow_neg, zpow_natCast]
      push_cast
      exact gue_corr_term_algebra hN hpr hps
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · rw [ite_eq_right hps]
      exact sum_eq_zero fun q hq ↦
        ite_eq_right fun heq ↦ hps (by have := Nat.lt_succ_iff.mp (mem_range.mp hq); omega)
  · rw [← Finset.sum_filter_of_ne (p := (· ≤ s))
      (fun _ _ hne ↦ by by_contra h; exact hne (ite_eq_right h)), mul_sum]
    refine sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ fun p hp ↦ ?_
    · intro p hp; rw [mem_filter, mem_range] at hp; exact mem_range.mpr (by omega)
    · intro p hp; have := Nat.lt_succ_iff.mp (mem_range.mp hp)
      exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), le_trans this (min_le_right r s)⟩, rfl⟩
    · rw [mem_filter] at hp; rw [ite_eq_left hp.2]

/-- Odd-odd correlation of GUE secular coefficients `𝔼_N^{(H)}[Sc_{2r+1}(M) Sc_{2s+1}(M)]`
for `1 ≤ N`, `2 * r + 1 ≤ N`, `2 * s + 1 ≤ N` (eq. (5.12)). -/
theorem integral_secularCoeff_odd_mul_odd_gaussianEnsemble_two {N r s : ℕ} (hN : 1 ≤ N)
    (hr : 2 * r + 1 ≤ N) (hs : 2 * s + 1 ≤ N) :
    ∫ g, secularCoeff (gaussianEnsemble 2 N g) (2 * r + 1) *
        secularCoeff (gaussianEnsemble 2 N g) (2 * s + 1) ∂(gaussianMatrixMeasure N) =
      (-1 / (2 * (N : ℂ))) ^ (r + s) *
        ∑ j ∈ range (min r s + 1),
          (2 : ℂ) ^ (2 * j) / (((r - j).factorial : ℂ) * ((s - j).factorial : ℂ)) *
            (((N - 1).factorial : ℂ) * ((N - 2 * j - 1).factorial : ℂ) /
              (((N - 2 * r - 1).factorial : ℂ) * ((N - 2 * s - 1).factorial : ℂ))) := by
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hr1 := congrArg (MvPolynomial.map Complex.ofRealHom)
    (esymm_two_mul_add_one_eq_sum_multivariateHermite hNc hr)
  have hs1 := congrArg (MvPolynomial.map Complex.ofRealHom)
    (esymm_two_mul_add_one_eq_sum_multivariateHermite hNc hs)
  rw [MvPolynomial.map_esymm] at hr1 hs1
  rw [integral_secularCoeff_mul_eq hN]
  have hfn : ∀ x : Fin N → ℝ,
      MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * r + 1)) *
        MvPolynomial.aeval (fun m ↦ (x m : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (2 * s + 1)) =
      (∑ p ∈ range (r + 1), (((-1 : ℝ) ^ (r - p) * (((N - 2 * p - 1).factorial : ℝ) /
          ((2 * (N : ℝ)) ^ (r - p) * ((r - p).factorial : ℝ) *
            ((N - 2 * r - 1).factorial : ℝ))) : ℝ) : ℂ) *
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * p + 1)))) : ℂ)) *
      (∑ q ∈ range (s + 1), (((-1 : ℝ) ^ (s - q) * (((N - 2 * q - 1).factorial : ℝ) /
          ((2 * (N : ℝ)) ^ (s - q) * ((s - q).factorial : ℝ) *
            ((N - 2 * s - 1).factorial : ℝ))) : ℝ) : ℂ) *
        (MvPolynomial.eval x (MvPolynomial.multivariateHermite (N : ℝ) N
          (YoungDiagram.ofPartition (TauCeti.Nat.Partition.ones (2 * q + 1)))) : ℂ)) := by
    intro x
    simp only [hr1, hs1, map_sum]
    congr 1 <;> refine sum_congr rfl fun _ _ ↦ aeval_ofReal_smul x _ _
  simp_rw [hfn]
  rw [integral_double_sum_hermite_gue hN (fun p ↦ 2 * p + 1) (fun q ↦ 2 * q + 1)
    (fun p hp ↦ by omega) (fun q hq ↦ by omega)]
  trans ∑ p ∈ range (r + 1),
      if p ≤ s then (-1 / (2 * (N : ℂ))) ^ (r + s) * ((2 : ℂ) ^ (2 * p) /
        (((r - p).factorial : ℂ) * ((s - p).factorial : ℂ)) * (((N - 1).factorial : ℂ) *
        ((N - 2 * p - 1).factorial : ℂ) / (((N - 2 * r - 1).factorial : ℂ) *
        ((N - 2 * s - 1).factorial : ℂ))))
      else 0
  · refine sum_congr rfl fun p hp ↦ ?_
    have hpr : p ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hp)
    by_cases hps : p ≤ s
    · have hNfac : (N.factorial : ℂ) = (N : ℂ) * ((N - 1).factorial : ℂ) := by
        have hNnat : N.factorial = N * (N - 1).factorial := by
          conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.factorial_succ]
          rw [show (N - 1) + 1 = N by omega]
        exact_mod_cast hNnat
      rw [ite_eq_left hps, sum_eq_single p (fun _ _ h ↦ ite_eq_right (fun h2 ↦ h (by omega)))
        (fun h ↦ absurd (mem_range.mpr (by omega)) h), ite_eq_left rfl,
        show N - (2 * p + 1) = N - 2 * p - 1 by omega,
        zpow_neg, zpow_natCast, pow_succ, hNfac]
      have hNc' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcancel : ((N : ℂ) ^ (2 * p) * (N : ℂ))⁻¹ *
          ((N : ℂ) * ((N - 1).factorial : ℂ) / ((N - 2 * p - 1).factorial : ℂ)) =
          ((N : ℂ) ^ (2 * p))⁻¹ *
            (((N - 1).factorial : ℂ) / ((N - 2 * p - 1).factorial : ℂ)) := by
        rw [mul_inv]
        field_simp [hNc']
      rw [hcancel]
      push_cast
      exact gue_corr_term_algebra hN hpr hps
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    · rw [ite_eq_right hps]
      exact sum_eq_zero fun q hq ↦
        ite_eq_right fun heq ↦ hps (by have := Nat.lt_succ_iff.mp (mem_range.mp hq); omega)
  · rw [← Finset.sum_filter_of_ne (p := (· ≤ s))
      (fun _ _ hne ↦ by by_contra h; exact hne (ite_eq_right h)), mul_sum]
    refine sum_bij (fun p _ ↦ p) ?_ (fun _ _ _ _ h ↦ h) ?_ fun p hp ↦ ?_
    · intro p hp; rw [mem_filter, mem_range] at hp; exact mem_range.mpr (by omega)
    · intro p hp; have := Nat.lt_succ_iff.mp (mem_range.mp hp)
      exact ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), le_trans this (min_le_right r s)⟩, rfl⟩
    · rw [mem_filter] at hp; rw [ite_eq_left hp.2]

private lemma integral_prod_parts_secularCoeff_bridge {N w : ℕ} (hN : 1 ≤ N)
    (lam : w.Partition) :
    ∫ g, (lam.parts.map fun a ↦ secularCoeff (gaussianEnsemble 2 N g) a).prod
        ∂(gaussianMatrixMeasure N) =
      ∑ μ : w.Partition, (TauCeti.kostkaNumber μ.conjugate lam : ℂ) *
        ∫ x : Fin N → ℝ,
          (MvPolynomial.eval x (TauCeti.diagramSchurPoly N ℝ (YoungDiagram.ofPartition μ)) : ℂ)
          ∂(opeEigenMeasure Set.univ (gueWeight N) N) := by
  simp_rw [prod_parts_secularCoeff_eq_fin]
  rw [integral_prod_secularCoeff_gaussianEnsemble_two hN
      (fun j : Fin lam.parts.toList.length ↦ lam.parts.toList[j]),
    ← integral_prod_parts_esymm_ope_bridge MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
      (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) lam]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  conv_rhs => rw [← Multiset.coe_toList lam.parts, Multiset.map_coe, Multiset.prod_coe]
  exact Fin.prod_univ_fun_getElem lam.parts.toList
    (fun a ↦ MvPolynomial.aeval (fun i ↦ (x i : ℂ)) (MvPolynomial.esymm (Fin N) ℂ a))

private lemma integral_diagramSchurPoly_gue_eq {N : ℕ} (hN : 1 ≤ N) {μ : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) :
    ∫ x : Fin N → ℝ, (MvPolynomial.eval x (TauCeti.diagramSchurPoly N ℝ μ) : ℂ)
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) =
      ((MvPolynomial.hermitePsiCoeff (N : ℝ) N μ ⊥ : ℝ) : ℂ) := by
  classical
  have hNc : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact integral_diagramSchurPoly_bot_coeff MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
    (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN))
    (MvPolynomial.multivariateHermite (N : ℝ) N)
    (MvPolynomial.hermitePsiCoeff (N : ℝ) N μ)
    (MvPolynomial.diagramSchurPoly_eq_sum_multivariateHermite hNc hμ)
    (by
      simpa using integral_eval_multivariateHermite_gue_bot hN
        (by simp : (⊥ : YoungDiagram).colLen 0 ≤ N))
    (fun ν hν hne ↦ by
      rw [integral_eval_multivariateHermite_gue_bot hN
        ((YoungDiagram.colLen_le_of_le (YoungDiagram.mem_subdiagrams.mp hν) 0).trans hμ),
        ite_eq_right hne])

/-- **Repaired Proposition 5.1 (even weight `w = 2 * k`, eqs. (5.13)–(5.15))**:
fixing the Kostka index from `K_{λ', μ}` to `K_{μ', λ}`. -/
theorem integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_even {N k : ℕ} (hN : 1 ≤ N)
    (lam : (2 * k).Partition) :
    ∫ g, (lam.parts.map fun a ↦ secularCoeff (gaussianEnsemble 2 N g) a).prod
        ∂(gaussianMatrixMeasure N) =
      ∑ μ : (2 * k).Partition,
        (1 / ((2 * (N : ℂ)) ^ k * (k.factorial : ℂ))) *
          (TauCeti.kostkaNumber μ.conjugate lam : ℂ) *
          (TauCeti.spechtCharValue μ (Nat.Partition.replicateTwo k) : ℂ) *
          (((YoungDiagram.ofPartition μ).shiftedContentProd N : ℤ) : ℂ) := by
  rw [integral_prod_parts_secularCoeff_bridge hN lam]
  refine sum_congr rfl fun μ _ ↦ ?_
  by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N
  · rw [integral_diagramSchurPoly_gue_eq hN hμ,
      MvPolynomial.hermitePsiCoeff_bot_of_even (N : ℝ) μ hμ]
    push_cast; rw [zpow_neg, zpow_natCast]
    have hNc' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [pow_ne_zero k (mul_ne_zero two_ne_zero hNc'),
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
  · have hlt : N < (YoungDiagram.ofPartition μ).colLen 0 := not_le.mp hμ
    rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen hlt,
      YoungDiagram.shiftedContentProd_eq_zero_of_lt_colLen hlt]
    simp

/-- **Repaired Proposition 5.1 (odd weight `w`, eq. (5.13))**: vanishes identically. -/
theorem integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_odd {N w : ℕ} (hN : 1 ≤ N)
    (hw : Odd w) (lam : w.Partition) :
    ∫ g, (lam.parts.map fun a ↦ secularCoeff (gaussianEnsemble 2 N g) a).prod
        ∂(gaussianMatrixMeasure N) = 0 := by
  rw [integral_prod_parts_secularCoeff_bridge hN lam]
  refine sum_eq_zero fun μ _ ↦ ?_
  by_cases hμ : (YoungDiagram.ofPartition μ).colLen 0 ≤ N
  · rw [integral_diagramSchurPoly_gue_eq hN hμ,
      MvPolynomial.hermitePsiCoeff_bot_of_odd (N : ℝ) N
        (by rw [YoungDiagram.card_ofPartition]; exact hw),
      Complex.ofReal_zero, mul_zero]
  · rw [TauCeti.diagramSchurPoly_eq_zero_of_lt_colLen (not_le.mp hμ)]
    simp

/-- **Repaired Proposition 5.1 (general weight `w`, eqs. (5.13)–(5.15))**: combines even and odd
cases cleanly without dependent partition casts. -/
theorem integral_prod_parts_secularCoeff_gaussianEnsemble_two {N w : ℕ} (hN : 1 ≤ N)
    (lam : w.Partition) :
    ∫ g, (lam.parts.map fun a ↦ secularCoeff (gaussianEnsemble 2 N g) a).prod
        ∂(gaussianMatrixMeasure N) =
      if hw : Even w then
        ∑ μ : w.Partition,
          (1 / ((2 * (N : ℂ)) ^ (w / 2) * ((w / 2).factorial : ℂ))) *
            (TauCeti.kostkaNumber μ.conjugate lam : ℂ) *
            (TauCeti.spechtCharValue μ ⟨Multiset.replicate (w / 2) 2,
              fun h ↦ by simp only [Multiset.mem_replicate] at h; omega,
              by obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hw; simp [mul_comm]⟩ : ℂ) *
            (((YoungDiagram.ofPartition μ).shiftedContentProd N : ℤ) : ℂ)
      else 0 := by
  by_cases hw : Even w
  · rw [dite_eq_left hw]
    obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp hw
    have hrep : (⟨Multiset.replicate (2 * k / 2) 2,
        fun h ↦ by simp only [Multiset.mem_replicate] at h; omega,
        by simp [mul_comm]⟩ : (2 * k).Partition) = Nat.Partition.replicateTwo k := by
      apply Nat.Partition.ext
      rw [Nat.Partition.replicateTwo_parts]
      dsimp only
      rw [Nat.mul_div_right k two_pos]
    rw [integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_even hN lam]
    refine sum_congr rfl fun μ _ ↦ ?_
    rw [hrep, Nat.mul_div_right k two_pos]
  · rw [dite_eq_right hw]
    exact integral_prod_parts_secularCoeff_gaussianEnsemble_two_of_odd hN
      (Nat.not_even_iff_odd.mp hw) lam

end GUESecular

end Papers.arxiv_2106_11743

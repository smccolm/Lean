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

public import PaperLib.Analysis.OrthogonalPolynomials.ShiftedJacobi
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import Papers.arxiv_2106_11743.Defs

import Mathlib.Tactic.Positivity

/-!
# Jacobi Unitary Ensemble: Shifted Jacobi Orthogonality and Partitions

This module establishes the scalar and multivariate orthogonality relations and exact partition
functions for the Jacobi unitary ensemble (JUE) on `[0, 1]` with weight
$x^{\gamma_1}(1 - x)^{\gamma_2}$ ($\gamma_1, \gamma_2 > -1$), under standard Lean axioms.

## Main declarations

- `jueWeight`, `jueNormSq`, `isMonicOrthogonalOn_jue`
- `opePartition_jue`, `opePartition_jue_eq_gamma_prod`
- `integral_multivariateJacobi_mul_opeEigenMeasure`,
  `integral_multivariateJacobi_mul_opeEigenMeasure_eq_gamma_prod`

## Source correspondence (`moments_v7.tex`)

- Section 2, eqs. (2.6), (2.9), (2.10c), (2.13), and (2.16): shifted Jacobi weight, monic Jacobi
  polynomials, exact partition function, and multivariate orthogonality relation (fixing the source
  indexing typos `\prod_{j=1}^N`, `2\lambda_j`, `\delta_{\lambda\mu}` in eq. (2.16) to `n`,
  `2\mu_j`, `\delta_{\mu\nu}`).
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory
open scoped Polynomial Nat

/-! ### Jacobi Unitary Ensemble (Shifted Jacobi) -/

section JUE

/-- The JUE scalar weight $w^{(J)}(x) = x^{\gamma_1} (1 - x)^{\gamma_2}$ on $[0, 1]$
($\gamma_1, \gamma_2 > -1$). -/
noncomputable def jueWeight (γ₁ γ₂ x : ℝ) : ℝ :=
  x ^ γ₁ * (1 - x) ^ γ₂

theorem jueWeight_def (γ₁ γ₂ : ℝ) :
    jueWeight γ₁ γ₂ = fun x ↦ x ^ γ₁ * (1 - x) ^ γ₂ := by
  rfl

@[simp, grind =]
theorem jueWeight_apply (γ₁ γ₂ x : ℝ) :
    jueWeight γ₁ γ₂ x = x ^ γ₁ * (1 - x) ^ γ₂ := by
  rfl

theorem jueWeight_nonneg {γ₁ γ₂ x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ jueWeight γ₁ γ₂ x :=
  mul_nonneg (Real.rpow_nonneg hx.1 γ₁) (Real.rpow_nonneg (sub_nonneg.mpr hx.2) γ₂)

/-- Squared $L^2([0, 1], x^{\gamma_1}(1 - x)^{\gamma_2}\,dx)$ norm of
`Polynomial.monicUnitJacobi γ₁ γ₂ k`. -/
noncomputable def jueNormSq (γ₁ γ₂ : ℝ) (k : ℕ) : ℝ :=
  Polynomial.monicShiftedJacobiNormSq (γ₁ + 1) (γ₂ + 1) k

theorem jueNormSq_def (γ₁ γ₂ : ℝ) (k : ℕ) :
    jueNormSq γ₁ γ₂ k = Polynomial.monicShiftedJacobiNormSq (γ₁ + 1) (γ₂ + 1) k := by
  rfl

theorem jueNormSq_pos {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (k : ℕ) :
    0 < jueNormSq γ₁ γ₂ k :=
  Polynomial.monicShiftedJacobiNormSq_pos (by linarith) (by linarith) k

/-- Monic orthogonality of `Polynomial.monicUnitJacobi γ₁ γ₂` on `Set.Icc 0 1` with weight
`jueWeight γ₁ γ₂` for `-1 < γ₁` and `-1 < γ₂`. -/
private lemma continuous_eval_poly (P : ℝ[X]) : Continuous fun x : ℝ ↦ P.eval x := by
  have hform : (fun x : ℝ ↦ P.eval x) = fun x ↦ ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * x ^ i := by
    ext x
    exact Polynomial.eval_eq_sum_range x
  rw [hform]
  exact continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_id.pow i)

private lemma gamma_add_nat_div_gamma_eq (z : ℝ) {n : ℕ} (hz : ∀ m : ℕ, m < n → z + m ≠ 0)
    (hz0 : Real.Gamma z ≠ 0) :
    (ascPochhammer ℝ n).eval z = Real.Gamma (z + n) / Real.Gamma z := by
  induction n with
  | zero => simp [div_self hz0]
  | succ k ih =>
    have hzk : ∀ m < k, z + m ≠ 0 := fun m hm ↦ hz m (Nat.lt_succ_of_lt hm)
    have hne : z + k ≠ 0 := hz k (Nat.lt_succ_self k)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, ih hzk, Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hne]
    field_simp [hz0]

/-- Monic orthogonality of `Polynomial.monicUnitJacobi γ₁ γ₂` on `Set.Icc 0 1` with weight
`jueWeight γ₁ γ₂` for `-1 < γ₁` and `-1 < γ₂`. -/
theorem isMonicOrthogonalOn_jue {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) :
    Polynomial.IsMonicOrthogonalOn (Set.Icc 0 1) (jueWeight γ₁ γ₂)
      (Polynomial.monicUnitJacobi γ₁ γ₂) (jueNormSq γ₁ γ₂) where
  monic k := Polynomial.monic_monicUnitJacobi hγ₁ hγ₂ k
  natDegree k := Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k
  integrable m n := by
    have ha : 0 < γ₁ + 1 := by linarith
    have hb : 0 < γ₂ + 1 := by linarith
    have hint := Polynomial.integrableOn_Icc_betaWeight_mul ha hb
      ((continuous_eval_poly
        (Polynomial.monicUnitJacobi γ₁ γ₂ m * Polynomial.monicUnitJacobi γ₁ γ₂ n)).continuousOn)
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    simp [jueWeight_apply, Polynomial.eval_mul]
    ring
  integrable_mul_x m n := by
    have ha : 0 < γ₁ + 1 := by linarith
    have hb : 0 < γ₂ + 1 := by linarith
    have hint := Polynomial.integrableOn_Icc_betaWeight_mul ha hb
      ((continuous_eval_poly (Polynomial.X * Polynomial.monicUnitJacobi γ₁ γ₂ m *
        Polynomial.monicUnitJacobi γ₁ γ₂ n)).continuousOn)
    refine hint.congr_fun (fun x _ ↦ ?_) measurableSet_Icc
    simp [jueWeight_apply, Polynomial.eval_mul]
    ring
  normSq_pos k := jueNormSq_pos hγ₁ hγ₂ k
  ortho m n := by
    have ha : 0 < γ₁ + 1 := by linarith
    have hb : 0 < γ₂ + 1 := by linarith
    let cm := ((Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) m).coeff m)⁻¹
    let cn := ((Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n).coeff n)⁻¹
    have hcongr :
        ∫ x in Set.Icc (0 : ℝ) 1,
            (Polynomial.monicUnitJacobi γ₁ γ₂ m).eval x *
              (Polynomial.monicUnitJacobi γ₁ γ₂ n).eval x * jueWeight γ₁ γ₂ x =
          (cm * cn) *
            ∫ x in Set.Icc (0 : ℝ) 1,
              x ^ (γ₁ + 1 - 1) * (1 - x) ^ (γ₂ + 1 - 1) *
                (Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) m).eval x *
                (Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) n).eval x := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦ ?_
      simp only [Polynomial.monicUnitJacobi_def, Polynomial.monicShiftedJacobiPoly_def,
        Polynomial.eval_mul, Polynomial.eval_C, jueWeight_apply, add_sub_cancel_right, cm, cn]
      ring
    rw [hcongr]
    by_cases hmn : m = n
    · subst hmn
      rw [ite_eq_left rfl]
      have hsq :
          (∫ x in Set.Icc (0 : ℝ) 1,
              x ^ (γ₁ + 1 - 1) * (1 - x) ^ (γ₂ + 1 - 1) *
                (Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) m).eval x *
                (Polynomial.shiftedJacobiPoly ℝ (γ₁ + 1) (γ₂ + 1) m).eval x) =
            Polynomial.shiftedJacobiNormSq (γ₁ + 1) (γ₂ + 1) m := by
        simpa [sq, mul_assoc] using Polynomial.integral_Icc_shiftedJacobiPoly_sq ha hb m
      dsimp only [cm, cn]
      rw [hsq, jueNormSq_def, Polynomial.monicShiftedJacobiNormSq_def,
        Polynomial.shiftedJacobiNormSq_def, Polynomial.coeff_shiftedJacobiPoly_self]
      have hc : Ring.choose (γ₁ + 1 + (γ₂ + 1) + 2 * m - 2) m ≠ 0 := by
        have hnorm : 0 < Polynomial.shiftedJacobiNormSq (γ₁ + 1) (γ₂ + 1) m :=
          Polynomial.shiftedJacobiNormSq_pos ha hb m
        rw [Polynomial.shiftedJacobiNormSq_def] at hnorm
        intro h0
        simp [h0] at hnorm
      field_simp [hc]
    · rw [ite_eq_right hmn, Polynomial.integral_Icc_shiftedJacobiPoly_mul_eq_zero ha hb hmn,
        mul_zero]

/-- Exact pole-free JUE partition function on `[0, 1]` for all `-1 < γ₁, -1 < γ₂` and `N : ℕ`. -/
theorem opePartition_jue {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (N : ℕ) :
    opePartition (Set.Icc 0 1) (jueWeight γ₁ γ₂) N =
      (N.factorial : ℝ) *
        ∏ j ∈ Finset.range N,
          ((j.factorial : ℝ) * Real.Gamma (γ₁ + 1 + j) * Real.Gamma (γ₂ + 1 + j) /
            Real.Gamma (γ₁ + γ₂ + 1 + N + j)) := by
  rw [opePartition_eq_factorial_mul_prod (isMonicOrthogonalOn_jue hγ₁ hγ₂) N]
  simp_rw [jueNormSq_def]
  rw [Polynomial.prod_monicShiftedJacobiNormSq_eq_prod_Gamma (by linarith) (by linarith) N]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring_nf

private lemma prod_range_two_mul_gamma (c : ℝ) (N : ℕ) :
    (∏ j ∈ Finset.range N, (Real.Gamma (c + 2 * j) * Real.Gamma (c + 2 * j + 1))) =
      (∏ j ∈ Finset.range N, Real.Gamma (c + j)) *
        ∏ j ∈ Finset.range N, Real.Gamma (c + N + j) := by
  have h1 : (∏ j ∈ Finset.range N, (Real.Gamma (c + 2 * j) * Real.Gamma (c + 2 * j + 1))) =
      ∏ k ∈ Finset.range (2 * N), Real.Gamma (c + k) := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, show 2 * (N + 1) = 2 * N + 2 by ring, Finset.prod_range_succ,
        Finset.prod_range_succ, ih]
      push_cast
      ring_nf
  have h2 : (∏ k ∈ Finset.range (2 * N), Real.Gamma (c + k)) =
      (∏ j ∈ Finset.range N, Real.Gamma (c + j)) *
        ∏ j ∈ Finset.range N, Real.Gamma (c + N + j) := by
    rw [two_mul, Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    push_cast
    ring_nf
  exact h1.trans h2

/-- Exact JUE partition function in the Gamma-product form of eq. (2.13), under
`1 ≤ N → γ₁ + γ₂ + 1 ≠ 0` (avoiding the `Γ(0)` pole at `j = 0, γ₁ + γ₂ = -1`). -/
theorem opePartition_jue_eq_gamma_prod {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {N : ℕ}
    (hsum : 1 ≤ N → γ₁ + γ₂ + 1 ≠ 0) :
    opePartition (Set.Icc 0 1) (jueWeight γ₁ γ₂) N =
      (N.factorial : ℝ) *
        ∏ j ∈ Finset.range N,
          ((j.factorial : ℝ) * Real.Gamma (j + γ₁ + 1) * Real.Gamma (j + γ₂ + 1) *
              Real.Gamma (j + γ₁ + γ₂ + 1) /
            (Real.Gamma (2 * j + γ₁ + γ₂ + 2) * Real.Gamma (2 * j + γ₁ + γ₂ + 1))) := by
  rw [opePartition_jue hγ₁ hγ₂ N]
  cases N with
  | zero => simp
  | succ M =>
    have h0 : γ₁ + γ₂ + 1 ≠ 0 := hsum (Nat.succ_pos M)
    set c : ℝ := γ₁ + γ₂ + 1
    have hgam_ne : ∀ j : ℕ, Real.Gamma (c + j) ≠ 0 := fun j ↦ by
      cases j with
      | zero =>
        simpa [c] using Real.Gamma_ne_zero fun k hk ↦ by
          cases k with
          | zero => exact h0 (by simpa [c] using hk)
          | succ m =>
            push_cast at hk
            linarith
      | succ k =>
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        exact (Real.Gamma_pos_of_pos (by dsimp [c]; linarith)).ne'
    have hgam_prod_ne : (∏ j ∈ Finset.range (M + 1), Real.Gamma (c + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ hgam_ne j
    have hgam_N_ne : (∏ j ∈ Finset.range (M + 1), Real.Gamma (c + ((M + 1 : ℕ) : ℝ) + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
        have hM1 : (1 : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos M
        exact (Real.Gamma_pos_of_pos (by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) j])).ne'
    have hrel := prod_range_two_mul_gamma c (M + 1)
    simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
    have h1 : (∏ x ∈ Finset.range (M + 1), Real.Gamma (γ₁ + 1 + x)) =
        ∏ x ∈ Finset.range (M + 1), Real.Gamma (x + γ₁ + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by ring_nf
    have h2 : (∏ x ∈ Finset.range (M + 1), Real.Gamma (γ₂ + 1 + x)) =
        ∏ x ∈ Finset.range (M + 1), Real.Gamma (x + γ₂ + 1) :=
      Finset.prod_congr rfl fun j _ ↦ by ring_nf
    have h3 : (∏ x ∈ Finset.range (M + 1), Real.Gamma (γ₁ + γ₂ + 1 + (M + 1 : ℕ) + x)) =
        ∏ x ∈ Finset.range (M + 1), Real.Gamma (c + ((M + 1 : ℕ) : ℝ) + x) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [c]
    have h4 : (∏ x ∈ Finset.range (M + 1), Real.Gamma (x + γ₁ + γ₂ + 1)) =
        ∏ x ∈ Finset.range (M + 1), Real.Gamma (c + x) :=
      Finset.prod_congr rfl fun j _ ↦ by simp [c]; ring_nf
    have h5 : (∏ x ∈ Finset.range (M + 1), Real.Gamma (2 * x + γ₁ + γ₂ + 2)) *
        (∏ x ∈ Finset.range (M + 1), Real.Gamma (2 * x + γ₁ + γ₂ + 1)) =
        ∏ x ∈ Finset.range (M + 1), (Real.Gamma (c + 2 * x) * Real.Gamma (c + 2 * x + 1)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [c]
      ring_nf
    rw [h1, h2, h3, h4, h5, hrel]
    field_simp [hgam_prod_ne, hgam_N_ne]

private lemma jueNormSq_eq_gamma_prod {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {k : ℕ}
    (hk : 1 ≤ k ∨ γ₁ + γ₂ + 1 ≠ 0) :
    jueNormSq γ₁ γ₂ k =
      (k.factorial : ℝ) * Real.Gamma (k + γ₁ + 1) * Real.Gamma (k + γ₂ + 1) *
          Real.Gamma (k + γ₁ + γ₂ + 1) /
        (Real.Gamma (2 * k + γ₁ + γ₂ + 1) * Real.Gamma (2 * k + γ₁ + γ₂ + 2)) := by
  rw [jueNormSq_def, Polynomial.monicShiftedJacobiNormSq_def]
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hgam_sum : (k : ℝ) + γ₁ + γ₂ + 1 ≠ 0 := by
    rcases hk with hk1 | h0
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      linarith
    · cases k with
      | zero => simpa using h0
      | succ m =>
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        push_cast
        linarith
  have hksum_ne : Real.Gamma ((k : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := by
    rcases hk with hk1 | h0
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    · cases k with
      | zero =>
        simpa using Real.Gamma_ne_zero fun m hm ↦ by
          cases m with
          | zero => exact h0 (by simpa using hm)
          | succ j => push_cast at hm; linarith
      | succ m =>
        exact (Real.Gamma_pos_of_pos (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          push_cast; linarith)).ne'
  have hrc :
      Ring.choose (γ₁ + 1 + (γ₂ + 1) + 2 * k - 2) k * (k.factorial : ℝ) *
          Real.Gamma (k + γ₁ + γ₂ + 1) =
        Real.Gamma (2 * k + γ₁ + γ₂ + 1) := by
    have hs1 : γ₁ + 1 + (γ₂ + 1) + 2 * (k : ℝ) - 2 = (k + γ₁ + γ₂ + 1) + k - 1 := by ring
    have hpoch : (k.factorial : ℝ) * Ring.choose ((k + γ₁ + γ₂ + 1) + k - 1) k =
        (ascPochhammer ℝ k).eval (k + γ₁ + γ₂ + 1) := by
      have h1 : (k.factorial : ℝ) * Ring.multichoose (k + γ₁ + γ₂ + 1) k =
          (ascPochhammer ℕ k).smeval (k + γ₁ + γ₂ + 1) := by
        simpa [nsmul_eq_mul] using
          Ring.factorial_nsmul_multichoose_eq_ascPochhammer (k + γ₁ + γ₂ + 1 : ℝ) k
      rwa [Ring.multichoose_eq, Polynomial.ascPochhammer_smeval_eq_eval] at h1
    have hdiv := gamma_add_nat_div_gamma_eq (n := k) (k + γ₁ + γ₂ + 1)
      (fun m hm ↦ by
        rcases hk with hk1 | h0
        · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
          linarith [Nat.cast_nonneg (α := ℝ) m]
        · cases m with
          | zero => simpa using hgam_sum
          | succ j =>
            have : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            linarith [Nat.cast_nonneg (α := ℝ) k]) hksum_ne
    rw [hs1, mul_comm (Ring.choose _ k) (k.factorial : ℝ), hpoch, hdiv]
    rw [show (k : ℝ) + γ₁ + γ₂ + 1 + k = 2 * k + γ₁ + γ₂ + 1 by ring]
    field_simp [hksum_ne]
  have h2k_ne : Real.Gamma (2 * (k : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := by
    rcases hk with hk1 | h0
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    · cases k with
      | zero =>
        simpa using Real.Gamma_ne_zero fun m hm ↦ by
          cases m with
          | zero => exact h0 (by simpa using hm)
          | succ j => push_cast at hm; linarith
      | succ m =>
        exact (Real.Gamma_pos_of_pos (by
          have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          push_cast; linarith)).ne'
  have h2k2_ne : Real.Gamma (2 * (k : ℝ) + γ₁ + γ₂ + 2) ≠ 0 := by
    cases k with
    | zero => exact (Real.Gamma_pos_of_pos (by linarith)).ne'
    | succ m =>
      exact (Real.Gamma_pos_of_pos (by
        have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        push_cast; linarith)).ne'
  have hc_eq : Ring.choose (γ₁ + 1 + (γ₂ + 1) + 2 * (k : ℝ) - 2) k =
      Real.Gamma (2 * k + γ₁ + γ₂ + 1) / ((k.factorial : ℝ) * Real.Gamma (k + γ₁ + γ₂ + 1)) := by
    field_simp [hk_ne, hksum_ne]
    exact hrc
  rw [hc_eq]
  have hk1 : (k : ℝ) + (γ₁ + 1) = (k : ℝ) + γ₁ + 1 := by ring
  have hk2 : (k : ℝ) + (γ₂ + 1) = (k : ℝ) + γ₂ + 1 := by ring
  have hk12 : (γ₁ + 1) + (γ₂ + 1) + 2 * (k : ℝ) = 2 * (k : ℝ) + γ₁ + γ₂ + 2 := by ring
  rw [hk1, hk2, hk12]
  field_simp [hk_ne, hksum_ne, h2k_ne, h2k2_ne]

/-- Exact multivariate Jacobi orthogonality in terms of `jueNormSq` for all `-1 < γ₁, -1 < γ₂`
and `n : ℕ`. -/
theorem integral_multivariateJacobi_mul_opeEigenMeasure {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) {n : ℕ} {μ ν : YoungDiagram} [Decidable (μ = ν)]
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      if μ = ν then
        ∏ j : Fin n,
          (jueNormSq γ₁ γ₂ (μ.betaNumber n j) / jueNormSq γ₁ γ₂ (n - 1 - j.1))
      else 0 := by
  rw [MvPolynomial.multivariateJacobi_def, MvPolynomial.multivariateJacobi_def]
  exact integral_multivariateMonicPoly_mul_opeEigenMeasure measurableSet_Icc
    (fun _ hx ↦ jueWeight_nonneg hx) (isMonicOrthogonalOn_jue hγ₁ hγ₂) hμ hν

/-- Exact multivariate Jacobi orthogonality in the Gamma-product form of eq. (2.16) (fixing the
source's `N` / `λ` indexing typos to `n` / `μ`), under `1 ≤ n → γ₁ + γ₂ + 1 ≠ 0`. -/
theorem integral_multivariateJacobi_mul_opeEigenMeasure_eq_gamma_prod {γ₁ γ₂ : ℝ}
    (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {n : ℕ} (hsum : 1 ≤ n → γ₁ + γ₂ + 1 ≠ 0)
    {μ ν : YoungDiagram} [Decidable (μ = ν)]
    (hμ : μ.colLen 0 ≤ n) (hν : ν.colLen 0 ≤ n) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateJacobi γ₁ γ₂ n ν)
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      if μ = ν then
        (∏ j : Fin n,
          (Real.Gamma (2 * ((n - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) *
              Real.Gamma (2 * ((n - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2)) /
            (Real.Gamma (2 * (μ.rowLen j : ℝ) + 2 * ((n - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) *
              Real.Gamma (2 * (μ.rowLen j : ℝ) + 2 * ((n - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2))) *
          ((μ.shiftedGammaProd n (γ₁ + γ₂) * μ.shiftedGammaProd n γ₁ *
              μ.shiftedGammaProd n γ₂) /
            ((⊥ : YoungDiagram).shiftedGammaProd n (γ₁ + γ₂) *
              (⊥ : YoungDiagram).shiftedGammaProd n γ₁ *
              (⊥ : YoungDiagram).shiftedGammaProd n γ₂)) *
          (μ.shiftedContentProd n : ℝ)
      else 0 := by
  rw [integral_multivariateJacobi_mul_opeEigenMeasure hγ₁ hγ₂ hμ hν]
  split_ifs with hμν
  · subst hμν
    cases n with
    | zero =>
      have hbot : μ = ⊥ := YoungDiagram.ext (Finset.eq_empty_iff_forall_notMem.mpr fun c hc ↦ by
        have hlt : c.1 < μ.colLen c.2 := YoungDiagram.mem_iff_lt_colLen.mp hc
        have hle : μ.colLen c.2 ≤ μ.colLen 0 := μ.colLen_anti 0 c.2 (Nat.zero_le _)
        omega)
      subst hbot
      simp [YoungDiagram.shiftedGammaProd_def, YoungDiagram.shiftedContentProd_def]
    | succ m =>
      have h0 : γ₁ + γ₂ + 1 ≠ 0 := hsum (Nat.succ_pos m)
      have hterm : ∀ j : Fin (m + 1),
          jueNormSq γ₁ γ₂ (μ.betaNumber (m + 1) j) /
              jueNormSq γ₁ γ₂ ((m + 1) - 1 - j.1) =
            ((Real.Gamma (2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) *
                Real.Gamma (2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2)) /
              (Real.Gamma (2 * (μ.rowLen j : ℝ) +
                  2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) *
                Real.Gamma (2 * (μ.rowLen j : ℝ) +
                  2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2))) *
            (Real.Gamma ((μ.betaNumber (m + 1) j : ℝ) + γ₁ + γ₂ + 1) /
              Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1)) *
            (Real.Gamma ((μ.betaNumber (m + 1) j : ℝ) + γ₁ + 1) /
              Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + 1)) *
            (Real.Gamma ((μ.betaNumber (m + 1) j : ℝ) + γ₂ + 1) /
              Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₂ + 1)) *
            (((μ.betaNumber (m + 1) j).factorial : ℝ) / (((m + 1) - 1 - j.1).factorial : ℝ)) := by
        intro j
        rw [jueNormSq_eq_gamma_prod hγ₁ hγ₂ (Or.inr h0),
          jueNormSq_eq_gamma_prod hγ₁ hγ₂ (Or.inr h0)]
        have hbeta : (μ.betaNumber (m + 1) j : ℝ) =
            (μ.rowLen j : ℝ) + (((m + 1) - 1 - j.1 : ℕ) : ℝ) := by
          rw [YoungDiagram.betaNumber_def]
          push_cast
          ring
        rw [show 2 * (μ.betaNumber (m + 1) j : ℝ) + γ₁ + γ₂ + 1 =
            2 * (μ.rowLen j : ℝ) + 2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1 by
          rw [hbeta]; ring]
        rw [show 2 * (μ.betaNumber (m + 1) j : ℝ) + γ₁ + γ₂ + 2 =
            2 * (μ.rowLen j : ℝ) + 2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2 by
          rw [hbeta]; ring]
        have h1_ne : Real.Gamma (2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := by
          by_cases hjk : (m + 1) - 1 - j.1 = 0
          · have hjk' : m - j.1 = 0 := by omega
            simpa [hjk', Nat.add_sub_cancel] using Real.Gamma_ne_zero fun t ht ↦ by
              cases t with
              | zero => exact h0 (by simpa using ht)
              | succ r => push_cast at ht; linarith
          · have : (1 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ (m + 1) - 1 - j.1)
            exact (Real.Gamma_pos_of_pos (by linarith)).ne'
        have h2_ne : Real.Gamma (2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by
            have : (0 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)).ne'
        have h3_ne : Real.Gamma (2 * (μ.rowLen j : ℝ) +
            2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := by
          by_cases hpos : μ.rowLen j + ((m + 1) - 1 - j.1) = 0
          · have hr0 : μ.rowLen j = 0 := by omega
            have hj0 : m - j.1 = 0 := by omega
            simpa [hr0, hj0, Nat.add_sub_cancel] using Real.Gamma_ne_zero fun t ht ↦ by
              cases t with
              | zero => exact h0 (by simpa using ht)
              | succ r => push_cast at ht; linarith
          · have : (1 : ℝ) ≤ (μ.rowLen j : ℝ) + (((m + 1) - 1 - j.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ μ.rowLen j + ((m + 1) - 1 - j.1))
            exact (Real.Gamma_pos_of_pos (by linarith)).ne'
        have h4_ne : Real.Gamma (2 * (μ.rowLen j : ℝ) +
            2 * (((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 2) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by
            have : (0 : ℝ) ≤ (μ.rowLen j : ℝ) := Nat.cast_nonneg _
            have : (0 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)).ne'
        have h5_ne : Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1) ≠ 0 := by
          by_cases hjk : (m + 1) - 1 - j.1 = 0
          · have hjk' : m - j.1 = 0 := by omega
            simpa [hjk', Nat.add_sub_cancel] using Real.Gamma_ne_zero fun t ht ↦ by
              cases t with
              | zero => exact h0 (by simpa using ht)
              | succ r => push_cast at ht; linarith
          · have : (1 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := by
              exact_mod_cast (by omega : 1 ≤ (m + 1) - 1 - j.1)
            exact (Real.Gamma_pos_of_pos (by linarith)).ne'
        have h6_ne : Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₁ + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by
            have : (0 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)).ne'
        have h7_ne : Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + γ₂ + 1) ≠ 0 :=
          (Real.Gamma_pos_of_pos (by
            have : (0 : ℝ) ≤ (((m + 1) - 1 - j.1 : ℕ) : ℝ) := Nat.cast_nonneg _
            linarith)).ne'
        have h8_ne : (((m + 1) - 1 - j.1).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        field_simp [h1_ne, h2_ne, h3_ne, h4_ne, h5_ne, h6_ne, h7_ne, h8_ne]
      simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_div_distrib]
      have hG : ∀ g : ℝ,
          (∏ j : Fin (m + 1), Real.Gamma ((μ.betaNumber (m + 1) j : ℝ) + g + 1)) /
            (∏ j : Fin (m + 1), Real.Gamma ((((m + 1) - 1 - j.1 : ℕ) : ℝ) + g + 1)) =
          μ.shiftedGammaProd (m + 1) g / (⊥ : YoungDiagram).shiftedGammaProd (m + 1) g := by
        intro g
        rw [YoungDiagram.shiftedGammaProd_def, YoungDiagram.shiftedGammaProd_def]
        congr 1
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h2 : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
          rw [YoungDiagram.betaNumber_def, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_sub h2]
          push_cast
          ring_nf
        · refine Finset.prod_congr rfl fun j _ ↦ ?_
          have h2 : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
          simp only [YoungDiagram.rowLen_bot, Nat.cast_zero, zero_add, Nat.add_sub_cancel]
          rw [Nat.cast_sub h2]
          push_cast
          ring_nf
      have hshift :
          (∏ j : Fin (m + 1), ((μ.betaNumber (m + 1) j).factorial : ℝ)) /
            (∏ j : Fin (m + 1), (((m + 1) - 1 - j.1).factorial : ℝ)) =
          (μ.shiftedContentProd (m + 1) : ℝ) := by
        have hc := congrArg (Rat.cast : ℚ → ℝ)
          (YoungDiagram.cast_shiftedContentProd_eq_prod_fin hμ)
        push_cast at hc
        rw [Finset.prod_div_distrib] at hc
        rw [hc]
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have h2 : j.1 ≤ m := Nat.le_of_lt_succ j.isLt
        rw [YoungDiagram.betaNumber_def, Nat.add_sub_cancel,
          show μ.rowLen j + (m - j.1) = μ.rowLen j + (m + 1) - 1 - j.1 by omega]
      rw [← Finset.prod_div_distrib]
      rw [show (fun x : Fin (m + 1) ↦ Real.Gamma ((μ.betaNumber (m + 1) x : ℝ) + γ₁ + γ₂ + 1)) =
          (fun x : Fin (m + 1) ↦ Real.Gamma ((μ.betaNumber (m + 1) x : ℝ) + (γ₁ + γ₂) + 1)) by
        ext x; ring_nf]
      rw [show (fun x : Fin (m + 1) ↦
            Real.Gamma ((((m + 1) - 1 - x.1 : ℕ) : ℝ) + γ₁ + γ₂ + 1)) =
          (fun x : Fin (m + 1) ↦
            Real.Gamma ((((m + 1) - 1 - x.1 : ℕ) : ℝ) + (γ₁ + γ₂) + 1)) by
        ext x; ring_nf]
      rw [hG (γ₁ + γ₂), hG γ₁, hG γ₂, hshift]
      ring
  · rfl

end JUE

end Papers.arxiv_2106_11743

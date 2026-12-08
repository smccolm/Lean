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

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
public import PaperLib.Analysis.OrthogonalPolynomials.SemiClassical.MonicOrthogonal
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Basic
public import PaperLib.Probability.RandomMatrix.DeterminantalProjection
import Mathlib.RingTheory.Polynomial.Vieta
import TauCeti.Probability.Density

/-!
# Characteristic Polynomials, Secular Coefficients, and Orthogonal Polynomial Ensembles

Foundational definitions and general identities for *On the moments of characteristic polynomials*
(B. Jonnadula, J. P. Keating, and F. Mezzadri, `arXiv:2106.11743v1`), proved under standard Lean
axioms.

## Source correspondence (`moments_v7.tex`)
- Section 1, eq. (1.10): Vandermonde product `vandermondeProd`.
- Section 2, eqs. (2.1)–(2.2): multivariate monic orthogonal polynomial orthogonality
  (`integral_multivariateMonicPoly_mul_opeWeight`,
  `integral_multivariateMonicPoly_mul_opeEigenMeasure`) and eigenvalue ensemble partition/measure
  (`opeWeight`, `opePartition`, `opeEigenMeasure`).
- Section 4.2.2, eqs. (4.16) and (4.21): general Mehta–Forrester correlation-to-characteristic
  polynomial identity (`opeCorrelationFun`, `opeCorrelationFun_eq_charpoly_sq`).
- Section 5, eqs. (5.1)–(5.3): secular coefficients (`secularCoeff`), characteristic polynomial
  expansion (`det_smul_one_sub_eq_sum_secularCoeff`), trace/determinant specializations
  (`secularCoeff_one_eq_trace`, `secularCoeff_self_eq_det`), and elementary symmetric polynomial
  identities (`secularCoeff_diagReal_eq_esymm`, `secularCoeff_eq_esymm_eigenvalues`).
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory
open scoped Polynomial

/-! ### Diagonal real-spectrum matrices and secular coefficients -/

/-- The `N × N` complex diagonal matrix with real diagonal entries `x : Fin N → ℝ`. -/
noncomputable def diagReal {N : ℕ} (x : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun j ↦ (x j : ℂ)

theorem diagReal_def {N : ℕ} (x : Fin N → ℝ) :
    diagReal x = Matrix.diagonal fun j ↦ (x j : ℂ) := by
  rfl

@[simp, grind =]
theorem diagReal_apply {N : ℕ} (x : Fin N → ℝ) (i j : Fin N) :
    diagReal x i j = if i = j then (x i : ℂ) else 0 := by
  simp [diagReal_def, Matrix.diagonal_apply]

/-- Every `diagReal x` is a complex Hermitian matrix. -/
theorem isHermitian_diagReal {N : ℕ} (x : Fin N → ℝ) : (diagReal x).IsHermitian := by
  ext i j
  by_cases hij : i = j <;> simp [diagReal_apply, hij, eq_comm]

/-- Characteristic determinant of `diagReal x` at spectral parameter `t : ℂ`. -/
theorem det_smul_one_sub_diagReal {N : ℕ} (t : ℂ) (x : Fin N → ℝ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℂ) - diagReal x).det =
      ∏ j : Fin N, (t - (x j : ℂ)) := by
  have hdiag : t • (1 : Matrix (Fin N) (Fin N) ℂ) - diagReal x =
      Matrix.diagonal fun j ↦ t - (x j : ℂ) := by
    ext i j
    by_cases hij : i = j <;> simp [diagReal_apply, hij]
  rw [hdiag, Matrix.det_diagonal]

private lemma det_smul_one_sub_eq_eval_charpoly {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det = M.charpoly.eval t := by
  rw [Matrix.eval_charpoly]
  congr 2
  ext i j
  by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]

/-- The `j`-th secular coefficient $\mathrm{Sc}_j(M)$ of an `N × N` complex matrix `M`, defined by
$\det(t I - M) = \sum_{j=0}^N (-1)^j \mathrm{Sc}_j(M) t^{N - j}$ for $j \le N$ and $0$ for
$j > N$. -/
noncomputable def secularCoeff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) : ℂ :=
  if j ≤ N then (-1 : ℂ) ^ j * M.charpoly.coeff (N - j) else 0

theorem secularCoeff_def {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (j : ℕ) :
    secularCoeff M j = if j ≤ N then (-1 : ℂ) ^ j * M.charpoly.coeff (N - j) else 0 := by
  rfl

theorem secularCoeff_of_le {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {j : ℕ} (hj : j ≤ N) :
    secularCoeff M j = (-1 : ℂ) ^ j * M.charpoly.coeff (N - j) := by
  simp [secularCoeff_def, hj]

@[simp, grind =]
theorem secularCoeff_of_gt {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) {j : ℕ} (hj : N < j) :
    secularCoeff M j = 0 := by
  rw [secularCoeff_def, ite_eq_right_iff.mpr fun hle ↦ absurd hj (not_lt.mpr hle)]

@[simp, grind =]
theorem secularCoeff_zero {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    secularCoeff M 0 = 1 := by
  rw [secularCoeff_of_le M (Nat.zero_le N), pow_zero, one_mul, Nat.sub_zero]
  have hdeg : M.charpoly.natDegree = N := by
    simp
  have hlead := (Matrix.charpoly_monic M).leadingCoeff
  rwa [Polynomial.leadingCoeff, hdeg] at hlead

/-- Characteristic polynomial expansion of $\det(t I - M)$ in terms of secular coefficients. -/
theorem det_smul_one_sub_eq_sum_secularCoeff {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (t : ℂ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det =
      ∑ j ∈ Finset.range (N + 1), (-1 : ℂ) ^ j * secularCoeff M j * t ^ (N - j) := by
  have hdeg : M.charpoly.natDegree = N := by
    simp
  rw [det_smul_one_sub_eq_eval_charpoly, Polynomial.eval_eq_sum_range, hdeg,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjle : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : N + 1 - 1 - j = N - j := by omega
  rw [hsub, secularCoeff_of_le M hjle, ← mul_assoc, ← mul_pow]
  norm_num

/-- First secular coefficient equals the matrix trace when $1 \le N$. -/
theorem secularCoeff_one_eq_trace {N : ℕ} (hN : 1 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ) :
    secularCoeff M 1 = M.trace := by
  have : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  rw [secularCoeff_of_le M hN, pow_one, neg_one_mul, Matrix.trace_eq_neg_charpoly_coeff]
  simp

/-- Top secular coefficient $\mathrm{Sc}_N(M)$ equals $\det M$. -/
theorem secularCoeff_self_eq_det {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    secularCoeff M N = M.det := by
  rw [secularCoeff_of_le M le_rfl, Nat.sub_self, Matrix.det_eq_sign_charpoly_coeff]
  simp

/-- Secular coefficients of `diagReal x` evaluate the elementary symmetric polynomials at `x`. -/
theorem secularCoeff_diagReal_eq_esymm {N : ℕ} (x : Fin N → ℝ) (j : ℕ) :
    secularCoeff (diagReal x) j =
      MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ j) := by
  by_cases hj : j ≤ N
  · rw [secularCoeff_of_le _ hj, diagReal_def, Matrix.charpoly_diagonal]
    let s : Multiset ℂ := Finset.univ.val.map fun k : Fin N ↦ (x k : ℂ)
    have hcard : Multiset.card s = N := by simp [s]
    have hprod : (∏ k : Fin N, (Polynomial.X - Polynomial.C (x k : ℂ))) =
        (s.map fun r : ℂ ↦ Polynomial.X - Polynomial.C r).prod := by
      simp [s, Finset.prod_eq_multiset_prod, Function.comp_def]
    have hsub : N - j ≤ Multiset.card s := by omega
    have hsub' : Multiset.card s - (N - j) = j := by omega
    rw [hprod, Multiset.prod_X_sub_C_coeff s hsub, hsub',
      MvPolynomial.aeval_esymm_eq_multiset_esymm, ← mul_assoc, ← mul_pow]
    simp [s]
  · have hgt : N < j := not_le.mp hj
    rw [secularCoeff_of_gt _ hgt, MvPolynomial.esymm_eq_sum_monomial,
      Finset.powersetCard_eq_empty.mpr (by simpa using hgt), Finset.sum_empty, map_zero]

/-- The characteristic polynomial of a Hermitian matrix coincides with that of the diagonal matrix
of its real eigenvalues. -/
theorem charpoly_eq_charpoly_diagReal_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) :
    M.charpoly = (diagReal hM.eigenvalues).charpoly := by
  let U : Matrix (Fin N) (Fin N) ℂ := (hM.eigenvectorUnitary : Matrix (Fin N) (Fin N) ℂ)
  have hspec : M = U * diagReal hM.eigenvalues * star U := by
    simpa [U, diagReal_def, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hM.spectral_theorem
  have hunit : star U * U = 1 := by
    simp [U]
  calc M.charpoly
      = (U * diagReal hM.eigenvalues * star U).charpoly := congrArg Matrix.charpoly hspec
    _ = (star U * (U * diagReal hM.eigenvalues)).charpoly := Matrix.charpoly_mul_comm _ _
    _ = ((star U * U) * diagReal hM.eigenvalues).charpoly := by rw [Matrix.mul_assoc]
    _ = (diagReal hM.eigenvalues).charpoly := by rw [hunit, Matrix.one_mul]

/-- Spectral factorization of $\det(t I - M)$ for an `N × N` complex Hermitian matrix `M`. -/
theorem det_smul_one_sub_eq_prod_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (t : ℂ) :
    (t • (1 : Matrix (Fin N) (Fin N) ℂ) - M).det =
      ∏ j : Fin N, (t - (hM.eigenvalues j : ℂ)) := by
  rw [det_smul_one_sub_eq_eval_charpoly, charpoly_eq_charpoly_diagReal_eigenvalues hM,
    ← det_smul_one_sub_eq_eval_charpoly, det_smul_one_sub_diagReal]

/-- Secular coefficients of a Hermitian matrix evaluate the elementary symmetric polynomials at
its eigenvalues. -/
theorem secularCoeff_eq_esymm_eigenvalues {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) (j : ℕ) :
    secularCoeff M j =
      MvPolynomial.aeval (fun k ↦ (hM.eigenvalues k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ j) := by
  have hsc : secularCoeff M j = secularCoeff (diagReal hM.eigenvalues) j := by
    simp only [secularCoeff_def, charpoly_eq_charpoly_diagReal_eigenvalues hM]
  rw [hsc, secularCoeff_diagReal_eq_esymm]

/-! ### Vandermonde product and monic orthogonal polynomial ensembles -/

/-- The falling-index Vandermonde product $\Delta(x) = \prod_{i < j} (x_i - x_j)$. -/
def vandermondeProd {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)

theorem vandermondeProd_def {n : ℕ} (x : Fin n → ℝ) :
    vandermondeProd x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  rfl

@[simp, grind =]
theorem vandermondeProd_zero (x : Fin 0 → ℝ) : vandermondeProd x = 1 := by
  simp [vandermondeProd_def]

/-- Evaluating the staircase alternant `alternant (Fin n) R (fun j ↦ n - 1 - j)` at `x` yields
$\prod_{i < j} (x_i - x_j)$ in any commutative `R`-algebra `S`. -/
theorem aeval_alternant_eq_prod_sub {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n : ℕ} (x : Fin n → S) :
    MvPolynomial.aeval x (TauCeti.alternant (Fin n) R (fun j ↦ n - 1 - (j : ℕ))) =
      ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j) := by
  rw [TauCeti.alternant_def, AlgHom.map_det]
  have hmat :
      (MvPolynomial.aeval x).mapMatrix
        (Matrix.of fun i j : Fin n ↦ (MvPolynomial.X i : MvPolynomial (Fin n) R) ^
          (n - 1 - (j : ℕ))) =
        (Matrix.vandermonde (x ∘ Fin.revPerm)).submatrix Fin.revPerm Fin.revPerm := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, map_pow,
      MvPolynomial.aeval_X, Matrix.submatrix_apply, Matrix.vandermonde_apply, Function.comp_apply,
      Fin.revPerm_apply, Fin.rev_rev, Fin.val_rev]
    have hj := j.isLt
    congr 1
    omega
  rw [hmat, Matrix.det_submatrix_equiv_self, Matrix.det_vandermonde]
  simp only [Function.comp_apply, Fin.revPerm_apply]
  let pairs := (Finset.univ : Finset (Fin n × Fin n)).filter fun p ↦ p.1 < p.2
  have h1 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x (Fin.rev j) - x (Fin.rev i))) =
      ∏ p ∈ pairs, (x (Fin.rev p.2) - x (Fin.rev p.1)) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  have h2 : (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x i - x j)) =
      ∏ p ∈ pairs, (x p.1 - x p.2) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [h1, h2]
  refine Finset.prod_bij (fun p _ ↦ (Fin.rev p.2, Fin.rev p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev] at hp ⊢
    exact hp
  · intro p₁ _ p₂ _ h
    exact Prod.ext (Fin.rev_injective (congrArg Prod.snd h))
      (Fin.rev_injective (congrArg Prod.fst h))
  · intro q hq
    refine ⟨(Fin.rev q.2, Fin.rev q.1), ?_, by simp⟩
    simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, Fin.rev_lt_rev] at hq ⊢
    exact hq
  · intro _ _
    rfl

/-- Real specialization connecting the staircase alternant to `vandermondeProd`. -/
theorem eval_alternant_eq_vandermondeProd {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial.eval x (TauCeti.alternant (Fin n) ℝ (fun j ↦ n - 1 - (j : ℕ))) =
      vandermondeProd x :=
  aeval_alternant_eq_prod_sub x

/-- Real bialternant identity with `vandermondeProd`. -/
theorem eval_multivariateMonicPoly_mul_vandermondeProd (φ : ℕ → ℝ[X])
    (hφ : ∀ k, (φ k).natDegree ≤ k) {N : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ N)
    (x : Fin N → ℝ) :
    MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) * vandermondeProd x =
      (Matrix.of fun k j : Fin N ↦ (φ (μ.betaNumber N j)).eval (x k)).det := by
  have h := MvPolynomial.eval_multivariateMonicPoly_mul_alternant (S := ℝ) φ hφ hμ x
  rw [MvPolynomial.aeval_eq_eval, eval_alternant_eq_vandermondeProd] at h
  refine h.trans (congrArg Matrix.det (Matrix.ext fun k j ↦ ?_))
  simp [Polynomial.aeval_def]

private lemma vandermondeProd_comp_cast {m n : ℕ} (h : m = n) (u : Fin m → ℝ) :
    vandermondeProd (u ∘ Fin.cast h.symm) = vandermondeProd u := by
  subst h
  rfl

private lemma prod_comp_cast {m n : ℕ} (h : m = n) (w : ℝ → ℝ) (u : Fin m → ℝ) :
    (∏ j : Fin n, w ((u ∘ Fin.cast h.symm) j)) = ∏ j : Fin m, w (u j) := by
  subst h
  rfl

/-- Block factorization of `vandermondeProd` along `Fin.append t y`. -/
theorem vandermondeProd_append {r k : ℕ} (t : Fin r → ℝ) (y : Fin k → ℝ) :
    vandermondeProd (Fin.append t y) =
      vandermondeProd t * (∏ a : Fin r, ∏ b : Fin k, (t a - y b)) * vandermondeProd y := by
  have hite : ∀ {m : ℕ} (u : Fin m → ℝ),
      vandermondeProd u = ∏ i : Fin m, ∏ j : Fin m, if i < j then u i - u j else 1 := by
    intro m u
    rw [vandermondeProd_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Finset.prod_filter]
    congr 1
    ext j
    simp
  rw [hite (Fin.append t y), hite t, hite y, Fin.prod_univ_add]
  have hleft :
      (∏ a : Fin r, ∏ j : Fin (r + k),
        if Fin.castAdd k a < j then
          Fin.append t y (Fin.castAdd k a) - Fin.append t y j
        else 1) =
      (∏ a : Fin r, ∏ a' : Fin r, if a < a' then t a - t a' else 1) *
        ∏ a : Fin r, ∏ b : Fin k, (t a - y b) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    rw [Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun a' _ ↦ ?_
      have hiff : Fin.castAdd k a < Fin.castAdd k a' ↔ a < a' := by
        change (Fin.castAdd k a : ℕ) < (Fin.castAdd k a' : ℕ) ↔ (a : ℕ) < (a' : ℕ)
        simp
      by_cases haa : a < a'
      · simp [hiff.mpr haa, haa]
      · simp [mt hiff.mp haa, haa]
    · refine Finset.prod_congr rfl fun b _ ↦ ?_
      have hlt : Fin.castAdd k a < Fin.natAdd r b := by
        change (Fin.castAdd k a : ℕ) < (Fin.natAdd r b : ℕ)
        simp
        omega
      simp [hlt]
  have hright :
      (∏ b : Fin k, ∏ j : Fin (r + k),
        if Fin.natAdd r b < j then
          Fin.append t y (Fin.natAdd r b) - Fin.append t y j
        else 1) =
      ∏ b : Fin k, ∏ b' : Fin k, if b < b' then y b - y b' else 1 := by
    refine Finset.prod_congr rfl fun b _ ↦ ?_
    rw [Fin.prod_univ_add]
    have hzero :
        (∏ a' : Fin r,
          if Fin.natAdd r b < Fin.castAdd k a' then
            Fin.append t y (Fin.natAdd r b) - Fin.append t y (Fin.castAdd k a')
          else 1) = 1 := by
      refine Finset.prod_eq_one fun a' _ ↦ ?_
      have hnot : ¬ Fin.natAdd r b < Fin.castAdd k a' := by
        change ¬ (Fin.natAdd r b : ℕ) < (Fin.castAdd k a' : ℕ)
        simp
        omega
      simp [hnot]
    rw [hzero, one_mul]
    refine Finset.prod_congr rfl fun b' _ ↦ ?_
    have hiff : Fin.natAdd r b < Fin.natAdd r b' ↔ b < b' := by
      change (Fin.natAdd r b : ℕ) < (Fin.natAdd r b' : ℕ) ↔ (b : ℕ) < (b' : ℕ)
      simp
    by_cases hbb : b < b'
    · simp [hiff.mpr hbb, hbb]
    · simp [mt hiff.mp hbb, hbb]
  rw [hleft, hright]

/-- Unnormalized joint eigenvalue weight $\Delta(x)^2 \prod_{j=1}^N w(x_j)$ for a scalar weight
`w : ℝ → ℝ`. -/
def opeWeight (w : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ :=
  (vandermondeProd x) ^ 2 * ∏ j : Fin N, w (x j)

theorem opeWeight_def (w : ℝ → ℝ) (N : ℕ) :
    opeWeight w N = fun x ↦ (vandermondeProd x) ^ 2 * ∏ j : Fin N, w (x j) := by
  rfl

@[simp, grind =]
theorem opeWeight_apply (w : ℝ → ℝ) (N : ℕ) (x : Fin N → ℝ) :
    opeWeight w N x = (vandermondeProd x) ^ 2 * ∏ j : Fin N, w (x j) := by
  rfl

theorem opeWeight_zero (w : ℝ → ℝ) (x : Fin 0 → ℝ) : opeWeight w 0 x = 1 := by
  simp [opeWeight_apply]

theorem opeWeight_nonneg {s : Set ℝ} {w : ℝ → ℝ} (hw : ∀ t ∈ s, 0 ≤ w t) {N : ℕ}
    {x : Fin N → ℝ} (hx : x ∈ Set.univ.pi fun _ : Fin N ↦ s) :
    0 ≤ opeWeight w N x :=
  mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun j _ ↦ hw (x j) (hx j (Set.mem_univ j)))

/-- Partition function $\mathscr{Z}_N = \int_{s^N} \Delta(x)^2 \prod_{j=1}^N w(x_j)\,dx$ of an
orthogonal polynomial ensemble on `s : Set ℝ`. -/
noncomputable def opePartition (s : Set ℝ) (w : ℝ → ℝ) (N : ℕ) : ℝ :=
  ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), opeWeight w N x

theorem opePartition_def (s : Set ℝ) (w : ℝ → ℝ) (N : ℕ) :
    opePartition s w N = ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), opeWeight w N x := by
  rfl

/-- Joint eigenvalue probability measure of an orthogonal polynomial ensemble on `s^N`. -/
noncomputable def opeEigenMeasure (s : Set ℝ) (w : ℝ → ℝ) (N : ℕ) : Measure (Fin N → ℝ) :=
  (Measure.pi fun _ : Fin N ↦ volume.restrict s).withDensity fun x ↦
    ENNReal.ofReal ((opePartition s w N)⁻¹ * opeWeight w N x)

theorem opeEigenMeasure_def (s : Set ℝ) (w : ℝ → ℝ) (N : ℕ) :
    opeEigenMeasure s w N =
      (Measure.pi fun _ : Fin N ↦ volume.restrict s).withDensity fun x ↦
        ENNReal.ofReal ((opePartition s w N)⁻¹ * opeWeight w N x) := by
  rfl

/-! ### Andréief evaluation of multivariate orthogonal polynomial integrals -/

private lemma ope_integrand_eq_det_mul_det {w : ℝ → ℝ} {φ : ℕ → ℝ[X]}
    (hdeg : ∀ k, (φ k).natDegree ≤ k) {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) (x : Fin N → ℝ) :
    MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x =
      (Matrix.of fun i j : Fin N ↦ (φ (μ.betaNumber N j)).eval (x i)).det *
        (Matrix.of fun i j : Fin N ↦ w (x i) * (φ (ν.betaNumber N j)).eval (x i)).det := by
  let B : Matrix (Fin N) (Fin N) ℝ :=
    Matrix.of fun i j : Fin N ↦ (φ (ν.betaNumber N j)).eval (x i)
  have hB : (Matrix.of fun i j : Fin N ↦ w (x i) * (φ (ν.betaNumber N j)).eval (x i)).det =
      (∏ i : Fin N, w (x i)) * B.det :=
    Matrix.det_mul_column (fun i : Fin N ↦ w (x i)) B
  rw [hB]
  simp only [B, ← eval_multivariateMonicPoly_mul_vandermondeProd φ hdeg hμ x,
    ← eval_multivariateMonicPoly_mul_vandermondeProd φ hdeg hν x, opeWeight_apply]
  ring

private lemma eq_of_betaNumber_range_eq {N : ℕ} {μ ν : YoungDiagram}
    (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N)
    (hrange : ∀ i : Fin N, ∃ j : Fin N, μ.betaNumber N i = ν.betaNumber N j) :
    μ = ν := by
  have hanti_μ : StrictAnti (fun i : Fin N ↦ μ.betaNumber N i) :=
    fun i j hij ↦ YoungDiagram.betaNumber_lt_betaNumber μ hij j.isLt
  have hanti_ν : StrictAnti (fun i : Fin N ↦ ν.betaNumber N i) :=
    fun i j hij ↦ YoungDiagram.betaNumber_lt_betaNumber ν hij j.isLt
  let Sμ := Finset.univ.image (fun i : Fin N ↦ μ.betaNumber N i)
  let Sν := Finset.univ.image (fun j : Fin N ↦ ν.betaNumber N j)
  have hsub : Sμ ⊆ Sν := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨i, _, rfl⟩
    rcases hrange i with ⟨j, hj⟩
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, hj.symm⟩
  have hcardμ : Sμ.card = N := by
    rw [Finset.card_image_of_injective _ hanti_μ.injective, Finset.card_fin]
  have hcardν : Sν.card = N := by
    rw [Finset.card_image_of_injective _ hanti_ν.injective, Finset.card_fin]
  have hSeq : Sμ = Sν := Finset.eq_of_subset_of_card_le hsub (by omega)
  let fμ : Fin N → ℕ := fun i ↦ μ.betaNumber N (Fin.rev i)
  let fν : Fin N → ℕ := fun i ↦ ν.betaNumber N (Fin.rev i)
  have hfμ_eq : fμ = ⇑(Sμ.orderEmbOfFin hcardμ) :=
    Finset.orderEmbOfFin_unique hcardμ
      (fun i ↦ Finset.mem_image.mpr ⟨Fin.rev i, Finset.mem_univ _, rfl⟩)
      (fun i j hij ↦ hanti_μ (Fin.rev_lt_rev.mpr hij))
  have hfν_eq : fν = ⇑(Sμ.orderEmbOfFin hcardμ) :=
    Finset.orderEmbOfFin_unique hcardμ
      (fun i ↦ hSeq ▸ Finset.mem_image.mpr ⟨Fin.rev i, Finset.mem_univ _, rfl⟩)
      (fun i j hij ↦ hanti_ν (Fin.rev_lt_rev.mpr hij))
  have hbeta : ∀ i : Fin N, μ.betaNumber N i = ν.betaNumber N i := by
    intro i
    have hrev := congrFun (hfμ_eq.trans hfν_eq.symm) (Fin.rev i)
    dsimp only [fμ, fν] at hrev
    rwa [Fin.rev_rev] at hrev
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
    YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen]
  by_cases hi : i < N
  · have hb := hbeta ⟨i, hi⟩
    simp only [YoungDiagram.betaNumber_def] at hb
    have hrow : μ.rowLen i = ν.rowLen i := by omega
    rw [hrow]
  · have hμ0 : μ.rowLen i = 0 := by
      by_contra hne
      have hlt : 0 < μ.rowLen i := Nat.pos_of_ne_zero hne
      have hmem : (i, 0) ∈ μ := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact hi ((YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le hμ)
    have hν0 : ν.rowLen i = 0 := by
      by_contra hne
      have hlt : 0 < ν.rowLen i := Nat.pos_of_ne_zero hne
      have hmem : (i, 0) ∈ ν := YoungDiagram.mem_iff_lt_rowLen.mpr hlt
      exact hi ((YoungDiagram.mem_iff_lt_colLen.mp hmem).trans_le hν)
    rw [hμ0, hν0]

private lemma restrict_pi_volume (s : Set ℝ) (N : ℕ) :
    (volume : Measure (Fin N → ℝ)).restrict (Set.univ.pi fun _ : Fin N ↦ s) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict s :=
  Measure.restrict_pi_pi (fun _ : Fin N ↦ (volume : Measure ℝ)) (fun _ ↦ s)

/-- Integrability of products of two multivariate monic orthogonal polynomials against `opeWeight`
on `s^N`. -/
theorem integrableOn_multivariateMonicPoly_mul_opeWeight {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ}
    (μ ν : YoungDiagram) :
    IntegrableOn
      (fun x : Fin N → ℝ ↦
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
          MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x)
      (Set.univ.pi fun _ : Fin N ↦ s) := by
  by_cases hμ : μ.colLen 0 ≤ N
  · by_cases hν : ν.colLen 0 ≤ N
    · rw [IntegrableOn, restrict_pi_volume s N,
        show (fun x : Fin N → ℝ ↦
            MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
              MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x) =
          (fun x : Fin N → ℝ ↦
            (Matrix.of fun i j : Fin N ↦ (φ (μ.betaNumber N j)).eval (x i)).det *
              (Matrix.of fun i j : Fin N ↦ w (x i) * (φ (ν.betaNumber N j)).eval (x i)).det) from
          funext (ope_integrand_eq_det_mul_det (fun k ↦ (hO.natDegree k).le) hμ hν)]
      refine ProbabilityTheory.integrable_det_mul_det_measure (μ := volume.restrict s)
        (f := fun j t ↦ (φ (μ.betaNumber N j)).eval t)
        (g := fun j t ↦ w t * (φ (ν.betaNumber N j)).eval t) fun i j ↦ ?_
      rw [show (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
            (w t * (φ (ν.betaNumber N j)).eval t)) =
          (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
            (φ (ν.betaNumber N j)).eval t * w t) from funext fun _ ↦ by ring]
      exact hO.integrable (μ.betaNumber N i) (ν.betaNumber N j)
    · rw [MvPolynomial.multivariateMonicPoly_eq_zero_of_lt_colLen φ (not_le.mp hν)]
      simp
  · rw [MvPolynomial.multivariateMonicPoly_eq_zero_of_lt_colLen φ (not_le.mp hμ)]
    simp

/-- Unnormalized orthogonality relation for multivariate monic orthogonal polynomials against
`opeWeight` on `s^N`. -/
theorem integral_multivariateMonicPoly_mul_opeWeight {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ}
    {μ ν : YoungDiagram} [Decidable (μ = ν)] (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) :
    ∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
          MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x =
      if μ = ν then (N.factorial : ℝ) * ∏ j : Fin N, h (μ.betaNumber N j) else 0 := by
  classical
  rw [restrict_pi_volume s N,
    show (fun x : Fin N → ℝ ↦
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
          MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x) =
      (fun x : Fin N → ℝ ↦
        (Matrix.of fun i j : Fin N ↦ (φ (μ.betaNumber N j)).eval (x i)).det *
          (Matrix.of fun i j : Fin N ↦ w (x i) * (φ (ν.betaNumber N j)).eval (x i)).det) from
      funext (ope_integrand_eq_det_mul_det (fun k ↦ (hO.natDegree k).le) hμ hν)]
  have hfg : ∀ i j : Fin N, Integrable
      (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t * (w t * (φ (ν.betaNumber N j)).eval t))
      (volume.restrict s) := by
    intro i j
    rw [show (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
          (w t * (φ (ν.betaNumber N j)).eval t)) =
        (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
          (φ (ν.betaNumber N j)).eval t * w t) from funext fun _ ↦ by ring]
    exact hO.integrable (μ.betaNumber N i) (ν.betaNumber N j)
  rw [ProbabilityTheory.integral_det_mul_det_measure hfg]
  have hentry :
      (Matrix.of fun i j : Fin N ↦ ∫ t : ℝ,
        (φ (μ.betaNumber N i)).eval t * (w t * (φ (ν.betaNumber N j)).eval t)
          ∂volume.restrict s) =
      Matrix.of fun i j : Fin N ↦
        if μ.betaNumber N i = ν.betaNumber N j then h (μ.betaNumber N i) else 0 := by
    ext i j
    simp only [Matrix.of_apply]
    rw [show (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
          (w t * (φ (ν.betaNumber N j)).eval t)) =
        (fun t : ℝ ↦ (φ (μ.betaNumber N i)).eval t *
          (φ (ν.betaNumber N j)).eval t * w t) from funext fun _ ↦ by ring,
      hO.ortho (μ.betaNumber N i) (ν.betaNumber N j)]
    split_ifs with hmn
    · rw [hmn]
    · rfl
  rw [hentry]
  split_ifs with hμν
  · subst hμν
    have hdiag :
        (Matrix.of fun i j : Fin N ↦
          if μ.betaNumber N i = μ.betaNumber N j then h (μ.betaNumber N i) else 0) =
        Matrix.diagonal fun i : Fin N ↦ h (μ.betaNumber N i) := by
      ext i j
      simp only [Matrix.of_apply, Matrix.diagonal_apply]
      have hstrict : StrictAnti fun k : Fin N ↦ μ.betaNumber N k :=
        fun a b hab ↦ YoungDiagram.betaNumber_lt_betaNumber μ hab b.isLt
      have hinj : Function.Injective fun k : Fin N ↦ μ.betaNumber N k := hstrict.injective
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, hinj.ne hij]
    rw [hdiag, Matrix.det_diagonal]
  · have hex : ∃ i : Fin N, ∀ j : Fin N, μ.betaNumber N i ≠ ν.betaNumber N j := by
      by_contra! hrange
      exact hμν (eq_of_betaNumber_range_eq hμ hν hrange)
    rcases hex with ⟨i, hi⟩
    rw [Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [hi j], mul_zero]

/-- Integrability of `opeWeight w N` on `s^N` for any monic orthogonal polynomial system. -/
theorem integrableOn_opeWeight {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    IntegrableOn (opeWeight w N) (Set.univ.pi fun _ : Fin N ↦ s) := by
  have hint := integrableOn_multivariateMonicPoly_mul_opeWeight hO (N := N) ⊥ ⊥
  rw [MvPolynomial.multivariateMonicPoly_bot φ hO.monic hO.natDegree N] at hint
  simpa only [map_one, one_mul] using hint

/-- Andréief–Gram evaluation of the partition function:
$\mathscr{Z}_N = N! \prod_{j=0}^{N-1} h_j$. -/
theorem opePartition_eq_factorial_mul_prod {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    opePartition s w N = (N.factorial : ℝ) * ∏ j ∈ Finset.range N, h j := by
  classical
  have hbot : (⊥ : YoungDiagram).colLen 0 ≤ N := by simp
  have hval := integral_multivariateMonicPoly_mul_opeWeight hO (N := N) hbot hbot
  rw [MvPolynomial.multivariateMonicPoly_bot φ hO.monic hO.natDegree N] at hval
  simp only [map_one, one_mul, ↓reduceIte] at hval
  rw [opePartition_def, hval]
  congr 1
  have hbeta : (∏ j : Fin N, h ((⊥ : YoungDiagram).betaNumber N j)) =
      ∏ j ∈ Finset.range N, h (N - 1 - j) := by
    rw [← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    simp [YoungDiagram.betaNumber_def]
  rw [hbeta]
  simpa using Finset.prod_range_reflect h N

/-- Strict positivity of `opePartition s w N` for any monic orthogonal polynomial system. -/
theorem opePartition_pos {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    0 < opePartition s w N := by
  rw [opePartition_eq_factorial_mul_prod hO N]
  exact mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos N))
    (Finset.prod_pos fun j _ ↦ hO.normSq_pos j)

private lemma opeDensity_aemeasurable {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    AEMeasurable (fun x : Fin N → ℝ ↦ (opePartition s w N)⁻¹ * opeWeight w N x)
      (Measure.pi fun _ : Fin N ↦ volume.restrict s) := by
  have hint : Integrable (opeWeight w N) (Measure.pi fun _ : Fin N ↦ volume.restrict s) := by
    rw [← restrict_pi_volume s N]
    exact integrableOn_opeWeight hO N
  exact hint.aemeasurable.const_mul _

private lemma opeDensity_ae_nonneg {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    0 ≤ᵐ[Measure.pi fun _ : Fin N ↦ volume.restrict s]
      fun x : Fin N → ℝ ↦ (opePartition s w N)⁻¹ * opeWeight w N x := by
  rw [← restrict_pi_volume s N]
  filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ ↦ hs)] with x hx
  exact mul_nonneg (inv_nonneg.mpr (opePartition_pos hO N).le) (opeWeight_nonneg hw hx)

/-- The eigenvalue ensemble measure `opeEigenMeasure s w N` is a probability measure. -/
theorem isProbabilityMeasure_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ) :
    IsProbabilityMeasure (opeEigenMeasure s w N) := by
  constructor
  rw [opeEigenMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : Integrable (fun x : Fin N → ℝ ↦ (opePartition s w N)⁻¹ * opeWeight w N x)
      (Measure.pi fun _ : Fin N ↦ volume.restrict s) := by
    rw [← restrict_pi_volume s N]
    exact (integrableOn_opeWeight hO N).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (opeDensity_ae_nonneg hs hw hO N),
    integral_const_mul, ← restrict_pi_volume s N, ← opePartition_def,
    inv_mul_cancel₀ (opePartition_pos hO N).ne', ENNReal.ofReal_one]

/-- Bochner integral identity for `opeEigenMeasure s w N` over any real Banach space `E`. -/
theorem integral_opeEigenMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ)
    (F : (Fin N → ℝ) → E) :
    ∫ x, F x ∂(opeEigenMeasure s w N) =
      (opePartition s w N)⁻¹ •
        ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), opeWeight w N x • F x := by
  rw [opeEigenMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal (opeDensity_aemeasurable hO N)
      (opeDensity_ae_nonneg hs hw hO N),
    ← restrict_pi_volume s N]
  simp_rw [mul_smul]
  exact integral_smul (opePartition s w N)⁻¹ _

/-- Integrability criterion under `opeEigenMeasure s w N` over any real Banach space `E`. -/
theorem integrable_opeEigenMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s)
    (hw : ∀ x ∈ s, 0 ≤ w x) (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (N : ℕ)
    {F : (Fin N → ℝ) → E} :
    Integrable F (opeEigenMeasure s w N) ↔
      IntegrableOn (fun x ↦ opeWeight w N x • F x) (Set.univ.pi fun _ : Fin N ↦ s) := by
  rw [opeEigenMeasure_def,
    TauCeti.Probability.integrable_withDensity_ofReal_iff (opeDensity_aemeasurable hO N)
      (opeDensity_ae_nonneg hs hw hO N),
    ← restrict_pi_volume s N, IntegrableOn]
  have hZ : opePartition s w N ≠ 0 := (opePartition_pos hO N).ne'
  constructor
  · intro hint
    have hsmul := hint.smul (opePartition s w N)
    refine hsmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change opePartition s w N • (((opePartition s w N)⁻¹ * opeWeight w N x) • F x) =
      opeWeight w N x • F x
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hZ, one_mul]
  · intro hint
    have hsmul := hint.smul (opePartition s w N)⁻¹
    refine hsmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
    change (opePartition s w N)⁻¹ • (opeWeight w N x • F x) =
      ((opePartition s w N)⁻¹ * opeWeight w N x) • F x
    rw [smul_smul]

/-- Every real multivariate polynomial `P : MvPolynomial (Fin N) ℝ` is integrable against
`opeWeight w N` on `s^N`. -/
theorem integrableOn_eval_mvPolynomial_mul_opeWeight {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ}
    (P : MvPolynomial (Fin N) ℝ) :
    IntegrableOn (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P * opeWeight w N x)
      (Set.univ.pi fun _ : Fin N ↦ s) := by
  let Δ := TauCeti.alternant (Fin N) ℝ (fun j ↦ N - 1 - (j : ℕ))
  suffices hQ : ∀ Q : MvPolynomial (Fin N) ℝ,
      Integrable (fun x : Fin N → ℝ ↦ MvPolynomial.eval x Q * ∏ j : Fin N, w (x j))
        (Measure.pi fun _ : Fin N ↦ volume.restrict s) by
    rw [IntegrableOn, restrict_pi_volume s N]
    have hrew : (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P * opeWeight w N x) =
        fun x : Fin N → ℝ ↦ MvPolynomial.eval x (P * Δ ^ 2) * ∏ j : Fin N, w (x j) := by
      ext x
      simp only [map_mul, map_pow, Δ, eval_alternant_eq_vandermondeProd, opeWeight_apply,
        mul_assoc]
    rw [hrew]
    exact hQ (P * Δ ^ 2)
  intro Q
  induction Q using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hrew : (fun x : Fin N → ℝ ↦ MvPolynomial.eval x (p + q) * ∏ j : Fin N, w (x j)) =
        fun x : Fin N → ℝ ↦
          MvPolynomial.eval x p * (∏ j : Fin N, w (x j)) +
            MvPolynomial.eval x q * (∏ j : Fin N, w (x j)) := by
      ext x
      rw [map_add, add_mul]
    rw [hrew]
    exact hp.add hq
  | monomial d a =>
    have hrew :
        (fun x : Fin N → ℝ ↦
          MvPolynomial.eval x (MvPolynomial.monomial d a) * ∏ j : Fin N, w (x j)) =
        fun x : Fin N → ℝ ↦ a * ∏ j : Fin N, ((x j) ^ (d j) * w (x j)) := by
      ext x
      rw [MvPolynomial.eval_monomial, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
        _ (fun _ _ ↦ pow_zero _), mul_assoc, ← Finset.prod_mul_distrib]
    rw [hrew]
    exact (Integrable.fintype_prod fun j ↦ hO.integrableOn_pow_mul_weight (d j)).const_mul a

/-- Every real multivariate polynomial `P : MvPolynomial (Fin N) ℝ` is integrable with respect to
`opeEigenMeasure s w N`. -/
theorem integrable_eval_mvPolynomial_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ} (P : MvPolynomial (Fin N) ℝ) :
    Integrable (fun x : Fin N → ℝ ↦ MvPolynomial.eval x P) (opeEigenMeasure s w N) := by
  rw [integrable_opeEigenMeasure_iff hs hw hO N]
  have h := integrableOn_eval_mvPolynomial_mul_opeWeight hO P
  simpa only [smul_eq_mul, mul_comm] using h

/-- Every complex multivariate polynomial `P : MvPolynomial (Fin N) ℂ` evaluated at real
eigenvalues is integrable with respect to `opeEigenMeasure s w N`. -/
theorem integrable_aeval_mvPolynomial_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    Integrable (fun x : Fin N → ℝ ↦ MvPolynomial.aeval (fun j ↦ (x j : ℂ)) P)
      (opeEigenMeasure s w N) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq =>
    have hrew :
        (fun x : Fin N → ℝ ↦ MvPolynomial.aeval (fun j ↦ (x j : ℂ)) (p + q)) =
        fun x : Fin N → ℝ ↦
          MvPolynomial.aeval (fun j ↦ (x j : ℂ)) p +
            MvPolynomial.aeval (fun j ↦ (x j : ℂ)) q := by
      ext x
      exact map_add _ p q
    rw [hrew]
    exact hp.add hq
  | monomial d c =>
    let monoR : MvPolynomial (Fin N) ℝ := MvPolynomial.monomial d 1
    have hrew :
        (fun x : Fin N → ℝ ↦ MvPolynomial.aeval (fun j ↦ (x j : ℂ)) (MvPolynomial.monomial d c)) =
        fun x : Fin N → ℝ ↦ c * (MvPolynomial.eval x monoR : ℂ) := by
      ext x
      simp only [monoR, MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, one_mul,
        Algebra.algebraMap_self, RingHom.id_apply]
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
        Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]
      push_cast
      rfl
    rw [hrew]
    exact ((integrable_eval_mvPolynomial_opeEigenMeasure hs hw hO monoR).ofReal).const_mul c

/-- Normalized orthogonality relation for multivariate monic orthogonal polynomials under
`opeEigenMeasure s w N`. -/
theorem integral_multivariateMonicPoly_mul_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ} {μ ν : YoungDiagram}
    [Decidable (μ = ν)] (hμ : μ.colLen 0 ≤ N) (hν : ν.colLen 0 ≤ N) :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) ∂(opeEigenMeasure s w N) =
      if μ = ν then ∏ j : Fin N, (h (μ.betaNumber N j) / h (N - 1 - (j : ℕ))) else 0 := by
  classical
  rw [integral_opeEigenMeasure hs hw hO N, smul_eq_mul]
  have hcongr :
      (∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
        opeWeight w N x •
          (MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
            MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν))) =
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ s),
        MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) *
          MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N ν) * opeWeight w N x := by
    refine congrArg (fun f : (Fin N → ℝ) → ℝ ↦
      ∫ x in Set.univ.pi (fun _ : Fin N ↦ s), f x) (funext fun x ↦ ?_)
    simp only [smul_eq_mul]
    ring
  rw [hcongr, integral_multivariateMonicPoly_mul_opeWeight hO hμ hν,
    opePartition_eq_factorial_mul_prod hO N]
  split_ifs with hμν
  · have hrefl : (∏ j ∈ Finset.range N, h j) = ∏ j : Fin N, h (N - 1 - (j : ℕ)) := by
      rw [← Finset.prod_range_reflect h N, ← Fin.prod_univ_eq_prod_range]
    have hfac : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
    have hden : (∏ j : Fin N, h (N - 1 - (j : ℕ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ (hO.normSq_pos _).ne'
    rw [hrefl, Finset.prod_div_distrib]
    field_simp [hfac, hden]
  · simp

/-- Expectation of a single multivariate monic orthogonal polynomial under `opeEigenMeasure s w N`
vanishes for every nonempty Young diagram `μ ≠ ⊥` and equals `1` at `μ = ⊥`. -/
theorem integral_multivariateMonicPoly_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ}
    {φ : ℕ → ℝ[X]} {h : ℕ → ℝ} (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N : ℕ} (μ : YoungDiagram)
    [Decidable (μ = ⊥)] :
    ∫ x, MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ N μ) ∂(opeEigenMeasure s w N) =
      if μ = ⊥ then 1 else 0 := by
  classical
  by_cases hμ : μ.colLen 0 ≤ N
  · have hbot : (⊥ : YoungDiagram).colLen 0 ≤ N := by simp
    have hortho := integral_multivariateMonicPoly_mul_opeEigenMeasure hs hw hO hμ hbot
    rw [MvPolynomial.multivariateMonicPoly_bot φ hO.monic hO.natDegree N] at hortho
    simp only [map_one, mul_one] at hortho
    rw [hortho]
    split_ifs with hμ0
    · subst hμ0
      refine Finset.prod_eq_one fun j _ ↦ ?_
      simp [YoungDiagram.betaNumber_def, div_self (hO.normSq_pos _).ne']
    · rfl
  · have hne : μ ≠ ⊥ := by
      rintro rfl
      simp at hμ
    rw [MvPolynomial.multivariateMonicPoly_eq_zero_of_lt_colLen φ (not_le.mp hμ),
      ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    simp

/-! ### Eigenvalue correlation functions and Mehta–Forrester identity -/

/-- The `r`-point eigenvalue correlation function $R_r^{(N)}(t_1,\dots,t_r)$ of an orthogonal
polynomial ensemble ($r \le N$). -/
noncomputable def opeCorrelationFun (s : Set ℝ) (w : ℝ → ℝ) (N r : ℕ) (hNr : r ≤ N)
    (t : Fin r → ℝ) : ℝ :=
  ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) * (opePartition s w N)⁻¹ *
    ∫ y in Set.univ.pi (fun _ : Fin (N - r) ↦ s),
      opeWeight w N (Fin.append t y ∘ Fin.cast (Nat.add_sub_of_le hNr).symm)

theorem opeCorrelationFun_def (s : Set ℝ) (w : ℝ → ℝ) (N r : ℕ) (hNr : r ≤ N)
    (t : Fin r → ℝ) :
    opeCorrelationFun s w N r hNr t =
      ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) * (opePartition s w N)⁻¹ *
        ∫ y in Set.univ.pi (fun _ : Fin (N - r) ↦ s),
          opeWeight w N (Fin.append t y ∘ Fin.cast (Nat.add_sub_of_le hNr).symm) := by
  rfl

/-- **Mehta–Forrester identity**: the `r`-point eigenvalue correlation function of a monic
orthogonal polynomial ensemble of size `N` equals a squared characteristic-polynomial expectation
in the ensemble of size `N - r`. -/
theorem opeCorrelationFun_eq_charpoly_sq {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) {N r : ℕ} (hNr : r ≤ N) (t : Fin r → ℝ) :
    opeCorrelationFun s w N r hNr t =
      ((N.factorial : ℝ) / ((N - r).factorial : ℝ)) *
        (opePartition s w (N - r) / opePartition s w N) *
        (∏ a : Fin r, w (t a)) * (vandermondeProd t) ^ 2 *
        ∫ y : Fin (N - r) → ℝ,
          (∏ a : Fin r, ∏ b : Fin (N - r), (t a - y b) ^ 2) ∂(opeEigenMeasure s w (N - r)) := by
  have hweight : ∀ y : Fin (N - r) → ℝ,
      opeWeight w N (Fin.append t y ∘ Fin.cast (Nat.add_sub_of_le hNr).symm) =
        ((∏ a : Fin r, w (t a)) * (vandermondeProd t) ^ 2) *
          (opeWeight w (N - r) y * ∏ a : Fin r, ∏ b : Fin (N - r), (t a - y b) ^ 2) := by
    intro y
    rw [opeWeight_apply, vandermondeProd_comp_cast (Nat.add_sub_of_le hNr),
      prod_comp_cast (Nat.add_sub_of_le hNr), vandermondeProd_append, Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right, opeWeight_apply, mul_pow]
    have hsq : (∏ a : Fin r, ∏ b : Fin (N - r), (t a - y b)) ^ 2 =
        ∏ a : Fin r, ∏ b : Fin (N - r), (t a - y b) ^ 2 := by
      simp_rw [Finset.prod_pow]
    rw [hsq]
    ring
  rw [opeCorrelationFun_def]
  simp_rw [hweight]
  rw [integral_const_mul, integral_opeEigenMeasure hs hw hO (N - r)]
  simp only [smul_eq_mul]
  have hZ : opePartition s w (N - r) ≠ 0 := (opePartition_pos hO (N - r)).ne'
  field_simp [hZ]

end Papers.arxiv_2106_11743

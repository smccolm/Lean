module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Sheng Tan, "Optimal Cosine Polynomials
   for Riemann Zeta Zero-Free Region", arXiv:2411.01385v2, https://arxiv.org/abs/2411.01385v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01385.FunctionalProps

import Mathlib.Algebra.Polynomial.Roots

/-!
# Exact Values of the Extremal Constants $V_2$ and $V_3$

This module formalizes the exact evaluation of the degree-$2$ and degree-$3$ extremal constants
$V_2$ and $V_3$ for the Landau zero-free-region functional $v(f)$, via double-root factorizations,
admissibility characterizations, reduction of the cubic parameter $\beta$ to $\beta = 1$, and
algebraic quartic lower-bound certificates paired with explicit primal witnesses.

## Main declarations

* Degree-$2$ double-root family and admissibility: `quadDoubleCosine`, `quadDoubleCosine_def`,
  `quadDoubleCosine_apply`, `quadDoubleCosine_eq_trigCosinePoly`,
  `isCosinePoly_quadDoubleCosine`, `cosineCoeff_quadDoubleCosine_zero`,
  `cosineCoeff_quadDoubleCosine_one`, `cosineCoeff_quadDoubleCosine_two`,
  `chebyshevPoly_quadDoubleCosine`, `hasDoubleCosineRoot_quadDoubleCosine`,
  `quadDoubleCosine_mem_cosinePolyZeroSet_iff`, `quadDoubleCosine_one_mem_cosinePolyZeroSet`,
  `cosineCoeff_two_pos_of_mem_cosinePolySet_two`,
  `exists_quadDoubleCosine_scale_of_mem_cosinePolyZeroSet`.
* Exact value of $V_2$: `vFunctional_quadDoubleCosine`, `VConst_two_eq_sInf_quadDoubleCosine`,
  `vFunctional_quadDoubleCosine_ge`, `quadDoubleCosine_witness_mem_cosinePolyZeroSet`,
  `vFunctional_quadDoubleCosine_witness_lt`, `VConst_two_bounds`, `VConst_two_lt_paper`.
* Degree-$3$ double-root family and admissibility: `cubicDoubleCosine`, `cubicDoubleCosine_def`,
  `cubicDoubleCosine_apply`, `cubicDoubleCosine_eq_trigCosinePoly`,
  `isCosinePoly_cubicDoubleCosine`, `cosineCoeff_cubicDoubleCosine_zero`,
  `cosineCoeff_cubicDoubleCosine_one`, `cosineCoeff_cubicDoubleCosine_two`,
  `cosineCoeff_cubicDoubleCosine_three`, `chebyshevPoly_cubicDoubleCosine`,
  `hasDoubleCosineRoot_cubicDoubleCosine`, `cubicDoubleCosine_mem_cosinePolyZeroSet_iff`,
  `mem_cosinePolyZeroSet_two_or_exists_cubicDoubleCosine_scale`,
  `exists_cubicDoubleCosine_scale_of_mem_cosinePolyZeroSet_of_cosineCoeff_three_ne_zero`.
* Reduction of $\beta$ to $1$: `vFunctional_cubicDoubleCosine`,
  `vFunctional_cubicDoubleCosine_one`, `vFunctional_cubicDoubleCosine_one_one`,
  `paper_cubic_max_lt_exact`, `vFunctional_cubicDoubleCosine_one_le_of_ge`,
  `vFunctional_cubicDoubleCosine_one_lt_of_gt_one`.
* Exact value of $V_3$: `VConst_three_eq_sInf_cubicDoubleCosine`,
  `vFunctional_cubicDoubleCosine_one_ge`, `cubicDoubleCosine_witness_mem_cosinePolyZeroSet`,
  `vFunctional_cubicDoubleCosine_witness_lt`, `VConst_three_bounds`, `paper_V3_lt_VConst_three`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 2.2 (`\label{th2.6}`, lines 384--417):
  `quadDoubleCosine`, `quadDoubleCosine_eq_trigCosinePoly`,
  `quadDoubleCosine_mem_cosinePolyZeroSet_iff`, `quadDoubleCosine_one_mem_cosinePolyZeroSet`,
  `exists_quadDoubleCosine_scale_of_mem_cosinePolyZeroSet`.
* `arXiv:2411.01385v2`, Section 2.2 (`\label{th2.7}`, lines 419--454):
  `vFunctional_quadDoubleCosine`, `VConst_two_eq_sInf_quadDoubleCosine`,
  `vFunctional_quadDoubleCosine_ge`, `VConst_two_bounds`, `VConst_two_lt_paper`.
* `arXiv:2411.01385v2`, Section 2.3 (`\label{2.8}`, lines 457--503):
  `cubicDoubleCosine`, `cubicDoubleCosine_eq_trigCosinePoly`,
  `cubicDoubleCosine_mem_cosinePolyZeroSet_iff`,
  `mem_cosinePolyZeroSet_two_or_exists_cubicDoubleCosine_scale`.
* `arXiv:2411.01385v2`, Section 2.3 (`\label{th2.12}`, lines 556--654):
  `vFunctional_cubicDoubleCosine_one_one`, `paper_cubic_max_lt_exact`,
  `vFunctional_cubicDoubleCosine_one_le_of_ge`,
  `vFunctional_cubicDoubleCosine_one_lt_of_gt_one`.
* `arXiv:2411.01385v2`, Section 2.3 (lines 658--702):
  `VConst_three_eq_sInf_cubicDoubleCosine`, `vFunctional_cubicDoubleCosine_one_ge`,
  `VConst_three_bounds`, `paper_V3_lt_VConst_three`.

## Formalization Notes

* In `arXiv:2411.01385v2`, Theorem 2.6 (line 396) excludes the endpoint $\alpha = 1$ by writing
  $1 - 1/\sqrt{2} < \alpha < 1$, whereas $\alpha = 1$ gives $(\cos \phi + 1)^2 \in C_2^0$
  (`quadDoubleCosine_one_mem_cosinePolyZeroSet`), and line 402 omits the factor $1/2$ on
  $\cos 2\phi$ and the constant term.
* The reported numerical values $V_2 = 53.1390720$ (line 422), $22 + 44\sqrt{6}/5 = 43.5555097$
  (line 641), and $V_3 = 36.9199911$ (line 661) are $7$-decimal rounded approximations rather than
  exact equalities (`VConst_two_lt_paper`, `paper_cubic_max_lt_exact`,
    `paper_V3_lt_VConst_three`).
-/

public section

namespace Papers.arxiv_2411_01385

open scoped Polynomial

private lemma one_div_sqrt_two_lt : (1 : ℝ) / Real.sqrt 2 < 71 / 100 := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [div_lt_div_iff₀ hsq2_pos (by norm_num)]
  have h1 : (100 : ℝ) ^ 2 < (71 * Real.sqrt 2) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma lt_one_div_sqrt_two : (707 / 1000 : ℝ) < 1 / Real.sqrt 2 := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [lt_div_iff₀ hsq2_pos]
  have h1 : (707 * Real.sqrt 2) ^ 2 < (1000 : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  nlinarith

private lemma two_nine_hundredths_lt_one_sub_inv_sqrt_two :
    (29 / 100 : ℝ) < 1 - 1 / Real.sqrt 2 := by
  linarith [one_div_sqrt_two_lt]

private lemma one_sub_inv_sqrt_two_lt_three_tenths :
    1 - 1 / Real.sqrt 2 < (3 / 10 : ℝ) := by
  linarith [lt_one_div_sqrt_two]

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = (1 / 2 : ℝ) := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma quadratic_nonneg_of_disc_nonpos {A B C x : ℝ} (hA : 0 < A)
    (hdisc : B ^ 2 ≤ 4 * A * C) : 0 ≤ A * x ^ 2 + B * x + C := by
  have h1 : 0 ≤ (2 * A * x + B) ^ 2 + (4 * A * C - B ^ 2) := by
    nlinarith [sq_nonneg (2 * A * x + B)]
  nlinarith

private lemma le_of_sq_le_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 ≤ b ^ 2) :
    a ≤ b := by
  nlinarith [abs_le_of_sq_le_sq hsq hb, le_abs_self a]

private lemma lt_of_sq_lt_sq_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (hsq : a ^ 2 < b ^ 2) :
    a < b := by
  by_contra h
  have hle : b ≤ a := not_lt.mp h
  nlinarith

/-! ### Part 1: Degree-2 Double-Root Cosine Polynomials -/

/-- The degree-`2` double-root cosine polynomial `φ ↦ (cos φ + α)^2`. -/
noncomputable def quadDoubleCosine (alpha : ℝ) (φ : ℝ) : ℝ :=
  (Real.cos φ + alpha) ^ 2

theorem quadDoubleCosine_def (alpha : ℝ) :
    quadDoubleCosine alpha = fun φ ↦ (Real.cos φ + alpha) ^ 2 := by
  rfl

@[simp, grind =]
theorem quadDoubleCosine_apply (alpha φ : ℝ) :
    quadDoubleCosine alpha φ = (Real.cos φ + alpha) ^ 2 := by
  rfl

/-- Explicit Fourier cosine expansion of `quadDoubleCosine alpha`. -/
theorem quadDoubleCosine_eq_trigCosinePoly (alpha : ℝ) :
    quadDoubleCosine alpha = trigCosinePoly 2 ![alpha ^ 2 + 1 / 2, 2 * alpha, 1 / 2] := by
  ext φ
  rw [quadDoubleCosine_apply, trigCosinePoly_apply, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul,
    Real.cos_zero, Nat.cast_one, one_mul, Nat.cast_ofNat]
  rw [Real.cos_two_mul]
  ring

/-- `quadDoubleCosine alpha` is a cosine polynomial of degree at most `2`. -/
theorem isCosinePoly_quadDoubleCosine (alpha : ℝ) :
    IsCosinePoly 2 (quadDoubleCosine alpha) := by
  rw [quadDoubleCosine_eq_trigCosinePoly]
  exact isCosinePoly_trigCosinePoly 2 _

/-- Zeroth Fourier cosine coefficient of `quadDoubleCosine alpha`. -/
@[simp]
theorem cosineCoeff_quadDoubleCosine_zero (alpha : ℝ) :
    cosineCoeff 0 (quadDoubleCosine alpha) = alpha ^ 2 + 1 / 2 := by
  rw [quadDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 0 < 3)]
  rfl

/-- First Fourier cosine coefficient of `quadDoubleCosine alpha`. -/
@[simp]
theorem cosineCoeff_quadDoubleCosine_one (alpha : ℝ) :
    cosineCoeff 1 (quadDoubleCosine alpha) = 2 * alpha := by
  rw [quadDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 1 < 3)]
  rfl

/-- Second Fourier cosine coefficient of `quadDoubleCosine alpha`. -/
@[simp]
theorem cosineCoeff_quadDoubleCosine_two (alpha : ℝ) :
    cosineCoeff 2 (quadDoubleCosine alpha) = 1 / 2 := by
  rw [quadDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 2 < 3)]
  rfl

/-- The Chebyshev algebraic polynomial of `quadDoubleCosine alpha` is `(X + α)^2`. -/
theorem chebyshevPoly_quadDoubleCosine (alpha : ℝ) :
    chebyshevPoly 2 (quadDoubleCosine alpha) = (Polynomial.X + Polynomial.C alpha) ^ 2 := by
  symm
  refine (isCosinePoly_quadDoubleCosine alpha).eq_chebyshevPoly_of_eval_cos fun φ ↦ ?_
  simp

/-- For every `α ∈ [-1, 1]`, `quadDoubleCosine alpha` has a double cosine root in `[-1, 1]`. -/
theorem hasDoubleCosineRoot_quadDoubleCosine {alpha : ℝ} (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1) :
    HasDoubleCosineRoot 2 (quadDoubleCosine alpha) := by
  rw [hasDoubleCosineRoot_iff, chebyshevPoly_quadDoubleCosine]
  have hp0 : ((Polynomial.X + Polynomial.C alpha) ^ 2 : ℝ[X]) ≠ 0 :=
    pow_ne_zero 2 (Polynomial.X_add_C_ne_zero alpha)
  refine ⟨-alpha, ⟨by linarith [halpha.2], by linarith [halpha.1]⟩,
    (Polynomial.le_rootMultiplicity_iff hp0).mpr ?_⟩
  rw [map_neg, sub_neg_eq_add]

/-- Exact admissibility characterization for `quadDoubleCosine alpha` with `α ∈ [-1, 1]`:
it belongs to `cosinePolyZeroSet 2` if and only if `1 - 1 / √2 < α ≤ 1` (including `α = 1`). -/
theorem quadDoubleCosine_mem_cosinePolyZeroSet_iff {alpha : ℝ}
    (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1) :
    quadDoubleCosine alpha ∈ cosinePolyZeroSet 2 ↔
      1 - 1 / Real.sqrt 2 < alpha ∧ alpha ≤ 1 := by
  rw [mem_cosinePolyZeroSet_iff, mem_cosinePolySet_iff]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hsq2_pos
  have hiff_quad : alpha ^ 2 + 1 / 2 < 2 * alpha ↔ 1 - 1 / Real.sqrt 2 < alpha := by
    have hsq : (1 - alpha) ^ 2 < (1 / Real.sqrt 2) ^ 2 ↔ alpha ^ 2 + 1 / 2 < 2 * alpha := by
      rw [inv_sqrt_two_sq]
      constructor <;> intro h <;> linarith
    rw [← hsq]
    constructor
    · intro h
      have h1 : 1 - alpha < 1 / Real.sqrt 2 := lt_of_sq_lt_sq_of_nonneg hinv_pos.le h
      linarith
    · intro h
      have hnonneg : 0 ≤ 1 - alpha := by linarith [halpha.2]
      have hlt : 1 - alpha < 1 / Real.sqrt 2 := by linarith
      nlinarith
  constructor
  · rintro ⟨⟨_, _, _, ha01, _⟩, _⟩
    rw [cosineCoeff_quadDoubleCosine_zero, cosineCoeff_quadDoubleCosine_one] at ha01
    exact ⟨hiff_quad.mp ha01, halpha.2⟩
  · rintro ⟨hlt, hle⟩
    have ha01 : alpha ^ 2 + 1 / 2 < 2 * alpha := hiff_quad.mpr hlt
    refine ⟨⟨isCosinePoly_quadDoubleCosine alpha, fun k hk ↦ ?_, ?_, ?_,
      fun φ ↦ sq_nonneg _⟩, hasDoubleCosineRoot_quadDoubleCosine halpha⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · rw [cosineCoeff_quadDoubleCosine_zero]; positivity
      · rw [cosineCoeff_quadDoubleCosine_one]; nlinarith [sq_nonneg alpha]
      · rw [cosineCoeff_quadDoubleCosine_two]; norm_num
    · rw [cosineCoeff_quadDoubleCosine_zero]; positivity
    · rw [cosineCoeff_quadDoubleCosine_zero, cosineCoeff_quadDoubleCosine_one]
      exact ha01

/-- Explicit boundary witness: `quadDoubleCosine 1` belongs to `cosinePolyZeroSet 2`, refuting
the strict upper bound `α < 1`. -/
theorem quadDoubleCosine_one_mem_cosinePolyZeroSet :
    quadDoubleCosine 1 ∈ cosinePolyZeroSet 2 := by
  rw [quadDoubleCosine_def]
  exact mem_cosinePolyZeroSet_two_cos_add_one_sq

/-- Every admissible cosine polynomial of degree at most `2` has strictly positive second cosine
coefficient. -/
theorem cosineCoeff_two_pos_of_mem_cosinePolySet_two {f : ℝ → ℝ} (hf : f ∈ cosinePolySet 2) :
    0 < cosineCoeff 2 f := by
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, hcoeff, _, ha01, hnonneg⟩
  have hge : 0 ≤ cosineCoeff 2 f := hcoeff 2 le_rfl
  refine lt_of_le_of_ne hge fun h0 ↦ ?_
  have hpi : f Real.pi = cosineCoeff 0 f - cosineCoeff 1 f + cosineCoeff 2 f := by
    rw [hpoly.eval_pi_eq_sum, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    ring
  linarith [hnonneg Real.pi, h0]

/-- Homogeneity reduction at degree `2`: every `f ∈ cosinePolyZeroSet 2` is a positive scalar
multiple of `quadDoubleCosine alpha` for some `α ∈ [-1, 1]`. -/
theorem exists_quadDoubleCosine_scale_of_mem_cosinePolyZeroSet {f : ℝ → ℝ}
    (hf : f ∈ cosinePolyZeroSet 2) :
    ∃ (c alpha : ℝ), 0 < c ∧ alpha ∈ Set.Icc (-1 : ℝ) 1 ∧
      f = fun φ ↦ c * quadDoubleCosine alpha φ := by
  rcases mem_cosinePolyZeroSet_iff.mp hf with ⟨hf_set, hroot⟩
  rcases hasDoubleCosineRoot_iff.mp hroot with ⟨x₀, hx₀, hmult⟩
  have hp0 : chebyshevPoly 2 f ≠ 0 := chebyshevPoly_ne_zero_of_mem_cosinePolySet hf_set
  have hdvd : (Polynomial.X - Polynomial.C x₀) ^ 2 ∣ chebyshevPoly 2 f :=
    (Polynomial.le_rootMultiplicity_iff hp0).mp hmult
  obtain ⟨q, hq⟩ := hdvd
  have hlin_ne : (Polynomial.X - Polynomial.C x₀ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero x₀
  have hsq_ne : (Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hlin_ne
  have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hq, h])
  have hdeg_sq : ((Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hq_deg : q.natDegree = 0 := by
    have hle : (chebyshevPoly 2 f).natDegree ≤ 2 := natDegree_chebyshevPoly_le 2 f
    rw [hq, Polynomial.natDegree_mul hsq_ne hq0, hdeg_sq] at hle
    omega
  let c : ℝ := q.coeff 0
  have hq_eq : q = Polynomial.C c := Polynomial.eq_C_of_natDegree_eq_zero hq_deg
  have hp1_pos : 0 < (chebyshevPoly 2 f).eval 1 :=
    eval_one_chebyshevPoly_pos_of_mem_cosinePolySet hf_set
  have hp1_eq : (chebyshevPoly 2 f).eval 1 = (1 - x₀) ^ 2 * c := by
    rw [hq, hq_eq]
    simp
  have hc_pos : 0 < c := pos_of_mul_pos_right (hp1_eq ▸ hp1_pos) (sq_nonneg _)
  have hf_poly : IsCosinePoly 2 f := (mem_cosinePolySet_iff.mp hf_set).1
  refine ⟨c, -x₀, hc_pos, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩, ?_⟩
  ext φ
  have hev := (hf_poly.eval_chebyshevPoly_cos φ).symm
  rw [hev, hq, hq_eq]
  simp [quadDoubleCosine_apply]
  ring

/-! ### Part 2: Exact Value of $V_2$ -/

/-- Closed-form expression for `vFunctional (quadDoubleCosine alpha)`. -/
theorem vFunctional_quadDoubleCosine (alpha : ℝ) :
    vFunctional (quadDoubleCosine alpha) =
      (1 / 2 + 2 * alpha) / (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 := by
  rw [vFunctional_def, quadDoubleCosine_apply, Real.cos_zero, cosineCoeff_quadDoubleCosine_zero,
    cosineCoeff_quadDoubleCosine_one]
  congr 1
  ring

/-- The degree-`2` extremal constant `VConst 2` equals the one-dimensional infimum of
`vFunctional (quadDoubleCosine alpha)` over `α ∈ (1 - 1 / √2, 1]`. -/
theorem VConst_two_eq_sInf_quadDoubleCosine :
    VConst 2 =
      sInf ((fun alpha ↦ vFunctional (quadDoubleCosine alpha)) ''
        Set.Ioc (1 - 1 / Real.sqrt 2) 1) := by
  rw [VConst_eq_sInf_cosinePolyZeroSet le_rfl]
  congr 1
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨c, alpha, hc, halpha, hfeq⟩ :=
      exists_quadDoubleCosine_scale_of_mem_cosinePolyZeroSet hf
    have hq_mem : quadDoubleCosine alpha ∈ cosinePolyZeroSet 2 := by
      have hinv := mem_cosinePolyZeroSet_smul (inv_pos.mpr hc) hf
      have heq : (fun φ ↦ c⁻¹ * f φ) = quadDoubleCosine alpha := by
        ext φ
        rw [hfeq, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rwa [heq] at hinv
    have hmem_Ioc : alpha ∈ Set.Ioc (1 - 1 / Real.sqrt 2) 1 :=
      (quadDoubleCosine_mem_cosinePolyZeroSet_iff halpha).mp hq_mem
    refine ⟨alpha, hmem_Ioc, ?_⟩
    rw [hfeq, vFunctional_smul hc]
  · rintro ⟨alpha, halpha, rfl⟩
    have hIcc : alpha ∈ Set.Icc (-1 : ℝ) 1 :=
      ⟨by linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two, halpha.1], halpha.2⟩
    exact ⟨quadDoubleCosine alpha,
      (quadDoubleCosine_mem_cosinePolyZeroSet_iff hIcc).mpr halpha, rfl⟩

/-- Algebraic quartic lower bound for `vFunctional (quadDoubleCosine alpha)` on
`(1 - 1 / √2, 1]`. -/
theorem vFunctional_quadDoubleCosine_ge {alpha : ℝ}
    (halpha : alpha ∈ Set.Ioc (1 - 1 / Real.sqrt 2) 1) :
    (5313907198 / 100000000 : ℝ) ≤ vFunctional (quadDoubleCosine alpha) := by
  have hIcc : alpha ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two, halpha.1], halpha.2⟩
  have hmem : quadDoubleCosine alpha ∈ cosinePolySet 2 :=
    (mem_cosinePolyZeroSet_iff.mp ((quadDoubleCosine_mem_cosinePolyZeroSet_iff hIcc).mpr halpha)).1
  have ha01 : alpha ^ 2 + 1 / 2 < 2 * alpha := by
    have h := (mem_cosinePolySet_iff.mp hmem).2.2.2.1
    rwa [cosineCoeff_quadDoubleCosine_zero, cosineCoeff_quadDoubleCosine_one] at h
  have ha0_pos : 0 < alpha ^ 2 + 1 / 2 := by positivity
  have ha1_pos : 0 < 2 * alpha := ha0_pos.trans ha01
  have hden_pos : 0 < (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0_pos.le ha01))
  rw [vFunctional_quadDoubleCosine, le_div_iff₀ hden_pos]
  let L : ℝ := 5313907198 / 100000000
  let s : ℝ := 7415574 / 10000000
  let d : ℝ := alpha - s
  have hden_eq : (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 =
      alpha ^ 2 + 2 * alpha + 1 / 2 - 2 * Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2)) := by
    have hprod : Real.sqrt (2 * alpha) * Real.sqrt (alpha ^ 2 + 1 / 2) =
        Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2)) :=
      (Real.sqrt_mul ha1_pos.le _).symm
    calc (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2
        = (Real.sqrt (2 * alpha)) ^ 2 + (Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 -
            2 * (Real.sqrt (2 * alpha) * Real.sqrt (alpha ^ 2 + 1 / 2)) := by ring
      _ = alpha ^ 2 + 2 * alpha + 1 / 2 - 2 * Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2)) := by
          rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0_pos.le, hprod]
          ring
  change L * (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 ≤ 1 / 2 + 2 * alpha
  rw [hden_eq]
  suffices hmain :
      L * (alpha ^ 2 + 2 * alpha + 1 / 2) - (2 * alpha + 1 / 2) ≤
        2 * L * Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2)) by
    linarith
  have hrhs_nonneg : 0 ≤ 2 * L * Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2)) := by positivity
  refine le_of_sq_le_sq_of_nonneg hrhs_nonneg ?_
  have hrhs_sq : (2 * L * Real.sqrt (2 * alpha * (alpha ^ 2 + 1 / 2))) ^ 2 =
      4 * L ^ 2 * (2 * alpha * (alpha ^ 2 + 1 / 2)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha1_pos.le ha0_pos.le)]
    ring
  rw [hrhs_sq]
  let c4 : ℝ := -L ^ 2
  let c3 : ℝ := -4 * L * (L * s - L - 1)
  let c2 : ℝ := -6 * L ^ 2 * s ^ 2 + 12 * L ^ 2 * s - 5 * L ^ 2 + 12 * L * s + 9 * L - 4
  let c1 : ℝ := -2 * (2 * L ^ 2 * s ^ 3 - 6 * L ^ 2 * s ^ 2 + 5 * L ^ 2 * s - L ^ 2 -
    6 * L * s ^ 2 - 9 * L * s - 2 * L + 4 * s + 1)
  let c0 : ℝ := -(4 * L ^ 2 * s ^ 4 - 16 * L ^ 2 * s ^ 3 + 20 * L ^ 2 * s ^ 2 -
    8 * L ^ 2 * s + L ^ 2 - 16 * L * s ^ 3 - 36 * L * s ^ 2 - 16 * L * s - 2 * L +
    16 * s ^ 2 + 8 * s + 1) / 4
  have hQ_eq :
      4 * L ^ 2 * (2 * alpha * (alpha ^ 2 + 1 / 2)) -
        (L * (alpha ^ 2 + 2 * alpha + 1 / 2) - (2 * alpha + 1 / 2)) ^ 2 =
      d ^ 2 * (c4 * d ^ 2 + c3 * d + 2639) + ((c2 - 2639) * d ^ 2 + c1 * d + c0) := by
    have ha_eq : alpha = s + d := by dsimp only [d]; ring
    rw [ha_eq]
    dsimp only [c4, c3, c2, c1, c0]
    ring
  have hd_lo : -(46 / 100 : ℝ) ≤ d := by
    have h29 : (29 / 100 : ℝ) < alpha := two_nine_hundredths_lt_one_sub_inv_sqrt_two.trans halpha.1
    dsimp only [d, s]
    linarith
  have hd_hi : d ≤ 26 / 100 := by
    have h1 : alpha ≤ 1 := halpha.2
    dsimp only [d, s]
    linarith
  have hbox : 0 ≤ (d + 46 / 100) * (26 / 100 - d) := mul_nonneg (by linarith) (by linarith)
  have hd2_le : d ^ 2 ≤ 1196 / 10000 - (20 / 100 : ℝ) * d := by nlinarith
  have hc4_neg : c4 < 0 := by dsimp only [c4, L]; norm_num
  have hlin_lo : 0 ≤ c4 * (1196 / 10000 - (20 / 100 : ℝ) * (-(46 / 100))) +
      c3 * (-(46 / 100)) + 2639 := by
    dsimp only [c4, c3, L, s]; norm_num
  have hslope : 0 ≤ c3 - (20 / 100 : ℝ) * c4 := by dsimp only [c4, c3, L, s]; norm_num
  have houter_nonneg : 0 ≤ c4 * d ^ 2 + c3 * d + 2639 := by
    have hstep1 : c4 * (1196 / 10000 - (20 / 100 : ℝ) * d) + c3 * d + 2639 ≤
        c4 * d ^ 2 + c3 * d + 2639 := by
      have hdiff : c4 * (d ^ 2 - (1196 / 10000 - (20 / 100 : ℝ) * d)) ≥ 0 :=
        mul_nonneg_of_nonpos_of_nonpos hc4_neg.le (by linarith)
      linarith
    have hstep2 : c4 * (1196 / 10000 - (20 / 100 : ℝ) * (-(46 / 100))) +
        c3 * (-(46 / 100)) + 2639 ≤
        c4 * (1196 / 10000 - (20 / 100 : ℝ) * d) + c3 * d + 2639 := by
      have hdiff : (c3 - (20 / 100 : ℝ) * c4) * (d - -(46 / 100)) ≥ 0 :=
        mul_nonneg hslope (by linarith)
      linarith
    exact hlin_lo.trans (hstep2.trans hstep1)
  have hc2_pos : 0 < c2 - 2639 := by dsimp only [c2, L, s]; norm_num
  have hdisc : c1 ^ 2 ≤ 4 * (c2 - 2639) * c0 := by dsimp only [c2, c1, c0, L, s]; norm_num
  have hinner_nonneg : 0 ≤ (c2 - 2639) * d ^ 2 + c1 * d + c0 :=
    quadratic_nonneg_of_disc_nonpos hc2_pos hdisc
  have hQ_nonneg : 0 ≤ d ^ 2 * (c4 * d ^ 2 + c3 * d + 2639) +
      ((c2 - 2639) * d ^ 2 + c1 * d + c0) :=
    add_nonneg (mul_nonneg (sq_nonneg d) houter_nonneg) hinner_nonneg
  rw [← hQ_eq] at hQ_nonneg
  exact sub_nonneg.mp hQ_nonneg

/-- Admissibility of the degree-`2` primal witness `α₀ = 7415574 / 10000000`. -/
theorem quadDoubleCosine_witness_mem_cosinePolyZeroSet :
    quadDoubleCosine (7415574 / 10000000) ∈ cosinePolyZeroSet 2 := by
  refine (quadDoubleCosine_mem_cosinePolyZeroSet_iff (by norm_num)).mpr ⟨?_, by norm_num⟩
  have hlt := one_sub_inv_sqrt_two_lt_three_tenths
  linarith

/-- Sharp rational upper bound on `vFunctional` at the degree-`2` witness `α₀ = 7415574 / 10^7`. -/
theorem vFunctional_quadDoubleCosine_witness_lt :
    vFunctional (quadDoubleCosine (7415574 / 10000000)) < (53139071987 / 1000000000 : ℝ) := by
  let a : ℝ := 7415574 / 10000000
  let U : ℝ := 53139071987 / 1000000000
  have ha0_pos : 0 < a ^ 2 + 1 / 2 := by dsimp only [a]; norm_num
  have ha01 : a ^ 2 + 1 / 2 < 2 * a := by dsimp only [a]; norm_num
  have ha1_pos : 0 < 2 * a := ha0_pos.trans ha01
  have hden_pos : 0 < (Real.sqrt (2 * a) - Real.sqrt (a ^ 2 + 1 / 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0_pos.le ha01))
  change vFunctional (quadDoubleCosine a) < U
  rw [vFunctional_quadDoubleCosine, div_lt_iff₀ hden_pos]
  have hden_eq : (Real.sqrt (2 * a) - Real.sqrt (a ^ 2 + 1 / 2)) ^ 2 =
      a ^ 2 + 2 * a + 1 / 2 - 2 * Real.sqrt (2 * a * (a ^ 2 + 1 / 2)) := by
    have hprod : Real.sqrt (2 * a) * Real.sqrt (a ^ 2 + 1 / 2) =
        Real.sqrt (2 * a * (a ^ 2 + 1 / 2)) :=
      (Real.sqrt_mul ha1_pos.le _).symm
    calc (Real.sqrt (2 * a) - Real.sqrt (a ^ 2 + 1 / 2)) ^ 2
        = (Real.sqrt (2 * a)) ^ 2 + (Real.sqrt (a ^ 2 + 1 / 2)) ^ 2 -
            2 * (Real.sqrt (2 * a) * Real.sqrt (a ^ 2 + 1 / 2)) := by ring
      _ = a ^ 2 + 2 * a + 1 / 2 - 2 * Real.sqrt (2 * a * (a ^ 2 + 1 / 2)) := by
          rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0_pos.le, hprod]
          ring
  rw [hden_eq]
  suffices hmain :
      2 * U * Real.sqrt (2 * a * (a ^ 2 + 1 / 2)) <
        U * (a ^ 2 + 2 * a + 1 / 2) - (2 * a + 1 / 2) by
    linarith
  have hrhs_pos : 0 < U * (a ^ 2 + 2 * a + 1 / 2) - (2 * a + 1 / 2) := by
    dsimp only [U, a]; norm_num
  refine lt_of_sq_lt_sq_of_nonneg hrhs_pos.le ?_
  have hlhs_sq : (2 * U * Real.sqrt (2 * a * (a ^ 2 + 1 / 2))) ^ 2 =
      4 * U ^ 2 * (2 * a * (a ^ 2 + 1 / 2)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha1_pos.le ha0_pos.le)]
    ring
  rw [hlhs_sq]
  dsimp only [U, a]
  norm_num

/-- Sharp rational enclosure for the exact degree-`2` extremal constant `VConst 2`. -/
theorem VConst_two_bounds :
    (5313907198 / 100000000 : ℝ) ≤ VConst 2 ∧ VConst 2 < (53139071987 / 1000000000 : ℝ) := by
  constructor
  · rw [VConst_two_eq_sInf_quadDoubleCosine]
    have hne : ((fun alpha ↦ vFunctional (quadDoubleCosine alpha)) ''
        Set.Ioc (1 - 1 / Real.sqrt 2) 1).Nonempty :=
      ⟨vFunctional (quadDoubleCosine 1), 1,
        ⟨by linarith [one_sub_inv_sqrt_two_lt_three_tenths], le_rfl⟩, rfl⟩
    refine le_csInf hne ?_
    rintro y ⟨alpha, halpha, rfl⟩
    exact vFunctional_quadDoubleCosine_ge halpha
  · exact (VConst_le_of_mem_cosinePolySet
      (mem_cosinePolyZeroSet_iff.mp quadDoubleCosine_witness_mem_cosinePolyZeroSet).1).trans_lt
      vFunctional_quadDoubleCosine_witness_lt

/-- Explicit strict inequality showing `VConst 2 < 53.1390720`. -/
theorem VConst_two_lt_paper : VConst 2 < (531390720 / 10000000 : ℝ) :=
  VConst_two_bounds.2.trans (by norm_num)

/-! ### Part 3: Degree-3 Double-Root Cosine Polynomials -/

/-- The normalized degree-`3` double-root cosine polynomial
`φ ↦ 4 * (cos φ + α)^2 * (cos φ + β)`, scaled to have leading cosine coefficient `1`. -/
noncomputable def cubicDoubleCosine (alpha beta : ℝ) (φ : ℝ) : ℝ :=
  4 * (Real.cos φ + alpha) ^ 2 * (Real.cos φ + beta)

theorem cubicDoubleCosine_def (alpha beta : ℝ) :
    cubicDoubleCosine alpha beta = fun φ ↦ 4 * (Real.cos φ + alpha) ^ 2 * (Real.cos φ + beta) := by
  rfl

@[simp, grind =]
theorem cubicDoubleCosine_apply (alpha beta φ : ℝ) :
    cubicDoubleCosine alpha beta φ = 4 * (Real.cos φ + alpha) ^ 2 * (Real.cos φ + beta) := by
  rfl

/-- Explicit Fourier cosine expansion of `cubicDoubleCosine alpha beta`. -/
theorem cubicDoubleCosine_eq_trigCosinePoly (alpha beta : ℝ) :
    cubicDoubleCosine alpha beta =
      trigCosinePoly 3 ![4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta,
        4 * alpha ^ 2 + 8 * alpha * beta + 3, 2 * beta + 4 * alpha, 1] := by
  ext φ
  rw [cubicDoubleCosine_apply, trigCosinePoly_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul,
    Nat.cast_ofNat]
  rw [Real.cos_two_mul, Real.cos_three_mul]
  ring

/-- `cubicDoubleCosine alpha beta` is a cosine polynomial of degree at most `3`. -/
theorem isCosinePoly_cubicDoubleCosine (alpha beta : ℝ) :
    IsCosinePoly 3 (cubicDoubleCosine alpha beta) := by
  rw [cubicDoubleCosine_eq_trigCosinePoly]
  exact isCosinePoly_trigCosinePoly 3 _

/-- Zeroth Fourier cosine coefficient of `cubicDoubleCosine alpha beta`. -/
@[simp]
theorem cosineCoeff_cubicDoubleCosine_zero (alpha beta : ℝ) :
    cosineCoeff 0 (cubicDoubleCosine alpha beta) =
      4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta := by
  rw [cubicDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 0 < 4)]
  rfl

/-- First Fourier cosine coefficient of `cubicDoubleCosine alpha beta`. -/
@[simp]
theorem cosineCoeff_cubicDoubleCosine_one (alpha beta : ℝ) :
    cosineCoeff 1 (cubicDoubleCosine alpha beta) = 4 * alpha ^ 2 + 8 * alpha * beta + 3 := by
  rw [cubicDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 1 < 4)]
  rfl

/-- Second Fourier cosine coefficient of `cubicDoubleCosine alpha beta`. -/
@[simp]
theorem cosineCoeff_cubicDoubleCosine_two (alpha beta : ℝ) :
    cosineCoeff 2 (cubicDoubleCosine alpha beta) = 2 * beta + 4 * alpha := by
  rw [cubicDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 2 < 4)]
  rfl

/-- Third Fourier cosine coefficient of `cubicDoubleCosine alpha beta`. -/
@[simp]
theorem cosineCoeff_cubicDoubleCosine_three (alpha beta : ℝ) :
    cosineCoeff 3 (cubicDoubleCosine alpha beta) = 1 := by
  rw [cubicDoubleCosine_eq_trigCosinePoly, cosineCoeff_trigCosinePoly_lt (by omega : 3 < 4)]
  rfl

/-- The Chebyshev algebraic polynomial of `cubicDoubleCosine alpha beta` is
`4 * (X + α)^2 * (X + β)`. -/
theorem chebyshevPoly_cubicDoubleCosine (alpha beta : ℝ) :
    chebyshevPoly 3 (cubicDoubleCosine alpha beta) =
      Polynomial.C 4 * (Polynomial.X + Polynomial.C alpha) ^ 2 *
        (Polynomial.X + Polynomial.C beta) := by
  symm
  refine (isCosinePoly_cubicDoubleCosine alpha beta).eq_chebyshevPoly_of_eval_cos fun φ ↦ ?_
  simp

/-- For every `α ∈ [-1, 1]` and `β : ℝ`, `cubicDoubleCosine alpha beta` has a double cosine root
in `[-1, 1]`. -/
theorem hasDoubleCosineRoot_cubicDoubleCosine {alpha : ℝ} (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1)
    (beta : ℝ) :
    HasDoubleCosineRoot 3 (cubicDoubleCosine alpha beta) := by
  rw [hasDoubleCosineRoot_iff, chebyshevPoly_cubicDoubleCosine]
  have hp0 : (Polynomial.C 4 * (Polynomial.X + Polynomial.C alpha) ^ 2 *
      (Polynomial.X + Polynomial.C beta) : ℝ[X]) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Polynomial.X_add_C_ne_zero _)))
      (Polynomial.X_add_C_ne_zero _)
  refine ⟨-alpha, ⟨by linarith [halpha.2], by linarith [halpha.1]⟩,
    (Polynomial.le_rootMultiplicity_iff hp0).mpr ?_⟩
  rw [map_neg, sub_neg_eq_add]
  refine ⟨Polynomial.C 4 * (Polynomial.X + Polynomial.C beta), ?_⟩
  ring

private lemma quad_factor_nonpos_iff {alpha : ℝ} (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1) :
    4 * alpha ^ 2 - 8 * alpha + 2 ≤ 0 ↔ 1 - 1 / Real.sqrt 2 ≤ alpha := by
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
  have hsq : (1 - alpha) ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 ↔ 4 * alpha ^ 2 - 8 * alpha + 2 ≤ 0 := by
    rw [inv_sqrt_two_sq]
    constructor <;> intro h <;> linarith
  rw [← hsq]
  constructor
  · intro h
    have h1 : 1 - alpha ≤ 1 / Real.sqrt 2 := le_of_sq_le_sq_of_nonneg hinv_pos.le h
    linarith
  · intro h
    have hnonneg : 0 ≤ 1 - alpha := by linarith [halpha.2]
    have hle : 1 - alpha ≤ 1 / Real.sqrt 2 := by linarith
    nlinarith

/-- Exact admissibility characterization for `cubicDoubleCosine alpha beta` with `α ∈ [-1, 1]`
and `β ≥ 1`. -/
theorem cubicDoubleCosine_mem_cosinePolyZeroSet_iff {alpha beta : ℝ}
    (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1) (hbeta : 1 ≤ beta) :
    cubicDoubleCosine alpha beta ∈ cosinePolyZeroSet 3 ↔
      1 - 1 / Real.sqrt 2 ≤ alpha ∨
        (-1 / 4 < alpha ∧ alpha < 1 - 1 / Real.sqrt 2 ∧
          beta < 1 + (4 * alpha + 1) / (4 * alpha ^ 2 - 8 * alpha + 2)) := by
  rw [mem_cosinePolyZeroSet_iff, mem_cosinePolySet_iff]
  have hdiff_id : (4 * alpha ^ 2 + 8 * alpha * beta + 3) -
      (4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta) =
      (4 * alpha ^ 2 - 4 * alpha + 3) - beta * (4 * alpha ^ 2 - 8 * alpha + 2) := by ring
  have hquad_pos : 0 < 4 * alpha ^ 2 - 4 * alpha + 3 := by nlinarith [sq_nonneg (2 * alpha - 1)]
  constructor
  · rintro ⟨⟨_, _, _, ha01, _⟩, _⟩
    rw [cosineCoeff_cubicDoubleCosine_zero, cosineCoeff_cubicDoubleCosine_one] at ha01
    by_cases hge : 1 - 1 / Real.sqrt 2 ≤ alpha
    · exact Or.inl hge
    · right
      have hlt : alpha < 1 - 1 / Real.sqrt 2 := lt_of_not_ge hge
      have hdenom_pos : 0 < 4 * alpha ^ 2 - 8 * alpha + 2 :=
        lt_of_not_ge (mt (quad_factor_nonpos_iff halpha).mp hge)
      have hmul_lt : beta * (4 * alpha ^ 2 - 8 * alpha + 2) < 4 * alpha ^ 2 - 4 * alpha + 3 := by
        linarith
      have hbeta_lt : beta < 1 + (4 * alpha + 1) / (4 * alpha ^ 2 - 8 * alpha + 2) := by
        have hfrac : 1 + (4 * alpha + 1) / (4 * alpha ^ 2 - 8 * alpha + 2) =
            (4 * alpha ^ 2 - 4 * alpha + 3) / (4 * alpha ^ 2 - 8 * alpha + 2) := by
          rw [one_add_div hdenom_pos.ne']
          congr 1
          ring
        rw [hfrac, lt_div_iff₀ hdenom_pos]
        exact hmul_lt
      have h4a_pos : 0 < 4 * alpha + 1 := by
        have h1 : 1 * (4 * alpha ^ 2 - 8 * alpha + 2) < 4 * alpha ^ 2 - 4 * alpha + 3 := by
          nlinarith
        linarith
      exact ⟨by linarith, hlt, hbeta_lt⟩
  · intro hcond
    have hgt_neg_quarter : -1 / 4 < alpha := by
      rcases hcond with hge | ⟨hgt, _, _⟩
      · linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two]
      · exact hgt
    have ha01 : 4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta <
        4 * alpha ^ 2 + 8 * alpha * beta + 3 := by
      rcases hcond with hge | ⟨_, hlt, hbeta_lt⟩
      · have hnp : 4 * alpha ^ 2 - 8 * alpha + 2 ≤ 0 := (quad_factor_nonpos_iff halpha).mpr hge
        have hbmul : beta * (4 * alpha ^ 2 - 8 * alpha + 2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) hnp
        linarith
      · have hdenom_pos : 0 < 4 * alpha ^ 2 - 8 * alpha + 2 :=
          lt_of_not_ge (mt (quad_factor_nonpos_iff halpha).mp (not_le.mpr hlt))
        have hfrac : 1 + (4 * alpha + 1) / (4 * alpha ^ 2 - 8 * alpha + 2) =
            (4 * alpha ^ 2 - 4 * alpha + 3) / (4 * alpha ^ 2 - 8 * alpha + 2) := by
          rw [one_add_div hdenom_pos.ne']
          congr 1
          ring
        rw [hfrac, lt_div_iff₀ hdenom_pos] at hbeta_lt
        linarith
    have ha0_pos : 0 < 4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta := by
      nlinarith [sq_nonneg alpha]
    have ha2_nonneg : 0 ≤ 2 * beta + 4 * alpha := by linarith
    refine ⟨⟨isCosinePoly_cubicDoubleCosine alpha beta, fun k hk ↦ ?_, ?_, ?_, fun φ ↦ ?_⟩,
      hasDoubleCosineRoot_cubicDoubleCosine halpha beta⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl | rfl
      · rw [cosineCoeff_cubicDoubleCosine_zero]; exact ha0_pos.le
      · rw [cosineCoeff_cubicDoubleCosine_one]; linarith
      · rw [cosineCoeff_cubicDoubleCosine_two]; exact ha2_nonneg
      · rw [cosineCoeff_cubicDoubleCosine_three]; norm_num
    · rw [cosineCoeff_cubicDoubleCosine_zero]; exact ha0_pos
    · rw [cosineCoeff_cubicDoubleCosine_zero, cosineCoeff_cubicDoubleCosine_one]; exact ha01
    · rw [cubicDoubleCosine_apply]
      exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
        (by linarith [Real.neg_one_le_cos φ])

private lemma coeff_three_chebyshevPoly_three (f : ℝ → ℝ) :
    (chebyshevPoly 3 f).coeff 3 = 4 * cosineCoeff 3 f := by
  rw [chebyshevPoly_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hT0 : Polynomial.Chebyshev.T ℝ 0 = 1 := Polynomial.Chebyshev.T_zero ℝ
  have hT1 : Polynomial.Chebyshev.T ℝ 1 = Polynomial.X := Polynomial.Chebyshev.T_one ℝ
  have hT2 : Polynomial.Chebyshev.T ℝ 2 = 2 * Polynomial.X ^ 2 - 1 := Polynomial.Chebyshev.T_two ℝ
  have hT3 : Polynomial.Chebyshev.T ℝ 3 = 4 * Polynomial.X ^ 3 - 3 * Polynomial.X := by
    have h := Polynomial.Chebyshev.T_add_two ℝ 1
    rw [show (1 : ℤ) + 2 = 3 by norm_num, show (1 : ℤ) + 1 = 2 by norm_num, hT2, hT1] at h
    rw [h]
    ring
  rw [show ((0 : ℕ) : ℤ) = 0 by rfl, show ((1 : ℕ) : ℤ) = 1 by rfl,
    show ((2 : ℕ) : ℤ) = 2 by rfl, show ((3 : ℕ) : ℤ) = 3 by rfl, hT0, hT1, hT2, hT3]
  have hp :
      Polynomial.C (cosineCoeff 0 f) * 1 + Polynomial.C (cosineCoeff 1 f) * Polynomial.X +
        Polynomial.C (cosineCoeff 2 f) * (2 * Polynomial.X ^ 2 - 1) +
        Polynomial.C (cosineCoeff 3 f) * (4 * Polynomial.X ^ 3 - 3 * Polynomial.X) =
      Polynomial.C (4 * cosineCoeff 3 f) * Polynomial.X ^ 3 +
        Polynomial.C (2 * cosineCoeff 2 f) * Polynomial.X ^ 2 +
        Polynomial.C (cosineCoeff 1 f - 3 * cosineCoeff 3 f) * Polynomial.X +
        Polynomial.C (cosineCoeff 0 f - cosineCoeff 2 f) := by
    simp only [map_sub, map_mul, map_ofNat]
    ring
  rw [hp]
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_C_mul_X,
    Polynomial.coeff_C]
  norm_num

/-- Complete double-root factorization at degree `3`: every `f ∈ cosinePolyZeroSet 3` either
already lies in `cosinePolyZeroSet 2` (when `cosineCoeff 3 f = 0`) or is a positive scalar
multiple of `cubicDoubleCosine alpha beta` with `α ∈ [-1, 1]` and `β ≥ 1`. -/
theorem mem_cosinePolyZeroSet_two_or_exists_cubicDoubleCosine_scale {f : ℝ → ℝ}
    (hf : f ∈ cosinePolyZeroSet 3) :
    f ∈ cosinePolyZeroSet 2 ∨
      ∃ (c alpha beta : ℝ), 0 < c ∧ alpha ∈ Set.Icc (-1 : ℝ) 1 ∧ 1 ≤ beta ∧
        f = fun φ ↦ c * cubicDoubleCosine alpha beta φ := by
  rcases mem_cosinePolyZeroSet_iff.mp hf with ⟨hf_set, hroot⟩
  rcases mem_cosinePolySet_iff.mp hf_set with ⟨hf_poly, hcoeff, ha0, ha01, hf_nonneg⟩
  rcases hasDoubleCosineRoot_iff.mp hroot with ⟨x₀, hx₀, hmult⟩
  have hp0 : chebyshevPoly 3 f ≠ 0 := chebyshevPoly_ne_zero_of_mem_cosinePolySet hf_set
  have hdvd : (Polynomial.X - Polynomial.C x₀) ^ 2 ∣ chebyshevPoly 3 f :=
    (Polynomial.le_rootMultiplicity_iff hp0).mp hmult
  obtain ⟨q, hq⟩ := hdvd
  have hlin_ne : (Polynomial.X - Polynomial.C x₀ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero x₀
  have hsq_ne : (Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 hlin_ne
  have hq0 : q ≠ 0 := fun h ↦ hp0 (by simp [hq, h])
  have hdeg_sq : ((Polynomial.X - Polynomial.C x₀ : ℝ[X]) ^ 2).natDegree = 2 := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  have hq_deg : q.natDegree ≤ 1 := by
    have hle : (chebyshevPoly 3 f).natDegree ≤ 3 := natDegree_chebyshevPoly_le 3 f
    rw [hq, Polynomial.natDegree_mul hsq_ne hq0, hdeg_sq] at hle
    omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hq_deg with hq_deg0 | hq_deg1
  · left
    have hdeg2 : (chebyshevPoly 3 f).natDegree ≤ 2 := by
      rw [hq, Polynomial.natDegree_mul hsq_ne hq0, hdeg_sq, hq_deg0]
    have hf_poly2 : IsCosinePoly 2 f := by
      have h := isCosinePoly_eval_cos_of_natDegree_le hdeg2
      have hfeq : (fun φ ↦ (chebyshevPoly 3 f).eval (Real.cos φ)) = f :=
        funext hf_poly.eval_chebyshevPoly_cos
      rwa [hfeq] at h
    have hf_set2 : f ∈ cosinePolySet 2 :=
      mem_cosinePolySet_iff.mpr ⟨hf_poly2, fun k hk ↦ hcoeff k (by omega), ha0, ha01, hf_nonneg⟩
    exact mem_cosinePolyZeroSet_iff.mpr
      ⟨hf_set2, (HasDoubleCosineRoot.congr_deg hf_poly2 hf_poly).mpr hroot⟩
  · right
    let b : ℝ := q.coeff 1
    let d : ℝ := q.coeff 0
    have hb_ne : b ≠ 0 := by
      have hlc : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hq0
      rwa [Polynomial.leadingCoeff, hq_deg1] at hlc
    have hq_eq : q = Polynomial.C b * (Polynomial.X - Polynomial.C (-d / b)) := by
      have hq_lin : q = Polynomial.C b * Polynomial.X + Polynomial.C d :=
        Polynomial.eq_X_add_C_of_natDegree_le_one hq_deg
      rw [hq_lin]
      ext n
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_sub,
        Polynomial.coeff_C, Polynomial.coeff_X]
      split_ifs <;> field_simp [hb_ne] <;> ring
    let x₁ : ℝ := -d / b
    have hp_eq : chebyshevPoly 3 f =
        Polynomial.C b * ((Polynomial.X - Polynomial.C x₀) ^ 2 *
          (Polynomial.X - Polynomial.C x₁)) := by
      rw [hq, hq_eq]
      ring
    have hb_eq : b = 4 * cosineCoeff 3 f := by
      have hc3 := coeff_three_chebyshevPoly_three f
      rw [hp_eq] at hc3
      have hmonic : ((Polynomial.X - Polynomial.C x₀) ^ 2 *
          (Polynomial.X - Polynomial.C x₁) : ℝ[X]).coeff 3 = 1 := by
        have h1 : ((Polynomial.X - Polynomial.C x₀) ^ 2 *
            (Polynomial.X - Polynomial.C x₁) : ℝ[X]) =
            Polynomial.X ^ 3 - Polynomial.C (2 * x₀ + x₁) * Polynomial.X ^ 2 +
            Polynomial.C (x₀ ^ 2 + 2 * x₀ * x₁) * Polynomial.X -
            Polynomial.C (x₀ ^ 2 * x₁) := by
          simp only [map_add, map_mul, map_pow, map_ofNat]
          ring
        rw [h1]
        simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
        norm_num
      rw [Polynomial.coeff_C_mul, hmonic, mul_one] at hc3
      exact hc3
    have hb_pos : 0 < b := lt_of_le_of_ne (by linarith [hcoeff 3 le_rfl]) hb_ne.symm
    have hp1_pos : 0 < (chebyshevPoly 3 f).eval 1 :=
      eval_one_chebyshevPoly_pos_of_mem_cosinePolySet hf_set
    have hp1_eq : (chebyshevPoly 3 f).eval 1 = b * ((1 - x₀) ^ 2 * (1 - x₁)) := by
      rw [hp_eq]
      simp
    have hx₁_lt_one : x₁ < 1 := by
      have hpos : 0 < (1 - x₀) ^ 2 * (1 - x₁) := pos_of_mul_pos_right (hp1_eq ▸ hp1_pos) hb_pos.le
      have h1_sub : 0 < 1 - x₁ := pos_of_mul_pos_right hpos (sq_nonneg _)
      linarith
    have hx₁_le_neg_one : x₁ ≤ -1 := by
      by_contra hgt
      have hx₁_Ioo : x₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨lt_of_not_ge hgt, hx₁_lt_one⟩
      have hp_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (chebyshevPoly 3 f).eval y := fun y hy ↦ by
        rw [hf_poly.eval_chebyshevPoly_of_mem_Icc hy]
        exact hf_nonneg (Real.arccos y)
      have hp_root : (chebyshevPoly 3 f).eval x₁ = 0 := by
        rw [hp_eq]
        simp
      have heven := (even_and_two_le_rootMultiplicity_of_nonneg_on_Icc hp0 hp_nonneg hx₁_Ioo
        hp_root).1
      have hCb0 : (Polynomial.C b : ℝ[X]) ≠ 0 := Polynomial.C_ne_zero.mpr hb_pos.ne'
      have hlin₁ : (Polynomial.X - Polynomial.C x₁ : ℝ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero x₁
      have hmult_x₁ : (chebyshevPoly 3 f).rootMultiplicity x₁ =
          ((Polynomial.X - Polynomial.C x₀) ^ 2).rootMultiplicity x₁ + 1 := by
        rw [hp_eq, Polynomial.rootMultiplicity_mul (mul_ne_zero hCb0 (mul_ne_zero hsq_ne hlin₁)),
          Polynomial.rootMultiplicity_C, zero_add,
          Polynomial.rootMultiplicity_mul (mul_ne_zero hsq_ne hlin₁),
          Polynomial.rootMultiplicity_X_sub_C]
        simp
      have hsq_even : Even (((Polynomial.X - Polynomial.C x₀) ^ 2).rootMultiplicity x₁) := by
        rw [show (Polynomial.X - Polynomial.C x₀) ^ 2 =
            (Polynomial.X - Polynomial.C x₀) * (Polynomial.X - Polynomial.C x₀) by ring,
          Polynomial.rootMultiplicity_mul (mul_ne_zero hlin_ne hlin_ne)]
        exact ⟨_, rfl⟩
      rw [hmult_x₁] at heven
      obtain ⟨r, hr⟩ := hsq_even
      obtain ⟨s, hs⟩ := heven
      omega
    refine ⟨b / 4, -x₀, -x₁, by linarith, ⟨by linarith [hx₀.2], by linarith [hx₀.1]⟩,
      by linarith, ?_⟩
    ext φ
    have hev := (hf_poly.eval_chebyshevPoly_cos φ).symm
    rw [hev, hp_eq]
    simp [cubicDoubleCosine_apply]
    ring

/-- Every `f ∈ cosinePolyZeroSet 3` with nonzero third cosine coefficient is a positive scalar
multiple of `cubicDoubleCosine alpha beta` with `α ∈ [-1, 1]` and `β ≥ 1`. -/
theorem exists_cubicDoubleCosine_scale_of_mem_cosinePolyZeroSet_of_cosineCoeff_three_ne_zero
    {f : ℝ → ℝ} (hf : f ∈ cosinePolyZeroSet 3) (ha3 : cosineCoeff 3 f ≠ 0) :
    ∃ (c alpha beta : ℝ), 0 < c ∧ alpha ∈ Set.Icc (-1 : ℝ) 1 ∧ 1 ≤ beta ∧
      f = fun φ ↦ c * cubicDoubleCosine alpha beta φ := by
  rcases mem_cosinePolyZeroSet_two_or_exists_cubicDoubleCosine_scale hf with hf2 | hex
  · have hf2_set : f ∈ cosinePolySet 2 := (mem_cosinePolyZeroSet_iff.mp hf2).1
    have hpoly2 : IsCosinePoly 2 f := (mem_cosinePolySet_iff.mp hf2_set).1
    exact (ha3 (hpoly2.cosineCoeff_eq_zero_of_gt (by omega : 2 < 3))).elim
  · exact hex

/-! ### Part 4: Reduction of $\beta$ to $1$ -/

/-- Closed-form expression for `vFunctional (cubicDoubleCosine alpha beta)`. -/
theorem vFunctional_cubicDoubleCosine (alpha beta : ℝ) :
    vFunctional (cubicDoubleCosine alpha beta) =
      (4 * alpha ^ 2 + 8 * alpha * beta + 4 * alpha + 2 * beta + 4) /
        (Real.sqrt (4 * alpha ^ 2 + 8 * alpha * beta + 3) -
          Real.sqrt (4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta)) ^ 2 := by
  rw [vFunctional_def, cubicDoubleCosine_apply, Real.cos_zero,
    cosineCoeff_cubicDoubleCosine_zero, cosineCoeff_cubicDoubleCosine_one]
  congr 1
  ring

/-- Closed-form expression for `vFunctional (cubicDoubleCosine alpha 1)`. -/
theorem vFunctional_cubicDoubleCosine_one (alpha : ℝ) :
    vFunctional (cubicDoubleCosine alpha 1) =
      (4 * alpha ^ 2 + 12 * alpha + 6) /
        (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
          Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 := by
  rw [vFunctional_cubicDoubleCosine]
  congr 1 <;> ring_nf

/-- Exact value of `vFunctional (cubicDoubleCosine 1 1) = 22 + 44 √6 / 5`. -/
theorem vFunctional_cubicDoubleCosine_one_one :
    vFunctional (cubicDoubleCosine 1 1) = 22 + 44 * Real.sqrt 6 / 5 := by
  rw [vFunctional_cubicDoubleCosine_one]
  have hnum : (4 * (1 : ℝ) ^ 2 + 12 * 1 + 6) = 22 := by norm_num
  have ha1 : (4 * (1 : ℝ) ^ 2 + 8 * 1 + 3) = 15 := by norm_num
  have ha0 : (4 * (1 : ℝ) ^ 2 + 4 * 1 + 2) = 10 := by norm_num
  rw [hnum, ha1, ha0]
  have h15_10 : Real.sqrt 15 * Real.sqrt 10 = 5 * Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 15)]
    have h150 : (15 : ℝ) * 10 = 5 ^ 2 * 6 := by norm_num
    rw [h150, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hden : (Real.sqrt 15 - Real.sqrt 10) ^ 2 = 25 - 10 * Real.sqrt 6 := by
    calc (Real.sqrt 15 - Real.sqrt 10) ^ 2
        = (Real.sqrt 15) ^ 2 + (Real.sqrt 10) ^ 2 - 2 * (Real.sqrt 15 * Real.sqrt 10) := by ring
      _ = 15 + 10 - 2 * (5 * Real.sqrt 6) := by
          rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num), h15_10]
      _ = 25 - 10 * Real.sqrt 6 := by ring
  have hden_ne : (25 : ℝ) - 10 * Real.sqrt 6 ≠ 0 := by
    intro h
    have hsq : (25 : ℝ) ^ 2 = (10 * Real.sqrt 6) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  rw [hden, div_eq_iff hden_ne]
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Explicit rounding discrepancy at `α = 1`: `43.5555097 < 22 + 44 √6 / 5`. -/
theorem paper_cubic_max_lt_exact :
    (435555097 / 10000000 : ℝ) < vFunctional (cubicDoubleCosine 1 1) := by
  rw [vFunctional_cubicDoubleCosine_one_one]
  have hsq : ((435555097 / 10000000 : ℝ) - 22) ^ 2 < (44 * Real.sqrt 6 / 5) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hrhs_pos : 0 ≤ (44 * Real.sqrt 6 / 5 : ℝ) := by positivity
  have hlt := lt_of_sq_lt_sq_of_nonneg hrhs_pos hsq
  linarith

/-- Sharp upper bound on `vFunctional (cubicDoubleCosine alpha 1)` for
`α ∈ [1 - 1 / √2, 1]`: it is maximized at `α = 1` with value `22 + 44 √6 / 5`. -/
theorem vFunctional_cubicDoubleCosine_one_le_of_ge {alpha : ℝ}
    (halpha : alpha ∈ Set.Icc (1 - 1 / Real.sqrt 2) 1) :
    vFunctional (cubicDoubleCosine alpha 1) ≤ 22 + 44 * Real.sqrt 6 / 5 := by
  have ha_29 : (29 / 100 : ℝ) < alpha :=
    two_nine_hundredths_lt_one_sub_inv_sqrt_two.trans_le halpha.1
  have ha0_pos : 0 < 4 * alpha ^ 2 + 4 * alpha + 2 := by positivity
  have ha01 : 4 * alpha ^ 2 + 4 * alpha + 2 < 4 * alpha ^ 2 + 8 * alpha + 3 := by linarith
  have ha1_pos : 0 < 4 * alpha ^ 2 + 8 * alpha + 3 := ha0_pos.trans ha01
  have hden_pos : 0 < (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0_pos.le ha01))
  rw [vFunctional_cubicDoubleCosine_one, div_le_iff₀ hden_pos]
  let M : ℝ := 22 + 44 * Real.sqrt 6 / 5
  have hden_eq : (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 =
      8 * alpha ^ 2 + 12 * alpha + 5 -
        2 * Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
    have hprod : Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) *
        Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2) =
        Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) :=
      (Real.sqrt_mul ha1_pos.le _).symm
    calc (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
            Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2
        = (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3)) ^ 2 +
            (Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 -
            2 * (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) *
              Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) := by ring
      _ = 8 * alpha ^ 2 + 12 * alpha + 5 -
            2 * Real.sqrt
              ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
          rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0_pos.le, hprod]
          ring
  change 4 * alpha ^ 2 + 12 * alpha + 6 ≤
    M * (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2
  rw [hden_eq]
  suffices hmain :
      2 * M * Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) ≤
        M * (8 * alpha ^ 2 + 12 * alpha + 5) - (4 * alpha ^ 2 + 12 * alpha + 6) by
    linarith
  have hsq6_lo : (244 / 100 : ℝ) < Real.sqrt 6 := by
    have h : (244 / 100 : ℝ) ^ 2 < (Real.sqrt 6) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_sq_lt_sq_of_nonneg (Real.sqrt_nonneg 6) h
  have hsq6_hi : Real.sqrt 6 < (245 / 100 : ℝ) := by
    have h : (Real.sqrt 6) ^ 2 < (245 / 100 : ℝ) ^ 2 := by
      rw [Real.sq_sqrt (by norm_num)]; norm_num
    exact lt_of_sq_lt_sq_of_nonneg (by norm_num) h
  have hrhs_nonneg :
      0 ≤ M * (8 * alpha ^ 2 + 12 * alpha + 5) - (4 * alpha ^ 2 + 12 * alpha + 6) := by
    have hM_lo : (43 : ℝ) < M := by dsimp only [M]; linarith
    nlinarith [sq_nonneg alpha, hM_lo]
  refine le_of_sq_le_sq_of_nonneg hrhs_nonneg ?_
  have hlhs_sq :
      (2 * M * Real.sqrt
        ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2))) ^ 2 =
      4 * M ^ 2 * ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha1_pos.le ha0_pos.le)]
    ring
  rw [hlhs_sq]
  let t : ℝ := 1 - alpha
  have ht_nonneg : 0 ≤ t := by dsimp only [t]; linarith [halpha.2]
  have ht_le : t ≤ 71 / 100 := by dsimp only [t]; linarith
  have hsq6 : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  let c3 : ℝ := -1392 - 2816 * Real.sqrt 6 / 5
  let c2 : ℝ := 11808 + 23936 * Real.sqrt 6 / 5
  let c1 : ℝ := -525744 / 25 - 42592 * Real.sqrt 6 / 5
  let c0 : ℝ := 51392 / 5 + 20768 * Real.sqrt 6 / 5
  have hpoly_eq :
      (M * (8 * alpha ^ 2 + 12 * alpha + 5) - (4 * alpha ^ 2 + 12 * alpha + 6)) ^ 2 -
        4 * M ^ 2 * ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) =
      t * (c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) := by
    have ha_eq : alpha = 1 - t := by dsimp only [t]; ring
    rw [ha_eq]
    dsimp only [M, c3, c2, c1, c0]
    linear_combination ((1936 / 25) * (4 * t - 5) ^ 2) * hsq6
  have hc3_ge : (-2772 : ℝ) ≤ c3 := by dsimp only [c3]; linarith
  have hc2_ge : (23488 : ℝ) ≤ c2 := by dsimp only [c2]; linarith
  have hc1_ge : (-41900 : ℝ) ≤ c1 := by dsimp only [c1]; linarith
  have hc0_ge : (20413 : ℝ) ≤ c0 := by dsimp only [c0]; linarith
  have hcub : (21519 : ℝ) * t ^ 2 ≤ c3 * t ^ 3 + c2 * t ^ 2 := by
    have hlin : (21519 : ℝ) ≤ c2 + c3 * t := by nlinarith [hc3_ge, hc2_ge]
    have hmul : (21519 : ℝ) * t ^ 2 ≤ (c2 + c3 * t) * t ^ 2 :=
      mul_le_mul_of_nonneg_right hlin (sq_nonneg t)
    linarith
  have hquad : 0 ≤ (21519 : ℝ) * t ^ 2 - 41900 * t + 20413 := by
    have h := quadratic_nonneg_of_disc_nonpos (A := (21519 : ℝ)) (B := (-41900 : ℝ))
      (C := (20413 : ℝ)) (x := t) (by norm_num) (by norm_num)
    linarith
  have hinner : 0 ≤ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
    nlinarith [hc1_ge, hc0_ge, hcub, hquad]
  have hprod_nonneg : 0 ≤ t * (c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) :=
    mul_nonneg ht_nonneg hinner
  rw [← hpoly_eq] at hprod_nonneg
  exact sub_nonneg.mp hprod_nonneg

/-- For any admissible `cubicDoubleCosine alpha beta ∈ cosinePolyZeroSet 3` with `α ∈ [-1, 1]`
and `β > 1`, replacing `β` by `1` preserves membership in `cosinePolyZeroSet 3` and strictly
reduces `vFunctional`. -/
theorem vFunctional_cubicDoubleCosine_one_lt_of_gt_one {alpha beta : ℝ}
    (halpha : alpha ∈ Set.Icc (-1 : ℝ) 1) (hbeta : 1 < beta)
    (hf : cubicDoubleCosine alpha beta ∈ cosinePolyZeroSet 3) :
    cubicDoubleCosine alpha 1 ∈ cosinePolyZeroSet 3 ∧
      vFunctional (cubicDoubleCosine alpha 1) < vFunctional (cubicDoubleCosine alpha beta) := by
  have hcond := (cubicDoubleCosine_mem_cosinePolyZeroSet_iff halpha hbeta.le).mp hf
  have hgt_neg_quarter : -1 / 4 < alpha := by
    rcases hcond with hge | ⟨hgt, _, _⟩
    · linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two]
    · exact hgt
  have hfBar : cubicDoubleCosine alpha 1 ∈ cosinePolyZeroSet 3 := by
    refine (cubicDoubleCosine_mem_cosinePolyZeroSet_iff halpha le_rfl).mpr ?_
    rcases hcond with hge | ⟨hgt, hlt, hbeta_lt⟩
    · exact Or.inl hge
    · exact Or.inr ⟨hgt, hlt, hbeta.trans hbeta_lt⟩
  refine ⟨hfBar, ?_⟩
  let m : ℝ := beta - 1
  have hm_pos : 0 < m := sub_pos.mpr hbeta
  let a₀ : ℝ := 4 * alpha ^ 2 + 4 * alpha + 2
  let a₁ : ℝ := 4 * alpha ^ 2 + 8 * alpha + 3
  let num : ℝ := 4 * alpha ^ 2 + 12 * alpha + 6
  let δ₀ : ℝ := (4 * alpha ^ 2 + 2) * m
  let δ₁ : ℝ := 8 * alpha * m
  let Δ₁ : ℝ := (8 * alpha + 2) * m
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; nlinarith [sq_nonneg alpha]
  have ha₀₁ : a₀ < a₁ := by dsimp only [a₀, a₁]; linarith
  have ha₁_pos : 0 < a₁ := ha₀_pos.trans ha₀₁
  have hnum_pos : 0 < num := by dsimp only [num]; nlinarith [sq_nonneg alpha]
  have hΔ₁_pos : 0 < Δ₁ := mul_pos (by linarith) hm_pos
  have hδ₀_pos : 0 < δ₀ := mul_pos (by positivity) hm_pos
  have hf_a0 : cosineCoeff 0 (cubicDoubleCosine alpha beta) = a₀ + δ₀ := by
    rw [cosineCoeff_cubicDoubleCosine_zero]
    dsimp only [a₀, δ₀, m]; ring
  have hf_a1 : cosineCoeff 1 (cubicDoubleCosine alpha beta) = a₁ + δ₁ := by
    rw [cosineCoeff_cubicDoubleCosine_one]
    dsimp only [a₁, δ₁, m]; ring
  have ha₀'_pos : 0 < a₀ + δ₀ := by linarith
  have ha₀₁' : a₀ + δ₀ < a₁ + δ₁ := by
    have h := (mem_cosinePolySet_iff.mp (mem_cosinePolyZeroSet_iff.mp hf).1).2.2.2.1
    rwa [hf_a0, hf_a1] at h
  have ha₁'_pos : 0 < a₁ + δ₁ := ha₀'_pos.trans ha₀₁'
  have hs_bar_pos : 0 < Real.sqrt a₁ - Real.sqrt a₀ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ha₀_pos.le ha₀₁)
  have hs_f_pos : 0 < Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ha₀'_pos.le ha₀₁')
  have hvBar_eq : vFunctional (cubicDoubleCosine alpha 1) =
      num / (Real.sqrt a₁ - Real.sqrt a₀) ^ 2 := by
    rw [vFunctional_cubicDoubleCosine_one]
  have hvF_eq : vFunctional (cubicDoubleCosine alpha beta) =
      (num + Δ₁) / (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2 := by
    rw [vFunctional_cubicDoubleCosine]
    have h1 : 4 * alpha ^ 2 + 8 * alpha * beta + 4 * alpha + 2 * beta + 4 = num + Δ₁ := by
      dsimp only [num, Δ₁, m]; ring
    have h2 : 4 * alpha ^ 2 + 8 * alpha * beta + 3 = a₁ + δ₁ := by
      dsimp only [a₁, δ₁, m]; ring
    have h3 : 4 * alpha ^ 2 * beta + 4 * alpha + 2 * beta = a₀ + δ₀ := by
      dsimp only [a₀, δ₀, m]; ring
    rw [h1, h2, h3]
  rw [hvBar_eq, hvF_eq]
  by_cases hcase : alpha ≤ 1 - 1 / Real.sqrt 2
  · have hquad_ge : 0 ≤ 4 * alpha ^ 2 - 8 * alpha + 2 := by
      rcases eq_or_lt_of_le hcase with rfl | hlt
      · have hsq := inv_sqrt_two_sq
        nlinarith
      · exact (lt_of_not_ge (mt (quad_factor_nonpos_iff halpha).mp (not_le.mpr hlt))).le
    have hδ_le : δ₁ ≤ δ₀ := by
      dsimp only [δ₁, δ₀]
      nlinarith
    have hsqrt_le : Real.sqrt (a₁ + δ₁) ≤ Real.sqrt (a₁ + δ₀) :=
      Real.sqrt_le_sqrt (by linarith)
    have hconj_bar : (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) = a₁ - a₀ := by
      nlinarith [Real.sq_sqrt ha₀_pos.le, Real.sq_sqrt ha₁_pos.le]
    have hconj_shift : (Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀)) *
        (Real.sqrt (a₁ + δ₀) + Real.sqrt (a₀ + δ₀)) = a₁ - a₀ := by
      nlinarith [Real.sq_sqrt ha₀'_pos.le, Real.sq_sqrt (by linarith : 0 ≤ a₁ + δ₀)]
    have hshift_pos : 0 < Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀) :=
      sub_pos.mpr (Real.sqrt_lt_sqrt ha₀'_pos.le (by linarith))
    have hsum_lt : Real.sqrt a₁ + Real.sqrt a₀ <
        Real.sqrt (a₁ + δ₀) + Real.sqrt (a₀ + δ₀) :=
      add_lt_add (Real.sqrt_lt_sqrt ha₁_pos.le (by linarith))
        (Real.sqrt_lt_sqrt ha₀_pos.le (by linarith))
    have hs_shift_lt : Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀) <
        Real.sqrt a₁ - Real.sqrt a₀ := by
      have hmul : (Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀)) *
          (Real.sqrt a₁ + Real.sqrt a₀) <
          (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) := by
        calc (Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀)) * (Real.sqrt a₁ + Real.sqrt a₀)
            < (Real.sqrt (a₁ + δ₀) - Real.sqrt (a₀ + δ₀)) *
                (Real.sqrt (a₁ + δ₀) + Real.sqrt (a₀ + δ₀)) :=
              mul_lt_mul_of_pos_left hsum_lt hshift_pos
          _ = (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) := by
              rw [hconj_shift, hconj_bar]
      exact lt_of_mul_lt_mul_right hmul (by positivity)
    have hs_lt : Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀) < Real.sqrt a₁ - Real.sqrt a₀ := by
      linarith
    have hsq_lt : (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2 <
        (Real.sqrt a₁ - Real.sqrt a₀) ^ 2 := by nlinarith
    calc num / (Real.sqrt a₁ - Real.sqrt a₀) ^ 2
        < num / (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2 :=
          div_lt_div_of_pos_left hnum_pos (sq_pos_of_pos hs_f_pos) hsq_lt
      _ < (num + Δ₁) / (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2 :=
          div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hs_f_pos)
  · have hα_gt : 1 - 1 / Real.sqrt 2 < alpha := lt_of_not_ge hcase
    have hα_pos : 0 < alpha := by linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two]
    have hδ₁_pos : 0 < δ₁ := mul_pos (by linarith) hm_pos
    let den : ℝ := (Real.sqrt a₁ - Real.sqrt a₀) ^ 2
    let den' : ℝ := (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2
    let Δ₂ : ℝ := den' - den
    have hden_pos : 0 < den := sq_pos_of_pos hs_bar_pos
    have hden'_pos : 0 < den' := sq_pos_of_pos hs_f_pos
    change num / den < (num + Δ₁) / den'
    rcases le_or_gt Δ₂ 0 with hΔ₂_le | hΔ₂_pos
    · have hden'_le : den' ≤ den := by dsimp only [Δ₂] at hΔ₂_le; linarith
      calc num / den
          ≤ num / den' := div_le_div_of_nonneg_left hnum_pos.le hden'_pos hden'_le
        _ < (num + Δ₁) / den' := div_lt_div_of_pos_right (by linarith) hden'_pos
    · have hsuper := sqrt_mul_add_sqrt_mul_le ha₁_pos ha₀_pos hδ₁_pos hδ₀_pos
      have hden_exp : den = a₁ + a₀ - 2 * Real.sqrt (a₁ * a₀) := by
        dsimp only [den]
        have hprod := (Real.sqrt_mul ha₁_pos.le a₀).symm
        calc (Real.sqrt a₁ - Real.sqrt a₀) ^ 2
            = (Real.sqrt a₁) ^ 2 + (Real.sqrt a₀) ^ 2 - 2 * (Real.sqrt a₁ * Real.sqrt a₀) := by
                ring
          _ = a₁ + a₀ - 2 * Real.sqrt (a₁ * a₀) := by
              rw [Real.sq_sqrt ha₁_pos.le, Real.sq_sqrt ha₀_pos.le, hprod]
      have hden'_exp : den' = (a₁ + δ₁) + (a₀ + δ₀) - 2 * Real.sqrt ((a₁ + δ₁) * (a₀ + δ₀)) := by
        dsimp only [den']
        have hprod := (Real.sqrt_mul ha₁'_pos.le (a₀ + δ₀)).symm
        calc (Real.sqrt (a₁ + δ₁) - Real.sqrt (a₀ + δ₀)) ^ 2
            = (Real.sqrt (a₁ + δ₁)) ^ 2 + (Real.sqrt (a₀ + δ₀)) ^ 2 -
                2 * (Real.sqrt (a₁ + δ₁) * Real.sqrt (a₀ + δ₀)) := by ring
          _ = (a₁ + δ₁) + (a₀ + δ₀) - 2 * Real.sqrt ((a₁ + δ₁) * (a₀ + δ₀)) := by
              rw [Real.sq_sqrt ha₁'_pos.le, Real.sq_sqrt ha₀'_pos.le, hprod]
      have hΔ₂_le_step : Δ₂ ≤ δ₁ + δ₀ - 2 * Real.sqrt (δ₁ * δ₀) := by
        dsimp only [Δ₂]
        rw [hden'_exp, hden_exp]
        linarith
      have hqden_eq : δ₁ + δ₀ - 2 * Real.sqrt (δ₁ * δ₀) =
          4 * m * (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 := by
        have h2a_pos : 0 < 2 * alpha := by linarith
        have ha2_pos : 0 < alpha ^ 2 + 1 / 2 := by positivity
        have hprod_q : Real.sqrt (δ₁ * δ₀) =
            4 * m * (Real.sqrt (2 * alpha) * Real.sqrt (alpha ^ 2 + 1 / 2)) := by
          rw [← Real.sqrt_mul h2a_pos.le,
            show δ₁ * δ₀ = (4 * m) ^ 2 * (2 * alpha * (alpha ^ 2 + 1 / 2)) by
              dsimp only [δ₁, δ₀]; ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
        calc δ₁ + δ₀ - 2 * Real.sqrt (δ₁ * δ₀)
            = 4 * m * (2 * alpha + (alpha ^ 2 + 1 / 2) -
                2 * (Real.sqrt (2 * alpha) * Real.sqrt (alpha ^ 2 + 1 / 2))) := by
                rw [hprod_q]; dsimp only [δ₁, δ₀]; ring
          _ = 4 * m * ((Real.sqrt (2 * alpha)) ^ 2 + (Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 -
                2 * (Real.sqrt (2 * alpha) * Real.sqrt (alpha ^ 2 + 1 / 2))) := by
                rw [Real.sq_sqrt h2a_pos.le, Real.sq_sqrt ha2_pos.le]
          _ = 4 * m * (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 := by ring
      have hΔ₂_le_q : Δ₂ ≤ 4 * m * (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 :=
        hΔ₂_le_step.trans_eq hqden_eq
      have hratio_ge : vFunctional (quadDoubleCosine alpha) ≤ Δ₁ / Δ₂ := by
        rw [vFunctional_quadDoubleCosine]
        have hrew : (1 / 2 + 2 * alpha) /
            (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2 =
            Δ₁ / (4 * m * (Real.sqrt (2 * alpha) - Real.sqrt (alpha ^ 2 + 1 / 2)) ^ 2) := by
          have hΔ₁_eq : Δ₁ = 4 * m * (1 / 2 + 2 * alpha) := by dsimp only [Δ₁]; ring
          rw [hΔ₁_eq, mul_div_mul_left _ _ (by positivity : (4 * m : ℝ) ≠ 0)]
        rw [hrew]
        exact div_le_div_of_nonneg_left hΔ₁_pos.le hΔ₂_pos hΔ₂_le_q
      have hquad_lb : (5313907198 / 100000000 : ℝ) ≤ vFunctional (quadDoubleCosine alpha) :=
        vFunctional_quadDoubleCosine_ge ⟨hα_gt, halpha.2⟩
      have hcubic_ub : num / den ≤ 22 + 44 * Real.sqrt 6 / 5 := by
        rw [← hvBar_eq]
        exact vFunctional_cubicDoubleCosine_one_le_of_ge ⟨hα_gt.le, halpha.2⟩
      have hsq6_lt : Real.sqrt 6 < 5 / 2 := by
        have h : (Real.sqrt 6) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num)]; norm_num
        exact lt_of_sq_lt_sq_of_nonneg (by norm_num) h
      have hcmp : num / den < Δ₁ / Δ₂ := by linarith
      have hden'_eq : den' = den + Δ₂ := by dsimp only [Δ₂]; ring
      rw [hden'_eq]
      exact div_lt_add_div_add hden_pos hΔ₂_pos hcmp

/-! ### Part 5: Exact Value of $V_3$ -/

/-- The degree-`3` extremal constant `VConst 3` equals the one-dimensional infimum of
`vFunctional (cubicDoubleCosine alpha 1)` over `α ∈ (-1/4, 1]`. -/
theorem VConst_three_eq_sInf_cubicDoubleCosine :
    VConst 3 =
      sInf ((fun alpha ↦ vFunctional (cubicDoubleCosine alpha 1)) '' Set.Ioc (-1 / 4 : ℝ) 1) := by
  let S : Set ℝ :=
    (fun alpha ↦ vFunctional (cubicDoubleCosine alpha 1)) '' Set.Ioc (-1 / 4 : ℝ) 1
  have hS_sub : S ⊆ vFunctional '' cosinePolyZeroSet 3 := by
    rintro y ⟨alpha, halpha, rfl⟩
    have hIcc : alpha ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [halpha.1], halpha.2⟩
    refine ⟨cubicDoubleCosine alpha 1,
      (cubicDoubleCosine_mem_cosinePolyZeroSet_iff hIcc le_rfl).mpr ?_, rfl⟩
    by_cases hge : 1 - 1 / Real.sqrt 2 ≤ alpha
    · exact Or.inl hge
    · right
      have hlt : alpha < 1 - 1 / Real.sqrt 2 := lt_of_not_ge hge
      have hdenom_pos : 0 < 4 * alpha ^ 2 - 8 * alpha + 2 :=
        lt_of_not_ge (mt (quad_factor_nonpos_iff hIcc).mp hge)
      have hpos : 0 < (4 * alpha + 1) / (4 * alpha ^ 2 - 8 * alpha + 2) :=
        div_pos (by linarith [halpha.1]) hdenom_pos
      exact ⟨halpha.1, hlt, by linarith⟩
  have hS_bdd : BddBelow S := (bddBelow_vFunctional_cosinePolyZeroSet 3).mono hS_sub
  have hS_ne : S.Nonempty := ⟨vFunctional (cubicDoubleCosine 1 1), 1, ⟨by norm_num, le_rfl⟩, rfl⟩
  rw [VConst_eq_sInf_cosinePolyZeroSet (by omega)]
  refine le_antisymm (csInf_le_csInf (bddBelow_vFunctional_cosinePolyZeroSet 3) hS_ne hS_sub) ?_
  refine le_csInf ((cosinePolyZeroSet_nonempty (by omega)).image vFunctional) ?_
  rintro y ⟨f, hf, rfl⟩
  rcases mem_cosinePolyZeroSet_two_or_exists_cubicDoubleCosine_scale hf with hf2 |
      ⟨c, alpha, beta, hc, halpha, hbeta, hfeq⟩
  · have hge2 : (5313907198 / 100000000 : ℝ) ≤ vFunctional f :=
      VConst_two_bounds.1.trans
        (VConst_le_of_mem_cosinePolySet (mem_cosinePolyZeroSet_iff.mp hf2).1)
    have hsInf_le1 : sInf S ≤ vFunctional (cubicDoubleCosine 1 1) :=
      csInf_le hS_bdd ⟨1, ⟨by norm_num, le_rfl⟩, rfl⟩
    have hsq6_lt : Real.sqrt 6 < 5 / 2 := by
      have h : (Real.sqrt 6) ^ 2 < (5 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      exact lt_of_sq_lt_sq_of_nonneg (by norm_num) h
    rw [vFunctional_cubicDoubleCosine_one_one] at hsInf_le1
    change sInf S ≤ vFunctional f
    linarith
  · have hcub_mem : cubicDoubleCosine alpha beta ∈ cosinePolyZeroSet 3 := by
      have hinv := mem_cosinePolyZeroSet_smul (inv_pos.mpr hc) hf
      have heq : (fun φ ↦ c⁻¹ * f φ) = cubicDoubleCosine alpha beta := by
        ext φ
        rw [hfeq, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      rwa [heq] at hinv
    have hcond := (cubicDoubleCosine_mem_cosinePolyZeroSet_iff halpha hbeta).mp hcub_mem
    have halpha_Ioc : alpha ∈ Set.Ioc (-1 / 4 : ℝ) 1 := by
      refine ⟨?_, halpha.2⟩
      rcases hcond with hge | ⟨hgt, _, _⟩
      · linarith [two_nine_hundredths_lt_one_sub_inv_sqrt_two]
      · exact hgt
    have hsInf_le : sInf S ≤ vFunctional (cubicDoubleCosine alpha 1) :=
      csInf_le hS_bdd ⟨alpha, halpha_Ioc, rfl⟩
    rw [hfeq, vFunctional_smul hc]
    rcases eq_or_lt_of_le hbeta with rfl | hbeta_gt
    · exact hsInf_le
    · exact hsInf_le.trans
        (vFunctional_cubicDoubleCosine_one_lt_of_gt_one halpha hbeta_gt hcub_mem).2.le

/-- Algebraic quartic lower bound for `vFunctional (cubicDoubleCosine alpha 1)` on `(-1/4, 1]`. -/
theorem vFunctional_cubicDoubleCosine_one_ge {alpha : ℝ}
    (halpha : alpha ∈ Set.Ioc (-1 / 4 : ℝ) 1) :
    (3691999114 / 100000000 : ℝ) ≤ vFunctional (cubicDoubleCosine alpha 1) := by
  have ha0_pos : 0 < 4 * alpha ^ 2 + 4 * alpha + 2 := by nlinarith [sq_nonneg alpha]
  have ha01 : 4 * alpha ^ 2 + 4 * alpha + 2 < 4 * alpha ^ 2 + 8 * alpha + 3 := by
    linarith [halpha.1]
  have ha1_pos : 0 < 4 * alpha ^ 2 + 8 * alpha + 3 := ha0_pos.trans ha01
  have hden_pos : 0 < (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0_pos.le ha01))
  rw [vFunctional_cubicDoubleCosine_one, le_div_iff₀ hden_pos]
  let L : ℝ := 3691999114 / 100000000
  let s : ℝ := 4384345 / 10000000
  let d : ℝ := alpha - s
  have hden_eq : (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 =
      8 * alpha ^ 2 + 12 * alpha + 5 -
        2 * Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
    have hprod : Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) *
        Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2) =
        Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) :=
      (Real.sqrt_mul ha1_pos.le _).symm
    calc (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
            Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2
        = (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3)) ^ 2 +
            (Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 -
            2 * (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) *
              Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) := by ring
      _ = 8 * alpha ^ 2 + 12 * alpha + 5 -
            2 * Real.sqrt
              ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
          rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0_pos.le, hprod]
          ring
  change L * (Real.sqrt (4 * alpha ^ 2 + 8 * alpha + 3) -
      Real.sqrt (4 * alpha ^ 2 + 4 * alpha + 2)) ^ 2 ≤ 4 * alpha ^ 2 + 12 * alpha + 6
  rw [hden_eq]
  suffices hmain :
      L * (8 * alpha ^ 2 + 12 * alpha + 5) - (4 * alpha ^ 2 + 12 * alpha + 6) ≤
        2 * L * Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) by
    linarith
  have hrhs_nonneg :
      0 ≤ 2 * L * Real.sqrt ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) :=
    by positivity
  refine le_of_sq_le_sq_of_nonneg hrhs_nonneg ?_
  have hrhs_sq :
      (2 * L * Real.sqrt
        ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2))) ^ 2 =
      4 * L ^ 2 * ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha1_pos.le ha0_pos.le)]
    ring
  rw [hrhs_sq]
  let d4 : ℝ := 64 * L - 16
  let d3 : ℝ := L * (256 * s + 288) - 64 * s - 96
  let d2 : ℝ := -16 * L ^ 2 + L * (384 * s ^ 2 + 864 * s + 424) - 96 * s ^ 2 - 288 * s - 192
  let d1 : ℝ := L ^ 2 * (-32 * s - 8) + L * (256 * s ^ 3 + 864 * s ^ 2 + 848 * s + 264) -
    64 * s ^ 3 - 288 * s ^ 2 - 384 * s - 144
  let d0 : ℝ := L ^ 2 * (-16 * s ^ 2 - 8 * s - 1) +
    L * (64 * s ^ 4 + 288 * s ^ 3 + 424 * s ^ 2 + 264 * s + 60) -
    16 * s ^ 4 - 96 * s ^ 3 - 192 * s ^ 2 - 144 * s - 36
  have hQ_eq :
      4 * L ^ 2 * ((4 * alpha ^ 2 + 8 * alpha + 3) * (4 * alpha ^ 2 + 4 * alpha + 2)) -
        (L * (8 * alpha ^ 2 + 12 * alpha + 5) - (4 * alpha ^ 2 + 12 * alpha + 6)) ^ 2 =
      d ^ 2 * (d4 * d ^ 2 + d3 * d + 10200) + ((d2 - 10200) * d ^ 2 + d1 * d + d0) := by
    have ha_eq : alpha = s + d := by dsimp only [d]; ring
    rw [ha_eq]
    dsimp only [d4, d3, d2, d1, d0]
    ring
  let u : ℝ := d + 69 / 100
  have hu_nonneg : 0 ≤ u := by
    have hgt : -1 / 4 < alpha := halpha.1
    dsimp only [u, d, s]
    linarith
  have houter_eq : d4 * d ^ 2 + d3 * d + 10200 =
      d4 * u ^ 2 + (d3 - 2 * d4 * (69 / 100)) * u +
        (d4 * (69 / 100) ^ 2 - d3 * (69 / 100) + 10200) := by
    dsimp only [u]; ring
  have hd4_pos : 0 < d4 := by dsimp only [d4, L]; norm_num
  have hlin_pos : 0 < d3 - 2 * d4 * (69 / 100) := by dsimp only [d4, d3, L, s]; norm_num
  have hconst_pos : 0 < d4 * (69 / 100) ^ 2 - d3 * (69 / 100) + 10200 := by
    dsimp only [d4, d3, L, s]; norm_num
  have houter_nonneg : 0 ≤ d4 * d ^ 2 + d3 * d + 10200 := by
    rw [houter_eq]
    nlinarith [sq_nonneg u]
  have hd2_pos : 0 < d2 - 10200 := by dsimp only [d2, L, s]; norm_num
  have hdisc : d1 ^ 2 ≤ 4 * (d2 - 10200) * d0 := by dsimp only [d2, d1, d0, L, s]; norm_num
  have hinner_nonneg : 0 ≤ (d2 - 10200) * d ^ 2 + d1 * d + d0 :=
    quadratic_nonneg_of_disc_nonpos hd2_pos hdisc
  have hQ_nonneg : 0 ≤ d ^ 2 * (d4 * d ^ 2 + d3 * d + 10200) +
      ((d2 - 10200) * d ^ 2 + d1 * d + d0) :=
    add_nonneg (mul_nonneg (sq_nonneg d) houter_nonneg) hinner_nonneg
  rw [← hQ_eq] at hQ_nonneg
  exact sub_nonneg.mp hQ_nonneg

/-- Admissibility of the degree-`3` primal witness `α₀ = 4384345 / 10000000`, `β = 1`. -/
theorem cubicDoubleCosine_witness_mem_cosinePolyZeroSet :
    cubicDoubleCosine (4384345 / 10000000) 1 ∈ cosinePolyZeroSet 3 := by
  refine (cubicDoubleCosine_mem_cosinePolyZeroSet_iff (by norm_num) le_rfl).mpr (Or.inl ?_)
  have hlt := one_sub_inv_sqrt_two_lt_three_tenths
  linarith

/-- Sharp rational upper bound on `vFunctional` at the degree-`3` witness
`α₀ = 4384345 / 10^7`, `β = 1`. -/
theorem vFunctional_cubicDoubleCosine_witness_lt :
    vFunctional (cubicDoubleCosine (4384345 / 10000000) 1) < (3691999115 / 100000000 : ℝ) := by
  let a : ℝ := 4384345 / 10000000
  let U : ℝ := 3691999115 / 100000000
  have ha0_pos : 0 < 4 * a ^ 2 + 4 * a + 2 := by dsimp only [a]; norm_num
  have ha01 : 4 * a ^ 2 + 4 * a + 2 < 4 * a ^ 2 + 8 * a + 3 := by dsimp only [a]; norm_num
  have ha1_pos : 0 < 4 * a ^ 2 + 8 * a + 3 := ha0_pos.trans ha01
  have hden_pos : 0 < (Real.sqrt (4 * a ^ 2 + 8 * a + 3) -
      Real.sqrt (4 * a ^ 2 + 4 * a + 2)) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt ha0_pos.le ha01))
  change vFunctional (cubicDoubleCosine a 1) < U
  rw [vFunctional_cubicDoubleCosine_one, div_lt_iff₀ hden_pos]
  have hden_eq : (Real.sqrt (4 * a ^ 2 + 8 * a + 3) -
      Real.sqrt (4 * a ^ 2 + 4 * a + 2)) ^ 2 =
      8 * a ^ 2 + 12 * a + 5 -
        2 * Real.sqrt ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2)) := by
    have hprod : Real.sqrt (4 * a ^ 2 + 8 * a + 3) * Real.sqrt (4 * a ^ 2 + 4 * a + 2) =
        Real.sqrt ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2)) :=
      (Real.sqrt_mul ha1_pos.le _).symm
    calc (Real.sqrt (4 * a ^ 2 + 8 * a + 3) - Real.sqrt (4 * a ^ 2 + 4 * a + 2)) ^ 2
        = (Real.sqrt (4 * a ^ 2 + 8 * a + 3)) ^ 2 + (Real.sqrt (4 * a ^ 2 + 4 * a + 2)) ^ 2 -
            2 * (Real.sqrt (4 * a ^ 2 + 8 * a + 3) * Real.sqrt (4 * a ^ 2 + 4 * a + 2)) := by ring
      _ = 8 * a ^ 2 + 12 * a + 5 -
            2 * Real.sqrt ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2)) := by
          rw [Real.sq_sqrt ha1_pos.le, Real.sq_sqrt ha0_pos.le, hprod]
          ring
  rw [hden_eq]
  suffices hmain :
      2 * U * Real.sqrt ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2)) <
        U * (8 * a ^ 2 + 12 * a + 5) - (4 * a ^ 2 + 12 * a + 6) by
    linarith
  have hrhs_pos : 0 < U * (8 * a ^ 2 + 12 * a + 5) - (4 * a ^ 2 + 12 * a + 6) := by
    dsimp only [U, a]; norm_num
  refine lt_of_sq_lt_sq_of_nonneg hrhs_pos.le ?_
  have hlhs_sq :
      (2 * U * Real.sqrt ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2))) ^ 2 =
      4 * U ^ 2 * ((4 * a ^ 2 + 8 * a + 3) * (4 * a ^ 2 + 4 * a + 2)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg ha1_pos.le ha0_pos.le)]
    ring
  rw [hlhs_sq]
  dsimp only [U, a]
  norm_num

/-- Sharp rational enclosure for the exact degree-`3` extremal constant `VConst 3`. -/
theorem VConst_three_bounds :
    (3691999114 / 100000000 : ℝ) ≤ VConst 3 ∧ VConst 3 < (3691999115 / 100000000 : ℝ) := by
  constructor
  · rw [VConst_three_eq_sInf_cubicDoubleCosine]
    have hne : ((fun alpha ↦ vFunctional (cubicDoubleCosine alpha 1)) ''
        Set.Ioc (-1 / 4 : ℝ) 1).Nonempty :=
      ⟨vFunctional (cubicDoubleCosine 1 1), 1, ⟨by norm_num, le_rfl⟩, rfl⟩
    refine le_csInf hne ?_
    rintro y ⟨alpha, halpha, rfl⟩
    exact vFunctional_cubicDoubleCosine_one_ge halpha
  · exact (VConst_le_of_mem_cosinePolySet
      (mem_cosinePolyZeroSet_iff.mp cubicDoubleCosine_witness_mem_cosinePolyZeroSet).1).trans_lt
      vFunctional_cubicDoubleCosine_witness_lt

/-- Explicit strict inequality showing `36.9199911 < VConst 3`. -/
theorem paper_V3_lt_VConst_three : (369199911 / 10000000 : ℝ) < VConst 3 :=
  lt_of_lt_of_le (by norm_num) VConst_three_bounds.1

end Papers.arxiv_2411_01385

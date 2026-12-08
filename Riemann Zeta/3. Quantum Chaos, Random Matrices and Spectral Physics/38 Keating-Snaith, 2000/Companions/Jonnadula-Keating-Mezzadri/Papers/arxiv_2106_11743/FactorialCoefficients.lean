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

public import PaperLib.Analysis.SpecialFunctions.GammaQuotient

import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial

/-!
# GUE Gamma-Quotient Parameters and Explicit Expansion Coefficients

This module defines the scaling and shift parameters representing the even- and odd-dimensional
GUE rectangular factorial ratios as `Real.gammaQuotient` instances, evaluates their leading
invariants ($\Lambda = p$, $\Theta = p \log 2 - p$, $U = p^2$, $K = p^2 \log 2$), establishes
exact structural identities for the Bernoulli-polynomial sums $S_{n+1}^{\mathrm{even/odd}}(p)$,
and derives closed-form polynomials in $p$ for the multiplicative expansion coefficients
`Papers.arxiv_2106_11743.gueEvenAsympCoeff p n` and
`Papers.arxiv_2106_11743.gueOddAsympCoeff p n` through $n = 6$ (and at $p = 1$ through $n = 9$).

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11743.gueEvenLam`, `Papers.arxiv_2106_11743.gueEvenMu`,
  `Papers.arxiv_2106_11743.gueEvenU`, `Papers.arxiv_2106_11743.gueEvenV`,
  `Papers.arxiv_2106_11743.gueOddV`: scaling and shift parameters on `Fin p ⊕ Fin p`.
* `Papers.arxiv_2106_11743.gueEvenAsympCoeff`, `Papers.arxiv_2106_11743.gueOddAsympCoeff`:
  multiplicative expansion coefficients $P_n$ in powers of $N^{-n}$.
* `Papers.arxiv_2106_11743.gammaQuotientLambda_gueEven`,
  `Papers.arxiv_2106_11743.gammaQuotientTheta_gueEven`,
  `Papers.arxiv_2106_11743.gammaQuotientU_gueEven`,
  `Papers.arxiv_2106_11743.gammaQuotientU_gueOdd`,
  `Papers.arxiv_2106_11743.gammaQuotientK_gueEven`,
  `Papers.arxiv_2106_11743.gammaQuotientK_gueOdd`,
  `Papers.arxiv_2106_11743.exp_gueLeading_eq`: exact evaluation of the leading logarithmic
  invariants and exponential factor $e^{-x p} (2 x)^{x p + p^2}$.
* `Papers.arxiv_2106_11743.gammaQuotientS_gueOdd_eq_two_pow_mul_sum`,
  `Papers.arxiv_2106_11743.gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub`: structural identities
  relating the even and odd Bernoulli sums.
* `Papers.arxiv_2106_11743.gueEvenAsympCoeff_one` through
  `Papers.arxiv_2106_11743.gueEvenAsympCoeff_six`, and
  `Papers.arxiv_2106_11743.gueOddAsympCoeff_one` through
  `Papers.arxiv_2106_11743.gueOddAsympCoeff_six`:
  exact polynomial closed forms in $p$ for $1 \le n \le 6$.
* `Papers.arxiv_2106_11743.gueEvenAsympCoeff_one_seven_eight_nine`,
  `Papers.arxiv_2106_11743.gueOddAsympCoeff_one_seven_eight_nine`: exact $p = 1$ coefficients
  for $n \in \{7, 8, 9\}$.

## Source correspondence

* `moments_v7.tex`:
  - Section 4.1 (`\label{sec:at center}`, lines 473–478):
    `Papers.arxiv_2106_11743.exp_gueLeading_eq`,
    `Papers.arxiv_2106_11743.gueEvenAsympCoeff_one`,
    `Papers.arxiv_2106_11743.gueOddAsympCoeff_one`.
  - Appendix A (`\label{app:asymp_ratio_factorials}`, lines 811–813 and 835–859):
    `Papers.arxiv_2106_11743.gueEvenAsympCoeff_one` through
    `Papers.arxiv_2106_11743.gueEvenAsympCoeff_six`, and
    `Papers.arxiv_2106_11743.gueOddAsympCoeff_one` through
    `Papers.arxiv_2106_11743.gueOddAsympCoeff_six`.
  - Appendix B (`\label{app:more about second moment}`, lines 933–942):
    `Papers.arxiv_2106_11743.gueEvenAsympCoeff_one_seven_eight_nine`,
    `Papers.arxiv_2106_11743.gueOddAsympCoeff_one_seven_eight_nine`.

## Formalization Notes

None.
-/

public section

open Real Finset

namespace Papers.arxiv_2106_11743

/-! ### Gamma-quotient parameters and leading invariants -/

section Parameters

/-- Numerator scaling parameter $\lambda_i = 1$ on `Fin p ⊕ Fin p`. -/
noncomputable def gueEvenLam (p : ℕ) : Fin p ⊕ Fin p → ℝ := fun _ ↦ 1

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenLam`. -/
theorem gueEvenLam_def (p : ℕ) : gueEvenLam p = fun _ ↦ (1 : ℝ) := by rfl

@[simp]
theorem gueEvenLam_apply (p : ℕ) (i : Fin p ⊕ Fin p) : gueEvenLam p i = 1 := by rfl

/-- Denominator scaling parameter $\mu_k = 1 / 2$ on `Fin p ⊕ Fin p`. -/
noncomputable def gueEvenMu (p : ℕ) : Fin p ⊕ Fin p → ℝ := fun _ ↦ 1 / 2

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenMu`. -/
theorem gueEvenMu_def (p : ℕ) : gueEvenMu p = fun _ ↦ (1 / 2 : ℝ) := by rfl

@[simp]
theorem gueEvenMu_apply (p : ℕ) (i : Fin p ⊕ Fin p) : gueEvenMu p i = 1 / 2 := by rfl

/-- Numerator shift parameters $(j + 1)$ and $(p + j + 1)$ on `Fin p ⊕ Fin p`. -/
noncomputable def gueEvenU (p : ℕ) : Fin p ⊕ Fin p → ℝ :=
  Sum.elim (fun j ↦ (j : ℝ) + 1) (fun j ↦ (p : ℝ) + (j : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenU`. -/
theorem gueEvenU_def (p : ℕ) :
    gueEvenU p =
      Sum.elim (fun j : Fin p ↦ (j : ℝ) + 1) (fun j : Fin p ↦ (p : ℝ) + (j : ℝ) + 1) := by rfl

@[simp]
theorem gueEvenU_inl (p : ℕ) (j : Fin p) : gueEvenU p (Sum.inl j) = (j : ℝ) + 1 := by rfl

@[simp]
theorem gueEvenU_inr (p : ℕ) (j : Fin p) :
    gueEvenU p (Sum.inr j) = (p : ℝ) + (j : ℝ) + 1 := by rfl

/-- Even-$N$ denominator shift parameters $(j + 1)$ and $(j + 1)$ on `Fin p ⊕ Fin p`. -/
noncomputable def gueEvenV (p : ℕ) : Fin p ⊕ Fin p → ℝ :=
  Sum.elim (fun j ↦ (j : ℝ) + 1) (fun j ↦ (j : ℝ) + 1)

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenV`. -/
theorem gueEvenV_def (p : ℕ) :
    gueEvenV p =
      Sum.elim (fun j : Fin p ↦ (j : ℝ) + 1) (fun j : Fin p ↦ (j : ℝ) + 1) := by rfl

@[simp]
theorem gueEvenV_inl (p : ℕ) (j : Fin p) : gueEvenV p (Sum.inl j) = (j : ℝ) + 1 := by rfl

@[simp]
theorem gueEvenV_inr (p : ℕ) (j : Fin p) : gueEvenV p (Sum.inr j) = (j : ℝ) + 1 := by rfl

/-- Odd-$N$ denominator shift parameters $(j + 1/2)$ and $(j + 3/2)$ on `Fin p ⊕ Fin p`. -/
noncomputable def gueOddV (p : ℕ) : Fin p ⊕ Fin p → ℝ :=
  Sum.elim (fun j ↦ (j : ℝ) + 1 / 2) (fun j ↦ (j : ℝ) + 3 / 2)

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueOddV`. -/
theorem gueOddV_def (p : ℕ) :
    gueOddV p =
      Sum.elim (fun j : Fin p ↦ (j : ℝ) + 1 / 2) (fun j : Fin p ↦ (j : ℝ) + 3 / 2) := by rfl

@[simp]
theorem gueOddV_inl (p : ℕ) (j : Fin p) : gueOddV p (Sum.inl j) = (j : ℝ) + 1 / 2 := by rfl

@[simp]
theorem gueOddV_inr (p : ℕ) (j : Fin p) : gueOddV p (Sum.inr j) = (j : ℝ) + 3 / 2 := by rfl

/-- Even-$N$ multiplicative asymptotic expansion coefficient $P_n^{\mathrm{even}}(p)$ of
$C_{(N^{2p})}(2p)\,D_e(N) / \bigl(e^{-Np}(2N)^{Np + p^2}\gamma_p\bigr)$ in powers of $N^{-n}$. -/
noncomputable def gueEvenAsympCoeff (p n : ℕ) : ℝ :=
  gammaQuotientMultCoeff (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) n

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenAsympCoeff`. -/
theorem gueEvenAsympCoeff_def (p n : ℕ) :
    gueEvenAsympCoeff p n =
      gammaQuotientMultCoeff (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) n := by rfl

@[simp]
theorem gueEvenAsympCoeff_zero (p : ℕ) : gueEvenAsympCoeff p 0 = 1 := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_zero]

/-- Odd-$N$ multiplicative asymptotic expansion coefficient $P_n^{\mathrm{odd}}(p)$ of
$C_{(N^{2p})}(2p)\,D_o(N) / \bigl((-1)^p e^{-Np}(2N)^{Np + p^2}\gamma_p\bigr)$ in powers of
$N^{-n}$. -/
noncomputable def gueOddAsympCoeff (p n : ℕ) : ℝ :=
  gammaQuotientMultCoeff (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) n

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueOddAsympCoeff`. -/
theorem gueOddAsympCoeff_def (p n : ℕ) :
    gueOddAsympCoeff p n =
      gammaQuotientMultCoeff (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) n := by rfl

@[simp]
theorem gueOddAsympCoeff_zero (p : ℕ) : gueOddAsympCoeff p 0 = 1 := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_zero]

/-- Leading $x \log x$ exponent $\Lambda = p$ for both the even and odd GUE Gamma quotients. -/
theorem gammaQuotientLambda_gueEven (p : ℕ) :
    gammaQuotientLambda (gueEvenLam p) (gueEvenMu p) = (p : ℝ) := by
  rw [gammaQuotientLambda_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, gueEvenMu_apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Leading linear $x$ coefficient $\Theta = p \log 2 - p$ for both the even and odd GUE Gamma
quotients. -/
theorem gammaQuotientTheta_gueEven (p : ℕ) :
    gammaQuotientTheta (gueEvenLam p) (gueEvenMu p) = (p : ℝ) * log 2 - (p : ℝ) := by
  rw [gammaQuotientTheta_def, gammaQuotientLambda_gueEven,
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, gueEvenMu_apply, log_one, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    one_div, log_inv]
  ring

/-- Leading $\log x$ coefficient $U = p^2$ for the even GUE Gamma quotient. -/
theorem gammaQuotientU_gueEven (p : ℕ) :
    gammaQuotientU (gueEvenU p) (gueEvenV p) = (p : ℝ) ^ 2 := by
  rw [gammaQuotientU_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenU_inl, gueEvenU_inr, gueEvenV_inl, gueEvenV_inr]
  have hdiff :
      (∑ j : Fin p, ((j : ℝ) + 1 - 1 / 2)) + ∑ j : Fin p, ((p : ℝ) + (j : ℝ) + 1 - 1 / 2) -
          ((∑ j : Fin p, ((j : ℝ) + 1 - 1 / 2)) + ∑ j : Fin p, ((j : ℝ) + 1 - 1 / 2)) =
        ∑ _j : Fin p, (p : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

/-- Leading $\log x$ coefficient $U = p^2$ for the odd GUE Gamma quotient. -/
theorem gammaQuotientU_gueOdd (p : ℕ) :
    gammaQuotientU (gueEvenU p) (gueOddV p) = (p : ℝ) ^ 2 := by
  rw [gammaQuotientU_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenU_inl, gueEvenU_inr, gueOddV_inl, gueOddV_inr]
  have hdiff :
      (∑ j : Fin p, ((j : ℝ) + 1 - 1 / 2)) + ∑ j : Fin p, ((p : ℝ) + (j : ℝ) + 1 - 1 / 2) -
          ((∑ j : Fin p, ((j : ℝ) + 1 / 2 - 1 / 2)) +
            ∑ j : Fin p, ((j : ℝ) + 3 / 2 - 1 / 2)) =
        ∑ _j : Fin p, (p : ℝ) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdiff, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]

private lemma sum_range_add_half_eq (p : ℕ) :
    ∑ j ∈ Finset.range p, ((j : ℝ) + 1 / 2) = (p : ℝ) ^ 2 / 2 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast; ring

/-- Constant logarithmic term $K = p^2 \log 2$ for the even GUE Gamma quotient. -/
theorem gammaQuotientK_gueEven (p : ℕ) :
    gammaQuotientK (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) =
      (p : ℝ) ^ 2 * log 2 := by
  rw [gammaQuotientK_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, gueEvenMu_apply, gueEvenU_inl, gueEvenU_inr,
    gueEvenV_inl, gueEvenV_inr, log_one, mul_zero, Finset.sum_const_zero, add_zero,
    one_div, log_inv, mul_neg, Finset.sum_neg_distrib, Fintype.card_sum, Fintype.card_fin,
    sub_self, zero_div, zero_mul]
  rw [← Finset.sum_mul, Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ) + 1 - 2⁻¹) p]
  have hsum : ∑ j ∈ Finset.range p, ((j : ℝ) + 1 - 2⁻¹) = (p : ℝ) ^ 2 / 2 := by
    rw [← sum_range_add_half_eq p]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  ring

/-- Constant logarithmic term $K = p^2 \log 2$ for the odd GUE Gamma quotient. -/
theorem gammaQuotientK_gueOdd (p : ℕ) :
    gammaQuotientK (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) =
      (p : ℝ) ^ 2 * log 2 := by
  rw [gammaQuotientK_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, gueEvenMu_apply, gueEvenU_inl, gueEvenU_inr,
    gueOddV_inl, gueOddV_inr, log_one, mul_zero, Finset.sum_const_zero, add_zero,
    one_div, log_inv, mul_neg, Finset.sum_neg_distrib, Fintype.card_sum, Fintype.card_fin,
    sub_self, zero_div, zero_mul]
  rw [← Finset.sum_mul, ← Finset.sum_mul,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ) + 2⁻¹ - 2⁻¹) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ (j : ℝ) + 3 / 2 - 2⁻¹) p]
  have hsum :
      (∑ j ∈ Finset.range p, ((j : ℝ) + 2⁻¹ - 2⁻¹)) +
          (∑ j ∈ Finset.range p, ((j : ℝ) + 3 / 2 - 2⁻¹)) =
        (p : ℝ) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    have h2 :
        ∑ j ∈ Finset.range p, (((j : ℝ) + 2⁻¹ - 2⁻¹) + ((j : ℝ) + 3 / 2 - 2⁻¹)) =
          2 * ∑ j ∈ Finset.range p, ((j : ℝ) + 1 / 2) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h2, sum_range_add_half_eq]
    ring
  linear_combination (log 2) * hsum

/-- Identification of the exponential leading factor
$\exp(\Lambda x \log x + \Theta x + U \log x + K) = e^{-x p} (2 x)^{x p + p^2}$ for $x > 0$. -/
theorem exp_gueLeading_eq (p : ℕ) {x : ℝ} (hx : 0 < x) :
    exp ((p : ℝ) * x * log x + ((p : ℝ) * log 2 - (p : ℝ)) * x +
        (p : ℝ) ^ 2 * log x + (p : ℝ) ^ 2 * log 2) =
      exp (-(x * (p : ℝ))) * (2 * x) ^ (x * (p : ℝ) + (p : ℝ) ^ 2) := by
  rw [rpow_def_of_pos (by positivity : 0 < 2 * x), ← exp_add, log_mul two_ne_zero hx.ne']
  congr 1; ring

end Parameters

/-! ### Exact Bernoulli evaluations, $S_{n+1}$ sums, and closed forms for $P_1 \dots P_9$ -/

section ExplicitCoefficients

private lemma bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  have h := sum_bernoulli 5
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  have h := sum_bernoulli 7
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  have h := sum_bernoulli 9
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulli_ten_eq : bernoulli 10 = 5 / 66 := by
  have h := sum_bernoulli 11
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)
  have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    bernoulli_zero, bernoulli_one, bernoulli_two, h3, bernoulli_four_eq, h5,
    bernoulli_six_eq, h7, bernoulli_eight_eq, h9] at h
  norm_num [Nat.choose] at h; linarith

private lemma bernoulliFun_five (t : ℝ) :
    bernoulliFun 5 t = t ^ 5 - 5 / 2 * t ^ 4 + 5 / 3 * t ^ 3 - 1 / 6 * t := by
  rw [bernoulliFun_eq_sum_bernoulli]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5]
  norm_num [Nat.choose]; ring

private lemma bernoulliFun_six (t : ℝ) :
    bernoulliFun 6 t = t ^ 6 - 3 * t ^ 5 + 5 / 2 * t ^ 4 - 1 / 2 * t ^ 2 + 1 / 42 := by
  rw [bernoulliFun_eq_sum_bernoulli]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq]
  norm_num [Nat.choose]; ring

private lemma bernoulliFun_seven (t : ℝ) :
    bernoulliFun 7 t =
      t ^ 7 - 7 / 2 * t ^ 6 + 7 / 2 * t ^ 5 - 7 / 6 * t ^ 3 + 1 / 6 * t := by
  rw [bernoulliFun_eq_sum_bernoulli]
  have h3 : bernoulli 3 = 0 := bernoulli_eq_zero_of_odd ⟨1, rfl⟩ (by omega)
  have h5 : bernoulli 5 = 0 := bernoulli_eq_zero_of_odd ⟨2, rfl⟩ (by omega)
  have h7 : bernoulli 7 = 0 := bernoulli_eq_zero_of_odd ⟨3, rfl⟩ (by omega)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, bernoulli_zero, bernoulli_one,
    bernoulli_two, h3, bernoulli_four_eq, h5, bernoulli_six_eq, h7]
  norm_num [Nat.choose]; ring

/-- Structural formula for the odd-dimension Bernoulli sum $S_{n+1}^{\mathrm{odd}}(p)$:
$S_{n+1}^{\mathrm{odd}}(p) = 2^{n+1} \sum_{j=0}^{p-1} B_{n+1}(j + 1)$ for all
$p, n \in \mathbb{N}$. -/
theorem gammaQuotientS_gueOdd_eq_two_pow_mul_sum (p n : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) n =
      (2 : ℝ) ^ (n + 1) * ∑ j ∈ Finset.range p, bernoulliFun (n + 1) ((j : ℝ) + 1) := by
  rw [gammaQuotientS_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, one_pow, inv_one, one_mul, gueEvenU_inl, gueEvenU_inr,
    gueEvenMu_apply, one_div, inv_pow, inv_inv, gueOddV_inl, gueOddV_inr]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ bernoulliFun (n + 1) ((j : ℝ) + 1)) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ bernoulliFun (n + 1) ((p : ℝ) + (j : ℝ) + 1)) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 2 ^ n * bernoulliFun (n + 1) ((j : ℝ) + 2⁻¹)) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 2 ^ n * bernoulliFun (n + 1) ((j : ℝ) + 3 / 2)) p,
    ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
  have hsplit :
      ∑ k ∈ Finset.range (2 * p), bernoulliFun (n + 1) ((k : ℝ) + 1) =
        ∑ j ∈ Finset.range p,
          (bernoulliFun (n + 1) (2 * (j : ℝ) + 1) + bernoulliFun (n + 1) (2 * (j : ℝ) + 2)) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [show 2 * (p + 1) = 2 * p + 1 + 1 by omega, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, Finset.sum_range_succ]
      push_cast; ring_nf
  have hnum :
      (∑ j ∈ Finset.range p, bernoulliFun (n + 1) ((j : ℝ) + 1)) +
          ∑ j ∈ Finset.range p, bernoulliFun (n + 1) ((p : ℝ) + (j : ℝ) + 1) =
        ∑ k ∈ Finset.range (2 * p), bernoulliFun (n + 1) ((k : ℝ) + 1) := by
    rw [two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf
  rw [hnum, hsplit, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hadd1 :
      bernoulliFun (n + 1) (2 * (j : ℝ) + 2) =
        bernoulliFun (n + 1) (2 * (j : ℝ) + 1) + ((n : ℝ) + 1) * (2 * (j : ℝ) + 1) ^ n := by
    simpa [add_assoc, one_add_one_eq_two, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      bernoulliFun_add_one (n + 1) (2 * (j : ℝ) + 1)
  have hadd2 :
      bernoulliFun (n + 1) ((j : ℝ) + 3 / 2) =
        bernoulliFun (n + 1) ((j : ℝ) + 2⁻¹) + ((n : ℝ) + 1) * ((j : ℝ) + 2⁻¹) ^ n := by
    have h := bernoulliFun_add_one (n + 1) ((j : ℝ) + 2⁻¹)
    simpa [show (j : ℝ) + 2⁻¹ + 1 = (j : ℝ) + 3 / 2 by ring, Nat.cast_add, Nat.cast_one,
      Nat.add_sub_cancel] using h
  have hdup := bernoulliFun_duplication (n + 1) (2 * (j : ℝ) + 1)
  have harg1 : (2 * (j : ℝ) + 1) / 2 = (j : ℝ) + 2⁻¹ := by ring
  have harg2 : (2 * (j : ℝ) + 1 + 1) / 2 = (j : ℝ) + 1 := by ring
  rw [harg1, harg2] at hdup
  have hpow : (2 : ℝ) ^ n * ((j : ℝ) + 2⁻¹) ^ n = (2 * (j : ℝ) + 1) ^ n := by
    rw [← mul_pow]; congr 1; ring
  rw [hadd1, hadd2]
  have hpow' : (2 : ℝ) ^ n * (((n : ℝ) + 1) * ((j : ℝ) + 2⁻¹) ^ n) =
      ((n : ℝ) + 1) * (2 * (j : ℝ) + 1) ^ n := by
    rw [mul_left_comm, hpow]
  rw [mul_add ((2 : ℝ) ^ n), mul_add ((2 : ℝ) ^ n), hpow', pow_succ']
  rw [pow_succ'] at hdup
  linarith [hdup]

/-- Structural identity linking the even- and odd-dimension Bernoulli sums for all
$p, n \in \mathbb{N}$:
$S_{n+1}^{\mathrm{even}}(p) = 2^{-(n+1)} S_{n+1}^{\mathrm{odd}}(2p) - S_{n+1}^{\mathrm{odd}}(p)$. -/
theorem gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub (p n : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) n =
      ((2 : ℝ) ^ (n + 1))⁻¹ *
          gammaQuotientS (gueEvenLam (2 * p)) (gueEvenU (2 * p)) (gueEvenMu (2 * p))
            (gueOddV (2 * p)) n -
        gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) n := by
  rw [gammaQuotientS_gueOdd_eq_two_pow_mul_sum (2 * p) n,
    gammaQuotientS_gueOdd_eq_two_pow_mul_sum p n,
    inv_mul_cancel_left₀ (pow_ne_zero (n + 1) two_ne_zero)]
  rw [gammaQuotientS_def, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [gueEvenLam_apply, one_pow, inv_one, one_mul, gueEvenU_inl, gueEvenU_inr,
    gueEvenMu_apply, one_div, inv_pow, inv_inv, gueEvenV_inl, gueEvenV_inr]
  rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ bernoulliFun (n + 1) ((j : ℝ) + 1)) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ bernoulliFun (n + 1) ((p : ℝ) + (j : ℝ) + 1)) p,
    Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ 2 ^ n * bernoulliFun (n + 1) ((j : ℝ) + 1)) p,
    ← Finset.mul_sum]
  have hnum :
      (∑ j ∈ Finset.range p, bernoulliFun (n + 1) ((j : ℝ) + 1)) +
          ∑ j ∈ Finset.range p, bernoulliFun (n + 1) ((p : ℝ) + (j : ℝ) + 1) =
        ∑ k ∈ Finset.range (2 * p), bernoulliFun (n + 1) ((k : ℝ) + 1) := by
    rw [two_mul, Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast; ring_nf
  rw [hnum, pow_succ']
  ring

private lemma gammaQuotientS_gueOdd_of_step {n : ℕ} (Q : ℝ → ℝ) (h0 : Q 0 = 0)
    (hstep : ∀ p : ℕ, Q ((p : ℝ) + 1) - Q (p : ℝ) =
      (2 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) ((p : ℝ) + 1)) (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) n = Q (p : ℝ) := by
  rw [gammaQuotientS_gueOdd_eq_two_pow_mul_sum]
  induction p with
  | zero => simp [h0]
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_add, Nat.cast_one]
    linarith [hstep p]

private lemma gammaQuotientS_gueOdd_one (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 1 =
      4 / 3 * (p : ℝ) ^ 3 - 2 / 3 * (p : ℝ) := by
  refine gammaQuotientS_gueOdd_of_step (fun x ↦ 4 / 3 * x ^ 3 - 2 / 3 * x) (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_two]; ring

private lemma gammaQuotientS_gueOdd_two (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 2 =
      2 * (p : ℝ) ^ 4 - 2 * (p : ℝ) ^ 2 := by
  refine gammaQuotientS_gueOdd_of_step (fun x ↦ 2 * x ^ 4 - 2 * x ^ 2) (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_three]; ring

private lemma gammaQuotientS_gueOdd_three (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 3 =
      16 / 5 * (p : ℝ) ^ 5 - 16 / 3 * (p : ℝ) ^ 3 + 8 / 5 * (p : ℝ) := by
  refine gammaQuotientS_gueOdd_of_step (fun x ↦ 16 / 5 * x ^ 5 - 16 / 3 * x ^ 3 + 8 / 5 * x)
    (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_four]; ring

private lemma gammaQuotientS_gueOdd_four (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 4 =
      16 / 3 * (p : ℝ) ^ 6 - 40 / 3 * (p : ℝ) ^ 4 + 8 * (p : ℝ) ^ 2 := by
  refine gammaQuotientS_gueOdd_of_step (fun x ↦ 16 / 3 * x ^ 6 - 40 / 3 * x ^ 4 + 8 * x ^ 2)
    (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_five]; ring

private lemma gammaQuotientS_gueOdd_five (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 5 =
      64 / 7 * (p : ℝ) ^ 7 - 32 * (p : ℝ) ^ 5 + 32 * (p : ℝ) ^ 3 - 160 / 21 * (p : ℝ) := by
  refine gammaQuotientS_gueOdd_of_step
    (fun x ↦ 64 / 7 * x ^ 7 - 32 * x ^ 5 + 32 * x ^ 3 - 160 / 21 * x)
    (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_six]; ring

private lemma gammaQuotientS_gueOdd_six (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueOddV p) 6 =
      16 * (p : ℝ) ^ 8 - 224 / 3 * (p : ℝ) ^ 6 + 112 * (p : ℝ) ^ 4 - 160 / 3 * (p : ℝ) ^ 2 := by
  refine gammaQuotientS_gueOdd_of_step
    (fun x ↦ 16 * x ^ 8 - 224 / 3 * x ^ 6 + 112 * x ^ 4 - 160 / 3 * x ^ 2)
    (by ring) (fun k ↦ ?_) p
  rw [bernoulliFun_seven]; ring

private lemma gammaQuotientS_gueEven_one (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 1 =
      4 / 3 * (p : ℝ) ^ 3 + 1 / 3 * (p : ℝ) := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_one,
    gammaQuotientS_gueOdd_one]; push_cast; ring

private lemma gammaQuotientS_gueEven_two (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 2 =
      2 * (p : ℝ) ^ 4 + (p : ℝ) ^ 2 := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_two,
    gammaQuotientS_gueOdd_two]; push_cast; ring

private lemma gammaQuotientS_gueEven_three (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 3 =
      16 / 5 * (p : ℝ) ^ 5 + 8 / 3 * (p : ℝ) ^ 3 - 7 / 5 * (p : ℝ) := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_three,
    gammaQuotientS_gueOdd_three]; push_cast; ring

private lemma gammaQuotientS_gueEven_four (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 4 =
      16 / 3 * (p : ℝ) ^ 6 + 20 / 3 * (p : ℝ) ^ 4 - 7 * (p : ℝ) ^ 2 := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_four,
    gammaQuotientS_gueOdd_four]; push_cast; ring

private lemma gammaQuotientS_gueEven_five (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 5 =
      64 / 7 * (p : ℝ) ^ 7 + 16 * (p : ℝ) ^ 5 - 28 * (p : ℝ) ^ 3 + 155 / 21 * (p : ℝ) := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_five,
    gammaQuotientS_gueOdd_five]; push_cast; ring

private lemma gammaQuotientS_gueEven_six (p : ℕ) :
    gammaQuotientS (gueEvenLam p) (gueEvenU p) (gueEvenMu p) (gueEvenV p) 6 =
      16 * (p : ℝ) ^ 8 + 112 / 3 * (p : ℝ) ^ 6 - 98 * (p : ℝ) ^ 4 + 155 / 3 * (p : ℝ) ^ 2 := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_six,
    gammaQuotientS_gueOdd_six]; push_cast; ring

/-- Exact polynomial closed form for $P_1^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_one (p : ℕ) :
    gueEvenAsympCoeff p 1 = (p : ℝ) / 6 * (4 * (p : ℝ) ^ 2 + 1) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_one, gammaQuotientS_gueEven_one]; ring

/-- Exact polynomial closed form for $P_2^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_two (p : ℕ) :
    gueEvenAsympCoeff p 2 = (p : ℝ) ^ 2 / 72 * (16 * (p : ℝ) ^ 4 - 16 * (p : ℝ) ^ 2 - 11) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_two, gammaQuotientS_gueEven_one,
    gammaQuotientS_gueEven_two]; ring

private lemma sum_Icc_one_succ (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), f k = (∑ k ∈ Finset.Icc 1 n, f k) + f (n + 1) :=
  Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1) f

private lemma sum_Icc_one_one (f : ℕ → ℝ) : ∑ k ∈ Finset.Icc 1 1, f k = f 1 := by simp

/-- Exact polynomial closed form for $P_3^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_three (p : ℕ) :
    gueEvenAsympCoeff p 3 =
      (p : ℝ) / 6480 *
        (320 * (p : ℝ) ^ 8 - 1200 * (p : ℝ) ^ 6 + 708 * (p : ℝ) ^ 4 +
          1265 * (p : ℝ) ^ 2 - 756) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
  rw [gueEvenAsympCoeff_one, gueEvenAsympCoeff_two,
    gammaQuotientS_gueEven_one, gammaQuotientS_gueEven_two, gammaQuotientS_gueEven_three]
  ring

/-- Exact polynomial closed form for $P_4^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_four (p : ℕ) :
    gueEvenAsympCoeff p 4 =
      (p : ℝ) ^ 2 / 155520 *
        (1280 * (p : ℝ) ^ 10 - 10240 * (p : ℝ) ^ 8 + 25248 * (p : ℝ) ^ 6 -
          6400 * (p : ℝ) ^ 4 - 56371 * (p : ℝ) ^ 2 + 51408) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
  rw [gueEvenAsympCoeff_one, gueEvenAsympCoeff_two,
    gueEvenAsympCoeff_three, gammaQuotientS_gueEven_one, gammaQuotientS_gueEven_two,
    gammaQuotientS_gueEven_three, gammaQuotientS_gueEven_four]
  ring

/-- Exact polynomial closed form for $P_5^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_five (p : ℕ) :
    gueEvenAsympCoeff p 5 =
      (p : ℝ) / 6531840 *
        (7168 * (p : ℝ) ^ 14 - 98560 * (p : ℝ) ^ 12 + 499072 * (p : ℝ) ^ 10 -
          982688 * (p : ℝ) ^ 8 - 399844 * (p : ℝ) ^ 6 + 4606735 * (p : ℝ) ^ 4 -
          5598936 * (p : ℝ) ^ 2 + 1607040) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
  rw [gueEvenAsympCoeff_one, gueEvenAsympCoeff_two,
    gueEvenAsympCoeff_three, gueEvenAsympCoeff_four, gammaQuotientS_gueEven_one,
    gammaQuotientS_gueEven_two, gammaQuotientS_gueEven_three, gammaQuotientS_gueEven_four,
    gammaQuotientS_gueEven_five]
  ring

/-- Exact polynomial closed form for $P_6^{\mathrm{even}}(p)$. -/
theorem gueEvenAsympCoeff_six (p : ℕ) :
    gueEvenAsympCoeff p 6 =
      (p : ℝ) ^ 2 / 1175731200 *
        (143360 * (p : ℝ) ^ 16 - 3010560 * (p : ℝ) ^ 14 + 25294080 * (p : ℝ) ^ 12 -
          103093760 * (p : ℝ) ^ 10 + 158864016 * (p : ℝ) ^ 8 + 298943760 * (p : ℝ) ^ 6 -
          1697420809 * (p : ℝ) ^ 4 + 2663679600 * (p : ℝ) ^ 2 - 1390123296) := by
  rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    sum_Icc_one_one]
  conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
  rw [gueEvenAsympCoeff_one, gueEvenAsympCoeff_two,
    gueEvenAsympCoeff_three, gueEvenAsympCoeff_four, gueEvenAsympCoeff_five,
    gammaQuotientS_gueEven_one, gammaQuotientS_gueEven_two, gammaQuotientS_gueEven_three,
    gammaQuotientS_gueEven_four, gammaQuotientS_gueEven_five, gammaQuotientS_gueEven_six]
  ring

/-- Exact polynomial closed form for $P_1^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_one (p : ℕ) :
    gueOddAsympCoeff p 1 = (p : ℝ) / 3 * (2 * (p : ℝ) ^ 2 - 1) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_one, gammaQuotientS_gueOdd_one]; ring

/-- Exact polynomial closed form for $P_2^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_two (p : ℕ) :
    gueOddAsympCoeff p 2 = (p : ℝ) ^ 2 / 18 * (4 * (p : ℝ) ^ 4 - 10 * (p : ℝ) ^ 2 + 7) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_two, gammaQuotientS_gueOdd_one,
    gammaQuotientS_gueOdd_two]; ring

/-- Exact polynomial closed form for $P_3^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_three (p : ℕ) :
    gueOddAsympCoeff p 3 =
      (p : ℝ) / 810 *
        (40 * (p : ℝ) ^ 8 - 240 * (p : ℝ) ^ 6 + 516 * (p : ℝ) ^ 4 - 455 * (p : ℝ) ^ 2 + 108) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
  rw [gueOddAsympCoeff_one, gueOddAsympCoeff_two,
    gammaQuotientS_gueOdd_one, gammaQuotientS_gueOdd_two, gammaQuotientS_gueOdd_three]
  ring

/-- Exact polynomial closed form for $P_4^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_four (p : ℕ) :
    gueOddAsympCoeff p 4 =
      (p : ℝ) ^ 2 / 9720 *
        (80 * (p : ℝ) ^ 10 - 880 * (p : ℝ) ^ 8 + 3828 * (p : ℝ) ^ 6 - 8356 * (p : ℝ) ^ 4 +
          9509 * (p : ℝ) ^ 2 - 4320) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
  rw [gueOddAsympCoeff_one, gueOddAsympCoeff_two,
    gueOddAsympCoeff_three, gammaQuotientS_gueOdd_one, gammaQuotientS_gueOdd_two,
    gammaQuotientS_gueOdd_three, gammaQuotientS_gueOdd_four]
  ring

/-- Exact polynomial closed form for $P_5^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_five (p : ℕ) :
    gueOddAsympCoeff p 5 =
      (p : ℝ) / 204120 *
        (224 * (p : ℝ) ^ 14 - 3920 * (p : ℝ) ^ 12 + 28616 * (p : ℝ) ^ 10 -
          113428 * (p : ℝ) ^ 8 + 266818 * (p : ℝ) ^ 6 - 372127 * (p : ℝ) ^ 4 +
          255528 * (p : ℝ) ^ 2 - 51840) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
  conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
  rw [gueOddAsympCoeff_one, gueOddAsympCoeff_two,
    gueOddAsympCoeff_three, gueOddAsympCoeff_four, gammaQuotientS_gueOdd_one,
    gammaQuotientS_gueOdd_two, gammaQuotientS_gueOdd_three, gammaQuotientS_gueOdd_four,
    gammaQuotientS_gueOdd_five]
  ring

/-- Exact polynomial closed form for $P_6^{\mathrm{odd}}(p)$. -/
theorem gueOddAsympCoeff_six (p : ℕ) :
    gueOddAsympCoeff p 6 =
      (p : ℝ) ^ 2 / 18370800 *
        (2240 * (p : ℝ) ^ 16 - 57120 * (p : ℝ) ^ 14 + 628320 * (p : ℝ) ^ 12 -
          3919160 * (p : ℝ) ^ 10 + 15363624 * (p : ℝ) ^ 8 - 39481170 * (p : ℝ) ^ 6 +
          65605589 * (p : ℝ) ^ 4 - 62864640 * (p : ℝ) ^ 2 + 25046496) := by
  rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
    sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
    sum_Icc_one_one]
  conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
  rw [gueOddAsympCoeff_one, gueOddAsympCoeff_two,
    gueOddAsympCoeff_three, gueOddAsympCoeff_four, gueOddAsympCoeff_five,
    gammaQuotientS_gueOdd_one, gammaQuotientS_gueOdd_two, gammaQuotientS_gueOdd_three,
    gammaQuotientS_gueOdd_four, gammaQuotientS_gueOdd_five, gammaQuotientS_gueOdd_six]
  ring

private lemma gammaQuotientS_gueOdd_at_one {n : ℕ} (hn : 1 ≤ n) :
    gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) n =
      (2 : ℝ) ^ (n + 1) * (bernoulli (n + 1) : ℝ) := by
  rw [gammaQuotientS_gueOdd_eq_two_pow_mul_sum, Finset.sum_range_one, Nat.cast_zero, zero_add,
    bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero]

private lemma gammaQuotientS_gueEven_at_one {n : ℕ} (hn : 1 ≤ n) :
    gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) n =
      (2 - (2 : ℝ) ^ (n + 1)) * (bernoulli (n + 1) : ℝ) + ((n : ℝ) + 1) := by
  rw [gammaQuotientS_gueEven_eq_inv_mul_gueOdd_sub, gammaQuotientS_gueOdd_eq_two_pow_mul_sum,
    gammaQuotientS_gueOdd_at_one hn, inv_mul_cancel_left₀ (pow_ne_zero (n + 1) two_ne_zero)]
  simp only [Nat.mul_one, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Nat.cast_zero, Nat.cast_one, one_add_one_eq_two]
  have h1 : bernoulliFun (n + 1) 1 = (bernoulli (n + 1) : ℝ) := by
    rw [bernoulliFun_endpoints_eq_of_ne_one (by omega), bernoulliFun_eval_zero]
  have h2 : bernoulliFun (n + 1) 2 = (bernoulli (n + 1) : ℝ) + ((n : ℝ) + 1) := by
    simpa [one_add_one_eq_two, h1, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel] using
      bernoulliFun_add_one (n + 1) 1
  rw [h1, h2]
  ring

/-- Explicit $p = 1$ even-$N$ coefficients $P_7^{\mathrm{even}}(1), P_8^{\mathrm{even}}(1),
P_9^{\mathrm{even}}(1)$. -/
theorem gueEvenAsympCoeff_one_seven_eight_nine :
    gueEvenAsympCoeff 1 7 = 224766221 / 1410877440 ∧
      gueEvenAsympCoeff 1 8 = 41757020981 / 338610585600 ∧
      gueEvenAsympCoeff 1 9 = -889926952101377 / 1005673439232000 := by
  have hS1 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 1 = 5 / 3 := by
    rw [gammaQuotientS_gueEven_one]; norm_num
  have hS2 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 2 = 3 := by
    rw [gammaQuotientS_gueEven_two]; norm_num
  have hS3 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 3 = 67 / 15 := by
    rw [gammaQuotientS_gueEven_three]; norm_num
  have hS4 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 4 = 5 := by
    rw [gammaQuotientS_gueEven_four]; norm_num
  have hS5 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 5 = 95 / 21 := by
    rw [gammaQuotientS_gueEven_five]; norm_num
  have hS6 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 6 = 7 := by
    rw [gammaQuotientS_gueEven_six]; norm_num
  have hS7 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 7 = 247 / 15 := by
    rw [gammaQuotientS_gueEven_at_one (by omega), bernoulli_eight_eq]; norm_num
  have hS8 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 8 = 9 := by
    have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)
    rw [gammaQuotientS_gueEven_at_one (by omega), h9]; norm_num
  have hS9 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueEvenV 1) 9 = -2225 / 33 := by
    rw [gammaQuotientS_gueEven_at_one (by omega), bernoulli_ten_eq]; norm_num
  have h1 : gueEvenAsympCoeff 1 1 = 5 / 6 := by rw [gueEvenAsympCoeff_one]; norm_num
  have h2 : gueEvenAsympCoeff 1 2 = -11 / 72 := by rw [gueEvenAsympCoeff_two]; norm_num
  have h3 : gueEvenAsympCoeff 1 3 = 337 / 6480 := by rw [gueEvenAsympCoeff_three]; norm_num
  have h4 : gueEvenAsympCoeff 1 4 = 985 / 31104 := by rw [gueEvenAsympCoeff_four]; norm_num
  have h5 : gueEvenAsympCoeff 1 5 = -360013 / 6531840 := by rw [gueEvenAsympCoeff_five]; norm_num
  have h6 : gueEvenAsympCoeff 1 6 = -46723609 / 1175731200 := by
    rw [gueEvenAsympCoeff_six]; norm_num
  have h7 : gueEvenAsympCoeff 1 7 = 224766221 / 1410877440 := by
    rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, hS1, hS2, hS3, hS4, hS5, hS6, hS7]; norm_num
  have h8 : gueEvenAsympCoeff 1 8 = 41757020981 / 338610585600 := by
    rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, h7, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8]; norm_num
  have h9 : gueEvenAsympCoeff 1 9 = -889926952101377 / 1005673439232000 := by
    rw [gueEvenAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueEvenAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, h7, h8, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  exact ⟨h7, h8, h9⟩

/-- Explicit $p = 1$ odd-$N$ coefficients $P_7^{\mathrm{odd}}(1), P_8^{\mathrm{odd}}(1),
P_9^{\mathrm{odd}}(1)$. -/
theorem gueOddAsympCoeff_one_seven_eight_nine :
    gueOddAsympCoeff 1 7 = -8225671 / 55112400 ∧
      gueOddAsympCoeff 1 8 = -69685339 / 1322697600 ∧
      gueOddAsympCoeff 1 9 = 1674981058019 / 1964205936000 := by
  have hS1 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 1 = 2 / 3 := by
    rw [gammaQuotientS_gueOdd_one]; norm_num
  have hS2 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 2 = 0 := by
    rw [gammaQuotientS_gueOdd_two]; norm_num
  have hS3 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 3 = -8 / 15 := by
    rw [gammaQuotientS_gueOdd_three]; norm_num
  have hS4 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 4 = 0 := by
    rw [gammaQuotientS_gueOdd_four]; norm_num
  have hS5 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 5 = 32 / 21 := by
    rw [gammaQuotientS_gueOdd_five]; norm_num
  have hS6 : gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 6 = 0 := by
    rw [gammaQuotientS_gueOdd_six]; norm_num
  have hS7 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 7 = -128 / 15 := by
    rw [gammaQuotientS_gueOdd_at_one (by omega), bernoulli_eight_eq]; norm_num
  have hS8 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 8 = 0 := by
    have h9 : bernoulli 9 = 0 := bernoulli_eq_zero_of_odd ⟨4, rfl⟩ (by omega)
    rw [gammaQuotientS_gueOdd_at_one (by omega), h9]; norm_num
  have hS9 :
      gammaQuotientS (gueEvenLam 1) (gueEvenU 1) (gueEvenMu 1) (gueOddV 1) 9 = 2560 / 33 := by
    rw [gammaQuotientS_gueOdd_at_one (by omega), bernoulli_ten_eq]; norm_num
  have h1 : gueOddAsympCoeff 1 1 = 1 / 3 := by rw [gueOddAsympCoeff_one]; norm_num
  have h2 : gueOddAsympCoeff 1 2 = 1 / 18 := by rw [gueOddAsympCoeff_two]; norm_num
  have h3 : gueOddAsympCoeff 1 3 = -31 / 810 := by rw [gueOddAsympCoeff_three]; norm_num
  have h4 : gueOddAsympCoeff 1 4 = -139 / 9720 := by rw [gueOddAsympCoeff_four]; norm_num
  have h5 : gueOddAsympCoeff 1 5 = 9871 / 204120 := by rw [gueOddAsympCoeff_five]; norm_num
  have h6 : gueOddAsympCoeff 1 6 = 324179 / 18370800 := by rw [gueOddAsympCoeff_six]; norm_num
  have h7 : gueOddAsympCoeff 1 7 = -8225671 / 55112400 := by
    rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, hS1, hS2, hS3, hS4, hS5, hS6, hS7]; norm_num
  have h8 : gueOddAsympCoeff 1 8 = -69685339 / 1322697600 := by
    rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, h7, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8]; norm_num
  have h9 : gueOddAsympCoeff 1 9 = 1674981058019 / 1964205936000 := by
    rw [gueOddAsympCoeff_def, gammaQuotientMultCoeff_eq_sum_Icc _ _ _ _ (by omega),
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ,
      sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_succ, sum_Icc_one_one]
    conv_lhs => simp only [← gueOddAsympCoeff_def]; norm_num
    rw [h1, h2, h3, h4, h5, h6, h7, h8, hS1, hS2, hS3, hS4, hS5, hS6, hS7, hS8, hS9]; norm_num
  exact ⟨h7, h8, h9⟩

end ExplicitCoefficients

end Papers.arxiv_2106_11743

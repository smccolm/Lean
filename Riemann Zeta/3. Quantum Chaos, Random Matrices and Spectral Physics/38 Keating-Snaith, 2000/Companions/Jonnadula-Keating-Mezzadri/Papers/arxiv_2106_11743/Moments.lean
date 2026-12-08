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

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.DualCauchy
public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import Papers.arxiv_2106_11743.ClassicalEnsembles
public import Papers.arxiv_2106_11743.JacobiEnsemble
public import Papers.arxiv_2106_11743.EnsembleMatrixBridges
public import Papers.arxiv_2106_11743.RectHermiteDet

/-!
# Characteristic Polynomial Correlations, Confluent Wronskians, and Exact Moments

This module formalizes Section 3 (Lemmas 3.1–3.2, Propositions 3.3–3.4, and eqs. (3.1)–(3.9)),
eq. (4.3), and eq. (4.22) of *On the moments of characteristic polynomials* (B. Jonnadula, J. P.
Keating, and F. Mezzadri, `arXiv:2106.11743v1`) on canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers, proved under standard Lean axioms.

## Main declarations

- **Generalized dual Cauchy identities (Sec. 3, Lemmas 3.1–3.2)**:
  `aeval_diagramSchurPoly_dual_cauchy`, `multivariateHermite_dual_cauchy`,
  `aeval_multivariateHermite_dual_cauchy`, `multivariateLaguerre_dual_cauchy`,
  `aeval_multivariateLaguerre_dual_cauchy`, `multivariateJacobi_dual_cauchy`,
  `aeval_multivariateJacobi_dual_cauchy`.
- **Characteristic polynomial correlations (Sec. 3, Prop. 3.3)**:
  `integral_prod_sub_opeEigenMeasure`, `integral_prod_det_of_ordered_law_eq_multivariateMonicPoly`,
  `integral_prod_sub_opeEigenMeasure_gue`, `integral_prod_det_gaussianEnsemble_two_eq`,
  `integral_prod_sub_opeEigenMeasure_lue`, `integral_prod_det_of_ordered_law_lue`,
  `integral_prod_sub_opeEigenMeasure_jue`, `integral_prod_det_of_ordered_law_jue`.
- **Repaired confluent Wronskian moment formulas (Sec. 3, eq. (3.5))**:
  `aeval_const_multivariateMonicPoly_rectangle`,
  `aeval_const_multivariateMonicPoly_rectangle_algebra`,
  `integral_det_pow_gaussianEnsemble_two_eq_wronskian`,
  `tendsto_integral_prod_det_gaussianEnsemble_two_eq_wronskian`,
  `integral_prod_sub_const_opeEigenMeasure_lue_eq_wronskian`,
  `tendsto_integral_prod_sub_opeEigenMeasure_lue_eq_wronskian`,
  `integral_prod_sub_const_opeEigenMeasure_jue_eq_wronskian`,
  `tendsto_integral_prod_sub_opeEigenMeasure_jue_eq_wronskian`.
- **Combinatorial $C_\lambda(n)$, exact moment expansions, and eqs. (4.3) & (4.22)**:
  `eval_one_diagramSchurPoly_eq_finrank_mul_shiftedContentProd_div`,
  `rectContentProd_eq_factorial_mul_eval_one_div_finrank`,
  `integral_det_pow_gaussianEnsemble_two_eq_sum`,
  `integral_det_pow_two_mul_gaussianEnsemble_two_zero`,
  `integral_prod_det_two_mul_gaussianEnsemble_two_eq_sum_schur`,
  `integral_prod_sub_const_opeEigenMeasure_lue_eq_sum`,
  `integral_det_pow_of_ordered_law_lue_eq_sum`,
  `integral_prod_sub_const_opeEigenMeasure_jue_eq_sum`,
  `integral_det_pow_of_ordered_law_jue_eq_sum`.

## Source correspondence (`moments_v7.tex`)

- Section 3, Lemma 3.1 (eq. (3.1)), Lemma 3.2 (eq. (3.2)), Proposition 3.3 (eqs. (3.3)–(3.4), (c)),
  eq. (3.5) (repaired prefactor $+1/\prod_{j=0}^{p-1} j!$), eq. (3.6), and Proposition 3.4
  (eqs. (3.7)–(3.9)).
- Section 4.1, eq. (4.3), and Section 4.2.2, eq. (4.22).
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Polynomial

/-! ### Generalized Dual Cauchy Identities (Sec. 3, Lemmas 3.1–3.2) -/

section DualCauchy

/-- Evaluated dual Cauchy identity for Schur polynomials (Sec. 3, Lemma 3.1, eq. (3.1)). -/
theorem aeval_diagramSchurPoly_dual_cauchy {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (p N : ℕ) (t : Fin p → S) (x : Fin N → S) :
    ∏ i : Fin p, ∏ j : Fin N, (t i - x j) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p N},
        (-1 : S) ^ ((μ.1.transpose.boxComplement N p).card) *
          (MvPolynomial.aeval t (TauCeti.diagramSchurPoly p R μ.1) *
            MvPolynomial.aeval x
              (TauCeti.diagramSchurPoly N R (μ.1.transpose.boxComplement N p))) := by
  have h := congrArg (MvPolynomial.aeval (Sum.elim t x))
    (MvPolynomial.diagramSchurPoly_dual_cauchy (R := R) p N)
  simp only [map_prod, map_sub, MvPolynomial.aeval_X, Sum.elim_inl, Sum.elim_inr, map_sum,
    map_mul, MvPolynomial.aeval_rename, Function.comp_def, Algebra.smul_def,
    MvPolynomial.algebraMap_eq, map_pow, map_neg, map_one] at h
  exact h

/-- Polynomial generalized dual Cauchy identity for `MvPolynomial.multivariateHermite`. -/
theorem multivariateHermite_dual_cauchy {K : Type*} [Field K] [CharZero K] (N : K) (p n : ℕ) :
    ∏ i : Fin p, ∏ j : Fin n,
        ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin n) K) -
          MvPolynomial.X (Sum.inr j)) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : K) ^ ((μ.1.transpose.boxComplement n p).card) •
          (MvPolynomial.rename Sum.inl (MvPolynomial.multivariateHermite N p μ.1) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.multivariateHermite N n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateHermite_def]
  exact MvPolynomial.multivariateMonicPoly_dual_cauchy p n (Polynomial.monicScaledHermite N)
    fun k ↦ ⟨Polynomial.monic_monicScaledHermite N k, Polynomial.natDegree_monicScaledHermite N k⟩

/-- Evaluated generalized dual Cauchy identity for `MvPolynomial.multivariateHermite` (eq. (3.2)).
-/
theorem aeval_multivariateHermite_dual_cauchy {K S : Type*} [Field K] [CharZero K] [CommRing S]
    [Algebra K S] (N : K) (p n : ℕ) (t : Fin p → S) (x : Fin n → S) :
    ∏ i : Fin p, ∏ j : Fin n, (t i - x j) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : S) ^ ((μ.1.transpose.boxComplement n p).card) *
          (MvPolynomial.aeval t (MvPolynomial.multivariateHermite N p μ.1) *
            MvPolynomial.aeval x
              (MvPolynomial.multivariateHermite N n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateHermite_def]
  exact MvPolynomial.aeval_multivariateMonicPoly_dual_cauchy p n (Polynomial.monicScaledHermite N)
    (fun k ↦ ⟨Polynomial.monic_monicScaledHermite N k,
      Polynomial.natDegree_monicScaledHermite N k⟩) t x

/-- Polynomial generalized dual Cauchy identity for `MvPolynomial.multivariateLaguerre`. -/
theorem multivariateLaguerre_dual_cauchy {K : Type*} [Field K] [CharZero K] {N : K} (hN : N ≠ 0)
    (γ : K) (p n : ℕ) :
    ∏ i : Fin p, ∏ j : Fin n,
        ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin n) K) -
          MvPolynomial.X (Sum.inr j)) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : K) ^ ((μ.1.transpose.boxComplement n p).card) •
          (MvPolynomial.rename Sum.inl (MvPolynomial.multivariateLaguerre N γ p μ.1) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.multivariateLaguerre N γ n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateLaguerre_def]
  exact MvPolynomial.multivariateMonicPoly_dual_cauchy p n (Polynomial.monicScaledLaguerre N γ)
    fun k ↦ ⟨Polynomial.monic_monicScaledLaguerre hN γ k,
      Polynomial.natDegree_monicScaledLaguerre hN γ k⟩

/-- Evaluated generalized dual Cauchy identity for `MvPolynomial.multivariateLaguerre` (eq. (3.2)).
-/
theorem aeval_multivariateLaguerre_dual_cauchy {K S : Type*} [Field K] [CharZero K] [CommRing S]
    [Algebra K S] {N : K} (hN : N ≠ 0) (γ : K) (p n : ℕ) (t : Fin p → S) (x : Fin n → S) :
    ∏ i : Fin p, ∏ j : Fin n, (t i - x j) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : S) ^ ((μ.1.transpose.boxComplement n p).card) *
          (MvPolynomial.aeval t (MvPolynomial.multivariateLaguerre N γ p μ.1) *
            MvPolynomial.aeval x
              (MvPolynomial.multivariateLaguerre N γ n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateLaguerre_def]
  exact MvPolynomial.aeval_multivariateMonicPoly_dual_cauchy p n
    (Polynomial.monicScaledLaguerre N γ)
    (fun k ↦ ⟨Polynomial.monic_monicScaledLaguerre hN γ k,
      Polynomial.natDegree_monicScaledLaguerre hN γ k⟩)
    t x

/-- Polynomial generalized dual Cauchy identity for `MvPolynomial.multivariateJacobi`. -/
theorem multivariateJacobi_dual_cauchy {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (p n : ℕ) :
    ∏ i : Fin p, ∏ j : Fin n,
        ((MvPolynomial.X (Sum.inl i) : MvPolynomial (Fin p ⊕ Fin n) ℝ) -
          MvPolynomial.X (Sum.inr j)) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : ℝ) ^ ((μ.1.transpose.boxComplement n p).card) •
          (MvPolynomial.rename Sum.inl (MvPolynomial.multivariateJacobi γ₁ γ₂ p μ.1) *
            MvPolynomial.rename Sum.inr
              (MvPolynomial.multivariateJacobi γ₁ γ₂ n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateJacobi_def]
  exact MvPolynomial.multivariateMonicPoly_dual_cauchy p n (Polynomial.monicUnitJacobi γ₁ γ₂)
    fun k ↦ ⟨Polynomial.monic_monicUnitJacobi hγ₁ hγ₂ k,
      Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k⟩

/-- Evaluated generalized dual Cauchy identity for `MvPolynomial.multivariateJacobi` (eq. (3.2)).
-/
theorem aeval_multivariateJacobi_dual_cauchy {S : Type*} [CommRing S] [Algebra ℝ S]
    {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) (p n : ℕ) (t : Fin p → S) (x : Fin n → S) :
    ∏ i : Fin p, ∏ j : Fin n, (t i - x j) =
      ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (-1 : S) ^ ((μ.1.transpose.boxComplement n p).card) *
          (MvPolynomial.aeval t (MvPolynomial.multivariateJacobi γ₁ γ₂ p μ.1) *
            MvPolynomial.aeval x
              (MvPolynomial.multivariateJacobi γ₁ γ₂ n (μ.1.transpose.boxComplement n p))) := by
  simp_rw [MvPolynomial.multivariateJacobi_def]
  exact MvPolynomial.aeval_multivariateMonicPoly_dual_cauchy p n (Polynomial.monicUnitJacobi γ₁ γ₂)
    (fun k ↦ ⟨Polynomial.monic_monicUnitJacobi hγ₁ hγ₂ k,
      Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k⟩)
    t x

end DualCauchy

/-! ### Characteristic Polynomial Correlation Functions (Sec. 3, Prop. 3.3) -/

section Correlations

private lemma boxComplement_transpose_eq_bot_iff {p n : ℕ} {μ : YoungDiagram}
    (hμ : μ ≤ YoungDiagram.rectangle p n) :
    μ.transpose.boxComplement n p = ⊥ ↔ μ = YoungDiagram.rectangle p n := by
  have hμt : μ.transpose ≤ YoungDiagram.rectangle n p := by
    rw [← YoungDiagram.rectangle_transpose p n]
    exact YoungDiagram.transpose_mono hμ
  constructor
  · intro hbot
    have h1 := congrArg (YoungDiagram.boxComplement n p) hbot
    rw [YoungDiagram.boxComplement_boxComplement hμt, YoungDiagram.boxComplement_bot,
      ← YoungDiagram.rectangle_transpose p n] at h1
    simpa using congrArg YoungDiagram.transpose h1
  · rintro rfl
    rw [YoungDiagram.rectangle_transpose, YoungDiagram.boxComplement_rectangle]

private lemma aeval_ofReal_eq_eval {n : ℕ} (x : Fin n → ℝ) (P : MvPolynomial (Fin n) ℝ) :
    MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P = ((MvPolynomial.eval x P : ℝ) : ℂ) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq]
  | monomial d c =>
    simp only [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial,
      Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
    push_cast
    rfl

private lemma map_monicScaledHermite {K L : Type*} [Field K] [Field L] (f : K →+* L) (N : K)
    (k : ℕ) :
    (Polynomial.monicScaledHermite N k).map f = Polynomial.monicScaledHermite (f N) k := by
  simp only [Polynomial.monicScaledHermite_def, Polynomial.map_sum, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  simp [map_div₀, map_mul, map_pow, map_neg, map_one, map_natCast, map_ofNat]

private lemma map_multivariateHermite {K L : Type*} [Field K] [Field L] (f : K →+* L) (N : K)
    (p : ℕ) (μ : YoungDiagram) :
    MvPolynomial.map f (MvPolynomial.multivariateHermite N p μ) =
      MvPolynomial.multivariateHermite (f N) p μ := by
  rw [MvPolynomial.multivariateHermite_def, MvPolynomial.multivariateHermite_def,
    MvPolynomial.map_multivariateMonicPoly]
  congr 1
  funext k
  exact map_monicScaledHermite f N k

private lemma aeval_map_ofReal {p : ℕ} (t : Fin p → ℂ) (P : MvPolynomial (Fin p) ℝ) :
    MvPolynomial.aeval t (MvPolynomial.map Complex.ofRealHom P) = MvPolynomial.aeval t P := by
  induction P using MvPolynomial.induction_on' with
  | add a b ha hb => simp [map_add, ha, hb]
  | monomial d c =>
    simp only [MvPolynomial.map_monomial, MvPolynomial.aeval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Algebra.algebraMap_self, RingHom.id_apply]
    rfl

private lemma aeval_multivariateHermite_real_eq_complex (N : ℝ) (p : ℕ) (μ : YoungDiagram)
    (t : Fin p → ℂ) :
    MvPolynomial.aeval t (MvPolynomial.multivariateHermite N p μ) =
      MvPolynomial.aeval t (MvPolynomial.multivariateHermite (N : ℂ) p μ) := by
  rw [← aeval_map_ofReal t, map_multivariateHermite]
  rfl

/-- General characteristic-polynomial correlation evaluation under an orthogonal polynomial ensemble
measure `opeEigenMeasure s w n`. -/
theorem integral_prod_sub_opeEigenMeasure {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h) (n p : ℕ) (t : Fin p → ℂ) :
    ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t j - (x i : ℂ)))
        ∂(opeEigenMeasure s w n) =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n)) := by
  classical
  have hrew : (fun x : Fin n → ℝ ↦ ∏ j : Fin p, ∏ i : Fin n, (t j - (x i : ℂ))) =
      fun x : Fin n → ℝ ↦
        ∑ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
          ((-1 : ℂ) ^ ((μ.1.transpose.boxComplement n p).card) *
            MvPolynomial.aeval t (MvPolynomial.multivariateMonicPoly φ p μ.1)) *
            ((MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ n
              (μ.1.transpose.boxComplement n p)) : ℝ) : ℂ) := by
    ext x
    rw [MvPolynomial.aeval_multivariateMonicPoly_dual_cauchy p n φ
      (fun k ↦ ⟨hO.monic k, hO.natDegree k⟩) t (fun i ↦ (x i : ℂ))]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [aeval_ofReal_eq_eval, mul_assoc]
  rw [hrew, MeasureTheory.integral_finsetSum]
  · have hterm : ∀ μ : {μ : YoungDiagram // μ ≤ YoungDiagram.rectangle p n},
        (∫ x : Fin n → ℝ,
          ((-1 : ℂ) ^ ((μ.1.transpose.boxComplement n p).card) *
            MvPolynomial.aeval t (MvPolynomial.multivariateMonicPoly φ p μ.1)) *
            ((MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ n
              (μ.1.transpose.boxComplement n p)) : ℝ) : ℂ) ∂(opeEigenMeasure s w n)) =
          if μ.1 = YoungDiagram.rectangle p n then
            MvPolynomial.aeval t
              (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n))
          else 0 := by
      intro μ
      rw [integral_const_mul]
      have hintR := integrable_eval_mvPolynomial_opeEigenMeasure hs hw hO (N := n)
        (MvPolynomial.multivariateMonicPoly φ n (μ.1.transpose.boxComplement n p))
      have hof : (∫ x : Fin n → ℝ, ((MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ n
          (μ.1.transpose.boxComplement n p)) : ℝ) : ℂ) ∂(opeEigenMeasure s w n)) =
          ((∫ x, MvPolynomial.eval x (MvPolynomial.multivariateMonicPoly φ n
            (μ.1.transpose.boxComplement n p)) ∂(opeEigenMeasure s w n) : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm hintR
      rw [hof]
      have hbot := integral_multivariateMonicPoly_mul_opeEigenMeasure hs hw hO (N := n)
        (μ := μ.1.transpose.boxComplement n p) (ν := ⊥)
        ((YoungDiagram.colLen_le_of_le (YoungDiagram.boxComplement_le_rectangle n p _) 0).trans
          (YoungDiagram.colLen_zero_rectangle_le n p))
        (by simp)
      rw [MvPolynomial.multivariateMonicPoly_bot φ hO.monic hO.natDegree n] at hbot
      simp only [map_one, mul_one] at hbot
      rw [hbot]
      by_cases hrect : μ.1 = YoungDiagram.rectangle p n
      · have hbot_eq : μ.1.transpose.boxComplement n p = ⊥ :=
          (boxComplement_transpose_eq_bot_iff μ.2).mpr hrect
        have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp
        rw [ite_eq_left hbot_eq, ite_eq_left hrect, hbot_eq, hbot_card, pow_zero, one_mul, hrect]
        have h1prod : (∏ j : Fin n,
            h ((⊥ : YoungDiagram).betaNumber n j) / h (n - 1 - ↑j)) = 1 :=
          Finset.prod_eq_one fun j _ ↦ by
            simp [YoungDiagram.betaNumber_def, div_self (hO.normSq_pos _).ne']
        rw [h1prod, Complex.ofReal_one, mul_one]
      · have hbot_ne : μ.1.transpose.boxComplement n p ≠ ⊥ :=
          fun hbot_eq ↦ hrect ((boxComplement_transpose_eq_bot_iff μ.2).mp hbot_eq)
        rw [ite_eq_right hbot_ne, ite_eq_right hrect]
        simp
    simp_rw [hterm]
    rw [Finset.sum_eq_single ⟨YoungDiagram.rectangle p n, le_rfl⟩]
    · simp
    · intro μ _ hne
      have hne1 : μ.1 ≠ YoungDiagram.rectangle p n := fun h ↦ hne (Subtype.ext h)
      rw [ite_eq_right hne1]
    · intro hnot
      exact absurd (Finset.mem_univ _) hnot
  · intro μ _
    refine (integrable_eval_mvPolynomial_opeEigenMeasure hs hw hO (N := n) _).ofReal.const_mul _

/-- General ordered-law Hermitian random matrix characteristic-polynomial correlation identity. -/
theorem integral_prod_det_of_ordered_law_eq_multivariateMonicPoly {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n p : ℕ} {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h)
    (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin n) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
    (hlaw : P.map (fun ω (i : Fin n) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) =
      (opeEigenMeasure s w n).map (fun x (i : Fin n) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : Fin p → ℂ) :
    ∫ ω, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin n) (Fin n) ℂ) - M ω).det) ∂P =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n)) := by
  rw [integral_prod_det_smul_one_sub_of_ordered_law hs hw hO M hM heig heig₀ hlaw t,
    integral_prod_sub_opeEigenMeasure hs hw hO n p t]

/-- **Prop. 3.3(a) (GUE eigenvalue law)**: characteristic polynomial correlations under
`opeEigenMeasure Set.univ (gueWeight N) n` equal `multivariateHermite (N : ℂ) p (n^p)`. -/
theorem integral_prod_sub_opeEigenMeasure_gue {N : ℝ} (hN : 0 < N) (n p : ℕ) (t : Fin p → ℂ) :
    ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t j - (x i : ℂ)))
        ∂(opeEigenMeasure Set.univ (gueWeight N) n) =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateHermite (N : ℂ) p (YoungDiagram.rectangle p n)) := by
  rw [← aeval_multivariateHermite_real_eq_complex, MvPolynomial.multivariateHermite_def]
  exact integral_prod_sub_opeEigenMeasure MeasurableSet.univ (fun x _ ↦ gueWeight_nonneg N x)
    (isMonicOrthogonalOn_gue hN) n p t

/-- **Prop. 3.3(a) (GUE random matrix law, eq. (3.3))**: characteristic polynomial correlations of
`TauCeti.Probability.gaussianEnsemble 2 n` (`1 ≤ n`) equal
`MvPolynomial.aeval t (MvPolynomial.multivariateHermite (n : ℂ) p (YoungDiagram.rectangle p n))`. -/
theorem integral_prod_det_gaussianEnsemble_two_eq {n p : ℕ} (hn : 1 ≤ n) (t : Fin p → ℂ) :
    ∫ g, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin n) (Fin n) ℂ) -
        gaussianEnsemble 2 n g).det) ∂(gaussianMatrixMeasure n) =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateHermite (n : ℂ) p (YoungDiagram.rectangle p n)) := by
  rw [integral_prod_det_gaussianEnsemble_two hn t,
    integral_prod_sub_opeEigenMeasure_gue (Nat.cast_pos.mpr hn) n p t]
  simp only [Complex.ofReal_natCast]

/-- **Prop. 3.3(b) (LUE eigenvalue law, eq. (3.4))**: characteristic polynomial correlations under
`opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n` equal `multivariateLaguerre N γ p (n^p)`. -/
theorem integral_prod_sub_opeEigenMeasure_lue {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    (n p : ℕ) (t : Fin p → ℂ) :
    ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t j - (x i : ℂ)))
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateLaguerre N γ p (YoungDiagram.rectangle p n)) := by
  rw [MvPolynomial.multivariateLaguerre_def]
  exact integral_prod_sub_opeEigenMeasure measurableSet_Ioi (fun _ hx ↦ lueWeight_nonneg hx.le)
    (isMonicOrthogonalOn_lue hN hγ) n p t

/-- **Prop. 3.3(b) (LUE matrix law, eq. (3.4))**: characteristic polynomial correlations of any
Hermitian random matrix ensemble realizing `opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n`. -/
theorem integral_prod_det_of_ordered_law_lue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) {n p : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin n) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
    (hlaw : P.map (fun ω (i : Fin n) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) =
      (opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n).map
        (fun x (i : Fin n) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : Fin p → ℂ) :
    ∫ ω, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin n) (Fin n) ℂ) - M ω).det) ∂P =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateLaguerre N γ p (YoungDiagram.rectangle p n)) := by
  rw [MvPolynomial.multivariateLaguerre_def]
  exact integral_prod_det_of_ordered_law_eq_multivariateMonicPoly measurableSet_Ioi
    (fun _ hx ↦ lueWeight_nonneg hx.le) (isMonicOrthogonalOn_lue hN hγ) M hM heig heig₀ hlaw t

/-- **Prop. 3.3(c) (JUE eigenvalue law)**: characteristic polynomial correlations under
`opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n` equal `multivariateJacobi γ₁ γ₂ p (n^p)`. -/
theorem integral_prod_sub_opeEigenMeasure_jue {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂)
    (n p : ℕ) (t : Fin p → ℂ) :
    ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t j - (x i : ℂ)))
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateJacobi γ₁ γ₂ p (YoungDiagram.rectangle p n)) := by
  rw [MvPolynomial.multivariateJacobi_def]
  exact integral_prod_sub_opeEigenMeasure measurableSet_Icc (fun _ hx ↦ jueWeight_nonneg hx)
    (isMonicOrthogonalOn_jue hγ₁ hγ₂) n p t

/-- **Prop. 3.3(c) (JUE matrix law)**: characteristic polynomial correlations of any Hermitian
random matrix ensemble realizing `opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n`. -/
theorem integral_prod_det_of_ordered_law_jue {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {n p : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin n) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
    (hlaw : P.map (fun ω (i : Fin n) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) =
      (opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n).map
        (fun x (i : Fin n) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : Fin p → ℂ) :
    ∫ ω, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin n) (Fin n) ℂ) - M ω).det) ∂P =
      MvPolynomial.aeval t
        (MvPolynomial.multivariateJacobi γ₁ γ₂ p (YoungDiagram.rectangle p n)) := by
  rw [MvPolynomial.multivariateJacobi_def]
  exact integral_prod_det_of_ordered_law_eq_multivariateMonicPoly measurableSet_Icc
    (fun _ hx ↦ jueWeight_nonneg hx) (isMonicOrthogonalOn_jue hγ₁ hγ₂) M hM heig heig₀ hlaw t

end Correlations

/-! ### Repaired Confluent Wronskian Moment Formula (Sec. 3, eq. (3.5)) -/

section ConfluentWronskian

private lemma betaNumber_rectangle_rev (p n : ℕ) (k : Fin p) :
    (YoungDiagram.rectangle p n).betaNumber p (Fin.rev k) = n + (k : ℕ) := by
  have hrev : (Fin.rev k : ℕ) < p := (Fin.rev k).isLt
  rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, ite_eq_left hrev, Fin.val_rev]
  have hk : (k : ℕ) < p := k.isLt
  omega

private lemma continuous_aeval_mvPolynomial {R S : Type*} [CommRing R] [TopologicalSpace S]
    [CommRing S] [IsTopologicalRing S] [Algebra R S] {p : ℕ} (P : MvPolynomial (Fin p) R) :
    Continuous fun t : Fin p → S ↦ MvPolynomial.aeval t P := by
  have hform : (fun t : Fin p → S ↦ MvPolynomial.aeval t P) =
      fun t ↦ ∑ d ∈ P.support, algebraMap R S (P.coeff d) * ∏ i ∈ d.support, t i ^ d i := by
    ext t
    simp [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  rw [hform]
  refine continuous_finsetSum P.support fun d _ ↦ ?_
  exact continuous_const.mul
    (continuous_finsetProd d.support fun i _ ↦ (continuous_apply i).pow (d i))

/-- Algebra-valued confluent Wronskian formula (eq. (3.5)) for `φ : ℕ → K[X]` evaluated at `t : S`.
-/
theorem aeval_const_multivariateMonicPoly_rectangle_algebra {K S : Type*} [Field K] [CharZero K]
    [Field S] [Algebra K S] (φ : ℕ → K[X]) (hφ : ∀ k, (φ k).natDegree ≤ k) (p n : ℕ) (t : S) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n)) =
      (∏ j ∈ Finset.range p, (j.factorial : S))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.aeval t (Polynomial.derivative^[j] (φ (n + k)))).det := by
  have hpol := MvPolynomial.aeval_const_multivariateMonicPoly_eq_div φ hφ
    (YoungDiagram.colLen_zero_rectangle_le p n)
  have hev := congrArg (Polynomial.aeval t : K[X] →ₐ[K] S) hpol
  have hcomp : Polynomial.aeval t
      (MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : K[X]))
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n))) =
      MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n)) := by
    let ψ₁ : MvPolynomial (Fin p) K →ₐ[K] S :=
      (Polynomial.aeval t).comp (MvPolynomial.aeval (fun _ : Fin p ↦ (Polynomial.X : K[X])))
    have hψ₁ : ψ₁ = MvPolynomial.aeval (fun _ : Fin p ↦ t) :=
      MvPolynomial.algHom_ext fun i ↦ by simp [ψ₁]
    exact AlgHom.congr_fun hψ₁ _
  rw [hcomp, map_mul, Polynomial.aeval_C, AlgHom.map_det] at hev
  rw [hev]
  congr 1
  · have hq : (algebraMap ℚ K (∏ j ∈ Finset.range p, (j.factorial : ℚ))⁻¹) =
        (∏ j ∈ Finset.range p, (j.factorial : K))⁻¹ := by
      simp [map_inv₀, map_prod, map_natCast]
    rw [hq, map_inv₀, map_prod]
    simp
  · congr 1
    ext j k
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    rw [betaNumber_rectangle_rev p n k]

/-- **Repaired confluent Wronskian formula (Sec. 3, eq. (3.5))**: specializing
`MvPolynomial.multivariateMonicPoly φ p (rectangle p n)` to `(t, …, t)` yields prefactor
`+1 / ∏ j ∈ range p, j!` (fixing the source's erroneous `(-1)^{p(p-1)/2} / ∏_{j=1}^{p-1}(j-1)!`).
-/
theorem aeval_const_multivariateMonicPoly_rectangle {K : Type*} [Field K] [CharZero K]
    (φ : ℕ → K[X]) (hφ : ∀ k, (φ k).natDegree ≤ k) (p n : ℕ) (t : K) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateMonicPoly φ p (YoungDiagram.rectangle p n)) =
      (∏ j ∈ Finset.range p, (j.factorial : K))⁻¹ *
        (Matrix.of fun j k : Fin p ↦ (Polynomial.derivative^[j] (φ (n + k))).eval t).det := by
  have h := aeval_const_multivariateMonicPoly_rectangle_algebra (S := K) φ hφ p n t
  simpa [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] using h

/-- GUE characteristic polynomial moment `𝔼[(det(t - M))^p]` via the confluent Hermite Wronskian
(`1 ≤ n`). -/
theorem integral_det_pow_gaussianEnsemble_two_eq_wronskian {n p : ℕ} (hn : 1 ≤ n) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin n) (Fin n) ℂ) - gaussianEnsemble 2 n g).det) ^ p
        ∂(gaussianMatrixMeasure n) =
      (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          (Polynomial.derivative^[j]
            (Polynomial.monicScaledHermite (n : ℂ) (n + k))).eval t).det := by
  have h := integral_prod_det_gaussianEnsemble_two_eq hn (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h, MvPolynomial.multivariateHermite_def]
  exact aeval_const_multivariateMonicPoly_rectangle (Polynomial.monicScaledHermite (n : ℂ))
    (fun k ↦ (Polynomial.natDegree_monicScaledHermite (n : ℂ) k).le) p n t

/-- Analytic confluent limit `t_vec → (t, …, t)` for GUE characteristic polynomial correlations. -/
theorem tendsto_integral_prod_det_gaussianEnsemble_two_eq_wronskian {n p : ℕ} (hn : 1 ≤ n)
    (t : ℂ) :
    Filter.Tendsto
      (fun t_vec : Fin p → ℂ ↦
        ∫ g, (∏ j : Fin p, ((t_vec j) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          gaussianEnsemble 2 n g).det) ∂(gaussianMatrixMeasure n))
      (nhds fun _ : Fin p ↦ t)
      (nhds ((∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          (Polynomial.derivative^[j]
            (Polynomial.monicScaledHermite (n : ℂ) (n + k))).eval t).det)) := by
  have heq :
      (fun t_vec : Fin p → ℂ ↦
        ∫ g, (∏ j : Fin p, ((t_vec j) • (1 : Matrix (Fin n) (Fin n) ℂ) -
          gaussianEnsemble 2 n g).det) ∂(gaussianMatrixMeasure n)) =
      fun t_vec : Fin p → ℂ ↦
        MvPolynomial.aeval t_vec
          (MvPolynomial.multivariateHermite (n : ℂ) p (YoungDiagram.rectangle p n)) :=
    funext fun t_vec ↦ integral_prod_det_gaussianEnsemble_two_eq hn t_vec
  have hlim :
      MvPolynomial.aeval (fun _ : Fin p ↦ t)
          (MvPolynomial.multivariateHermite (n : ℂ) p (YoungDiagram.rectangle p n)) =
        (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
          (Matrix.of fun j k : Fin p ↦
            (Polynomial.derivative^[j]
              (Polynomial.monicScaledHermite (n : ℂ) (n + k))).eval t).det := by
    rw [MvPolynomial.multivariateHermite_def]
    exact aeval_const_multivariateMonicPoly_rectangle (Polynomial.monicScaledHermite (n : ℂ))
      (fun k ↦ (Polynomial.natDegree_monicScaledHermite (n : ℂ) k).le) p n t
  rw [heq, ← hlim]
  exact (continuous_aeval_mvPolynomial _).tendsto _

/-- LUE confluent Wronskian moment identity on `opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n`. -/
theorem integral_prod_sub_const_opeEigenMeasure_lue_eq_wronskian {N γ : ℝ} (hN : 0 < N)
    (hγ : -1 < γ) (n p : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (t - (x i : ℂ))) ^ p
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.aeval t
            (Polynomial.derivative^[j] (Polynomial.monicScaledLaguerre N γ (n + k)))).det := by
  have h := integral_prod_sub_opeEigenMeasure_lue hN hγ n p (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h, MvPolynomial.multivariateLaguerre_def]
  exact aeval_const_multivariateMonicPoly_rectangle_algebra (Polynomial.monicScaledLaguerre N γ)
    (fun k ↦ (Polynomial.natDegree_monicScaledLaguerre hN.ne' γ k).le) p n t

/-- Analytic confluent limit `t_vec → (t, …, t)` for LUE characteristic polynomial correlations. -/
theorem tendsto_integral_prod_sub_opeEigenMeasure_lue_eq_wronskian {N γ : ℝ} (hN : 0 < N)
    (hγ : -1 < γ) (n p : ℕ) (t : ℂ) :
    Filter.Tendsto
      (fun t_vec : Fin p → ℂ ↦
        ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t_vec j - (x i : ℂ)))
          ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n))
      (nhds fun _ : Fin p ↦ t)
      (nhds ((∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.aeval t
            (Polynomial.derivative^[j] (Polynomial.monicScaledLaguerre N γ (n + k)))).det)) := by
  have heq :
      (fun t_vec : Fin p → ℂ ↦
        ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t_vec j - (x i : ℂ)))
          ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n)) =
      fun t_vec : Fin p → ℂ ↦
        MvPolynomial.aeval t_vec
          (MvPolynomial.multivariateLaguerre N γ p (YoungDiagram.rectangle p n)) :=
    funext fun t_vec ↦ integral_prod_sub_opeEigenMeasure_lue hN hγ n p t_vec
  have hlim :
      MvPolynomial.aeval (fun _ : Fin p ↦ t)
          (MvPolynomial.multivariateLaguerre N γ p (YoungDiagram.rectangle p n)) =
        (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
          (Matrix.of fun j k : Fin p ↦
            Polynomial.aeval t
              (Polynomial.derivative^[j] (Polynomial.monicScaledLaguerre N γ (n + k)))).det := by
    rw [MvPolynomial.multivariateLaguerre_def]
    exact aeval_const_multivariateMonicPoly_rectangle_algebra (Polynomial.monicScaledLaguerre N γ)
      (fun k ↦ (Polynomial.natDegree_monicScaledLaguerre hN.ne' γ k).le) p n t
  rw [heq, ← hlim]
  exact (continuous_aeval_mvPolynomial _).tendsto _

/-- JUE confluent Wronskian moment identity on `opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n`.
-/
theorem integral_prod_sub_const_opeEigenMeasure_jue_eq_wronskian {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) (n p : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (t - (x i : ℂ))) ^ p
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.aeval t
            (Polynomial.derivative^[j] (Polynomial.monicUnitJacobi γ₁ γ₂ (n + k)))).det := by
  have h := integral_prod_sub_opeEigenMeasure_jue hγ₁ hγ₂ n p (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h, MvPolynomial.multivariateJacobi_def]
  exact aeval_const_multivariateMonicPoly_rectangle_algebra (Polynomial.monicUnitJacobi γ₁ γ₂)
    (fun k ↦ (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k).le) p n t

/-- Analytic confluent limit `t_vec → (t, …, t)` for JUE characteristic polynomial correlations. -/
theorem tendsto_integral_prod_sub_opeEigenMeasure_jue_eq_wronskian {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) (n p : ℕ) (t : ℂ) :
    Filter.Tendsto
      (fun t_vec : Fin p → ℂ ↦
        ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t_vec j - (x i : ℂ)))
          ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n))
      (nhds fun _ : Fin p ↦ t)
      (nhds ((∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
        (Matrix.of fun j k : Fin p ↦
          Polynomial.aeval t
            (Polynomial.derivative^[j] (Polynomial.monicUnitJacobi γ₁ γ₂ (n + k)))).det)) := by
  have heq :
      (fun t_vec : Fin p → ℂ ↦
        ∫ x : Fin n → ℝ, (∏ j : Fin p, ∏ i : Fin n, (t_vec j - (x i : ℂ)))
          ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n)) =
      fun t_vec : Fin p → ℂ ↦
        MvPolynomial.aeval t_vec
          (MvPolynomial.multivariateJacobi γ₁ γ₂ p (YoungDiagram.rectangle p n)) :=
    funext fun t_vec ↦ integral_prod_sub_opeEigenMeasure_jue hγ₁ hγ₂ n p t_vec
  have hlim :
      MvPolynomial.aeval (fun _ : Fin p ↦ t)
          (MvPolynomial.multivariateJacobi γ₁ γ₂ p (YoungDiagram.rectangle p n)) =
        (∏ j ∈ Finset.range p, (j.factorial : ℂ))⁻¹ *
          (Matrix.of fun j k : Fin p ↦
            Polynomial.aeval t
              (Polynomial.derivative^[j] (Polynomial.monicUnitJacobi γ₁ γ₂ (n + k)))).det := by
    rw [MvPolynomial.multivariateJacobi_def]
    exact aeval_const_multivariateMonicPoly_rectangle_algebra (Polynomial.monicUnitJacobi γ₁ γ₂)
      (fun k ↦ (Polynomial.natDegree_monicUnitJacobi hγ₁ hγ₂ k).le) p n t
  rw [heq, ← hlim]
  exact (continuous_aeval_mvPolynomial _).tendsto _

end ConfluentWronskian

/-! ### Combinatorial $C_\lambda(n)$, Moment Expansions, and Eqs. (4.3) & (4.22) -/

section MomentExpansions

/-- Combinatorial identity (Sec. 3, eq. (3.6)):
$s_\nu(1^n) = \frac{\dim V_\nu}{|\nu|!} C_\nu(n)$ for any $\nu$ with $\nu'_0 \le n$. -/
theorem eval_one_diagramSchurPoly_eq_finrank_mul_shiftedContentProd_div {K : Type*} [Field K]
    [CharZero K] {n : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) :
    MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : K) /
        (μ.card.factorial : K) * (μ.shiftedContentProd n : K) := by
  have hq := YoungDiagram.cast_shiftedContentProd_eq_factorial_mul_eval_one_div_finrank hμ
  have hdim_pos : 0 < (Module.finrank ℚ
      (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : ℚ) := by
    have hdim := TauCeti.cast_finrank_spechtModule_eq_factorial_div_prod_hookLength
      (TauCeti.shapePartition μ)
    simp only [TauCeti.ofPartition_shapePartition] at hdim
    have : (0 : ℚ) < (Module.finrank ℚ
        (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : ℚ) := by
      rw [hdim]
      refine div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
      exact Finset.prod_pos fun c _ ↦ Nat.cast_pos.mpr (μ.hookLength_pos c)
    exact this
  have hfac_ne : (μ.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hq_ev : MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n ℚ μ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : ℚ) /
        (μ.card.factorial : ℚ) * (μ.shiftedContentProd n : ℚ) := by
    field_simp [hdim_pos.ne', hfac_ne] at hq ⊢
    linarith
  have hc := congrArg (algebraMap ℚ K) hq_ev
  have hev_rat : algebraMap ℚ K (MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n ℚ μ)) =
      MvPolynomial.eval 1 (TauCeti.diagramSchurPoly n K μ) := by
    have h1 := TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := ℚ) n μ
    have h2 := TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT (R := K) n μ
    change MvPolynomial.eval (fun _ ↦ (1 : ℚ)) _ = _ at h1
    change MvPolynomial.eval (fun _ ↦ (1 : K)) _ = _ at h2
    change algebraMap ℚ K (MvPolynomial.eval (fun _ ↦ (1 : ℚ)) _) =
      MvPolynomial.eval (fun _ ↦ (1 : K)) _
    rw [h1, h2, map_natCast]
  rw [hev_rat] at hc
  simpa [map_mul, map_div₀, map_natCast, map_intCast] using hc

/-- Rectangular eq. (3.6) bridge connecting `rectContentProd N p` to `eval 1 (diagramSchurPoly)`
and `Module.finrank ℚ (spechtModule _)`. -/
theorem rectContentProd_eq_factorial_mul_eval_one_div_finrank (N p : ℕ) :
    rectContentProd N p =
      (Nat.factorial (p * N) : ℚ) *
        MvPolynomial.eval 1 (TauCeti.diagramSchurPoly p ℚ (YoungDiagram.rectangle p N)) /
        (Module.finrank ℚ
          (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition (YoungDiagram.rectangle p N))) :
          ℚ) := by
  rw [rectContentProd_eq_shiftedContentProd,
    YoungDiagram.cast_shiftedContentProd_eq_factorial_mul_eval_one_div_finrank
      (YoungDiagram.colLen_zero_rectangle_le p N)]
  nth_rw 1 [YoungDiagram.card_rectangle]

/-- Algebra-valued confluent specialization
`s_μ(t, …, t) = (dim V_μ / |μ|!) C_μ(p) t^{|μ|}`. -/
theorem aeval_const_diagramSchurPoly_algebra {K S : Type*} [Field K] [CharZero K] [Field S]
    [Algebra K S] {p : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ p) (t : S) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t) (TauCeti.diagramSchurPoly p K μ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : S) /
        (μ.card.factorial : S) * (μ.shiftedContentProd p : S) * t ^ μ.card := by
  rw [TauCeti.aeval_diagramSchurPoly]
  have hcard : ∀ T : TauCeti.BoundedSSYT p μ, (∏ i : Fin p, t ^ T.weight i) = t ^ μ.card :=
    fun T ↦ by rw [Finset.prod_pow_eq_pow_sum, TauCeti.BoundedSSYT.sum_weight]
  simp_rw [hcard, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h1 := eval_one_diagramSchurPoly_eq_finrank_mul_shiftedContentProd_div (K := S) hμ
  change MvPolynomial.eval (fun _ ↦ (1 : S)) (TauCeti.diagramSchurPoly p S μ) = _ at h1
  rw [TauCeti.eval_one_diagramSchurPoly_eq_card_boundedSSYT] at h1
  change ((Nat.card (TauCeti.BoundedSSYT p μ) : ℕ) : S) = _ at h1
  rw [h1]

/-- Confluent specialization `s_μ(t, …, t) = (dim V_μ / |μ|!) C_μ(p) t^{|μ|}`. -/
theorem aeval_const_diagramSchurPoly_eq_finrank_mul_shiftedContentProd {K : Type*} [Field K]
    [CharZero K] {p : ℕ} {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ p) (t : K) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t) (TauCeti.diagramSchurPoly p K μ) =
      (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition μ)) : K) /
        (μ.card.factorial : K) * (μ.shiftedContentProd p : K) * t ^ μ.card :=
  aeval_const_diagramSchurPoly_algebra hμ t

/-- Confluent Hermite expansion on a rectangle (Sec. 3, Prop. 3.4(a), eq. (3.7)). -/
theorem aeval_const_multivariateHermite_rectangle_eq_sum {K : Type*} [Field K] [CharZero K]
    {N : K} (hN : N ≠ 0) (p n : ℕ) (t : K) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateHermite N p (YoungDiagram.rectangle p n)) =
      (rectContentProd n p : K) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          (-(1 / (2 * N))) ^ ((p * n - ν.card) / 2) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : K) / (ν.card.factorial : K)) *
            (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle p n) ν p : K) *
            t ^ ν.card := by
  rw [MvPolynomial.multivariateHermite_eq_sum_diagramSchurPoly N
    (YoungDiagram.colLen_zero_rectangle_le p n), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ p :=
    (YoungDiagram.colLen_le_of_le hν_le 0).trans (YoungDiagram.colLen_zero_rectangle_le p n)
  rw [map_smul, smul_eq_mul, MvPolynomial.hermiteUpsCoeff_def,
    aeval_const_diagramSchurPoly_eq_finrank_mul_shiftedContentProd hν_col t,
    YoungDiagram.card_rectangle]
  by_cases hev : Even (p * n - ν.card)
  · rw [ite_eq_left hev]
    have hrect : ((YoungDiagram.rectangle p n).shiftedContentProd p : K) =
        (rectContentProd n p : K) := by
      have hq := congrArg (algebraMap ℚ K) (rectContentProd_eq_shiftedContentProd n p)
      simpa [map_intCast] using hq.symm
    have hCν_ne : (ν.shiftedContentProd p : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (YoungDiagram.shiftedContentProd_pos hν_col).ne'
    have h2N_ne : (2 * N) ≠ 0 := mul_ne_zero two_ne_zero hN
    have hpow : (-1 : K) ^ ((p * n - ν.card) / 2) *
          (2 * N) ^ (-(((p * n - ν.card) / 2 : ℕ) : ℤ)) =
        (-(1 / (2 * N))) ^ ((p * n - ν.card) / 2) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, neg_one_mul, one_div]
    rw [hrect]
    calc (-1 : K) ^ ((p * n - ν.card) / 2) *
            (2 * N) ^ (-(((p * n - ν.card) / 2 : ℕ) : ℤ)) *
            ((rectContentProd n p : K) / (ν.shiftedContentProd p : K)) *
            (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle p n) ν p : K) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : K) / (ν.card.factorial : K) *
              (ν.shiftedContentProd p : K) * t ^ ν.card)
        = (rectContentProd n p : K) *
            ((-1 : K) ^ ((p * n - ν.card) / 2) *
              (2 * N) ^ (-(((p * n - ν.card) / 2 : ℕ) : ℤ)) *
              ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
                (TauCeti.shapePartition ν)) : K) / (ν.card.factorial : K)) *
              (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle p n) ν p : K) *
              t ^ ν.card * ((ν.shiftedContentProd p : K) / (ν.shiftedContentProd p : K))) := by
            ring
      _ = _ := by rw [div_self hCν_ne, mul_one, hpow]
  · rw [ite_eq_right hev, zero_mul]
    have hodd : Odd ((YoungDiagram.rectangle p n).card - ν.card) := by
      rw [YoungDiagram.card_rectangle]
      exact Nat.not_even_iff_odd.mp hev
    rw [MvPolynomial.hermiteTransDet_eq_zero_of_odd_sub hν_le
      (YoungDiagram.colLen_zero_rectangle_le p n) hodd]
    simp

/-- **Prop. 3.4(a) (GUE exact moment expansion, eq. (3.7))**: for `1 ≤ N`, `p : ℕ`, and `t : ℂ`.
-/
theorem integral_det_pow_gaussianEnsemble_two_eq_sum {N : ℕ} (hN : 1 ≤ N) (p : ℕ) (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det) ^ p
        ∂(gaussianMatrixMeasure N) =
      (rectContentProd N p : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p N).subdiagrams,
          (-(1 / (2 * (N : ℂ)))) ^ ((p * N - ν.card) / 2) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
            (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle p N) ν p : ℂ) *
            t ^ ν.card := by
  have h := integral_prod_det_gaussianEnsemble_two_eq hN (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h]
  exact aeval_const_multivariateHermite_rectangle_eq_sum
    (Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hN)) p N t

/-- Even-moment `2 * p` GUE expansion expressed via `rectHermiteBoxDet`. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_eq_sum {N : ℕ} (hN : 1 ≤ N) (p : ℕ)
    (t : ℂ) :
    ∫ g, ((t • (1 : Matrix (Fin N) (Fin N) ℂ) - gaussianEnsemble 2 N g).det) ^ (2 * p)
        ∂(gaussianMatrixMeasure N) =
      (rectContentProd N (2 * p) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams,
          (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
            (rectHermiteBoxDet N p (fun k ↦ ν.rowLen k) : ℂ) * t ^ ν.card := by
  rw [integral_det_pow_gaussianEnsemble_two_eq_sum hN (2 * p) t]
  refine congrArg ((rectContentProd N (2 * p) : ℂ) * ·) (Finset.sum_congr rfl fun ν _ ↦ ?_)
  rw [rectHermiteBoxDet_eq_hermiteTransDet]

/-- **Eq. (4.3) (`t = 0` specialization for `2 * p`)**:
$\mathbb{E}_N^{(H)}[\det M^{2p}] = (-1/(2N))^{Np} C_{(N^{2p})}(2p) D^{(H)}_{(N^{2p}) 0}$. -/
theorem integral_det_pow_two_mul_gaussianEnsemble_two_zero {N : ℕ} (hN : 1 ≤ N) (p : ℕ) :
    ∫ g, (gaussianEnsemble 2 N g).det ^ (2 * p) ∂(gaussianMatrixMeasure N) =
      (-(1 / (2 * (N : ℂ)))) ^ (N * p) * (rectContentProd N (2 * p) : ℂ) *
        (rectHermiteBoxDet N p 0 : ℂ) := by
  have hdet : ∀ g, ((0 : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        gaussianEnsemble 2 N g).det ^ (2 * p) =
      (gaussianEnsemble 2 N g).det ^ (2 * p) := fun g ↦ by
    rw [zero_smul, zero_sub, Matrix.det_neg, Fintype.card_fin, mul_pow, ← pow_mul,
      show N * (2 * p) = 2 * (N * p) by ring, pow_mul, neg_one_sq, one_pow, one_mul]
  have h := integral_det_pow_two_mul_gaussianEnsemble_two_eq_sum hN p 0
  simp_rw [hdet] at h
  have hbot_card : (⊥ : YoungDiagram).card = 0 := by simp
  rw [h, Finset.sum_eq_single ⊥]
  · have hdim : (Module.finrank ℚ
        (TauCeti.spechtModule (R := ℚ) (TauCeti.shapePartition (⊥ : YoungDiagram))) : ℂ) = 1 := by
      have hev := eval_one_diagramSchurPoly_eq_finrank_mul_shiftedContentProd_div (K := ℂ)
        (n := 2 * p) (μ := ⊥) (by simp)
      have hfac0 : ((⊥ : YoungDiagram).card.factorial : ℂ) = 1 := by simp [hbot_card]
      rw [TauCeti.diagramSchurPoly_bot, map_one, hfac0, div_one,
        YoungDiagram.shiftedContentProd_bot, Int.cast_one, mul_one] at hev
      exact hev.symm
    have hrow0 : (fun k : Fin (2 * p) ↦ (⊥ : YoungDiagram).rowLen k) = 0 := by
      ext k; simp
    have hdiv0 : (2 * p * N - (⊥ : YoungDiagram).card) / 2 = N * p := by
      rw [hbot_card, Nat.sub_zero, show 2 * p * N = 2 * (N * p) by ring,
        Nat.mul_div_right _ two_pos]
    have hfac0 : ((⊥ : YoungDiagram).card.factorial : ℂ) = 1 := by simp [hbot_card]
    have hpow0 : (0 : ℂ) ^ (⊥ : YoungDiagram).card = 1 := by simp [hbot_card]
    rw [hdiv0, hdim, hfac0, div_one, mul_one, hrow0, hpow0, mul_one]
    ring
  · intro ν _ hne
    have hcard : ν.card ≠ 0 := fun hc ↦ hne (YoungDiagram.ext (Finset.card_eq_zero.mp hc))
    simp [zero_pow hcard]
  · intro hnot
    exact absurd (YoungDiagram.mem_subdiagrams.mpr bot_le) hnot

/-- **Eq. (4.22)**: expansion of
`∏_{j=0}^{2p-1} det(t_j - M)` in Schur polynomials `diagramSchurPoly (2 * p) ℂ ν`. -/
theorem integral_prod_det_two_mul_gaussianEnsemble_two_eq_sum_schur {N : ℕ} (hN : 1 ≤ N) (p : ℕ)
    (t : Fin (2 * p) → ℂ) :
    ∫ g, (∏ j : Fin (2 * p), ((t j) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        gaussianEnsemble 2 N g).det) ∂(gaussianMatrixMeasure N) =
      (rectContentProd N (2 * p) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle (2 * p) N).subdiagrams,
          (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) *
            (ν.shiftedContentProd (2 * p) : ℂ)⁻¹ *
            (rectHermiteBoxDet N p (fun k ↦ ν.rowLen k) : ℂ) *
            MvPolynomial.aeval t (TauCeti.diagramSchurPoly (2 * p) ℂ ν) := by
  rw [integral_prod_det_gaussianEnsemble_two_eq hN t,
    MvPolynomial.multivariateHermite_eq_sum_diagramSchurPoly (N : ℂ)
      (YoungDiagram.colLen_zero_rectangle_le (2 * p) N), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  rw [map_smul, smul_eq_mul, MvPolynomial.hermiteUpsCoeff_def, YoungDiagram.card_rectangle,
    rectHermiteBoxDet_eq_hermiteTransDet]
  by_cases hev : Even (2 * p * N - ν.card)
  · rw [ite_eq_left hev]
    have hrect : ((YoungDiagram.rectangle (2 * p) N).shiftedContentProd (2 * p) : ℂ) =
        (rectContentProd N (2 * p) : ℂ) := by
      have hq := congrArg (algebraMap ℚ ℂ) (rectContentProd_eq_shiftedContentProd N (2 * p))
      simpa [map_intCast] using hq.symm
    have hpow : (-1 : ℂ) ^ ((2 * p * N - ν.card) / 2) *
          (2 * (N : ℂ)) ^ (-(((2 * p * N - ν.card) / 2 : ℕ) : ℤ)) =
        (-(1 / (2 * (N : ℂ)))) ^ ((2 * p * N - ν.card) / 2) := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, neg_one_mul, one_div]
    rw [hrect, div_eq_mul_inv]
    calc (-1 : ℂ) ^ ((2 * p * N - ν.card) / 2) *
            (2 * (N : ℂ)) ^ (-(((2 * p * N - ν.card) / 2 : ℕ) : ℤ)) *
            ((rectContentProd N (2 * p) : ℂ) * (ν.shiftedContentProd (2 * p) : ℂ)⁻¹) *
            (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle (2 * p) N) ν (2 * p) : ℂ) *
            MvPolynomial.aeval t (TauCeti.diagramSchurPoly (2 * p) ℂ ν)
        = (rectContentProd N (2 * p) : ℂ) *
            (((-1 : ℂ) ^ ((2 * p * N - ν.card) / 2) *
              (2 * (N : ℂ)) ^ (-(((2 * p * N - ν.card) / 2 : ℕ) : ℤ))) *
              (ν.shiftedContentProd (2 * p) : ℂ)⁻¹ *
              (MvPolynomial.hermiteTransDet (YoungDiagram.rectangle (2 * p) N) ν (2 * p) : ℂ) *
              MvPolynomial.aeval t (TauCeti.diagramSchurPoly (2 * p) ℂ ν)) := by ring
      _ = _ := by rw [hpow]
  · rw [ite_eq_right hev, zero_mul]
    have hodd : Odd ((YoungDiagram.rectangle (2 * p) N).card - ν.card) := by
      rw [YoungDiagram.card_rectangle]
      exact Nat.not_even_iff_odd.mp hev
    rw [MvPolynomial.hermiteTransDet_eq_zero_of_odd_sub hν_le
      (YoungDiagram.colLen_zero_rectangle_le (2 * p) N) hodd]
    simp

/-- Confluent Laguerre expansion on a rectangle (Sec. 3, Prop. 3.4(b), eq. (3.8)). -/
theorem aeval_const_multivariateLaguerre_rectangle_eq_sum {N γ : ℝ} (hN : N ≠ 0) (hγ : -1 < γ)
    (p n : ℕ) (t : ℂ) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateLaguerre N γ p (YoungDiagram.rectangle p n)) =
      (-(1 / (2 * (N : ℂ)))) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-2 * (N : ℂ)) ^ ν.card / (ν.shiftedGammaProd p γ : ℂ)) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
            (MvPolynomial.laguerreTransDet (YoungDiagram.rectangle p n) ν p : ℂ) *
            t ^ ν.card := by
  rw [MvPolynomial.multivariateLaguerre_eq_sum_diagramSchurPoly hN hγ
    (YoungDiagram.colLen_zero_rectangle_le p n), map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ p :=
    (YoungDiagram.colLen_le_of_le hν_le 0).trans (YoungDiagram.colLen_zero_rectangle_le p n)
  have hcard_le : ν.card ≤ p * n := by
    have hc : ν.card ≤ (YoungDiagram.rectangle p n).card := Finset.card_le_card hν_le
    rwa [YoungDiagram.card_rectangle] at hc
  rw [map_smul, Algebra.smul_def, aeval_const_diagramSchurPoly_algebra hν_col t]
  have hG0 : ν.shiftedGammaProd p 0 =
      (⊥ : YoungDiagram).shiftedGammaProd p 0 * (ν.shiftedContentProd p : ℝ) := by
    have hdiv := YoungDiagram.shiftedGammaProd_zero_div_bot hν_col
    have hbot_ne : (⊥ : YoungDiagram).shiftedGammaProd p 0 ≠ 0 :=
      (YoungDiagram.shiftedGammaProd_pos p (by norm_num) ⊥).ne'
    field_simp [hbot_ne] at hdiv ⊢
    linarith
  have hbot_ne : ((⊥ : YoungDiagram).shiftedGammaProd p 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (YoungDiagram.shiftedGammaProd_pos p (by norm_num) ⊥).ne'
  have hCν_ne : (ν.shiftedContentProd p : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (YoungDiagram.shiftedContentProd_pos hν_col).ne'
  have hGν_ne : (ν.shiftedGammaProd p γ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (YoungDiagram.shiftedGammaProd_pos p hγ ν).ne'
  have h2N_ne : (2 * (N : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hN)
  have hpow : (-1 : ℂ) ^ (p * n - ν.card) *
        ((2 * (N : ℂ)) ^ (-((p * n - ν.card : ℕ) : ℤ))) =
      (-(1 / (2 * (N : ℂ)))) ^ (n * p) * (-2 * (N : ℂ)) ^ ν.card := by
    rw [zpow_neg, zpow_natCast, ← inv_pow, ← mul_pow, neg_one_mul, one_div]
    have hsplit : n * p = (p * n - ν.card) + ν.card := by
      rw [mul_comm n p, Nat.sub_add_cancel hcard_le]
    rw [hsplit, pow_add, mul_assoc, ← mul_pow]
    have hcan : (-(2 * (N : ℂ))⁻¹) * (-2 * (N : ℂ)) = 1 := by
      have hNc : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN
      field_simp [hNc]
    rw [hcan, one_pow, mul_one]
  change (MvPolynomial.laguerreUpsCoeff N γ p (YoungDiagram.rectangle p n) ν : ℂ) * _ = _
  rw [MvPolynomial.laguerreUpsCoeff_def, YoungDiagram.card_rectangle, hG0]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_zpow, Complex.ofReal_ratCast, Complex.ofReal_ofNat,
    Complex.ofReal_intCast]
  rw [hpow]
  field_simp [hbot_ne, hCν_ne, hGν_ne, h2N_ne]

/-- **Prop. 3.4(b) (LUE exact moment expansion, eq. (3.8))**: under
`opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n`. -/
theorem integral_prod_sub_const_opeEigenMeasure_lue_eq_sum {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ)
    (n p : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (t - (x i : ℂ))) ^ p
        ∂(opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n) =
      (-(1 / (2 * (N : ℂ)))) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-2 * (N : ℂ)) ^ ν.card / (ν.shiftedGammaProd p γ : ℂ)) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
            (MvPolynomial.laguerreTransDet (YoungDiagram.rectangle p n) ν p : ℂ) *
            t ^ ν.card := by
  have h := integral_prod_sub_opeEigenMeasure_lue hN hγ n p (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h]
  exact aeval_const_multivariateLaguerre_rectangle_eq_sum hN.ne' hγ p n t

/-- **Prop. 3.4(b) (LUE matrix law, eq. (3.8))**: for any Hermitian random matrix ensemble realizing
`opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n`. -/
theorem integral_det_pow_of_ordered_law_lue_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N γ : ℝ} (hN : 0 < N) (hγ : -1 < γ) {n p : ℕ}
    (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin n) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
    (hlaw : P.map (fun ω (i : Fin n) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) =
      (opeEigenMeasure (Set.Ioi 0) (lueWeight N γ) n).map
        (fun x (i : Fin n) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : ℂ) :
    ∫ ω, ((t • (1 : Matrix (Fin n) (Fin n) ℂ) - M ω).det) ^ p ∂P =
      (-(1 / (2 * (N : ℂ)))) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-2 * (N : ℂ)) ^ ν.card / (ν.shiftedGammaProd p γ : ℂ)) *
            ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) / (ν.card.factorial : ℂ)) *
            (MvPolynomial.laguerreTransDet (YoungDiagram.rectangle p n) ν p : ℂ) *
            t ^ ν.card := by
  have h := integral_prod_det_of_ordered_law_lue hN hγ M hM heig heig₀ hlaw (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h]
  exact aeval_const_multivariateLaguerre_rectangle_eq_sum hN.ne' hγ p n t

/-- Confluent Jacobi expansion on a rectangle (Sec. 3, Prop. 3.4(c), eq. (3.9)), under
`1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0` (automatic when `1 ≤ n`). -/
theorem aeval_const_multivariateJacobi_rectangle_eq_sum {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) {n : ℕ} (hcond : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0) (p : ℕ) (t : ℂ) :
    MvPolynomial.aeval (fun _ : Fin p ↦ t)
        (MvPolynomial.multivariateJacobi γ₁ γ₂ p (YoungDiagram.rectangle p n)) =
      ((∏ j ∈ Finset.Ico n (n + p), (Real.Gamma (2 * (j : ℝ) + γ₁ + γ₂ + 1))⁻¹ : ℝ) : ℂ) *
        (-1 : ℂ) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ₁ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-1 : ℂ) ^ ν.card / ((ν.card.factorial : ℂ) * (ν.shiftedGammaProd p γ₁ : ℂ))) *
            (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) *
            (MvPolynomial.jacobiUpsDet γ₁ γ₂ p (YoungDiagram.rectangle p n) ν : ℂ) *
            t ^ ν.card := by
  have hnonpole : ∀ j : Fin p,
      1 ≤ (YoungDiagram.rectangle p n).betaNumber p j ∨ γ₁ + γ₂ + 1 ≠ 0 := fun j ↦ by
    rcases hcond with hn | hne
    · left
      rw [YoungDiagram.betaNumber_def, YoungDiagram.rowLen_rectangle, ite_eq_left j.isLt]
      omega
    · exact Or.inr hne
  have hgam_prod :
      (∏ j : Fin p, (Real.Gamma
          (2 * ((YoungDiagram.rectangle p n).betaNumber p j : ℝ) + γ₁ + γ₂ + 1))⁻¹) =
        ∏ j ∈ Finset.Ico n (n + p), (Real.Gamma (2 * (j : ℝ) + γ₁ + γ₂ + 1))⁻¹ := by
    rw [← Equiv.prod_comp Fin.revPerm]
    have hbeta_rev : ∀ j : Fin p,
        ((YoungDiagram.rectangle p n).betaNumber p (Fin.revPerm j) : ℝ) = ((n + j.1 : ℕ) : ℝ) :=
      fun j ↦ by rw [Fin.revPerm_apply, betaNumber_rectangle_rev]
    simp_rw [hbeta_rev, Fin.prod_univ_eq_prod_range
      (fun j ↦ (Real.Gamma (2 * ((n + j : ℕ) : ℝ) + γ₁ + γ₂ + 1))⁻¹) p]
    rw [Finset.prod_Ico_eq_prod_range]
    simp
  rw [MvPolynomial.multivariateJacobi_eq_sum_diagramSchurPoly hγ₁ hγ₂
    (YoungDiagram.colLen_zero_rectangle_le p n) hnonpole, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν hν ↦ ?_
  have hν_le := YoungDiagram.mem_subdiagrams.mp hν
  have hν_col : ν.colLen 0 ≤ p :=
    (YoungDiagram.colLen_le_of_le hν_le 0).trans (YoungDiagram.colLen_zero_rectangle_le p n)
  rw [map_smul, Algebra.smul_def, aeval_const_diagramSchurPoly_algebra hν_col t]
  change (MvPolynomial.jacobiUpsCoeff γ₁ γ₂ p (YoungDiagram.rectangle p n) ν : ℂ) * _ = _
  rw [MvPolynomial.jacobiUpsCoeff_def, hgam_prod, YoungDiagram.card_rectangle]
  have hG0 : ν.shiftedGammaProd p 0 =
      (⊥ : YoungDiagram).shiftedGammaProd p 0 * (ν.shiftedContentProd p : ℝ) := by
    have hdiv := YoungDiagram.shiftedGammaProd_zero_div_bot hν_col
    have hbot_ne : (⊥ : YoungDiagram).shiftedGammaProd p 0 ≠ 0 :=
      (YoungDiagram.shiftedGammaProd_pos p (by norm_num) ⊥).ne'
    field_simp [hbot_ne] at hdiv ⊢
    linarith
  have hbot_ne : ((⊥ : YoungDiagram).shiftedGammaProd p 0 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (YoungDiagram.shiftedGammaProd_pos p (by norm_num) ⊥).ne'
  have hCν_ne : (ν.shiftedContentProd p : ℂ) ≠ 0 :=
    Int.cast_ne_zero.mpr (YoungDiagram.shiftedContentProd_pos hν_col).ne'
  have hGν_ne : (ν.shiftedGammaProd p γ₁ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (YoungDiagram.shiftedGammaProd_pos p hγ₁ ν).ne'
  have hfac_ne : (ν.card.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hG0]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_one, Complex.ofReal_intCast]
  rw [show p * n + ν.card = n * p + ν.card by ring, pow_add]
  generalize ((∏ j ∈ Finset.Ico n (n + p),
    (Real.Gamma (2 * (j : ℝ) + γ₁ + γ₂ + 1))⁻¹ : ℝ) : ℂ) = G
  field_simp [hbot_ne, hCν_ne, hGν_ne, hfac_ne]

/-- **Prop. 3.4(c) (JUE exact moment expansion, eq. (3.9))**: under
`opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n`. -/
theorem integral_prod_sub_const_opeEigenMeasure_jue_eq_sum {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁)
    (hγ₂ : -1 < γ₂) {n : ℕ} (hcond : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0) (p : ℕ) (t : ℂ) :
    ∫ x : Fin n → ℝ, (∏ i : Fin n, (t - (x i : ℂ))) ^ p
        ∂(opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n) =
      ((∏ j ∈ Finset.Ico n (n + p), (Real.Gamma (2 * (j : ℝ) + γ₁ + γ₂ + 1))⁻¹ : ℝ) : ℂ) *
        (-1 : ℂ) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ₁ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-1 : ℂ) ^ ν.card / ((ν.card.factorial : ℂ) * (ν.shiftedGammaProd p γ₁ : ℂ))) *
            (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) *
            (MvPolynomial.jacobiUpsDet γ₁ γ₂ p (YoungDiagram.rectangle p n) ν : ℂ) *
            t ^ ν.card := by
  have h := integral_prod_sub_opeEigenMeasure_jue hγ₁ hγ₂ n p (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h]
  exact aeval_const_multivariateJacobi_rectangle_eq_sum hγ₁ hγ₂ hcond p t

/-- **Prop. 3.4(c) (JUE matrix law, eq. (3.9))**: for any Hermitian random matrix ensemble realizing
`opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n`. -/
theorem integral_det_pow_of_ordered_law_jue_eq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {γ₁ γ₂ : ℝ} (hγ₁ : -1 < γ₁) (hγ₂ : -1 < γ₂) {n p : ℕ} (hcond : 1 ≤ n ∨ γ₁ + γ₂ + 1 ≠ 0)
    (M : Ω → Matrix (Fin n) (Fin n) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin n) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i))
    (hlaw : P.map (fun ω (i : Fin n) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin n).symm i)) =
      (opeEigenMeasure (Set.Icc 0 1) (jueWeight γ₁ γ₂) n).map
        (fun x (i : Fin n) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : ℂ) :
    ∫ ω, ((t • (1 : Matrix (Fin n) (Fin n) ℂ) - M ω).det) ^ p ∂P =
      ((∏ j ∈ Finset.Ico n (n + p), (Real.Gamma (2 * (j : ℝ) + γ₁ + γ₂ + 1))⁻¹ : ℝ) : ℂ) *
        (-1 : ℂ) ^ (n * p) *
        (((YoungDiagram.rectangle p n).shiftedGammaProd p γ₁ *
            (YoungDiagram.rectangle p n).shiftedGammaProd p 0 /
          (⊥ : YoungDiagram).shiftedGammaProd p 0 : ℝ) : ℂ) *
        ∑ ν ∈ (YoungDiagram.rectangle p n).subdiagrams,
          ((-1 : ℂ) ^ ν.card / ((ν.card.factorial : ℂ) * (ν.shiftedGammaProd p γ₁ : ℂ))) *
            (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
              (TauCeti.shapePartition ν)) : ℂ) *
            (MvPolynomial.jacobiUpsDet γ₁ γ₂ p (YoungDiagram.rectangle p n) ν : ℂ) *
            t ^ ν.card := by
  have h := integral_prod_det_of_ordered_law_jue hγ₁ hγ₂ M hM heig heig₀ hlaw (fun _ : Fin p ↦ t)
  simp only [Finset.prod_const, Finset.card_fin] at h
  rw [h]
  exact aeval_const_multivariateJacobi_rectangle_eq_sum hγ₁ hγ₂ hcond p t

end MomentExpansions

end Papers.arxiv_2106_11743

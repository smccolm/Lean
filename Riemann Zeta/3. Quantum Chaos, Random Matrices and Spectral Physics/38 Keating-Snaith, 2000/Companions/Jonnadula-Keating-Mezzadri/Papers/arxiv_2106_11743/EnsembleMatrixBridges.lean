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

public import PaperLib.Probability.RandomMatrixUniversality.GueEigenvalueDensity
public import Papers.arxiv_2106_11743.ClassicalEnsembles
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Basic

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.Positivity

/-!
# Random-Matrix Eigenvalue Expectation Bridges

This module bridges matrix-level expectations of characteristic polynomials and secular coefficients
against ordered-eigenvalue and GUE Gaussian matrix laws to orthogonal-polynomial ensemble integrals
against `opeEigenMeasure`, under standard Lean axioms.

## Main declarations

- **GUE matrix bridges (`TauCeti.Probability.gaussianEnsemble 2 N`)**:
  `lintegral_gaussianEnsemble_two_eigenvalues`, `integral_gaussianEnsemble_two_eigenvalues`,
  `integral_prod_det_gaussianEnsemble_two`, `integral_prod_secularCoeff_gaussianEnsemble_two`.
- **General Hermitian ordered-eigenvalue bridges**:
  `lintegral_eigenvalues_of_ordered_law_eq`, `integral_eigenvalues_of_ordered_law_eq`,
  `integral_prod_det_smul_one_sub_of_ordered_law`,
  `integral_prod_secularCoeff_of_ordered_law`.
-/

public section

namespace Papers.arxiv_2106_11743

open Finset MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped BigOperators ENNReal Polynomial

section Helpers

private lemma eigenvalues_eq_eigenvalues₀_comp_perm {N : ℕ} {M : Matrix (Fin N) (Fin N) ℂ}
    (hM : M.IsHermitian) :
    ∃ σ : Equiv.Perm (Fin N),
      hM.eigenvalues =
        (fun i : Fin N ↦ hM.eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) ∘ σ := by
  let e1 : Fin N ≃ Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm
  let e2 : Fin (Fintype.card (Fin N)) ≃ Fin N := finCongr (Fintype.card_fin N)
  refine ⟨e1.trans e2, ?_⟩
  ext i
  change hM.eigenvalues₀
      ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm i) =
    hM.eigenvalues₀ (finCongr (Fintype.card_fin N).symm (e2 (e1 i)))
  simp [e1, e2]

private lemma integral_real_of_lintegral_eigenvalues_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {s : Set ℝ} {w : ℝ → ℝ}
    {eig : Ω → (Fin N → ℝ)} (heig_meas : Measurable eig)
    (hl : ∀ (F : (Fin N → ℝ) → ℝ≥0∞), Measurable F →
      (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) →
      ∫⁻ ω, F (eig ω) ∂P = ∫⁻ x, F x ∂(opeEigenMeasure s w N))
    {f : (Fin N → ℝ) → ℝ} (hf_meas : Measurable f)
    (hf_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), f (x ∘ σ) = f x)
    (hf_int : Integrable f (opeEigenMeasure s w N)) :
    Integrable (fun ω ↦ f (eig ω)) P ∧
      ∫ ω, f (eig ω) ∂P = ∫ x, f x ∂(opeEigenMeasure s w N) := by
  have hf_meas_comp : Measurable (fun ω ↦ f (eig ω)) := hf_meas.comp heig_meas
  have hnorm_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), ‖f (x ∘ σ)‖ₑ = ‖f x‖ₑ := by
    intro σ x
    rw [hf_symm σ x]
  have hlint_norm : ∫⁻ ω, ‖f (eig ω)‖ₑ ∂P =
      ∫⁻ x, ‖f x‖ₑ ∂(opeEigenMeasure s w N) :=
    hl (fun x ↦ ‖f x‖ₑ) hf_meas.eNorm hnorm_symm
  have hfin : ∫⁻ ω, ‖f (eig ω)‖ₑ ∂P < ⊤ := by
    rw [hlint_norm]
    exact hf_int.2
  have hP_int : Integrable (fun ω ↦ f (eig ω)) P :=
    ⟨hf_meas_comp.aestronglyMeasurable, hfin⟩
  have hpos := hl (fun x ↦ ENNReal.ofReal (f x)) (ENNReal.measurable_ofReal.comp hf_meas)
    fun σ x ↦ by rw [hf_symm σ x]
  have hneg := hl (fun x ↦ ENNReal.ofReal (-f x)) (ENNReal.measurable_ofReal.comp hf_meas.neg)
    fun σ x ↦ by rw [hf_symm σ x]
  refine ⟨hP_int, ?_⟩
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hP_int,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf_int]
  change (∫⁻ ω, ENNReal.ofReal (f (eig ω)) ∂P).toReal -
      (∫⁻ ω, ENNReal.ofReal (-f (eig ω)) ∂P).toReal =
    (∫⁻ x, ENNReal.ofReal (f x) ∂(opeEigenMeasure s w N)).toReal -
      (∫⁻ x, ENNReal.ofReal (-f x) ∂(opeEigenMeasure s w N)).toReal
  rw [hpos, hneg]

private lemma integral_complex_of_lintegral_eigenvalues_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℕ} {s : Set ℝ} {w : ℝ → ℝ}
    {eig : Ω → (Fin N → ℝ)} (heig_meas : Measurable eig)
    (hl : ∀ (F : (Fin N → ℝ) → ℝ≥0∞), Measurable F →
      (∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) →
      ∫⁻ ω, F (eig ω) ∂P = ∫⁻ x, F x ∂(opeEigenMeasure s w N))
    {F : (Fin N → ℝ) → ℂ} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x)
    (hF_int : Integrable F (opeEigenMeasure s w N)) :
    Integrable (fun ω ↦ F (eig ω)) P ∧
      ∫ ω, F (eig ω) ∂P = ∫ x, F x ∂(opeEigenMeasure s w N) := by
  have hre := integral_real_of_lintegral_eigenvalues_eq heig_meas hl
    (Complex.continuous_re.measurable.comp hF_meas) (fun σ x ↦ by simp [hF_symm σ x]) hF_int.re
  have him := integral_real_of_lintegral_eigenvalues_eq heig_meas hl
    (Complex.continuous_im.measurable.comp hF_meas) (fun σ x ↦ by simp [hF_symm σ x]) hF_int.im
  have hnorm : ∫⁻ ω, ‖F (eig ω)‖ₑ ∂P = ∫⁻ x, ‖F x‖ₑ ∂(opeEigenMeasure s w N) :=
    hl (fun x ↦ ‖F x‖ₑ) hF_meas.eNorm (fun σ x ↦ by rw [hF_symm σ x])
  have hP_int : Integrable (fun ω ↦ F (eig ω)) P :=
    ⟨(hF_meas.comp heig_meas).aestronglyMeasurable, by
      change ∫⁻ ω, ‖F (eig ω)‖ₑ ∂P < ⊤
      rw [hnorm]
      exact hF_int.2⟩
  refine ⟨hP_int, ?_⟩
  apply Complex.ext
  · change Complex.reCLM (∫ ω, F (eig ω) ∂P) = Complex.reCLM (∫ x, F x ∂(opeEigenMeasure s w N))
    rw [← Complex.reCLM.integral_comp_comm hP_int, ← Complex.reCLM.integral_comp_comm hF_int]
    exact hre.2
  · change Complex.imCLM (∫ ω, F (eig ω) ∂P) = Complex.imCLM (∫ x, F x ∂(opeEigenMeasure s w N))
    rw [← Complex.imCLM.integral_comp_comm hP_int, ← Complex.imCLM.integral_comp_comm hF_int]
    exact him.2

private lemma continuous_eval_mvPolynomial_complex {N : ℕ} (P : MvPolynomial (Fin N) ℂ) :
    Continuous fun x : Fin N → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) P := by
  have hform : (fun x : Fin N → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) P) =
      fun x ↦ ∑ d ∈ P.support, P.coeff d * ∏ k ∈ d.support, ((x k : ℂ) ^ d k) := by
    ext x
    exact MvPolynomial.eval_eq (fun k ↦ (x k : ℂ)) P
  rw [hform]
  refine continuous_finsetSum P.support fun d _ ↦ ?_
  refine continuous_const.mul (continuous_finsetProd d.support fun k _ ↦ ?_)
  exact (Complex.continuous_ofReal.comp (continuous_apply k)).pow (d k)

private lemma measurable_sort_rev (N : ℕ) :
    Measurable (fun x : Fin N → ℝ ↦ fun i : Fin N ↦ x ((Tuple.sort x) (Fin.rev i))) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_of_Ici fun c ↦ ?_
  let j : Fin N := Fin.rev i
  have hpre : (fun x : Fin N → ℝ ↦ x ((Tuple.sort x) j)) ⁻¹' Set.Ici c =
      {x : Fin N → ℝ | (∑ k : Fin N, if x k < c then (1 : ℕ) else 0) ≤ j.1} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq]
    have hcard : (∑ k : Fin N, if x k < c then (1 : ℕ) else 0) =
        (Finset.univ.filter fun k : Fin N ↦ x (Tuple.sort x k) < c).card := by
      have hsum : (∑ k : Fin N, if x k < c then (1 : ℕ) else 0) =
          (Finset.univ.filter fun k : Fin N ↦ x k < c).card := by
        rw [Finset.card_filter]
      rw [hsum]
      refine Finset.card_bij (fun k _ ↦ (Tuple.sort x).symm k) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
        simpa using hk
      · intro k₁ _ k₂ _ h
        exact (Tuple.sort x).symm.injective h
      · intro q hq
        refine ⟨Tuple.sort x q, ?_, by simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq
    rw [hcard]
    have hmono : Monotone (x ∘ Tuple.sort x) := Tuple.monotone_sort x
    constructor
    · intro hle
      have hsub : (Finset.univ.filter fun k : Fin N ↦ x (Tuple.sort x k) < c) ⊆
          Finset.Iio j := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        simp only [Finset.mem_Iio]
        by_contra hkj
        have hjle : j ≤ k := not_lt.mp hkj
        have := hmono hjle
        change x (Tuple.sort x j) ≤ x (Tuple.sort x k) at this
        linarith
      exact (Finset.card_le_card hsub).trans (by simp [Fin.card_Iio])
    · intro hle
      by_contra hlt
      have hxc : x (Tuple.sort x j) < c := not_le.mp hlt
      have hsub : Finset.Iic j ⊆
          (Finset.univ.filter fun k : Fin N ↦ x (Tuple.sort x k) < c) := by
        intro k hk
        simp only [Finset.mem_Iic] at hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have := hmono hk
        change x (Tuple.sort x k) ≤ x (Tuple.sort x j) at this
        linarith
      have hcard_le := Finset.card_le_card hsub
      rw [Fin.card_Iic] at hcard_le
      omega
  rw [hpre]
  have hmeas_sum : Measurable fun x : Fin N → ℝ ↦ ∑ k : Fin N, if x k < c then (1 : ℕ) else 0 :=
    Finset.measurable_sum Finset.univ fun k _ ↦
      Measurable.ite (measurableSet_lt (measurable_pi_apply k) measurable_const)
        measurable_const measurable_const
  exact hmeas_sum measurableSet_Iic

end Helpers

/-! ### Gaussian Unitary Ensemble Matrix Bridge -/

section GueMatrixBridge

private lemma factorial_mul_prod_factorial_fin (N : ℕ) :
    (N.factorial : ℝ) * (∏ j : Fin N, (j.1.factorial : ℝ)) =
      ∏ j ∈ Finset.range N, ((j + 1).factorial : ℝ) := by
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (j.factorial : ℝ)) N]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ← ih]
    ring

private lemma detDensity_hermiteFunction_rescaled_eq {N : ℕ} (hN : 1 ≤ N) (u : Fin N → ℝ) :
    detDensity (rescaleOrtho (fun j : Fin N ↦ TauCeti.hermiteFunction j.val)
        ((Real.sqrt ((N : ℝ) / 2))⁻¹) 0) u =
      (opePartition Set.univ (gueWeight N) N)⁻¹ * opeWeight (gueWeight N) N u := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hs_pos : 0 < Real.sqrt ((N : ℝ) / 2) := Real.sqrt_pos.mpr (by positivity)
  have ha_pos : 0 < (Real.sqrt ((N : ℝ) / 2))⁻¹ := inv_pos.mpr hs_pos
  rw [detDensity_rescaleOrtho _ ha_pos 0 u]
  simp only [zero_add, inv_inv, detDensity_hermiteFunction_eq, gueUnscaledOrderedDensity_def,
    gueUnscaledNormConst_def]
  have harg : ∀ i : Fin N, Real.sqrt 2 * (Real.sqrt ((N : ℝ) / 2) * u i) = Real.sqrt N * u i := by
    intro i
    rw [← mul_assoc, ← Real.sqrt_mul two_pos.le, show (2 : ℝ) * ((N : ℝ) / 2) = N by ring]
  simp_rw [harg]
  have hsum : (-∑ i : Fin N, (Real.sqrt N * u i) ^ 2) / 2 =
      -∑ i : Fin N, (N : ℝ) * u i ^ 2 / 2 := by
    rw [neg_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, Real.sq_sqrt hNpos.le]
  have hvan : (tmVdmProd (fun i : Fin N ↦ Real.sqrt N * u i)) ^ 2 =
      (N : ℝ) ^ (N * (N - 1) / 2) * (vandermondeProd u) ^ 2 := by
    have htm : tmVdmProd (fun i : Fin N ↦ Real.sqrt N * u i) =
        (Real.sqrt N) ^ (N * (N - 1) / 2) * vandermondeProd u := by
      rw [vandermondeProd_eq_prod_Ioi, vandermondeProd_def]
      have hfactor :
          (∏ i : Fin N, ∏ j ∈ Finset.Ioi i, (Real.sqrt N * u i - Real.sqrt N * u j)) =
          ∏ i : Fin N, ∏ j ∈ Finset.Ioi i, Real.sqrt N * (u i - u j) := by
        refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
        ring
      have hcard_pairs : (∑ i : Fin N, (Finset.Ioi i).card) = N * (N - 1) / 2 := by
        have htot : 2 * ∑ i : Fin N, (Finset.Ioi i).card = N * (N - 1) := by
          have hs : ∀ i : Fin N, (Finset.Ioi i).card = N - 1 - i.1 := fun i ↦ by simp
          simp_rw [hs]
          have hsum_range : ∑ i : Fin N, (N - 1 - i.1) = ∑ k ∈ Finset.range N, k := by
            rw [Fin.sum_univ_eq_sum_range (fun k ↦ N - 1 - k) N,
              Finset.sum_range_reflect (fun k ↦ k) N]
          rw [hsum_range, Finset.sum_range_id]
          have hev : Even (N * (N - 1)) := Nat.even_mul_pred_self N
          rcases hev with ⟨u, hu⟩
          omega
        omega
      have hsprod : (∏ i : Fin N, ∏ _j ∈ Finset.Ioi i, Real.sqrt N) =
          (Real.sqrt N) ^ (N * (N - 1) / 2) := by
        simp only [Finset.prod_const]
        rw [Finset.prod_pow_eq_pow_sum, hcard_pairs]
      rw [hfactor]
      simp only [Finset.prod_mul_distrib]
      rw [hsprod]
    rw [htm, mul_pow, ← pow_mul, mul_comm (N * (N - 1) / 2) 2, pow_mul, Real.sq_sqrt hNpos.le]
  rw [hsum, hvan, opePartition_gue hNpos N, opeWeight_apply]
  have hpi : Real.exp (-∑ i : Fin N, (N : ℝ) * u i ^ 2 / 2) =
      ∏ i : Fin N, gueWeight N (u i) := by
    simp_rw [gueWeight_apply]
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
  rw [hpi]
  have hpow_fac :
      (Real.sqrt ((N : ℝ) / 2)) ^ N * (Real.sqrt 2) ^ N = (N : ℝ) ^ ((N : ℝ) / 2) := by
    rw [← mul_pow, ← Real.sqrt_mul (by positivity), show ((N : ℝ) / 2) * 2 = N by ring,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hNpos.le,
      show (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) / 2 by ring]
  have hN_pow : (N : ℝ) ^ ((N : ℝ) / 2) * (N : ℝ) ^ (N * (N - 1) / 2) =
      (N : ℝ) ^ ((N : ℝ) ^ 2 / 2) := by
    have hdiv2 : N * (N - 1) / 2 * 2 = N * (N - 1) :=
      Nat.div_mul_cancel (even_iff_two_dvd.mp (Nat.even_mul_pred_self N))
    have hdiv2_real : ((N * (N - 1) / 2 : ℕ) : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
      have hcast : ((N * (N - 1) / 2 : ℕ) : ℝ) * 2 = ((N * (N - 1) : ℕ) : ℝ) := by
        exact_mod_cast hdiv2
      rw [Nat.cast_mul, Nat.cast_pred hN] at hcast
      linarith
    rw [← Real.rpow_natCast (N : ℝ) (N * (N - 1) / 2), ← Real.rpow_add hNpos, hdiv2_real]
    congr 1
    ring
  have h2pi : (Real.sqrt (2 * Real.pi)) ^ N = (2 * Real.pi) ^ ((N : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      show (1 / 2 : ℝ) * (N : ℝ) = (N : ℝ) / 2 by ring]
  have h2pi_ne : (2 * Real.pi) ^ ((N : ℝ) / 2) ≠ 0 := by positivity
  have hN2_ne : (N : ℝ) ^ ((N : ℝ) ^ 2 / 2) ≠ 0 := by positivity
  have hfp_ne : (∏ j ∈ Finset.range N, ((j + 1).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  calc (Real.sqrt ((N : ℝ) / 2)) ^ N *
        ((N.factorial : ℝ)⁻¹ * (Real.sqrt 2) ^ N *
          (((Real.sqrt (2 * Real.pi)) ^ N * ∏ j : Fin N, (j.1.factorial : ℝ))⁻¹ *
            (∏ i : Fin N, gueWeight N (u i)) *
            ((N : ℝ) ^ (N * (N - 1) / 2) * vandermondeProd u ^ 2)))
      = ((Real.sqrt ((N : ℝ) / 2)) ^ N * (Real.sqrt 2) ^ N * (N : ℝ) ^ (N * (N - 1) / 2)) *
          ((Real.sqrt (2 * Real.pi)) ^ N)⁻¹ *
          ((N.factorial : ℝ) * ∏ j : Fin N, (j.1.factorial : ℝ))⁻¹ *
          (vandermondeProd u ^ 2 * ∏ i : Fin N, gueWeight N (u i)) := by ring
    _ = ((N : ℝ) ^ ((N : ℝ) ^ 2 / 2) * ((2 * Real.pi) ^ ((N : ℝ) / 2))⁻¹ *
          (∏ j ∈ Finset.range N, ((j + 1).factorial : ℝ))⁻¹) *
          (vandermondeProd u ^ 2 * ∏ i : Fin N, gueWeight N (u i)) := by
            rw [hpow_fac, hN_pow, h2pi, factorial_mul_prod_factorial_fin N]
    _ = ((2 * Real.pi) ^ ((N : ℝ) / 2) / (N : ℝ) ^ ((N : ℝ) ^ 2 / 2) *
          ∏ j ∈ Finset.range N, ((j + 1).factorial : ℝ))⁻¹ *
          (vandermondeProd u ^ 2 * ∏ i : Fin N, gueWeight N (u i)) := by
            field_simp [h2pi_ne, hN2_ne, hfp_ne]

/-- Lebesgue integral bridge for permutation-invariant measurable functions of the eigenvalues of
`TauCeti.Probability.gaussianEnsemble 2 N` against `opeEigenMeasure Set.univ (gueWeight N) N`. -/
theorem lintegral_gaussianEnsemble_two_eigenvalues {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) :
    ∫⁻ g, F (isHermitian_gaussianEnsemble 2 N g).eigenvalues ∂(gaussianMatrixMeasure N) =
      ∫⁻ x, F x ∂(opeEigenMeasure Set.univ (gueWeight N) N) := by
  have h1 :
      (∫⁻ g, F (isHermitian_gaussianEnsemble 2 N g).eigenvalues ∂(gaussianMatrixMeasure N)) =
        ∫⁻ g, F (fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ *
            (Real.sqrt ((N : ℝ) / 2) *
              (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀
                (finCongr (Fintype.card_fin N).symm i))) ∂(gaussianMatrixMeasure N) := by
    refine lintegral_congr fun g ↦ ?_
    rcases eigenvalues_eq_eigenvalues₀_comp_perm (isHermitian_gaussianEnsemble 2 N g) with ⟨σ, hσ⟩
    rw [hσ, hF_symm σ]
    congr 1
    ext i
    have hs_pos : 0 < Real.sqrt ((N : ℝ) / 2) :=
      Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) / 2)
    rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
  let G : (Fin N → ℝ) → ℝ≥0∞ := fun y ↦ F (fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i)
  have hG_meas : Measurable G :=
    hF_meas.comp (measurable_pi_iff.mpr fun i ↦ measurable_const.mul (measurable_pi_apply i))
  have hG_symm : ∀ (σ : Equiv.Perm (Fin N)) (y : Fin N → ℝ), G (y ∘ σ) = G y := fun σ y ↦ by
    dsimp only [G]
    exact hF_symm σ (fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * y i)
  rw [h1, lintegral_gue_rescaled_eigenvalues_eq_detDensity N hN hG_meas hG_symm]
  have h2 :
      (∫⁻ y : Fin N → ℝ,
          ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) y) *
            G y ∂volume) =
        ∫⁻ y : Fin N → ℝ,
          F (fun i ↦ (Real.sqrt ((N : ℝ) / 2))⁻¹ * (y i - 0)) *
            ENNReal.ofReal (detDensity (fun j : Fin N ↦ TauCeti.hermiteFunction j.val) y)
            ∂volume := by
    refine lintegral_congr fun y ↦ ?_
    simp [G, mul_comm]
  have hs_inv_pos : 0 < (Real.sqrt ((N : ℝ) / 2))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < (N : ℝ) / 2))
  rw [h2, lintegral_comp_affine_mul_detDensity _ hs_inv_pos 0 F]
  have hpi : (volume : Measure (Fin N → ℝ)) =
      Measure.pi fun _ : Fin N ↦ (volume : Measure ℝ).restrict Set.univ := by
    simp [Measure.restrict_univ]
    rfl
  have hdens_meas : Measurable (fun x : Fin N → ℝ ↦
      ENNReal.ofReal
        ((opePartition Set.univ (gueWeight N) N)⁻¹ * opeWeight (gueWeight N) N x)) := by
    refine ENNReal.measurable_ofReal.comp (measurable_const.mul ?_)
    have heq : opeWeight (gueWeight N) N = gbeWeight N 2 :=
      funext (opeWeight_gue_eq_gbeWeight N)
    rw [heq]
    exact (continuous_gbeWeight N two_pos).measurable
  rw [opeEigenMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      (by rw [← hpi]; exact hdens_meas.aemeasurable) hF_meas.aemeasurable, ← hpi]
  refine lintegral_congr fun u ↦ ?_
  rw [Pi.mul_apply, detDensity_hermiteFunction_rescaled_eq hN u, mul_comm]

private lemma measurable_eigenvalues_gaussianEnsemble_two (N : ℕ) :
    Measurable (fun g ↦ (isHermitian_gaussianEnsemble 2 N g).eigenvalues) := by
  have hcont_ge : Continuous (gaussianEnsemble 2 N) := by
    have heq : gaussianEnsemble 2 N =
        fun g ↦ ((Real.sqrt N)⁻¹ : ℝ) • unscaledGueMatrix N g :=
      funext (gaussianEnsemble_two_eq_smul_unscaled N)
    rw [heq]
    exact (continuous_const (y := ((Real.sqrt N)⁻¹ : ℝ))).smul (continuous_unscaledGueMatrix N)
  refine measurable_pi_iff.mpr fun i ↦ ?_
  change Measurable fun g ↦
    (isHermitian_gaussianEnsemble 2 N g).eigenvalues₀ ((Fintype.equivOfCardEq _).symm i)
  exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (Continuous.subtype_mk (f := gaussianEnsemble 2 N) hcont_ge
      (isHermitian_gaussianEnsemble 2 N)))).measurable

/-- Bochner integral bridge for complex permutation-invariant measurable functions of the
eigenvalues of `TauCeti.Probability.gaussianEnsemble 2 N`. -/
theorem integral_gaussianEnsemble_two_eigenvalues {N : ℕ} (hN : 1 ≤ N)
    {F : (Fin N → ℝ) → ℂ} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x)
    (hF_int : Integrable F (opeEigenMeasure Set.univ (gueWeight N) N)) :
    Integrable (fun g ↦ F (isHermitian_gaussianEnsemble 2 N g).eigenvalues)
        (gaussianMatrixMeasure N) ∧
      ∫ g, F (isHermitian_gaussianEnsemble 2 N g).eigenvalues ∂(gaussianMatrixMeasure N) =
        ∫ x, F x ∂(opeEigenMeasure Set.univ (gueWeight N) N) :=
  integral_complex_of_lintegral_eigenvalues_eq (measurable_eigenvalues_gaussianEnsemble_two N)
    (fun _ hFm hFs ↦ lintegral_gaussianEnsemble_two_eigenvalues hN hFm hFs)
    hF_meas hF_symm hF_int

/-- Matrix-expectation bridge for characteristic polynomial correlations in
`TauCeti.Probability.gaussianEnsemble 2 N` (`1 ≤ N`). -/
theorem integral_prod_det_gaussianEnsemble_two {N p : ℕ} (hN : 1 ≤ N) (t : Fin p → ℂ) :
    ∫ g, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin N) (Fin N) ℂ) -
        gaussianEnsemble 2 N g).det) ∂(gaussianMatrixMeasure N) =
      ∫ x, (∏ j : Fin p, ∏ i : Fin N, (t j - (x i : ℂ)))
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) := by
  let P : MvPolynomial (Fin N) ℂ :=
    ∏ j : Fin p, ∏ i : Fin N, (MvPolynomial.C (t j) - MvPolynomial.X i)
  let F : (Fin N → ℝ) → ℂ := fun x ↦ ∏ j : Fin p, ∏ i : Fin N, (t j - (x i : ℂ))
  have hF_eval : ∀ x : Fin N → ℝ, F x = MvPolynomial.aeval (fun i ↦ (x i : ℂ)) P := by
    intro x
    simp [F, P]
  have hF_meas : Measurable F := by
    refine Continuous.measurable ?_
    refine continuous_finsetProd Finset.univ fun j _ ↦
      continuous_finsetProd Finset.univ fun i _ ↦ ?_
    exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x := by
    intro σ x
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    exact Equiv.prod_comp σ fun i ↦ t j - (x i : ℂ)
  have hF_int : Integrable F (opeEigenMeasure Set.univ (gueWeight N) N) := by
    have hint := integrable_aeval_mvPolynomial_opeEigenMeasure MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg N x) (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) (N := N) P
    exact hint.congr (Filter.Eventually.of_forall fun x ↦ (hF_eval x).symm)
  have hbr := (integral_gaussianEnsemble_two_eigenvalues hN hF_meas hF_symm hF_int).2
  rw [← hbr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact det_smul_one_sub_eq_prod_eigenvalues (isHermitian_gaussianEnsemble 2 N g) (t j)

/-- Matrix-expectation bridge for products of secular coefficients in
`TauCeti.Probability.gaussianEnsemble 2 N` (`1 ≤ N`). -/
theorem integral_prod_secularCoeff_gaussianEnsemble_two {N l : ℕ} (hN : 1 ≤ N) (lam : Fin l → ℕ) :
    ∫ g, (∏ j : Fin l, secularCoeff (gaussianEnsemble 2 N g) (lam j))
        ∂(gaussianMatrixMeasure N) =
      ∫ x, (∏ j : Fin l,
          MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (lam j)))
        ∂(opeEigenMeasure Set.univ (gueWeight N) N) := by
  let P : MvPolynomial (Fin N) ℂ := ∏ j : Fin l, MvPolynomial.esymm (Fin N) ℂ (lam j)
  let F : (Fin N → ℝ) → ℂ := fun x ↦ MvPolynomial.aeval (fun k ↦ (x k : ℂ)) P
  have hF_meas : Measurable F := by
    refine Continuous.measurable ?_
    change Continuous fun x : Fin N → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) P
    exact continuous_eval_mvPolynomial_complex P
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x := by
    intro σ x
    dsimp only [F, P]
    simp only [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsym := MvPolynomial.esymm_isSymmetric (Fin N) ℂ (lam j) σ
    have heval := congrArg (MvPolynomial.aeval (fun k ↦ (x k : ℂ))) hsym
    simpa [MvPolynomial.aeval_rename, Function.comp_def] using heval
  have hF_int : Integrable F (opeEigenMeasure Set.univ (gueWeight N) N) :=
    integrable_aeval_mvPolynomial_opeEigenMeasure MeasurableSet.univ
      (fun x _ ↦ gueWeight_nonneg N x) (isMonicOrthogonalOn_gue (Nat.cast_pos.mpr hN)) P
  have hbr := (integral_gaussianEnsemble_two_eigenvalues hN hF_meas hF_symm hF_int).2
  have hFrhs : (fun x : Fin N → ℝ ↦ ∏ j : Fin l,
      MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (lam j))) = F := by
    ext x
    simp [F, P, map_prod]
  rw [hFrhs, ← hbr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  dsimp only [F, P]
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact secularCoeff_eq_esymm_eigenvalues (isHermitian_gaussianEnsemble 2 N g) (lam j)

end GueMatrixBridge

/-! ### General Hermitian Random-Matrix Ordered-Eigenvalue Law Bridge -/

section MatrixLawBridge

private lemma sort_rev_eq_comp_perm {N : ℕ} (x : Fin N → ℝ) :
    (fun i : Fin N ↦ x ((Tuple.sort x) (Fin.rev i))) =
      x ∘ ((Fin.revPerm (n := N)).trans (Tuple.sort x)) :=
  rfl

/-- Lebesgue integral bridge for any `N × N` Hermitian random matrix ensemble `M : Ω → Mat_N(ℂ)`
whose ordered eigenvalues `(hM ω).eigenvalues₀` match the sorted pushforward of
`opeEigenMeasure s w N`. -/
theorem lintegral_eigenvalues_of_ordered_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {s : Set ℝ} {w : ℝ → ℝ} (M : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ ω, (M ω).IsHermitian)
    (heig₀ : Measurable fun ω (i : Fin N) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hlaw : P.map (fun ω (i : Fin N) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) =
      (opeEigenMeasure s w N).map (fun x (i : Fin N) ↦ x ((Tuple.sort x) (Fin.rev i))))
    {F : (Fin N → ℝ) → ℝ≥0∞} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x) :
    ∫⁻ ω, F (hM ω).eigenvalues ∂P = ∫⁻ x, F x ∂(opeEigenMeasure s w N) := by
  have heq : (∫⁻ ω, F (hM ω).eigenvalues ∂P) =
      ∫⁻ ω, F (fun i ↦ (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) ∂P := by
    refine lintegral_congr fun ω ↦ ?_
    rcases eigenvalues_eq_eigenvalues₀_comp_perm (hM ω) with ⟨σ, hσ⟩
    rw [hσ, hF_symm σ]
  rw [heq, ← lintegral_map hF_meas heig₀, hlaw, lintegral_map hF_meas (measurable_sort_rev N)]
  refine lintegral_congr fun x ↦ ?_
  rw [sort_rev_eq_comp_perm, hF_symm]

/-- Bochner integral bridge for complex permutation-invariant measurable functions of the
eigenvalues of any Hermitian random matrix ensemble realizing `opeEigenMeasure s w N`. -/
theorem integral_eigenvalues_of_ordered_law_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} {s : Set ℝ} {w : ℝ → ℝ} (M : Ω → Matrix (Fin N) (Fin N) ℂ)
    (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin N) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hlaw : P.map (fun ω (i : Fin N) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) =
      (opeEigenMeasure s w N).map (fun x (i : Fin N) ↦ x ((Tuple.sort x) (Fin.rev i))))
    {F : (Fin N → ℝ) → ℂ} (hF_meas : Measurable F)
    (hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x)
    (hF_int : Integrable F (opeEigenMeasure s w N)) :
    Integrable (fun ω ↦ F (hM ω).eigenvalues) P ∧
      ∫ ω, F (hM ω).eigenvalues ∂P = ∫ x, F x ∂(opeEigenMeasure s w N) :=
  integral_complex_of_lintegral_eigenvalues_eq heig
    (fun _ hFm hFs ↦ lintegral_eigenvalues_of_ordered_law_eq M hM heig₀ hlaw hFm hFs)
    hF_meas hF_symm hF_int

/-- Matrix-expectation bridge for characteristic polynomial correlations of any Hermitian random
matrix ensemble realizing `opeEigenMeasure s w N`. -/
theorem integral_prod_det_smul_one_sub_of_ordered_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N p : ℕ} {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h)
    (M : Ω → Matrix (Fin N) (Fin N) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin N) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hlaw : P.map (fun ω (i : Fin N) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) =
      (opeEigenMeasure s w N).map (fun x (i : Fin N) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (t : Fin p → ℂ) :
    ∫ ω, (∏ j : Fin p, ((t j) • (1 : Matrix (Fin N) (Fin N) ℂ) - M ω).det) ∂P =
      ∫ x, (∏ j : Fin p, ∏ i : Fin N, (t j - (x i : ℂ))) ∂(opeEigenMeasure s w N) := by
  let Q : MvPolynomial (Fin N) ℂ :=
    ∏ j : Fin p, ∏ i : Fin N, (MvPolynomial.C (t j) - MvPolynomial.X i)
  let F : (Fin N → ℝ) → ℂ := fun x ↦ ∏ j : Fin p, ∏ i : Fin N, (t j - (x i : ℂ))
  have hF_meas : Measurable F := by
    refine Continuous.measurable ?_
    refine continuous_finsetProd Finset.univ fun j _ ↦
      continuous_finsetProd Finset.univ fun i _ ↦ ?_
    exact continuous_const.sub (Complex.continuous_ofReal.comp (continuous_apply i))
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x := fun σ x ↦
    Finset.prod_congr rfl fun j _ ↦ Equiv.prod_comp σ fun i ↦ t j - (x i : ℂ)
  have hF_int : Integrable F (opeEigenMeasure s w N) :=
    (integrable_aeval_mvPolynomial_opeEigenMeasure hs hw hO Q).congr
      (Filter.Eventually.of_forall fun x ↦ by simp [F, Q])
  have hbr := (integral_eigenvalues_of_ordered_law_eq M hM heig heig₀ hlaw hF_meas hF_symm hF_int).2
  rw [← hbr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact det_smul_one_sub_eq_prod_eigenvalues (hM ω) (t j)

/-- Matrix-expectation bridge for products of secular coefficients of any Hermitian random matrix
ensemble realizing `opeEigenMeasure s w N`. -/
theorem integral_prod_secularCoeff_of_ordered_law {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N l : ℕ} {s : Set ℝ} {w : ℝ → ℝ} {φ : ℕ → ℝ[X]} {h : ℕ → ℝ}
    (hs : MeasurableSet s) (hw : ∀ x ∈ s, 0 ≤ w x)
    (hO : Polynomial.IsMonicOrthogonalOn s w φ h)
    (M : Ω → Matrix (Fin N) (Fin N) ℂ) (hM : ∀ ω, (M ω).IsHermitian)
    (heig : Measurable fun ω ↦ (hM ω).eigenvalues)
    (heig₀ : Measurable fun ω (i : Fin N) ↦
      (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i))
    (hlaw : P.map (fun ω (i : Fin N) ↦
        (hM ω).eigenvalues₀ (finCongr (Fintype.card_fin N).symm i)) =
      (opeEigenMeasure s w N).map (fun x (i : Fin N) ↦ x ((Tuple.sort x) (Fin.rev i))))
    (lam : Fin l → ℕ) :
    ∫ ω, (∏ j : Fin l, secularCoeff (M ω) (lam j)) ∂P =
      ∫ x, (∏ j : Fin l,
          MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (lam j)))
        ∂(opeEigenMeasure s w N) := by
  let Q : MvPolynomial (Fin N) ℂ := ∏ j : Fin l, MvPolynomial.esymm (Fin N) ℂ (lam j)
  let F : (Fin N → ℝ) → ℂ := fun x ↦ MvPolynomial.aeval (fun k ↦ (x k : ℂ)) Q
  have hF_meas : Measurable F := by
    refine Continuous.measurable ?_
    change Continuous fun x : Fin N → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) Q
    exact continuous_eval_mvPolynomial_complex Q
  have hF_symm : ∀ (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ), F (x ∘ σ) = F x := by
    intro σ x
    dsimp only [F, Q]
    simp only [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hsym := MvPolynomial.esymm_isSymmetric (Fin N) ℂ (lam j) σ
    have heval := congrArg (MvPolynomial.aeval (fun k ↦ (x k : ℂ))) hsym
    simpa [MvPolynomial.aeval_rename, Function.comp_def] using heval
  have hF_int : Integrable F (opeEigenMeasure s w N) :=
    integrable_aeval_mvPolynomial_opeEigenMeasure hs hw hO Q
  have hbr := (integral_eigenvalues_of_ordered_law_eq M hM heig heig₀ hlaw hF_meas hF_symm hF_int).2
  have hFrhs : (fun x : Fin N → ℝ ↦ ∏ j : Fin l,
      MvPolynomial.aeval (fun k ↦ (x k : ℂ)) (MvPolynomial.esymm (Fin N) ℂ (lam j))) = F := by
    ext x
    simp [F, Q, map_prod]
  rw [hFrhs, ← hbr]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
  dsimp only [F, Q]
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  exact secularCoeff_eq_esymm_eigenvalues (hM ω) (lam j)

end MatrixLawBridge

end Papers.arxiv_2106_11743

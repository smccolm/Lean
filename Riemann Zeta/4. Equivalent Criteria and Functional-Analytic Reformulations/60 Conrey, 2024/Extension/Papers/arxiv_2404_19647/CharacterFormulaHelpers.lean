module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2404_19647.Defs
public import Papers.arxiv_2404_19647.ExplicitFormulaHelpers
public import Papers.arxiv_2404_19647.ZetaKernel

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Papers.arxiv_2404_19647.MellinLemmas
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Conrey, "Character Sums and the
   Riemann Hypothesis", arXiv:2404.19647, https://arxiv.org/abs/2404.19647. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Analytic Helpers for Character Sum Explicit Formula (`arXiv:2404.19647`)

Analytic continuation, functional-equation, vertical-strip growth bounds, and Bochner vertical
integral helpers supporting Theorem 4 of Brian Conrey's paper *"Character Sums and the Riemann
Hypothesis"* (`arXiv:2404.19647`, compiled lines 134–138 and 317–336), reusing `cosDivNegOne`
and its API from `Papers/arxiv_2404_19647/ExplicitFormulaHelpers.lean`:

- `exists_norm_conreyXKern_le_strip_any`, `conreyXKern_eq_cosDivNegOne`: vertical-strip Stirling
  decay bound on any strip `a₀ ≤ Re s ≤ a₁ < 1` and desingularized expression of
  `conreyXKern s` via `cosDivNegOne` and `Γ(s + 2)`.
- `conrey_functional_eq_gamma_factor`, `conrey_integrand_functional_eq`: gamma-factor identity
  and functional equation for `L(1 - u, χ_q) * conreyXKern (-u)`.
- `conrey_integrand_bound_strip`: uniform `|t| ^ (-1/4)` growth bound for
  `L(s + 1, χ_q) * conreyXKern s` across `-3/2 ≤ Re s ≤ 1/4` (`|t| ≥ 2`).
- `verticalIntegrable_bound_of_rpow`: general `|t| ^ (-r)` (`r > 1`) vertical integrability
  criterion.
- `integrable_inv_quarter_three_quarter`, `integral_inv_quarter_three_quarter`,
  `integrable_inv_neg_three_half_five_half`, `integral_inv_neg_three_half_five_half`: residue
  integrability and vertical-line evaluations of `(s * (1 - s))⁻¹` at `Re s = 1/4` and `-3/2`.
- `integrable_conreyFq_vertical`, `conreyFq_eq_verticalIntegral`: integrability and vertical
  Mellin integral representation of `f_q(x)` along `Re s = 1/4`.
- `integrable_conreySq_vertical`, `conreySq_verticalIntegral`: integrability along `Re s = -3/2`
  and Bochner vertical-line evaluation of `S_q(q x)` along `Re u = 3/2`.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L317–330: `exists_norm_conreyXKern_le_strip_any`, `conreyXKern_eq_cosDivNegOne`,
  `conrey_functional_eq_gamma_factor`, `conrey_integrand_functional_eq`,
  `conrey_integrand_bound_strip`, `conreyFq_eq_verticalIntegral`, `conreySq_verticalIntegral`.
-/

public section

namespace Papers.arxiv_2404_19647

open Complex Filter MeasureTheory Real Set
open scoped LSeries.notation Topology

/-! ### 1. Kernel decay bounds and desingularized representation -/

private lemma norm_cos_pi_div_two_le_char (s : ℂ) :
    ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi * |s.im| / 2) := by
  rw [Complex.cos]
  have him1 : ((Real.pi : ℂ) * s / 2 * Complex.I).re = -(Real.pi * s.im / 2) := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  have him2 : (-((Real.pi : ℂ) * s / 2) * Complex.I).re = Real.pi * s.im / 2 := by
    simp [Complex.mul_re, Complex.div_ofNat_re]
  calc ‖(Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I) +
        Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I)) / 2‖
      ≤ (‖Complex.exp ((Real.pi : ℂ) * s / 2 * Complex.I)‖ +
          ‖Complex.exp (-((Real.pi : ℂ) * s / 2) * Complex.I)‖) / 2 := by
        rw [norm_div, Complex.norm_ofNat]; gcongr; exact norm_add_le _ _
    _ = (Real.exp (-(Real.pi * s.im / 2)) + Real.exp (Real.pi * s.im / 2)) / 2 := by
        rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
    _ ≤ (Real.exp (Real.pi * |s.im| / 2) + Real.exp (Real.pi * |s.im| / 2)) / 2 := by
        have h1 := neg_le_abs s.im; have h2 := le_abs_self s.im
        gcongr; nlinarith [Real.pi_pos]
    _ = Real.exp (Real.pi * |s.im| / 2) := by ring

private lemma norm_jacobiSym_le_one (n q : ℕ) : ‖(jacobiSym n q : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  rcases jacobiSym.trichotomy n q with h | h | h <;> simp [h]

private lemma norm_LFunction_conreyChar_le_of_one_lt_re {q : ℕ} [NeZero q]
    {u : ℂ} (hu : 1 < u.re) :
    ‖(conreyChar q).LFunction u‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-u.re) := by
  rw [(conreyChar q).LFunction_eq_LSeries hu, LSeries]
  have hbd : ∀ n : ℕ,
      ‖LSeries.term (fun k : ℕ ↦ (conreyChar q k : ℂ)) u n‖ ≤ (n : ℝ) ^ (-u.re) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [Real.zero_rpow (by linarith : -u.re ≠ 0)]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [LSeries.term_of_ne_zero hn, norm_div, conreyChar_apply_nat,
        show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
      exact mul_le_of_le_one_left (Real.rpow_nonneg hn_pos.le _) (norm_jacobiSym_le_one n q)
  have hmaj : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-u.re)) := Real.summable_nat_rpow.mpr (by linarith)
  have hsum : Summable (fun n : ℕ ↦ ‖LSeries.term (fun k : ℕ ↦ (conreyChar q k : ℂ)) u n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd hmaj
  exact (norm_tsum_le_tsum_norm hsum).trans (Summable.tsum_le_tsum hbd hsum hmaj)

private lemma integrable_inv_three_halves_sq_add_sq :
    Integrable (fun t : ℝ ↦ ((3 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹) volume := by
  have heq : (fun t : ℝ ↦ ((3 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹) =
      fun t ↦ (4 / 9 : ℝ) * (1 + ((2 / 3 : ℝ) * t) ^ 2)⁻¹ := by ext t; field_simp; norm_num
  rw [heq]
  exact (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (2 / 3 : ℝ) ≠ 0)).const_mul _

private lemma three_halves_sq_add_sq_le_norm (t : ℝ) :
    (3 / 2 : ℝ) ^ 2 + t ^ 2 ≤
      ‖((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)‖ := by
  rw [norm_mul]
  have h1 : Real.sqrt ((3 / 2 : ℝ) ^ 2 + t ^ 2) ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
    rw [show (3 / 2 : ℂ) + (t : ℂ) * Complex.I = ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I by
      norm_num, Complex.norm_add_mul_I]
  have h2 : Real.sqrt ((3 / 2 : ℝ) ^ 2 + t ^ 2) ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1‖ := by
    rw [show (3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1 =
        ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I by push_cast; ring, Complex.norm_add_mul_I]
    exact Real.sqrt_le_sqrt (by nlinarith)
  calc (3 / 2 : ℝ) ^ 2 + t ^ 2
      = Real.sqrt ((3 / 2 : ℝ) ^ 2 + t ^ 2) * Real.sqrt ((3 / 2 : ℝ) ^ 2 + t ^ 2) :=
        (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I‖ * ‖(3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1‖ :=
        mul_le_mul h1 h2 (Real.sqrt_nonneg _) (norm_nonneg _)

private lemma summable_integral_norm_of_rpow_factor {F : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {K p : ℝ}
    (hp : 1 < p) (hg_int : Integrable g volume)
    (hF_int : ∀ n, Integrable (F n) volume)
    (hF_bd : ∀ n t, ‖F n t‖ ≤ (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-p)) * (K * g t)) :
    Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖F n t‖) := by
  have hzeta : Summable (fun n : ℕ ↦ ((n : ℝ) ^ p)⁻¹) :=
    (Real.summable_nat_rpow_inv (p := p)).mpr hp
  have hpow : Summable (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-p)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by
      split_ifs
      · exact le_rfl
      · exact Real.rpow_nonneg (Nat.cast_nonneg n) _) (fun n ↦ ?_) hzeta
    rcases eq_or_ne n 0 with rfl | hn
    · simp [show p ≠ 0 by linarith]
    · rw [ite_eq_right (fun h ↦ (hn h).elim), Real.rpow_neg (Nat.cast_nonneg n)]
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (hpow.mul_right (K * ∫ t : ℝ, g t))
  calc ∫ t : ℝ, ‖F n t‖
      ≤ ∫ t : ℝ, (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-p)) * (K * g t) :=
        integral_mono (hF_int n).norm ((hg_int.const_mul K).const_mul _) (hF_bd n)
    _ = (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-p)) * (K * ∫ t : ℝ, g t) := by
        rw [integral_const_mul, integral_const_mul]

/-- Vertical-strip Stirling bound for `conreyXKern` on any strip `a₀ ≤ Re s ≤ a₁ < 1`. -/
theorem exists_norm_conreyXKern_le_strip_any {a₀ a₁ : ℝ} (ha₁ : a₁ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (σ - 3 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hGam⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  refine ⟨2 * (2 * Real.pi) ^ (-a₀) * c₂, by positivity, fun σ hσ t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 := fun h ↦ by
    have hre := congrArg Complex.re h; simp [s] at hre; linarith [hσ.2]
  rw [conreyXKern_eq_div hs_ne, conreyX_one_sub, norm_div]
  have h2pi_pow : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ (2 * Real.pi) ^ (-a₀) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), show (-s).re = -σ by simp [s]]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (neg_le_neg hσ.1)
  have hGam_bd := (hGam σ hσ t ht).2
  have hcos_bd : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    simpa [show s.im = t by simp [s]] using norm_cos_pi_div_two_le_char s
  have hden_ge : |t| ≤ ‖1 - s‖ := by
    simpa [show (1 - s).im = -t by simp [s], abs_neg] using Complex.abs_im_le_norm (1 - s)
  have ht0 : 0 < |t| := by linarith
  have hnum : ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
      Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤
      2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
        ≤ 2 * (2 * Real.pi) ^ (-a₀) *
            (c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
            Real.exp (Real.pi * |t| / 2) := by gcongr
      _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) *
            (Real.exp (-Real.pi * |t| / 2) * Real.exp (Real.pi * |t| / 2)) := by ring
      _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) := by
          rw [← Real.exp_add, show -Real.pi * |t| / 2 + Real.pi * |t| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  calc ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2)‖ / ‖1 - s‖
      ≤ (2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2)) / |t| :=
        div_le_div₀ (by positivity) hnum ht0 hden_ge
    _ = 2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 3 / 2) := by
        rw [mul_div_assoc, ← Real.rpow_sub_one ht0.ne']; congr 2; ring

/-- Desingularized representation of `conreyXKern s` away from `{0, 1, -1}` via `cosDivNegOne`
and `Complex.Gamma (s + 2)`. -/
theorem conreyXKern_eq_cosDivNegOne {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (hsm1 : s ≠ -1) :
    conreyXKern s =
      (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 2) * cosDivNegOne s) /
        (s * (1 - s)) := by
  have hs1p : s + 1 ≠ 0 := fun h ↦ hsm1 (by linear_combination h)
  have hG1 : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hG2 : Complex.Gamma (s + 2) = (s + 1) * Complex.Gamma (s + 1) := by
    rw [show s + 2 = (s + 1) + 1 by ring, Complex.Gamma_add_one (s + 1) hs1p]
  rw [conreyXKern_eq_div hs1, conreyX_one_sub, cosDivNegOne_eq_div hsm1, hG2, hG1]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, hs1p, h1s]

/-! ### 2. Functional equation and uniform strip bound (`L317–330`) -/

/-- Gamma-factor identity `(Γ_ℝ(u + 1) / Γ_ℝ(2 - u)) * X(1 + u) / (1 + u) = -2π / (u(u + 1))`. -/
theorem conrey_functional_eq_gamma_factor {u : ℂ} (hu : ∀ k : ℤ, u ≠ k) :
    (Complex.Gammaℝ (u + 1) / Complex.Gammaℝ (2 - u)) * conreyX (1 + u) / (1 + u) =
      -2 * (Real.pi : ℂ) / (u * (u + 1)) := by
  have hu0 : u ≠ 0 := by simpa using hu 0
  have hu1 : 1 + u ≠ 0 := fun h ↦ hu (-1) (by linear_combination h)
  have hu1' : u + 1 ≠ 0 := by rwa [add_comm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * u) ≠ 0 := fun hsin ↦ by
    rw [Complex.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    exact hu k (mul_left_cancel₀ hpi (by linear_combination hk))
  have hsin_dbl : Complex.sin ((Real.pi : ℂ) * u) =
      2 * Complex.sin ((Real.pi : ℂ) * u / 2) * Complex.cos ((Real.pi : ℂ) * u / 2) := by
    simpa [two_mul] using Complex.sin_two_mul ((Real.pi : ℂ) * u / 2)
  have hsin_half_ne : Complex.sin ((Real.pi : ℂ) * u / 2) ≠ 0 := fun h ↦ by
    rw [h, mul_zero, zero_mul] at hsin_dbl; exact hsin_ne hsin_dbl
  have hcos_half_ne : Complex.cos ((Real.pi : ℂ) * u / 2) ≠ 0 := fun h ↦ by
    rw [h, mul_zero] at hsin_dbl; exact hsin_ne hsin_dbl
  have hGam_half_ne : Complex.Gamma (u / 2) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
    hu (-(2 * (n : ℤ))) (by push_cast; linear_combination 2 * hn)
  have hGam_one_sub_half_ne : Complex.Gamma (1 - u / 2) ≠ 0 := Complex.Gamma_ne_zero fun n hn ↦
    hu (2 + 2 * (n : ℤ)) (by push_cast; linear_combination -2 * hn)
  have hrefl_half : Complex.Gamma (u / 2) * Complex.Gamma (1 - u / 2) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * (u / 2)) :=
    Complex.Gamma_mul_Gamma_one_sub (u / 2)
  have hdup : Complex.Gamma (u / 2) * Complex.Gamma ((u + 1) / 2) =
      Complex.Gamma u * (2 : ℂ) ^ (1 - u) * ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    have hd := Complex.Gamma_mul_Gamma_add_half (u / 2)
    rwa [show u / 2 + 1 / 2 = (u + 1) / 2 by ring, show 2 * (u / 2) = u by ring] at hd
  have hGneg : Complex.Gamma (1 - u) = -u * Complex.Gamma (-u) := by
    simpa [sub_eq_add_neg, add_comm] using Complex.Gamma_add_one (-u) (neg_ne_zero.mpr hu0)
  have hsqrt_pi_sq : ((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ) =
      (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  have hpi_pow : (Real.pi : ℂ) ^ (-(u + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - u) / 2) =
      (Real.pi : ℂ) ^ (1 / 2 - u) := by
    rw [← Complex.cpow_sub _ _ hpi]; congr 1; ring
  have h2pi_pow : (2 * (Real.pi : ℂ)) ^ u * (2 : ℂ) ^ (1 - u) * (Real.pi : ℂ) ^ (1 / 2 - u) =
      2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (2 : ℂ) * (Real.pi : ℂ) = ((2 : ℝ) : ℂ) * (Real.pi : ℂ) by norm_cast,
      Complex.mul_cpow_ofReal_nonneg zero_le_two Real.pi_pos.le u]
    calc ((2 : ℝ) : ℂ) ^ u * (Real.pi : ℂ) ^ u * (2 : ℂ) ^ (1 - u) * (Real.pi : ℂ) ^ (1 / 2 - u)
        = ((2 : ℂ) ^ u * (2 : ℂ) ^ (1 - u)) *
            ((Real.pi : ℂ) ^ u * (Real.pi : ℂ) ^ (1 / 2 - u)) := by norm_cast; ring
      _ = (2 : ℂ) ^ (u + (1 - u)) * (Real.pi : ℂ) ^ (u + (1 / 2 - u)) := by
          rw [Complex.cpow_add _ _ two_ne_zero, Complex.cpow_add _ _ hpi]
      _ = 2 * (Real.pi : ℂ) ^ (1 / 2 : ℂ) := by
          rw [show u + (1 - u) = (1 : ℂ) by ring, show u + (1 / 2 - u) = (1 / 2 : ℂ) by ring,
            Complex.cpow_one]
  have hpi_half : (Real.pi : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt Real.pi : ℝ) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le, Real.sqrt_eq_rpow]
  have hGam_ratio : Complex.Gamma ((u + 1) / 2) / Complex.Gamma (1 - u / 2) =
      Complex.Gamma u * (2 : ℂ) ^ (1 - u) * ((Real.sqrt Real.pi : ℝ) : ℂ) *
        Complex.sin ((Real.pi : ℂ) * u / 2) / (Real.pi : ℂ) := by
    have h1 : Complex.Gamma ((u + 1) / 2) / Complex.Gamma (1 - u / 2) =
        (Complex.Gamma (u / 2) * Complex.Gamma ((u + 1) / 2)) /
          (Complex.Gamma (u / 2) * Complex.Gamma (1 - u / 2)) := by
      field_simp [hGam_half_ne, hGam_one_sub_half_ne]
    rw [h1, hdup, hrefl_half, show (Real.pi : ℂ) * (u / 2) = (Real.pi : ℂ) * u / 2 by ring]
    field_simp [hpi, hsin_half_ne]
  have hGam_prod : Complex.Gamma u * Complex.Gamma (-u) =
      -(Real.pi : ℂ) / (u * (2 * Complex.sin ((Real.pi : ℂ) * u / 2) *
        Complex.cos ((Real.pi : ℂ) * u / 2))) := by
    rw [← hsin_dbl]
    have h1 : Complex.Gamma u * (-u * Complex.Gamma (-u)) =
        (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * u) := by
      rw [← hGneg]; exact Complex.Gamma_mul_Gamma_one_sub u
    field_simp [hu0, hsin_ne] at h1 ⊢
    linear_combination -h1
  have hstep : (2 * (Real.pi : ℂ)) ^ u * (2 : ℂ) ^ (1 - u) * (Real.pi : ℂ) ^ (1 / 2 - u) =
      2 * ((Real.sqrt Real.pi : ℝ) : ℂ) := by rw [h2pi_pow, hpi_half]
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def, show (2 - u) / 2 = 1 - u / 2 by ring,
    show conreyX (1 + u) = conreyX (1 - (-u)) by ring_nf, conreyX_one_sub, neg_neg,
    show (Real.pi : ℂ) * (-u) / 2 = -((Real.pi : ℂ) * u / 2) by ring, Complex.cos_neg]
  calc ((Real.pi : ℂ) ^ (-(u + 1) / 2) * Complex.Gamma ((u + 1) / 2) /
          ((Real.pi : ℂ) ^ (-(2 - u) / 2) * Complex.Gamma (1 - u / 2))) *
        (2 * (2 * (Real.pi : ℂ)) ^ u * Complex.Gamma (-u) *
          Complex.cos ((Real.pi : ℂ) * u / 2)) / (1 + u)
      = ((Real.pi : ℂ) ^ (-(u + 1) / 2) / (Real.pi : ℂ) ^ (-(2 - u) / 2)) *
          (Complex.Gamma ((u + 1) / 2) / Complex.Gamma (1 - u / 2)) *
          (2 * (2 * (Real.pi : ℂ)) ^ u * Complex.Gamma (-u) *
            Complex.cos ((Real.pi : ℂ) * u / 2)) / (1 + u) := by ring
    _ = 2 * ((2 * (Real.pi : ℂ)) ^ u * (2 : ℂ) ^ (1 - u) * (Real.pi : ℂ) ^ (1 / 2 - u)) *
          ((Real.sqrt Real.pi : ℝ) : ℂ) / (Real.pi : ℂ) * (Complex.Gamma u * Complex.Gamma (-u)) *
          (Complex.sin ((Real.pi : ℂ) * u / 2) * Complex.cos ((Real.pi : ℂ) * u / 2)) /
          (1 + u) := by rw [hpi_pow, hGam_ratio]; ring
    _ = -2 * (Real.pi : ℂ) / (u * (u + 1)) := by
        rw [hstep, hGam_prod,
          show 2 * (2 * ((Real.sqrt Real.pi : ℝ) : ℂ)) * ((Real.sqrt Real.pi : ℝ) : ℂ) =
            4 * (((Real.sqrt Real.pi : ℝ) : ℂ) * ((Real.sqrt Real.pi : ℝ) : ℂ)) by ring,
          hsqrt_pi_sq, show 1 + u = u + 1 by ring]
        field_simp [hpi, hu0, hu1', hsin_half_ne, hcos_half_ne]; norm_num

/-- Functional equation for the Mellin integrand `L(1 - u, χ_q) * conreyXKern (-u)`. -/
theorem conrey_integrand_functional_eq {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) {u : ℂ} (hu : ∀ k : ℤ, u ≠ k) :
    (conreyChar q).LFunction (1 - u) * conreyXKern (-u) =
      -2 * (Real.pi : ℂ) * (q : ℂ) ^ (u - 1 / 2) *
        (conreyChar q).LFunction u / (u * (u + 1)) := by
  have hq1 : q ≠ 1 := by omega
  have hu_ne1 : -u ≠ 1 := fun h ↦ hu (-1) (by linear_combination -h)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG1 : (conreyChar q).gammaFactor (1 - u) = Complex.Gammaℝ (2 - u) := by
    rw [(conreyChar_odd hq4).gammaFactor_def]; congr 1; ring
  have hG2 : (conreyChar q).gammaFactor u = Complex.Gammaℝ (u + 1) :=
    (conreyChar_odd hq4).gammaFactor_def u
  have hG2_ne : Complex.Gammaℝ (u + 1) ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (Complex.Gamma_ne_zero fun n hn ↦
        hu (-2 * (n : ℤ) - 1) (by push_cast; linear_combination 2 * hn))
  have hG1_ne : Complex.Gammaℝ (2 - u) ≠ 0 := by
    rw [Complex.Gammaℝ_def]
    exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl hpi))
      (Complex.Gamma_ne_zero fun n hn ↦
        hu (2 + 2 * (n : ℤ)) (by push_cast; linear_combination -2 * hn))
  have hfe := (conreyChar_isPrimitive hqsf hq4).completedLFunction_one_sub u
  rw [rootNumber_conreyChar hqsf hq4, mul_one, (conreyChar_isQuadratic q).inv] at hfe
  have hcomp_u : (conreyChar q).completedLFunction u =
      Complex.Gammaℝ (u + 1) * (conreyChar q).LFunction u := by
    rw [(conreyChar q).LFunction_eq_completed_div_gammaFactor u (Or.inr hq1), hG2,
      mul_div_cancel₀ _ hG2_ne]
  have hL_1u : (conreyChar q).LFunction (1 - u) =
      (q : ℂ) ^ (u - 1 / 2) * (Complex.Gammaℝ (u + 1) / Complex.Gammaℝ (2 - u)) *
        (conreyChar q).LFunction u := by
    rw [(conreyChar q).LFunction_eq_completed_div_gammaFactor (1 - u) (Or.inr hq1), hG1, hfe,
      hcomp_u]
    field_simp [hG1_ne]
  rw [hL_1u, conreyXKern_eq_div hu_ne1, show 1 - (-u) = 1 + u by ring]
  have hgam := conrey_functional_eq_gamma_factor hu
  calc ((q : ℂ) ^ (u - 1 / 2) * (Complex.Gammaℝ (u + 1) / Complex.Gammaℝ (2 - u)) *
          (conreyChar q).LFunction u) * (conreyX (1 + u) / (1 + u))
      = (q : ℂ) ^ (u - 1 / 2) * (conreyChar q).LFunction u *
          ((Complex.Gammaℝ (u + 1) / Complex.Gammaℝ (2 - u)) * conreyX (1 + u) / (1 + u)) := by
          ring
    _ = -2 * (Real.pi : ℂ) * (q : ℂ) ^ (u - 1 / 2) *
          (conreyChar q).LFunction u / (u * (u + 1)) := by rw [hgam]; ring

/-- Uniform vertical-strip bound `‖L(s + 1, χ_q) * conreyXKern s‖ ≤ C * |t| ^ (-1/4)` on
`-3/2 ≤ Re s ≤ 1/4` for `|t| ≥ 2`. -/
theorem conrey_integrand_bound_strip {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc (-3 / 2 : ℝ) (1 / 4 : ℝ), ∀ t : ℝ, 2 ≤ |t| →
      ‖(conreyChar q).LFunction ((σ : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (-1 / 4 : ℝ) := by
  obtain ⟨Ck, hCk_pos, hCk⟩ := exists_norm_conreyXKern_le_strip_any (a₀ := -3 / 2) (a₁ := 1 / 4)
    (by norm_num)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let C_hi : ℝ := 2 * (q : ℝ) * 4 * Ck
  let C_lo : ℝ := 16 * Real.pi * (q : ℝ) ^ 2
  refine ⟨max C_hi C_lo, lt_max_of_lt_left (by positivity), fun σ hσ t ht ↦ ?_⟩
  have ht1 : 1 ≤ |t| := by linarith
  have ht_pos : 0 < |t| := by linarith
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  rcases le_total (-1 / 2 : ℝ) σ with hge | hle
  · have hCk_bd := hCk σ hσ t ht1
    have hw_re : 1 / 2 ≤ (s + 1).re := by simp [s]; linarith
    have hL := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re (conreyChar q)
      (conreyChar_ne_one hq4) (by linarith : 0 < (s + 1).re)
    have hnorm_w : ‖s + 1‖ ≤ 4 * |t| := by
      have hre_abs : |(s + 1).re| ≤ 2 := by
        simp only [add_re, s, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, one_re]
        rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
      have him_abs : |(s + 1).im| = |t| := by simp [s]
      calc ‖s + 1‖ ≤ |(s + 1).re| + |(s + 1).im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 + |t| := by linarith
        _ ≤ 4 * |t| := by linarith
    have hL_bd : ‖(conreyChar q).LFunction (s + 1)‖ ≤ 2 * (q : ℝ) * (4 * |t|) := by
      calc ‖(conreyChar q).LFunction (s + 1)‖
          ≤ (q : ℝ) * ‖s + 1‖ / (s + 1).re := hL
        _ ≤ (q : ℝ) * (4 * |t|) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_w hq_pos.le)
              (by norm_num) hw_re
        _ = 2 * (q : ℝ) * (4 * |t|) := by ring
    have hexp_le : |t| ^ (σ - 1 / 2) ≤ |t| ^ (-1 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht1 (by linarith [hσ.2])
    calc ‖(conreyChar q).LFunction (s + 1) * conreyXKern s‖
        = ‖(conreyChar q).LFunction (s + 1)‖ * ‖conreyXKern s‖ := norm_mul _ _
      _ ≤ (2 * (q : ℝ) * (4 * |t|)) * (Ck * |t| ^ (σ - 3 / 2)) :=
          mul_le_mul hL_bd hCk_bd (norm_nonneg _) (by positivity)
      _ = C_hi * (|t| * |t| ^ (σ - 3 / 2)) := by dsimp [C_hi]; ring
      _ = C_hi * |t| ^ (σ - 1 / 2) := by
          rw [← Real.rpow_one_add' ht_pos.le (by linarith [hσ.2] : 1 + (σ - 3 / 2) ≠ 0)]
          · congr 2; ring
      _ ≤ C_hi * |t| ^ (-1 / 4 : ℝ) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ max C_hi C_lo * |t| ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg ht_pos.le _)
  · set u : ℂ := -s
    have hu_int : ∀ k : ℤ, u ≠ k := fun k hk ↦ by
      have him := congrArg Complex.im hk
      simp [u, s] at him; simp [him] at ht; norm_num at ht
    have hfe := conrey_integrand_functional_eq hqsf hq4 hu_int
    have hq_pow : ‖(q : ℂ) ^ (u - 1 / 2)‖ ≤ (q : ℝ) := by
      rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
        Complex.norm_cpow_eq_rpow_re_of_pos hq_pos]
      have hre : (u - 1 / 2).re = -σ - 1 / 2 := by
        simp only [u, s, sub_re, neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im,
          I_im, mul_one, sub_self, add_zero, div_ofNat_re, one_re]
      rw [hre]
      have hq1_le : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      exact (Real.rpow_le_rpow_of_exponent_le hq1_le (by linarith [hσ.1])).trans_eq
        (Real.rpow_one _)
    have hu_re : 1 / 2 ≤ u.re := by simp [u, s]; linarith
    have hL_u := DirichletCharacter.norm_LFunction_le_level_mul_norm_div_re (conreyChar q)
      (conreyChar_ne_one hq4) (by linarith : 0 < u.re)
    have hnorm_u : ‖u‖ ≤ 4 * |t| := by
      have hre_abs : |u.re| ≤ 2 := by
        simp only [u, s, neg_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [abs_le]; constructor <;> linarith [hσ.1, hσ.2]
      have him_abs : |u.im| = |t| := by simp [u, s]
      calc ‖u‖ ≤ |u.re| + |u.im| := Complex.norm_le_abs_re_add_abs_im _
        _ ≤ 2 + |t| := by linarith
        _ ≤ 4 * |t| := by linarith
    have hL_u_bd : ‖(conreyChar q).LFunction u‖ ≤ 2 * (q : ℝ) * (4 * |t|) := by
      calc ‖(conreyChar q).LFunction u‖ ≤ (q : ℝ) * ‖u‖ / u.re := hL_u
        _ ≤ (q : ℝ) * (4 * |t|) / (1 / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnorm_u hq_pos.le)
              (by norm_num) hu_re
        _ = 2 * (q : ℝ) * (4 * |t|) := by ring
    have hden_ge : |t| ^ 2 ≤ ‖u * (u + 1)‖ := by
      have h1 : |t| ≤ ‖u‖ := by
        simpa only [u, s, neg_im, add_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
          mul_zero, add_zero, zero_add, abs_neg] using Complex.abs_im_le_norm u
      have h2 : |t| ≤ ‖u + 1‖ := by
        simpa only [u, s, add_im, neg_im, ofReal_re, ofReal_im, mul_im, I_re, I_im, mul_one,
          mul_zero, add_zero, zero_add, one_im, abs_neg] using Complex.abs_im_le_norm (u + 1)
      rw [norm_mul, sq]
      exact mul_le_mul h1 h2 ht_pos.le (norm_nonneg _)
    have hmatch : s + 1 = 1 - u := by simp only [u]; ring
    have hmatch2 : s = -u := by simp only [u, neg_neg]
    calc ‖(conreyChar q).LFunction (s + 1) * conreyXKern s‖
        = ‖-2 * (Real.pi : ℂ) * (q : ℂ) ^ (u - 1 / 2) * (conreyChar q).LFunction u /
            (u * (u + 1))‖ := by rw [hmatch, hmatch2, hfe]
      _ = 2 * Real.pi * ‖(q : ℂ) ^ (u - 1 / 2)‖ * ‖(conreyChar q).LFunction u‖ /
            ‖u * (u + 1)‖ := by
          rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat,
            Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
      _ ≤ 2 * Real.pi * (q : ℝ) * (2 * (q : ℝ) * (4 * |t|)) / |t| ^ 2 :=
          div_le_div₀ (by positivity) (by gcongr) (by positivity) hden_ge
      _ = C_lo * |t| ^ (-1 : ℝ) := by
          rw [Real.rpow_neg_one]; dsimp [C_lo]; field_simp [ht_pos.ne']; ring
      _ ≤ C_lo * |t| ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num))
            (by positivity)
      _ ≤ max C_hi C_lo * |t| ^ (-1 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht_pos.le _)

/-! ### 3. Vertical integrability and residue / Bochner integral helpers -/

/-- General vertical integrability criterion from a `|t| ^ (-r)` (`r > 1`) tail bound. -/
theorem verticalIntegrable_bound_of_rpow {f : ℝ → ℂ} {M C T r : ℝ} (hr : 1 < r)
    (hT : 1 ≤ T) (hmeas : AEStronglyMeasurable f volume)
    (hloc : ∀ t : ℝ, |t| ≤ T → ‖f t‖ ≤ M) (htail : ∀ t : ℝ, T ≤ |t| → ‖f t‖ ≤ C * |t| ^ (-r)) :
    Integrable f volume := by
  have hr0 : 0 < r := zero_lt_one.trans hr
  let K : ℝ := max (max M 0 * (1 + T) ^ r) (max C 0 * (2 : ℝ) ^ r)
  have hmaj : Integrable (fun t : ℝ ↦ K * (1 + |t|) ^ (-r)) volume := by
    simpa only [Real.norm_eq_abs] using
      (integrable_one_add_norm (E := ℝ) (μ := volume) (r := r) (by simpa using hr)).const_mul K
  refine hmaj.mono' hmeas (.of_forall fun t ↦ ?_)
  have h1t : 0 < 1 + |t| := by positivity
  rcases le_total |t| T with hle | hge
  · have h1 : (1 + |t|) ^ r ≤ (1 + T) ^ r := Real.rpow_le_rpow h1t.le (by linarith) hr0.le
    calc ‖f t‖ ≤ max M 0 * ((1 + |t|) ^ r * (1 + |t|) ^ (-r)) := by
          rw [← Real.rpow_add h1t, add_neg_cancel, Real.rpow_zero, mul_one]
          exact (hloc t hle).trans (le_max_left _ _)
      _ ≤ (max M 0 * (1 + T) ^ r) * (1 + |t|) ^ (-r) := by rw [← mul_assoc]; gcongr
      _ ≤ K * (1 + |t|) ^ (-r) := by gcongr; exact le_max_left _ _
  · have ht0 : 0 < |t| := by linarith
    have h2 : (2 * |t|) ^ (-r) ≤ (1 + |t|) ^ (-r) :=
      Real.rpow_le_rpow_of_nonpos h1t (by linarith) (neg_nonpos.mpr hr0.le)
    rw [Real.mul_rpow zero_le_two ht0.le] at h2
    have h4 : |t| ^ (-r) ≤ (2 : ℝ) ^ r * (1 + |t|) ^ (-r) := by
      calc |t| ^ (-r) = (2 : ℝ) ^ r * ((2 : ℝ) ^ (-r) * |t| ^ (-r)) := by
            rw [← mul_assoc, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ r * (1 + |t|) ^ (-r) := by gcongr
    calc ‖f t‖ ≤ max C 0 * |t| ^ (-r) :=
          (htail t hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.rpow_nonneg ht0.le _))
      _ ≤ (max C 0 * (2 : ℝ) ^ r) * (1 + |t|) ^ (-r) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h4 (le_max_right _ _)
      _ ≤ K * (1 + |t|) ^ (-r) := by gcongr; exact le_max_right _ _

private lemma inv_quarter_decomp (t : ℝ) :
    (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ =
      ((((1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) +
        Complex.I * (((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
  have h1 : (1 / 4 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have h2 : (3 / 4 : ℂ) - (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
    have hre := congrArg Complex.re h; simp at hre
  have h3 : (1 / 4 : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
  have h4 : (3 / 4 : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
  rw [show 1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) = (3 / 4 : ℂ) - (t : ℂ) * Complex.I by ring]
  have hinv1 : ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)⁻¹ =
      (((1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) +
        Complex.I * ((((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    refine inv_eq_of_mul_eq_one_right (Complex.ext ?_ ?_) <;>
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im] <;>
      field_simp [h3] <;> norm_num <;> ring
  have hinv2 : ((3 / 4 : ℂ) - (t : ℂ) * Complex.I)⁻¹ =
      (((3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) +
        Complex.I * (((t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) := by
    refine inv_eq_of_mul_eq_one_right (Complex.ext ?_ ?_) <;>
      simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.one_re, Complex.one_im] <;>
      field_simp [h4] <;> norm_num <;> ring
  have hsplit : (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      ((3 / 4 : ℂ) - (t : ℂ) * Complex.I))⁻¹ =
      ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)⁻¹ + ((3 / 4 : ℂ) - (t : ℂ) * Complex.I)⁻¹ := by
    rw [← one_div, ← one_div, ← one_div, div_add_div _ _ h1 h2, one_mul, mul_one,
      show (3 / 4 : ℂ) - (t : ℂ) * Complex.I + ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) = 1 by ring]
  rw [hsplit, hinv1, hinv2]; push_cast; ring

private lemma integrable_inv_quarter_parts :
    Integrable (fun t : ℝ ↦ (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2)) volume ∧
      Integrable (fun t : ℝ ↦ (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) volume ∧
      Integrable (fun t : ℝ ↦
        (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) + t / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) volume := by
  have hint_re1 : Integrable (fun t : ℝ ↦ (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2)) volume := by
    rw [show (fun t : ℝ ↦ (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2)) =
        fun t ↦ 4 * (1 + (4 * t) ^ 2)⁻¹ by ext t; field_simp]
    exact (integrable_inv_one_add_sq.comp_mul_left' (by norm_num : (4 : ℝ) ≠ 0)).const_mul 4
  have hint_re2 : Integrable (fun t : ℝ ↦ (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) volume := by
    rw [show (fun t : ℝ ↦ (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) =
        fun t ↦ (4 / 3 : ℝ) * (1 + ((4 / 3 : ℝ) * t) ^ 2)⁻¹ by ext t; field_simp]
    exact (integrable_inv_one_add_sq.comp_mul_left'
      (by norm_num : (4 / 3 : ℝ) ≠ 0)).const_mul (4 / 3)
  let g : ℝ → ℂ := fun t ↦ (((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
    t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)
  have hcont : Continuous g := Complex.continuous_ofReal.comp
    (Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity)
      (Continuous.div (by fun_prop) (by fun_prop) fun _ ↦ by positivity))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn (s := Icc (-1) 1)
  have hg_int : Integrable g volume := by
    refine verticalIntegrable_bound_of_rpow (r := 3) (T := 1) (M := M) (C := 1)
      (by norm_num) le_rfl hcont.aestronglyMeasurable
      (fun t ht ↦ hM t (abs_le.mp ht)) (fun t ht ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]
    have hnum : (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) + t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) =
        -(1 / 2 : ℝ) * t / (((1 / 4 : ℝ) ^ 2 + t ^ 2) * ((3 / 4 : ℝ) ^ 2 + t ^ 2)) := by
      have ha : (1 / 4 : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
      have hb : (3 / 4 : ℝ) ^ 2 + t ^ 2 ≠ 0 := by positivity
      field_simp [ha, hb]; ring
    rw [hnum, abs_div, abs_of_pos (by positivity : 0 < ((1 / 4 : ℝ) ^ 2 + t ^ 2) *
      ((3 / 4 : ℝ) ^ 2 + t ^ 2)), abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have ht_pos : 0 < |t| := by linarith
    have hden : |t| ^ 4 ≤ ((1 / 4 : ℝ) ^ 2 + t ^ 2) * ((3 / 4 : ℝ) ^ 2 + t ^ 2) := by
      rw [← sq_abs t]; nlinarith [sq_nonneg |t|]
    calc (1 / 2 : ℝ) * |t| / (((1 / 4 : ℝ) ^ 2 + t ^ 2) * ((3 / 4 : ℝ) ^ 2 + t ^ 2))
        ≤ (1 / 2 : ℝ) * |t| / |t| ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos ht_pos 4) hden
      _ ≤ 1 * |t| ^ (-3 : ℝ) := by
          rw [Real.rpow_neg ht_pos.le, show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast,
            mul_div_assoc, show |t| / |t| ^ 4 = (|t| ^ 3)⁻¹ by field_simp [ht_pos.ne'], one_mul]
          exact mul_le_of_le_one_left (by positivity) (by norm_num)
  exact ⟨hint_re1, hint_re2, (Complex.reCLM.integrable_comp hg_int).congr
    (.of_forall fun t ↦ by simp only [g, Complex.reCLM_apply, Complex.ofReal_re])⟩

/-- Vertical integrability of `(s * (1 - s))⁻¹` along `Re s = 1 / 4`. -/
theorem integrable_inv_quarter_three_quarter :
    Integrable (fun t : ℝ ↦ (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) volume := by
  rcases integrable_inv_quarter_parts with ⟨h1, h2, h3⟩
  have heq : (fun t : ℝ ↦ (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) =
      fun t ↦ ((((1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) +
        Complex.I * (((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) := funext inv_quarter_decomp
  rw [heq]; exact (h1.add h2).ofReal.add (h3.ofReal.const_mul Complex.I)

/-- Residue vertical integral `(2πi)⁻¹ ∫_{(1/4)} (s (1 - s))⁻¹ ds = 1`. -/
theorem integral_inv_quarter_three_quarter :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I = 1 := by
  rcases integrable_inv_quarter_parts with ⟨hint_re1, hint_re2, hint_im⟩
  have hval_re1 : ∫ t : ℝ, (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) = Real.pi := by
    rw [show (fun t : ℝ ↦ (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2)) =
        fun t ↦ 4 * (1 + (4 * t) ^ 2)⁻¹ by ext t; field_simp,
      integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) 4,
      integral_univ_inv_one_add_sq]
    norm_num [abs_of_pos]; ring
  have hval_re2 : ∫ t : ℝ, (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) = Real.pi := by
    rw [show (fun t : ℝ ↦ (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) =
        fun t ↦ (4 / 3 : ℝ) * (1 + ((4 / 3 : ℝ) * t) ^ 2)⁻¹ by ext t; field_simp,
      integral_const_mul, Measure.integral_comp_mul_left (fun u : ℝ ↦ (1 + u ^ 2)⁻¹) (4 / 3),
      integral_univ_inv_one_add_sq]
    norm_num [abs_of_pos]; ring
  have hval_im : ∫ t : ℝ, (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
      t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) = 0 := by
    have hneg := MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦
      (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) + t / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) volume
    have hneg' : ∫ t : ℝ, (-(-t)) / ((1 / 4 : ℝ) ^ 2 + (-t) ^ 2) +
        (-t) / ((3 / 4 : ℝ) ^ 2 + (-t) ^ 2) =
        -(∫ t : ℝ, (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) + t / ((3 / 4 : ℝ) ^ 2 + t ^ 2)) := by
      rw [← integral_neg]; refine integral_congr_ae (.of_forall fun t ↦ ?_); simp; ring
    linarith
  have hint_full :
      ∫ t : ℝ, (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
        (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ = 2 * (Real.pi : ℂ) := by
    simp_rw [inv_quarter_decomp]
    have hI1 : ∫ t : ℝ, (((1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
        (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) =
        ((∫ t : ℝ, (1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) := integral_ofReal
    have hI2 : ∫ t : ℝ, (((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
        t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) =
        ((∫ t : ℝ, (-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ) := integral_ofReal
    have hC1 : Integrable (fun t : ℝ ↦
        (((1 / 4 : ℝ) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          (3 / 4 : ℝ) / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) volume :=
      (hint_re1.add hint_re2).ofReal
    have hC2 : Integrable (fun t : ℝ ↦
        Complex.I * (((-t) / ((1 / 4 : ℝ) ^ 2 + t ^ 2) +
          t / ((3 / 4 : ℝ) ^ 2 + t ^ 2) : ℝ) : ℂ)) volume :=
      hint_im.ofReal.const_mul Complex.I
    rw [integral_add hC1 hC2, integral_const_mul, hI1, hI2, integral_add hint_re1 hint_re2,
      hval_re1, hval_re2, hval_im, Complex.ofReal_zero, mul_zero, add_zero]
    push_cast; ring
  rw [integral_mul_const, hint_full]
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpiC, Complex.I_ne_zero]

/-- Vertical integrability of `(s * (1 - s))⁻¹` along `Re s = -3 / 2`. -/
theorem integrable_inv_neg_three_half_five_half :
    Integrable (fun t : ℝ ↦ (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) volume := by
  have h3 := (lemma_three_bochner (c := 3 / 2) (x := 1) (by norm_num) zero_lt_one).1
  refine (h3.neg.comp_neg).congr (.of_forall fun t ↦ ?_)
  have hpow : ((1 : ℝ) : ℂ) ^ ((3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [Complex.ofReal_one, Complex.one_cpow]
  have hfac : ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)) =
      -(((3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I) *
        ((3 / 2 : ℝ) + ((-t : ℝ) : ℂ) * Complex.I + 1)) := by
    push_cast; ring
  dsimp only [Pi.neg_apply]; rw [hpow, hfac, inv_neg, one_div]

/-- Vertical integral `(2πi)⁻¹ ∫_{(-3/2)} (s (1 - s))⁻¹ ds = 0`. -/
theorem integral_inv_neg_three_half_five_half :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I = 0 := by
  have h3 := (lemma_three_bochner (c := 3 / 2) (x := 1) (by norm_num) zero_lt_one).2
  have hneg :
      ∫ t : ℝ, (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I =
        -(∫ t : ℝ, (((1 : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1))) * Complex.I) := by
    rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦
        (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I) volume, ← integral_neg]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    have hpow : ((1 : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_one, Complex.one_cpow]
    have hfac : ((-3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) *
        (1 - ((-3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I)) =
        -(((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)) := by
      push_cast; ring
    rw [hpow, hfac, inv_neg, one_div]; ring
  rw [hneg, mul_neg]
  have hite : (if (1 : ℝ) < 1 then (1 - 1 / (1 : ℝ) : ℂ) else 0) = 0 := by simp
  rw [hite] at h3
  have hzero : (2 * Real.pi * Complex.I)⁻¹ *
      ∫ t : ℝ, (((1 : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1))) *
        Complex.I = 0 := by simpa using h3
  rw [hzero, neg_zero]

/-- Vertical integrability of `L(s + 1, χ_q) * conreyXKern s * x ^ (1 - s)` on `Re s = 1 / 4`. -/
theorem integrable_conreyFq_vertical {q : ℕ} [NeZero q] (hq4 : q % 4 = 3) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦
      (conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
        conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) volume := by
  have hk := verticalIntegrable_conreyXKern (c := 1 / 4) (by norm_num) (by norm_num)
  let M : ℝ := (∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ))) * x ^ (3 / 4 : ℝ)
  have hcont : Continuous (fun t : ℝ ↦
      (conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
        conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    set s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
    have hL : ContinuousAt (fun z : ℂ ↦ (conreyChar q).LFunction (z + 1)) s :=
      ((DirichletCharacter.differentiable_LFunction (conreyChar_ne_one hq4)).comp
        (differentiable_id.add_const 1)).continuous.continuousAt
    have hK : ContinuousAt conreyXKern s := (analyticAt_conreyXKern fun n hn ↦ by
      have hre := congrArg Complex.re hn; simp [s] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]).continuousAt
    have hx_pow : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_const (x : ℂ)).cpow ((differentiableAt_const 1).sub differentiableAt_id)
        (Or.inl (by simpa using hx))).continuousAt
    have hline : Continuous (fun u : ℝ ↦ (1 / 4 : ℂ) + (u : ℂ) * Complex.I) := by continuity
    exact ContinuousAt.comp
      (g := fun z : ℂ ↦ (conreyChar q).LFunction (z + 1) * conreyXKern z * (x : ℂ) ^ (1 - z))
      ((hL.mul hK).mul hx_pow) hline.continuousAt
  have hmaj : Integrable (fun t : ℝ ↦ M * ‖conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖)
      volume := by
    simpa only [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] using hk.norm.const_mul M
  refine hmaj.mono' hcont.aestronglyMeasurable (.of_forall fun t ↦ ?_)
  set s : ℂ := (1 / 4 : ℂ) + (t : ℂ) * Complex.I
  have hL_bd : ‖(conreyChar q).LFunction (s + 1)‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
    have hsre : (s + 1).re = 5 / 4 := by
      simp only [s, add_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]
      norm_num
    have h := norm_LFunction_conreyChar_le_of_one_lt_re (q := q) (u := s + 1)
      (by rw [hsre]; norm_num)
    rwa [hsre] at h
  have hx_bd : ‖(x : ℂ) ^ (1 - s)‖ = x ^ (3 / 4 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; congr 1; simp [s]; norm_num
  rw [norm_mul, norm_mul, hx_bd]
  calc ‖(conreyChar q).LFunction (s + 1)‖ * ‖conreyXKern s‖ * x ^ (3 / 4 : ℝ)
      ≤ (∑' n : ℕ, (n : ℝ) ^ (-(5 / 4 : ℝ))) * ‖conreyXKern s‖ * x ^ (3 / 4 : ℝ) := by gcongr
    _ = M * ‖conreyXKern s‖ := by dsimp [M]; ring

/-- Vertical Mellin integral representation of `f_q(x)` along `Re s = 1 / 4` for `x > 0`. -/
theorem conreyFq_eq_verticalIntegral {q : ℕ} [NeZero q] {x : ℝ} (hx : 0 < x) :
    (conreyFq q x : ℂ) =
      (Real.pi : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, ((conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) := by
  have hk := verticalIntegrable_conreyXKern (c := 1 / 4) (by norm_num) (by norm_num)
  let c : ℂ := 1 / 4
  let F : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (jacobiSym n q : ℂ) * (n : ℂ) ^ (-(c + (t : ℂ) * Complex.I + 1)) *
      (conreyXKern (c + (t : ℂ) * Complex.I) * (x : ℂ) ^ (1 - (c + (t : ℂ) * Complex.I))) *
      Complex.I
  have hint_kern : Integrable (fun t : ℝ ↦ ‖conreyXKern (c + (t : ℂ) * Complex.I)‖) volume := by
    simpa [c] using hk.norm
  have hsplit_pow (n : ℕ) (hn : n ≠ 0) (t : ℝ) :
      (n : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1)) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) =
        (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) / (n : ℂ) ^ 2 := by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have hpow_mul : (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) =
        (n : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) := by
      push_cast; exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) hx.le _
    have hpow_div : (n : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) / (n : ℂ) ^ 2 =
        (n : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1)) := by
      rw [show (n : ℂ) ^ 2 = (n : ℂ) ^ (2 : ℂ) by norm_cast, ← Complex.cpow_sub _ _ hn_ne]
      congr 1; ring
    rw [hpow_mul, mul_div_right_comm, hpow_div]
  have hF_int : ∀ n : ℕ, Integrable (F n) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [F, ↓reduceIte]; exact integrable_zero _ _ _
    · have h1 := (lemma_one_bochner (c := 1 / 4) (y := (n : ℝ) * x) (by norm_num) (by norm_num)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx)).1
      have hF_eq : F n = fun t : ℝ ↦
          ((jacobiSym n q : ℂ) / (n : ℂ) ^ 2 * Complex.I) *
            ((conreyXKern (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
              (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) := by
        ext t; dsimp only [F, c]
        rw [ite_eq_right (fun h ↦ (hn h).elim), show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num]
        have hsp := hsplit_pow n hn t
        rw [show (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) by norm_num] at hsp
        linear_combination (jacobiSym n q : ℂ) *
          conreyXKern (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I * hsp
      rw [hF_eq]; exact h1.const_mul _
  have hF_bd : ∀ n t, ‖F n t‖ ≤ (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(5 / 4 : ℝ))) *
      (x ^ (3 / 4 : ℝ) * ‖conreyXKern (c + (t : ℂ) * Complex.I)‖) := fun n t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · dsimp only [F, c]
      rw [ite_eq_right (fun h ↦ (hn h).elim), ite_eq_right (fun h ↦ (hn h).elim)]
      have hnpow : ‖(n : ℂ) ^ (-((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1))‖ =
          (n : ℝ) ^ (-(5 / 4 : ℝ)) := by
        rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
          Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
        congr 1; simp; ring
      have hxpow : ‖(x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))‖ = x ^ (3 / 4 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx]; congr 1; simp; ring
      rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, hnpow, hxpow]
      have := norm_jacobiSym_le_one n q
      calc ‖(jacobiSym n q : ℂ)‖ * (n : ℝ) ^ (-(5 / 4 : ℝ)) *
            (‖conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ (3 / 4 : ℝ))
          ≤ 1 * (n : ℝ) ^ (-(5 / 4 : ℝ)) *
              (‖conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖ * x ^ (3 / 4 : ℝ)) := by gcongr
        _ = (n : ℝ) ^ (-(5 / 4 : ℝ)) *
              (x ^ (3 / 4 : ℝ) * ‖conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)‖) := by ring
  have hF_sum := summable_integral_norm_of_rpow_factor (p := 5 / 4) (K := x ^ (3 / 4 : ℝ))
    (by norm_num) hint_kern hF_int hF_bd
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hLHS : (conreyFq q x : ℂ) =
      (Real.pi : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ * ∑' n : ℕ, ∫ t : ℝ, F n t) := by
    rw [conreyFq_apply, Complex.ofReal_tsum (fun n ↦ conreyFqTerm q x n),
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [F]
    · have h1 := (lemma_one_bochner (c := 1 / 4) (y := (n : ℝ) * x) (by norm_num) (by norm_num)
        (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx)).2
      rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num] at h1
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      have hterm_eq : (conreyFqTerm q x n : ℂ) =
          (Real.pi : ℂ) * ((jacobiSym n q : ℂ) / (n : ℂ) ^ 2) *
            ((Real.sin (2 * Real.pi * ((n : ℝ) * x)) / Real.pi : ℝ) : ℂ) := by
        rw [conreyFqTerm_apply hn]; push_cast; field_simp [hpi_ne, hn_ne]
      rw [hterm_eq, ← h1]
      have hF_eq : ∫ t : ℝ, F n t = ((jacobiSym n q : ℂ) / (n : ℂ) ^ 2) *
          ∫ t : ℝ, (conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
            (((n : ℝ) * x : ℝ) : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) *
            Complex.I := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun t ↦ ?_)
        dsimp only [F, c]
        rw [ite_eq_right (fun h ↦ (hn h).elim)]
        linear_combination (jacobiSym n q : ℂ) * conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          Complex.I * hsplit_pow n hn t
      rw [hF_eq]; ring
  have hRHS_integrand : ∀ t : ℝ,
      (∑' n : ℕ, F n t) =
        ((conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := fun t ↦ by
    have hre : 1 < ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1).re := by simp
    rw [(conreyChar q).LFunction_eq_LSeries hre, LSeries]
    have hF_term : ∀ n : ℕ,
        F n t = LSeries.term (fun k : ℕ ↦ (conreyChar q k : ℂ))
          ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) n *
          (conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) * Complex.I) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [F]
      · dsimp only [F, c]
        rw [ite_eq_right (fun h ↦ (hn h).elim), LSeries.term_of_ne_zero hn,
          conreyChar_apply_nat, Complex.cpow_neg, ← div_eq_mul_inv]; ring
    simp_rw [hF_term, tsum_mul_right]; ring
  rw [hLHS, htsum_int]; congr 2; exact integral_congr_ae (.of_forall hRHS_integrand)

/-- Vertical integrability of `L(s + 1, χ_q) * conreyXKern s * x ^ (1 - s)` on `Re s = -3 / 2`. -/
theorem integrable_conreySq_vertical {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) {x : ℝ} (hx : 0 < x) :
    Integrable (fun t : ℝ ↦
      (conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
        conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I))) volume := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  let M : ℝ := 2 * Real.pi * (q : ℝ) * (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) * x ^ (5 / 2 : ℝ)
  have hcont : Continuous (fun t : ℝ ↦
      (conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
        conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    set s : ℂ := (-3 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hL : ContinuousAt (fun z : ℂ ↦ (conreyChar q).LFunction (z + 1)) s :=
      ((DirichletCharacter.differentiable_LFunction (conreyChar_ne_one hq4)).comp
        (differentiable_id.add_const 1)).continuous.continuousAt
    have hK : ContinuousAt conreyXKern s := (analyticAt_conreyXKern fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [s, add_re, neg_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, natCast_re] at hre
      have : (2 : ℕ) * n = 3 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 3)
      omega).continuousAt
    have hx_pow : ContinuousAt (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) s :=
      ((differentiableAt_const (x : ℂ)).cpow ((differentiableAt_const 1).sub differentiableAt_id)
        (Or.inl (by simpa using hx))).continuousAt
    have hline : Continuous (fun u : ℝ ↦ (-3 / 2 : ℂ) + (u : ℂ) * Complex.I) := by continuity
    exact ContinuousAt.comp
      (g := fun z : ℂ ↦ (conreyChar q).LFunction (z + 1) * conreyXKern z * (x : ℂ) ^ (1 - z))
      ((hL.mul hK).mul hx_pow) hline.continuousAt
  refine (integrable_inv_three_halves_sq_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
    (.of_forall fun t ↦ ?_)
  set u : ℂ := (3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I
  have hu_int : ∀ k : ℤ, u ≠ k := fun k hk ↦ by
    have hre := congrArg Complex.re hk
    simp only [u, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
      ofReal_im, I_im, mul_one, sub_self, add_zero, intCast_re] at hre
    have : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
    omega
  have hfe := conrey_integrand_functional_eq hqsf hq4 hu_int
  have hmatch : (-3 / 2 : ℂ) + (t : ℂ) * Complex.I = -u := by
    apply Complex.ext
    · simp [u]; norm_num
    · simp [u]
  have h2pi_norm : ‖-2 * (Real.pi : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
  have hq_bd : ‖(q : ℂ) ^ (u - 1 / 2)‖ = (q : ℝ) := by
    rw [show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast, Complex.norm_cpow_eq_rpow_re_of_pos hq_pos,
      show (u - 1 / 2).re = 1 by simp [u]; norm_num, Real.rpow_one]
  have hL_bd : ‖(conreyChar q).LFunction u‖ ≤ ∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hure : u.re = 3 / 2 := by
      simp only [u, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero]
    have h := norm_LFunction_conreyChar_le_of_one_lt_re (q := q) (u := u) (by rw [hure]; norm_num)
    rwa [hure] at h
  have hx_bd : ‖(x : ℂ) ^ (1 + u)‖ = x ^ (5 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show (1 + u).re = 5 / 2 by simp [u]; norm_num]
  have hden_le : (3 / 2 : ℝ) ^ 2 + t ^ 2 ≤ ‖u * (u + 1)‖ := by
    simpa only [u, Complex.ofReal_neg, neg_sq] using three_halves_sq_add_sq_le_norm (-t)
  rw [hmatch, show -u + 1 = 1 - u by ring, show 1 - -u = 1 + u by ring, hfe, norm_mul, norm_div,
    norm_mul, norm_mul, h2pi_norm, hq_bd, hx_bd]
  calc 2 * Real.pi * (q : ℝ) * ‖(conreyChar q).LFunction u‖ / ‖u * (u + 1)‖ * x ^ (5 / 2 : ℝ)
      ≤ 2 * Real.pi * (q : ℝ) * (∑' n : ℕ, (n : ℝ) ^ (-(3 / 2 : ℝ))) /
          ((3 / 2 : ℝ) ^ 2 + t ^ 2) * x ^ (5 / 2 : ℝ) := by gcongr
    _ = M * ((3 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹ := by dsimp [M]; rw [div_eq_mul_inv]; ring

/-- Bochner vertical-line evaluation for `S_q(q x)` along `Re u = 3 / 2` for `x > 0`. -/
theorem conreySq_verticalIntegral {q : ℕ} [NeZero q] {x : ℝ} (hx : 0 < x) :
    (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, ((q : ℂ) ^ (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
          (conreyChar q).LFunction ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)) *
          (x : ℂ) ^ (1 + ((3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
      (((x / Real.sqrt q : ℝ) : ℂ) * (conreySq q ((q : ℝ) * x) : ℂ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hsqrt_eq : ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
      ← Complex.ofReal_cpow (Nat.cast_nonneg q), Real.sqrt_eq_rpow]
  let G : ℕ → ℝ → ℂ := fun n t ↦
    if n = 0 then 0
    else (jacobiSym n q : ℂ) *
      ((((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
        (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1))) *
      Complex.I
  have hG_int : ∀ n : ℕ, Integrable (G n) volume := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [G, ↓reduceIte]; exact integrable_zero _ _ _
    · have h3 := (lemma_three_bochner (c := 3 / 2) (x := (q : ℝ) * x / (n : ℝ)) (by norm_num)
        (div_pos (mul_pos hq_pos hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).1
      have hG_eq : G n = fun t : ℝ ↦
          ((jacobiSym n q : ℂ) * Complex.I) *
            ((((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) ^ (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1))) := by
        ext t; dsimp only [G]; rw [ite_eq_right (fun h ↦ (hn h).elim)]; norm_num; ring
      rw [hG_eq]; exact h3.const_mul _
  have hG_bd : ∀ n t, ‖G n t‖ ≤ (if n = 0 then (0 : ℝ) else (n : ℝ) ^ (-(3 / 2 : ℝ))) *
      (((q : ℝ) * x) ^ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹) := fun n t ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [G]
    · dsimp only [G]
      rw [ite_eq_right (fun h ↦ (hn h).elim), ite_eq_right (fun h ↦ (hn h).elim)]
      have hyn : 0 < (q : ℝ) * x / (n : ℝ) :=
        div_pos (mul_pos hq_pos hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
      have hnum : ‖(((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) ^ ((3 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ =
          (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((q : ℝ) * x) ^ (3 / 2 : ℝ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hyn]
        simp only [add_re, div_ofNat_re, re_ofNat, mul_re, I_re, mul_zero, ofReal_im, I_im,
          mul_one, sub_self, add_zero]
        rw [Real.div_rpow (mul_pos hq_pos hx).le (Nat.cast_nonneg n),
          Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv, mul_comm]
      have hden_ge := three_halves_sq_add_sq_le_norm t
      rw [norm_mul, norm_mul, norm_div, Complex.norm_I, mul_one, hnum]
      have := norm_jacobiSym_le_one n q
      calc ‖(jacobiSym n q : ℂ)‖ * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * ((q : ℝ) * x) ^ (3 / 2 : ℝ) /
            ‖((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)‖)
          ≤ 1 * ((n : ℝ) ^ (-(3 / 2 : ℝ)) * ((q : ℝ) * x) ^ (3 / 2 : ℝ) /
              ((3 / 2 : ℝ) ^ 2 + t ^ 2)) :=
            mul_le_mul this (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge)
              (by positivity) zero_le_one
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) *
              (((q : ℝ) * x) ^ (3 / 2 : ℝ) * ((3 / 2 : ℝ) ^ 2 + t ^ 2)⁻¹) := by
            rw [one_mul, div_eq_mul_inv]; ring
  have hG_sum := summable_integral_norm_of_rpow_factor (p := 3 / 2)
    (K := ((q : ℝ) * x) ^ (3 / 2 : ℝ)) (by norm_num) integrable_inv_three_halves_sq_add_sq
    hG_int hG_bd
  have htsum_int := MeasureTheory.integral_tsum_of_summable_integral_norm hG_int hG_sum
  have hintegrand : ∀ t : ℝ,
      ((q : ℂ) ^ (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
          (conreyChar q).LFunction ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
          (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)) *
          (x : ℂ) ^ (1 + ((3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
        ((x / Real.sqrt q : ℝ) : ℂ) * ∑' n : ℕ, G n t := fun t ↦ by
    set u : ℂ := (3 / 2 : ℂ) + (t : ℂ) * Complex.I
    rw [(conreyChar q).LFunction_eq_LSeries (by simp [u]; norm_num), LSeries]
    have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
    have hxC_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    have hq_split : (q : ℂ) ^ (u - 1 / 2) = (q : ℂ) ^ u / ((Real.sqrt q : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hqC_ne, Complex.cpow_neg, hsqrt_eq, ← div_eq_mul_inv]
    have hx_split : (x : ℂ) ^ (1 + u) = (x : ℂ) * (x : ℂ) ^ u := by
      rw [Complex.cpow_add _ _ hxC_ne, Complex.cpow_one]
    have hG_term : ∀ n : ℕ, G n t = LSeries.term (fun k : ℕ ↦ (conreyChar q k : ℂ)) u n *
        ((q : ℂ) ^ u * (x : ℂ) ^ u / (u * (u + 1)) * Complex.I) := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G]
      · dsimp only [G]
        rw [ite_eq_right (fun h ↦ (hn h).elim), LSeries.term_of_ne_zero hn,
          conreyChar_apply_nat, show (jacobiSym n q : ℂ) / (n : ℂ) ^ u =
            (jacobiSym n q : ℂ) * (n : ℂ) ^ (-u) by rw [Complex.cpow_neg, div_eq_mul_inv]]
        have hqx_pow : (((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) ^ u =
            (q : ℂ) ^ u * (x : ℂ) ^ u * (n : ℂ) ^ (-u) := by
          have h1 : (((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) = (((q : ℝ) * x : ℝ) : ℂ) * (n : ℂ)⁻¹ := by
            push_cast; rw [div_eq_mul_inv]
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
          rw [h1, show (n : ℂ)⁻¹ = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
            Complex.mul_cpow_ofReal_nonneg (mul_pos hq_pos hx).le (inv_pos.mpr hn_pos).le,
            show (((q : ℝ) * x : ℝ) : ℂ) = ((q : ℝ) : ℂ) * (x : ℂ) by push_cast; rfl,
            Complex.mul_cpow_ofReal_nonneg hq_pos.le hx.le,
            show ((q : ℝ) : ℂ) = (q : ℂ) by norm_cast,
            show (((n : ℝ)⁻¹ : ℝ) : ℂ) = ((n : ℂ))⁻¹ by push_cast; rfl,
            Complex.inv_cpow_eq_ite, ite_eq_right (by
              rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast,
                Complex.arg_ofReal_of_nonneg (Nat.cast_nonneg n)]
              exact Real.pi_ne_zero.symm),
            Complex.cpow_neg]
        rw [hqx_pow]; ring
    simp_rw [hG_term, tsum_mul_right]; rw [hq_split, hx_split]; push_cast; ring
  rw [integral_congr_ae (.of_forall hintegrand), integral_const_mul, ← htsum_int]
  have htsum_eval : (∑' n : ℕ, ∫ t : ℝ, G n t) =
      (2 * Real.pi * Complex.I) * (conreySq q ((q : ℝ) * x) : ℂ) := by
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have h2piI_ne : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hpi_ne) Complex.I_ne_zero
    have hterm : ∀ n : ℕ, (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, G n t =
        if n = 0 then 0
        else if n ≤ ⌊(q : ℝ) * x⌋₊ then (jacobiSym n q : ℂ) * (1 - (n : ℂ) / ((q : ℂ) * x))
        else 0 := fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn
      · simp [G]
      · have h3 := (lemma_three_bochner (c := 3 / 2) (x := (q : ℝ) * x / (n : ℝ)) (by norm_num)
          (div_pos (mul_pos hq_pos hx) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))).2
        have heq : ∫ t : ℝ, G n t = (jacobiSym n q : ℂ) *
            ∫ t : ℝ, ((((q : ℝ) * x / (n : ℝ) : ℝ) : ℂ) ^
              (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
              ((((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
                (((3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I + 1))) * Complex.I := by
          rw [← integral_const_mul]; refine integral_congr_ae (.of_forall fun t ↦ ?_)
          dsimp only [G]; rw [ite_eq_right (fun h ↦ (hn h).elim)]; norm_num; ring
        rw [heq, mul_left_comm, h3, ite_eq_right (fun h ↦ (hn h).elim)]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        by_cases hlt : 1 < (q : ℝ) * x / (n : ℝ)
        · rw [ite_eq_left hlt, ite_eq_left (Nat.le_floor ((one_lt_div hn_pos).mp hlt).le)]
          push_cast; field_simp [hq_pos.ne', hx.ne', hn_pos.ne']
        · rw [ite_eq_right (fun h ↦ (hlt h).elim)]
          have hge : (q : ℝ) * x ≤ (n : ℝ) := (div_le_one hn_pos).mp (not_lt.mp hlt)
          rcases eq_or_lt_of_le hge with heq_qx | hgt_qx
          · by_cases hle : n ≤ ⌊(q : ℝ) * x⌋₊
            · have hqxC : (n : ℂ) = (q : ℂ) * (x : ℂ) := by exact_mod_cast heq_qx.symm
              rw [ite_eq_left hle, hqxC, div_self (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne q))
                (Complex.ofReal_ne_zero.mpr hx.ne')), sub_self, mul_zero]
            · rw [ite_eq_right hle, mul_zero]
          · have hnot : ¬ n ≤ ⌊(q : ℝ) * x⌋₊ := fun hle ↦ by
              have := (Nat.le_floor_iff (mul_pos hq_pos hx).le).mp hle; linarith
            rw [ite_eq_right hnot, mul_zero]
    have hsum_fin : ∑' n : ℕ, (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, G n t =
        (conreySq q ((q : ℝ) * x) : ℂ) := by
      simp_rw [hterm]
      rw [tsum_eq_sum (s := Finset.Icc 1 ⌊(q : ℝ) * x⌋₊) fun n hn ↦ by
        rcases eq_or_ne n 0 with rfl | hn0
        · simp
        · rw [ite_eq_right (fun h ↦ (hn0 h).elim),
            ite_eq_right (fun h ↦ hn (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hn0, h⟩))]]
      rw [conreySq_apply]; push_cast
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_Icc] at hn; rw [ite_eq_right (by omega : n ≠ 0), ite_eq_left hn.2]
    rw [tsum_mul_left] at hsum_fin
    calc ∑' n : ℕ, ∫ t : ℝ, G n t
        = (2 * Real.pi * Complex.I) * ((2 * Real.pi * Complex.I)⁻¹ *
            ∑' n : ℕ, ∫ t : ℝ, G n t) := by rw [← mul_assoc, mul_inv_cancel₀ h2piI_ne, one_mul]
      _ = (2 * Real.pi * Complex.I) * (conreySq q ((q : ℝ) * x) : ℂ) := by rw [hsum_fin]
  rw [htsum_eval]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi_ne, Complex.I_ne_zero]

end Papers.arxiv_2404_19647

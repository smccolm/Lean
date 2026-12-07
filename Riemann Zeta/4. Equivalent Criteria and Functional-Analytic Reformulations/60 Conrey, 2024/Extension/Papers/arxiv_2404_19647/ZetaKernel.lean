module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.NumberTheory.Harmonic.ZetaAsymp
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.LSeries.Basic

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.LSeries.Convolution
import Mathlib.NumberTheory.LSeries.Dirichlet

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
# Zeta Functional Factor, Mellin Integrand, and `ellArithmetic` for `arXiv:2404.19647`

Analytic functional-equation factor $X(s)$, removable-singularity Mellin integrand
$\pi X(1 - s) \zeta(2s + 2) / ((1 - s)\zeta(s + 1))$, and arithmetic Dirichlet coefficients
$\ell(n)$ for Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"*
(`arXiv:2404.19647`, compiled lines 1–598):

- `conreyX`, `conreyX_one_sub`, `riemannZeta_one_sub_eq_conreyX_mul`, `conreyX_three_halves`,
  `conreyX_one_sub_mul_conreyX`, `differentiableAt_conreyX_one_sub`, `analyticAt_conreyX_one_sub`.
- `cosDivOneSub`, `conreyXKern`, `conreyZetaIntegrand`, `conreyZetaIntegrand_eq`,
  `analyticAt_conreyZetaIntegrand`: desingularized Mellin integrand holomorphic at $s = 0$ and
  $s = 1$.
- `sqWeight`, `ellArithmetic`: Dirichlet coefficients satisfying
  $\sum_{n=1}^\infty \ell(n) n^{-s} = \zeta(2s - 1) / \zeta(s)$ for $\mathrm{Re}(s) > 1$ and
  $|\ell(n)| \le n$.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L79–84: `sqWeight`, `ellArithmetic`, `LSeries_ellArithmetic`, `conreyX`, `conreyX_one_sub`.
- L229–232, L266–285, L290–296: `conreyXKern`, `conreyZetaIntegrand`, `conreyX_three_halves`.

## Formalization notes

None in the definitions themselves.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Complex Filter Metric Real Set
open scoped LSeries.notation Moebius Topology

/-! ### 1. Functional-equation factor `conreyX` -/

/-- The zeta functional-equation factor $X(s)$ satisfying
$X(1 - s) = 2 (2\pi)^{-s} \Gamma(s) \cos(\pi s / 2)$. -/
noncomputable def conreyX (s : ℂ) : ℂ :=
  2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
    Complex.cos ((Real.pi : ℂ) * (1 - s) / 2)

theorem conreyX_def :
    conreyX = fun s ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
      Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) := by rfl

@[simp]
theorem conreyX_one_sub (s : ℂ) :
    conreyX (1 - s) =
      2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) := by
  simp [conreyX]

@[simp]
theorem conreyX_zero : conreyX 0 = 0 := by
  have h := conreyX_one_sub 1
  rw [sub_self, mul_one, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, Real.cos_pi_div_two] at h
  simpa using h

theorem riemannZeta_one_sub_eq_conreyX_mul {s : ℂ} (hs_neg : ∀ n : ℕ, s ≠ -n) (hs_one : s ≠ 1) :
    riemannZeta (1 - s) = conreyX (1 - s) * riemannZeta s := by
  rw [conreyX_one_sub]
  exact riemannZeta_one_sub hs_neg hs_one

theorem conreyX_three_halves : conreyX (3 / 2 : ℂ) = -4 * (Real.pi : ℂ) := by
  have h1 : (1 - (3 / 2 : ℂ)) = -(1 / 2 : ℂ) := by ring
  dsimp only [conreyX]
  rw [h1]
  have hGamma_neg_half : Complex.Gamma (-(1 / 2 : ℂ)) = -2 * (Real.sqrt Real.pi : ℂ) := by
    have hadd := Complex.Gamma_add_one (-(1 / 2 : ℂ)) (by norm_num)
    rw [show -(1 / 2 : ℂ) + 1 = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal,
      Real.Gamma_one_half_eq] at hadd
    rw [hadd]
    ring
  have h2pi : (2 * (Real.pi : ℂ)) ^ (-(-(1 / 2 : ℂ))) =
      (Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ) := by
    rw [neg_neg, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      show 2 * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_mul zero_le_two, Complex.ofReal_mul]
  have hcos : Complex.cos ((Real.pi : ℂ) * (-(1 / 2 : ℂ)) / 2) = (Real.sqrt 2 : ℂ) / 2 := by
    rw [show (Real.pi : ℂ) * (-(1 / 2 : ℂ)) / 2 = ((-(Real.pi / 4) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cos, Real.cos_neg, Real.cos_pi_div_four, Complex.ofReal_div,
      Complex.ofReal_ofNat]
  rw [hGamma_neg_half, h2pi, hcos]
  have hsqrt2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]
  have hsqrtpi : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
  calc 2 * ((Real.sqrt 2 : ℂ) * (Real.sqrt Real.pi : ℂ)) * (-2 * (Real.sqrt Real.pi : ℂ)) *
        ((Real.sqrt 2 : ℂ) / 2)
      = -2 * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) *
          ((Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ)) := by ring
    _ = -2 * 2 * (Real.pi : ℂ) := by rw [hsqrt2, hsqrtpi]
    _ = -4 * (Real.pi : ℂ) := by ring

theorem conreyX_one_sub_mul_conreyX {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    conreyX (1 - s) * conreyX s = 1 := by
  have hsin_ne : Complex.sin ((Real.pi : ℂ) * s) ≠ 0 := by
    intro hsin
    rw [Complex.sin_eq_zero_iff] at hsin
    rcases hsin with ⟨k, hk⟩
    apply hs k
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    exact mul_left_cancel₀ hpi (by linear_combination hk)
  have hrefl : Complex.Gamma s * Complex.Gamma (1 - s) =
      (Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s) := Complex.Gamma_mul_Gamma_one_sub s
  have hcos : Complex.cos ((Real.pi : ℂ) * (1 - s) / 2) = Complex.sin ((Real.pi : ℂ) * s / 2) := by
    rw [show (Real.pi : ℂ) * (1 - s) / 2 = (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * s / 2 by ring,
      Complex.cos_pi_div_two_sub]
  have hsin2 : 2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2) =
      Complex.sin ((Real.pi : ℂ) * s) := by
    simpa [two_mul] using (Complex.sin_two_mul ((Real.pi : ℂ) * s / 2)).symm
  have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hpow : (2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) =
      (2 * (Real.pi : ℂ))⁻¹ := by
    rw [← Complex.cpow_add _ _ h2pi_ne,
      show -s + -(1 - s) = (-1 : ℂ) by ring, Complex.cpow_neg_one]
  rw [conreyX_one_sub, conreyX_def]
  dsimp only
  rw [hcos]
  calc 2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos ((Real.pi : ℂ) * s / 2) *
        (2 * (2 * (Real.pi : ℂ)) ^ (-(1 - s)) * Complex.Gamma (1 - s) *
          Complex.sin ((Real.pi : ℂ) * s / 2))
      = 2 * ((2 * (Real.pi : ℂ)) ^ (-s) * (2 * (Real.pi : ℂ)) ^ (-(1 - s))) *
          (Complex.Gamma s * Complex.Gamma (1 - s)) *
          (2 * Complex.sin ((Real.pi : ℂ) * s / 2) * Complex.cos ((Real.pi : ℂ) * s / 2)) := by
          ring
    _ = 2 * (2 * (Real.pi : ℂ))⁻¹ * ((Real.pi : ℂ) / Complex.sin ((Real.pi : ℂ) * s)) *
          Complex.sin ((Real.pi : ℂ) * s) := by rw [hpow, hrefl, hsin2]
    _ = 1 := by field_simp [h2pi_ne, hsin_ne]

theorem conreyX_one_sub_ne_zero {s : ℂ} (hs : ∀ k : ℤ, s ≠ k) :
    conreyX (1 - s) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (conreyX_one_sub_mul_conreyX hs)

theorem differentiableAt_conreyX_one_sub {s : ℂ} (hs_neg : ∀ n : ℕ, s ≠ -n) :
    DifferentiableAt ℂ (fun z ↦ conreyX (1 - z)) s := by
  have hfn : (fun z : ℂ ↦ conreyX (1 - z)) = fun z ↦
      2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * Complex.cos ((Real.pi : ℂ) * z / 2) := by
    ext z; exact conreyX_one_sub z
  rw [hfn]
  have h2pi_slit : (2 * (Real.pi : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp [Real.pi_pos])
  refine (((differentiableAt_const (2 : ℂ)).mul
    ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow (differentiableAt_id.neg) h2pi_slit)).mul
      (Complex.differentiableAt_Gamma s hs_neg)).mul ?_
  exact (((differentiableAt_const (Real.pi : ℂ)).mul differentiableAt_id).div_const 2).ccos

theorem analyticAt_conreyX_one_sub {s : ℂ} (hs_neg : ∀ n : ℕ, s ≠ -n) :
    AnalyticAt ℂ (fun z ↦ conreyX (1 - z)) s := by
  let S : Finset ℂ := (Finset.range (Nat.ceil (‖s‖ + 2) + 1)).image (fun n : ℕ ↦ -(n : ℂ))
  let U : Set ℂ := Metric.ball s 1 ∩ (S : Set ℂ)ᶜ
  have hU_open : IsOpen U := Metric.isOpen_ball.inter S.finite_toSet.isClosed.isOpen_compl
  have hs_mem : s ∈ U := by
    refine ⟨Metric.mem_ball_self zero_lt_one, ?_⟩
    simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_range, not_exists,
      not_and, S]
    intro n _ hne
    exact hs_neg n hne.symm
  have hdiff : DifferentiableOn ℂ (fun z ↦ conreyX (1 - z)) U := by
    intro z hz
    refine (differentiableAt_conreyX_one_sub fun n hzn ↦ ?_).differentiableWithinAt
    apply hz.2
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_range, S]
    refine ⟨n, ?_, hzn.symm⟩
    have hzball : dist z s < 1 := hz.1
    have hnorm : (n : ℝ) < ‖s‖ + 1 := by
      have h1 : (n : ℝ) = ‖-(n : ℂ)‖ := by simp
      have h2 : ‖z‖ ≤ ‖s‖ + ‖z - s‖ := norm_le_insert' z s
      rw [← hzn] at h1
      rw [dist_eq_norm] at hzball
      linarith
    have hceil : ‖s‖ + 2 ≤ Nat.ceil (‖s‖ + 2) := Nat.le_ceil _
    have hn_lt : (n : ℝ) < ((Nat.ceil (‖s‖ + 2) + 1 : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast hn_lt
  exact (hdiff.analyticOnNhd hU_open) s hs_mem

/-! ### 2. Removable-singularity kernels `cosDivOneSub`, `conreyXKern`, `conreyZetaIntegrand` -/

/-- Removable-singularity cosine kernel `cos(π s / 2) / (1 - s)` (`π / 2` at `s = 1`). -/
noncomputable def cosDivOneSub (s : ℂ) : ℂ :=
  -dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) 1 s

theorem cosDivOneSub_def :
    cosDivOneSub = fun s ↦ -dslope (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) 1 s := by
  rfl

theorem cosDivOneSub_eq_div {s : ℂ} (hs : s ≠ 1) :
    cosDivOneSub s = Complex.cos ((Real.pi : ℂ) * s / 2) / (1 - s) := by
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [cosDivOneSub, dslope_of_ne _ hs, slope_def_field,
    show (Real.pi : ℂ) * 1 / 2 = (Real.pi : ℂ) / 2 by ring, Complex.cos_pi_div_two, sub_zero]
  field_simp [hs1, hs2]
  ring

@[simp]
theorem cosDivOneSub_one : cosDivOneSub 1 = (Real.pi : ℂ) / 2 := by
  rw [cosDivOneSub, dslope_same]
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2))
      (-Complex.sin ((Real.pi : ℂ) / 2) * ((Real.pi : ℂ) / 2)) 1 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) 1 := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
    simpa only [mul_one] using hlin.ccos
  rw [hd.deriv, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_sin, Real.sin_pi_div_two]
  push_cast
  ring

theorem analyticAt_cosDivOneSub (s : ℂ) : AnalyticAt ℂ cosDivOneSub s := by
  have han : AnalyticAt ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) s := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2)) :=
      fun z ↦ (((differentiableAt_const (Real.pi : ℂ)).mul differentiableAt_id).div_const 2).ccos
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  exact (han.dslope 1).neg

/-- Removable-singularity factor `X(1 - s) / (1 - s)` (`1 / 2` at `s = 1`). -/
noncomputable def conreyXKern (s : ℂ) : ℂ :=
  -dslope (fun z : ℂ ↦ conreyX (1 - z)) 1 s

theorem conreyXKern_def :
    conreyXKern = fun s ↦ -dslope (fun z : ℂ ↦ conreyX (1 - z)) 1 s := by rfl

theorem conreyXKern_eq_div {s : ℂ} (hs : s ≠ 1) :
    conreyXKern s = conreyX (1 - s) / (1 - s) := by
  have hs1 : 1 - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hs2 : s - 1 ≠ 0 := sub_ne_zero.mpr hs
  rw [conreyXKern, dslope_of_ne _ hs, slope_def_field, sub_self, conreyX_zero, sub_zero]
  field_simp [hs1, hs2]
  ring

@[simp]
theorem conreyXKern_one : conreyXKern 1 = 1 / 2 := by
  rw [conreyXKern, dslope_same]
  have h2pi_slit : (2 * (Real.pi : ℂ)) ∈ Complex.slitPlane := Or.inl (by simp [Real.pi_pos])
  have hf : DifferentiableAt ℂ
      (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) 1 :=
    ((differentiableAt_const (2 : ℂ)).mul
      ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow (differentiableAt_id.neg) h2pi_slit)).mul
      Complex.differentiableAt_Gamma_one
  have hg : HasDerivAt (fun z : ℂ ↦ Complex.cos ((Real.pi : ℂ) * z / 2))
      (-(Real.pi : ℂ) / 2) 1 := by
    have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2) ((Real.pi : ℂ) / 2) 1 := by
      simpa only [id_eq, mul_one] using
        ((hasDerivAt_id (1 : ℂ)).const_mul (Real.pi : ℂ)).div_const (2 : ℂ)
    have h := hlin.ccos
    rw [mul_one, show (Real.pi : ℂ) / 2 = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_sin, Real.sin_pi_div_two] at h
    simpa [neg_div] using h
  have hprod : HasDerivAt (fun z : ℂ ↦ conreyX (1 - z))
      (deriv (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z) 1 *
          Complex.cos ((Real.pi : ℂ) * 1 / 2) +
        2 * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) * Complex.Gamma 1 * (-(Real.pi : ℂ) / 2)) 1 :=
    (hf.hasDerivAt.mul hg).congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ by simpa only [Pi.mul_apply] using conreyX_one_sub z)
  rw [hprod.deriv, show (Real.pi : ℂ) * 1 / 2 = (Real.pi : ℂ) / 2 by ring,
    Complex.cos_pi_div_two, mul_zero, zero_add]
  have hval : 2 * (2 * (Real.pi : ℂ)) ^ (-(1 : ℂ)) * Complex.Gamma 1 =
      (Real.pi : ℂ)⁻¹ := by
    rw [Complex.cpow_neg_one, Complex.Gamma_one, mul_one]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
  rw [hval]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

theorem analyticAt_conreyXKern {s : ℂ} (hs_neg : ∀ n : ℕ, s ≠ -n) :
    AnalyticAt ℂ conreyXKern s :=
  ((analyticAt_conreyX_one_sub hs_neg).dslope 1).neg

/-- Desingularized Mellin integrand for $f(x)/\pi$ on $\mathrm{Re}(s) > -1$:
`conreyZetaIntegrand s = π * X(1 - s) * ζ(2s + 2) / ((1 - s) * ζ(s + 1))` for `s ≠ 0, 1`. -/
noncomputable def conreyZetaIntegrand (s : ℂ) : ℂ :=
  (Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 1) * cosDivOneSub s *
    riemannZeta (2 * s + 2)) / riemannZeta₁ (s + 1)

theorem conreyZetaIntegrand_def :
    conreyZetaIntegrand = fun s ↦
      (Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 1) * cosDivOneSub s *
        riemannZeta (2 * s + 2)) / riemannZeta₁ (s + 1) := by rfl

theorem conreyZetaIntegrand_eq {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    conreyZetaIntegrand s =
      (Real.pi : ℂ) * conreyXKern s * riemannZeta (2 * s + 2) / riemannZeta (s + 1) := by
  have hG : Complex.Gamma (s + 1) = s * Complex.Gamma s := Complex.Gamma_add_one s hs0
  have hz : riemannZeta (s + 1) = s⁻¹ * riemannZeta₁ (s + 1) := by
    have hs1' : s + 1 ≠ 1 := fun h ↦ hs0 (add_eq_right.mp h)
    simpa only [add_sub_cancel_right] using riemannZeta_eq_inv_sub_mul hs1'
  have hz1 : riemannZeta₁ (s + 1) = s * riemannZeta (s + 1) := by
    rw [hz, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  rw [conreyZetaIntegrand, conreyXKern_eq_div hs1, conreyX_one_sub, cosDivOneSub_eq_div hs1,
    hG, hz1]
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  field_simp [hs0, h1s]

theorem conreyZetaIntegrand_eq_div {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    conreyZetaIntegrand s =
      (Real.pi : ℂ) * conreyX (1 - s) * riemannZeta (2 * s + 2) /
        ((1 - s) * riemannZeta (s + 1)) := by
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
  rw [conreyZetaIntegrand_eq hs0 hs1, conreyXKern_eq_div hs1]
  field_simp [h1s]

theorem analyticAt_conreyZetaIntegrand {s : ℂ} (hs_re : -1 < s.re)
    (hs_half : s ≠ -(1 / 2 : ℂ)) (hs_zeta : riemannZeta₁ (s + 1) ≠ 0) :
    AnalyticAt ℂ conreyZetaIntegrand s := by
  have hs_ne : s + 1 / 2 ≠ 0 := fun h ↦ hs_half (by linear_combination h)
  let r : ℝ := min ((s.re + 1) / 2) (‖s + 1 / 2‖ / 2)
  have hr_pos : 0 < r := lt_min (by linarith) (div_pos (norm_pos_iff.mpr hs_ne) zero_lt_two)
  let U : Set ℂ := Metric.ball s r
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hs_mem : s ∈ U := Metric.mem_ball_self hr_pos
  have hpi_pow : AnalyticAt ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) s := by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) := fun z ↦
      (differentiableAt_const (2 : ℂ)).mul
        ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow differentiableAt_id.neg
          (Or.inl (by simp [Real.pi_pos])))
    exact (hdiff.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  have hG : AnalyticAt ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) s := by
    have hGdiff : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 1)) U := by
      intro z hz
      have hz_re : -1 < z.re := by
        have hd : ‖z - s‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hr1 : r ≤ (s.re + 1) / 2 := min_le_left _ _
        have hre := (Complex.abs_re_le_norm (z - s)).trans_lt (hd.trans_le hr1)
        rw [sub_re, abs_lt] at hre
        linarith
      have hne : ∀ m : ℕ, z + 1 ≠ -(m : ℂ) := fun m hm ↦ by
        have hre := congrArg Complex.re hm
        simp only [add_re, one_re, neg_re, natCast_re] at hre
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      exact ((Complex.differentiableAt_Gamma (z + 1) hne).comp z
        (differentiableAt_id.add_const 1)).differentiableWithinAt
    exact (hGdiff.analyticOnNhd hU_open) s hs_mem
  have hz2 : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2)) s := by
    have hzdiff : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2)) U := by
      intro z hz
      have hz_ne : 2 * z + 2 ≠ 1 := by
        intro heq
        have hzh : z = -(1 / 2 : ℂ) := by linear_combination heq / 2
        have hd : ‖z - s‖ < r := by simpa [dist_eq_norm] using Metric.mem_ball.mp hz
        have hr2 : r ≤ ‖s + 1 / 2‖ / 2 := min_le_right _ _
        have hnorm : ‖z - s‖ = ‖s + 1 / 2‖ := by
          rw [hzh, show -(1 / 2 : ℂ) - s = -(s + 1 / 2) by ring, norm_neg]
        linarith [norm_nonneg (s + 1 / 2)]
      exact ((differentiableAt_riemannZeta hz_ne).comp z
        (((differentiableAt_const (2 : ℂ)).mul differentiableAt_id).add_const
          2)).differentiableWithinAt
    exact (hzdiff.analyticOnNhd hU_open) s hs_mem
  have hnum : AnalyticAt ℂ (fun z : ℂ ↦
      (Real.pi : ℂ) * (2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma (z + 1) *
        cosDivOneSub z * riemannZeta (2 * z + 2))) s :=
    analyticAt_const.mul (((hpi_pow.mul hG).mul (analyticAt_cosDivOneSub s)).mul hz2)
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ riemannZeta₁ (z + 1)) s :=
    ((differentiable_riemannZeta₁.comp
      (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd isOpen_univ) s
      (Set.mem_univ s)
  exact hnum.div hden hs_zeta

/-! ### 3. The arithmetic function `ellArithmetic` ($\ell(n)$) -/

/-- Weighted square indicator sending `m ^ 2` (`m ≥ 1`) to `(m : ℤ)` and all other `n` to `0`. -/
def sqWeight : ArithmeticFunction ℤ where
  toFun n := if n = 0 then 0 else if IsSquare n then (Nat.sqrt n : ℤ) else 0
  map_zero' := by simp

theorem sqWeight_def :
    sqWeight = ⟨fun n ↦ if n = 0 then 0 else if IsSquare n then (Nat.sqrt n : ℤ) else 0,
      by simp⟩ := by rfl

@[simp]
theorem sqWeight_sq {m : ℕ} (hm : m ≠ 0) : sqWeight (m ^ 2) = (m : ℤ) := by
  have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  have hsq : IsSquare (m ^ 2) := ⟨m, sq m⟩
  rw [sqWeight, ArithmeticFunction.coe_mk, ite_eq_right (fun h ↦ (hm2 h).elim),
    ite_eq_left hsq, sq, Nat.sqrt_eq]

theorem sqWeight_eq_zero_of_not_isSquare {n : ℕ} (hn : ¬ IsSquare n) : sqWeight n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · rw [sqWeight, ArithmeticFunction.coe_mk, ite_eq_right (fun h ↦ (hn0 h).elim),
      ite_eq_right (fun h ↦ (hn h).elim)]

/-- Conrey's arithmetic function $\ell = \mathrm{sqWeight} \ast \mu$, whose Dirichlet series is
$\sum_{n=1}^\infty \ell(n) n^{-s} = \zeta(2s - 1) / \zeta(s)$ for $\mathrm{Re}(s) > 1$. -/
def ellArithmetic : ArithmeticFunction ℤ :=
  sqWeight * (μ : ArithmeticFunction ℤ)

theorem ellArithmetic_def : ellArithmetic = sqWeight * (μ : ArithmeticFunction ℤ) := by rfl

@[simp]
theorem ellArithmetic_apply (n : ℕ) :
    ellArithmetic n = ∑ d ∈ n.divisors, sqWeight d * μ (n / d) := by
  rw [ellArithmetic, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (f := fun d e ↦ sqWeight d * μ e)]

private lemma term_sqWeight_sq (s : ℂ) (m : ℕ) :
    LSeries.term ↗sqWeight s (m ^ 2) = LSeries.term 1 (2 * s - 1) m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp
  · have hm2 : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [LSeries.term_of_ne_zero hm2, LSeries.term_of_ne_zero hm, sqWeight_sq hm, Pi.one_apply]
    have hpow2 : (((m ^ 2 : ℕ) : ℂ) ^ s) = ((m : ℂ) ^ (2 * s)) := by
      have hcast : (((m ^ 2 : ℕ) : ℂ)) = ((((m : ℝ) ^ (2 : ℝ) : ℝ) : ℂ)) := by
        norm_cast
      rw [hcast, ← Complex.cpow_mul_ofReal_nonneg (Nat.cast_nonneg m) 2 s]
      simp
    have hpow : (m : ℂ) ^ (2 * s - 1) = (m : ℂ) ^ (2 * s) * (m : ℂ) ^ (-1 : ℂ) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ hmC]
    rw [hpow2, hpow, Complex.cpow_neg_one]
    field_simp [hmC]
    norm_cast

private lemma term_sqWeight_eq_zero_of_notMem_range {s : ℂ} {n : ℕ}
    (hn : n ∉ Set.range (fun m : ℕ ↦ m ^ 2)) : LSeries.term ↗sqWeight s n = 0 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hnsq : ¬ IsSquare n := fun ⟨m, hm⟩ ↦ hn ⟨m, hm.trans (sq m).symm ▸ rfl⟩
    simp [LSeries.term_of_ne_zero hn0, sqWeight_eq_zero_of_not_isSquare hnsq]

theorem LSeriesSummable_sqWeight {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗sqWeight s := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [LSeriesSummable,
    ← hinj.summable_iff (fun _ hn ↦ term_sqWeight_eq_zero_of_notMem_range hn),
    Function.comp_def]
  simp_rw [term_sqWeight_sq]
  rw [← LSeriesSummable, LSeriesSummable_one_iff]
  simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]
  linarith

theorem LSeries_sqWeight {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗sqWeight s = riemannZeta (2 * s - 1) := by
  have hinj : Function.Injective (fun m : ℕ ↦ m ^ 2) := Nat.pow_left_injective (by norm_num)
  have hsupp : Function.support (LSeries.term ↗sqWeight s) ⊆ Set.range (fun m : ℕ ↦ m ^ 2) :=
    fun _ hn ↦ by_contra fun hnr ↦ hn (term_sqWeight_eq_zero_of_notMem_range hnr)
  have hs2 : 1 < (2 * s - 1).re := by
    simp only [sub_re, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero, one_re]; linarith
  rw [LSeries, ← hinj.tsum_eq hsupp]
  simp_rw [term_sqWeight_sq]
  exact LSeries_one_eq_riemannZeta hs2

theorem LSeriesSummable_ellArithmetic {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable ↗ellArithmetic s := by
  have hmul := ArithmeticFunction.LSeriesSummable_mul
    (f := (sqWeight : ArithmeticFunction ℂ))
    (g := ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (by simpa using LSeriesSummable_sqWeight hs)
    (by simpa using LSeriesSummable_moebius_iff.mpr hs)
  rw [← intCoe_mul, ← ellArithmetic_def] at hmul
  exact (LSeriesSummable_congr s (fun {_} _ ↦ by simp)).mp hmul

theorem LSeries_ellArithmetic {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗ellArithmetic s = riemannZeta (2 * s - 1) / riemannZeta s := by
  have hmul := ArithmeticFunction.LSeries_mul'
    (f := (sqWeight : ArithmeticFunction ℂ))
    (g := ((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ))
    (by simpa using LSeriesSummable_sqWeight hs)
    (by simpa using LSeriesSummable_moebius_iff.mpr hs)
  rw [← intCoe_mul, ← ellArithmetic_def] at hmul
  have hL : LSeries ↗(ellArithmetic : ArithmeticFunction ℤ) s =
      LSeries ↗(ellArithmetic : ArithmeticFunction ℂ) s :=
    LSeries_congr (fun {_} _ ↦ by rw [ArithmeticFunction.intCoe_apply]) s
  have hsq : LSeries ↗(sqWeight : ArithmeticFunction ℂ) s = LSeries ↗sqWeight s :=
    LSeries_congr (fun {_} _ ↦ by rw [ArithmeticFunction.intCoe_apply]) s
  have hμ : LSeries ↗((μ : ArithmeticFunction ℤ) : ArithmeticFunction ℂ) s = LSeries ↗μ s :=
    LSeries_congr (fun {_} _ ↦ by rw [ArithmeticFunction.intCoe_apply]) s
  have hinv : riemannZeta s * LSeries ↗μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]
    exact LSeries_one_mul_Lseries_moebius hs
  have hμ_val : LSeries ↗μ s = (riemannZeta s)⁻¹ := (inv_eq_of_mul_eq_one_right hinv).symm
  rw [hL, hmul, hsq, hμ, LSeries_sqWeight hs, hμ_val, div_eq_mul_inv]

theorem natAbs_ellArithmetic_le (n : ℕ) : (ellArithmetic n).natAbs ≤ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · have hle1 : (ellArithmetic n).natAbs ≤ ∑ d ∈ n.divisors, (sqWeight d).natAbs := by
      rw [ellArithmetic_apply, ← Int.ofNat_le, Nat.cast_sum]
      calc ((∑ d ∈ n.divisors, sqWeight d * μ (n / d)).natAbs : ℤ)
          = |∑ d ∈ n.divisors, sqWeight d * μ (n / d)| := (Int.abs_eq_natAbs _).symm
        _ ≤ ∑ d ∈ n.divisors, |sqWeight d * μ (n / d)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d ∈ n.divisors, |sqWeight d| := by
            refine Finset.sum_le_sum fun d _ ↦ ?_
            rw [abs_mul]
            have hμ : |μ (n / d)| ≤ 1 := ArithmeticFunction.abs_moebius_le_one
            simpa only [mul_one] using mul_le_mul_of_nonneg_left hμ (abs_nonneg _)
        _ = ∑ d ∈ n.divisors, ((sqWeight d).natAbs : ℤ) :=
            Finset.sum_congr rfl fun d _ ↦ Int.abs_eq_natAbs _
    have hinj : Set.InjOn Nat.sqrt (n.divisors.filter (fun d ↦ d ≠ 0 ∧ IsSquare d)) := by
      intro a ha b hb hab
      rw [Finset.mem_coe, Finset.mem_filter] at ha hb
      rcases ha.2.2 with ⟨x, rfl⟩
      rcases hb.2.2 with ⟨y, rfl⟩
      rw [Nat.sqrt_eq, Nat.sqrt_eq] at hab
      rw [hab]
    have hmap : ∑ d ∈ n.divisors, (sqWeight d).natAbs ≤
        ∑ k ∈ Finset.Icc 1 (Nat.sqrt n), k := by
      have hfilt : ∑ d ∈ n.divisors, (sqWeight d).natAbs =
          ∑ d ∈ n.divisors.filter (fun d ↦ d ≠ 0 ∧ IsSquare d), (sqWeight d).natAbs := by
        refine (Finset.sum_filter_of_ne fun d _ hnd ↦ ?_).symm
        rcases eq_or_ne d 0 with rfl | hd0
        · simp at hnd
        · refine ⟨hd0, ?_⟩
          by_contra hnot
          exact hnd (by simp [sqWeight_eq_zero_of_not_isSquare hnot])
      have hterm : ∑ d ∈ n.divisors.filter (fun d ↦ d ≠ 0 ∧ IsSquare d), (sqWeight d).natAbs =
          ∑ d ∈ n.divisors.filter (fun d ↦ d ≠ 0 ∧ IsSquare d), Nat.sqrt d := by
        refine Finset.sum_congr rfl fun d hd ↦ ?_
        rw [Finset.mem_filter] at hd
        rw [sqWeight, ArithmeticFunction.coe_mk, ite_eq_right (fun h ↦ (hd.2.1 h).elim),
          ite_eq_left hd.2.2, Int.natAbs_natCast]
      rw [hfilt, hterm]
      refine Finset.sum_le_sum_of_injOn Nat.sqrt hinj ?_ (fun _ _ ↦ le_rfl)
        (fun _ _ _ ↦ Nat.zero_le _)
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨a, ha, rfl⟩
      rw [Finset.mem_filter] at ha
      rw [Finset.mem_Icc]
      refine ⟨Nat.pos_of_ne_zero fun h0 ↦ ?_, Nat.sqrt_le_sqrt (Nat.le_of_dvd
        (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors ha.1))⟩
      rcases ha.2.2 with ⟨x, rfl⟩
      rw [Nat.sqrt_eq] at h0
      exact ha.2.1 (by simp [h0])
    have hsum_tri : ∑ k ∈ Finset.Icc 1 (Nat.sqrt n), k ≤ (Nat.sqrt n) * (Nat.sqrt n) := by
      set m := Nat.sqrt n
      have h2 : 2 * ∑ k ∈ Finset.Icc 1 m, k = m * (m + 1) := by
        have hIcc : Finset.Icc 1 m = (Finset.range m).map
            ⟨Nat.succ, Nat.succ_injective⟩ := by
          ext k
          simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
            Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
          constructor
          · rintro ⟨h1, hm⟩
            exact ⟨k - 1, by omega, by omega⟩
          · rintro ⟨a, ha, rfl⟩
            omega
        rw [hIcc, Finset.sum_map]
        induction m with
        | zero => simp
        | succ r ih =>
          rw [Finset.sum_range_succ, mul_add, ih]
          simp only [Function.Embedding.coeFn_mk, Nat.succ_eq_add_one]
          ring
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · simp [hm0]
      · have hle_double : m * (m + 1) ≤ 2 * (m * m) := by nlinarith
        omega
    exact hle1.trans (hmap.trans (hsum_tri.trans (Nat.sqrt_le n)))

theorem abs_ellArithmetic_le (n : ℕ) : |(ellArithmetic n : ℝ)| ≤ (n : ℝ) := by
  have h : (ellArithmetic n).natAbs ≤ n := natAbs_ellArithmetic_le n
  have h1 : |(ellArithmetic n : ℤ)| ≤ (n : ℤ) := by
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h
  exact_mod_cast h1

end Papers.arxiv_2404_19647

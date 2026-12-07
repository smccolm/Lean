module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2404_19647.ExplicitFormulaHelpers
public import TauCeti.Analysis.Contour.Residue.Basic

import PaperLib.Analysis.SpecialFunctions.VerticalStirling
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import PaperLib.NumberTheory.RiemannHypothesis.Littlewood
import PaperLib.NumberTheory.RiemannHypothesis.Titchmarsh
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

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
# Explicit Formula for `conreyF` and Converse Inequality for `arXiv:2404.19647`

Formalization of Theorem 2, Erratum #2 (missing factor `1 / 2` in the residue at `s = -1/2`),
the simple-zero residue formula, and the conditional converse inequality (`eqn:ineq`) from
Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"* (`arXiv:2404.19647`, compiled
lines 74–98 and 287–316):

- `residue_conreyIntegrand_neg_half`: exact residue of `conreyZetaIntegrandStrip z * x^(1-z)` at
  `z = -1/2` equals `-(4π / (3 ζ(1/2))) x^(3/2)`.
- `erratum_theorem_two_l294`: proves `X(3/2) / ((3/2) ζ(1/2)) x^(3/2) = -(8π / (3 ζ(1/2)))
  x^(3/2) ≠ -(4π / (3 ζ(1/2))) x^(3/2)`.
- `conrey_theorem_two_of_rh`, `conrey_theorem_two`: conditional explicit formula for `f(x)` under
  an explicit `RiemannHypothesis` hypothesis and standard Lean axioms.
- `residue_conreyIntegrand_sub_one_of_deriv_ne_zero`: simple-zero residue at `z = ρ - 1`.
- `conrey_converse_of_eqn_ineq`: under RH, simplicity of critical-strip zeros, and `eqn:ineq`,
  `f(x) ≥ 0` for all `x ∈ [0, 1/4]` (proved under standard Lean axioms).

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L75–85, L287–315: `conrey_theorem_two_of_rh`, `conrey_theorem_two`,
  `residue_conreyIntegrand_neg_half`, `residue_conreyIntegrand_sub_one_of_deriv_ne_zero`.
- L87–98: `conrey_converse_of_eqn_ineq`.
- L294–295: `erratum_theorem_two_l294`.
-/

public section

namespace Papers.arxiv_2404_19647

open Complex Filter MeasureTheory Real Set
open scoped ComplexOrder Interval Topology

/-! ### 1. Residue at `s = -1/2` and Erratum #2 (`L294–295`) -/

private lemma differentiableAt_cpow_one_sub {x : ℝ} (hx : 0 < x) (z : ℂ) :
    DifferentiableAt ℂ (fun s : ℂ ↦ (x : ℂ) ^ (1 - s)) z :=
  (differentiableAt_const (x : ℂ)).cpow (differentiableAt_const 1 |>.sub differentiableAt_id)
    (Or.inl (by simp [hx]))

private lemma diff_conreyIntegrand_punctured_neg_half {x : ℝ} (hx : 0 < x) :
    ∀ᶠ z in 𝓝[≠] (-1 / 2 : ℂ),
      DifferentiableAt ℂ (fun s ↦ conreyZetaIntegrandStrip s * (x : ℂ) ^ (1 - s)) z := by
  have hre : ∀ᶠ z in 𝓝 (-1 / 2 : ℂ), (-2 : ℝ) < z.re ∧ z.re < 1 :=
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds (by norm_num)
  have hz_ne : ∀ᶠ z in 𝓝 (-1 / 2 : ℂ), riemannZeta (z + 1) ≠ 0 := by
    refine ContinuousAt.eventually_ne
      ((differentiableAt_riemannZeta (by norm_num : (-1 / 2 : ℂ) + 1 ≠ 1)).comp (-1 / 2)
        (differentiableAt_id.add_const 1)).continuousAt ?_
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring]
    exact riemannZeta_half_ne_zero
  filter_upwards [nhdsWithin_le_nhds hre, nhdsWithin_le_nhds hz_ne, self_mem_nhdsWithin]
    with z hzre hzz hzne
  have hne_half : z ≠ -(1 / 2 : ℂ) := by
    simpa [neg_div] using Set.mem_compl_singleton_iff.mp hzne
  exact (analyticAt_conreyZetaIntegrandStrip_of_strip hzre.1 hzre.2 hne_half
    hzz).differentiableAt.mul (differentiableAt_cpow_one_sub hx z)

private lemma tendsto_sub_mul_conreyIntegrand_neg_half {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun z : ℂ ↦ (z - (-1 / 2 : ℂ)) * (conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)))
      (𝓝[≠] (-1 / 2 : ℂ))
      (𝓝 (-(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ))) := by
  have hval : 2 * riemannZeta ((-1 / 2 : ℂ) + 1) ≠ 0 := by
    rw [show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring]
    exact mul_ne_zero two_ne_zero riemannZeta_half_ne_zero
  have hk_cont : ContinuousAt conreyXKern (-1 / 2) :=
    (analyticAt_conreyXKern fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [neg_div, one_div, neg_re, inv_re, re_ofNat, normSq_ofNat, natCast_re] at hre
      have hnZ : (2 : ℤ) * n = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * (n : ℝ) = 1)
      omega).continuousAt
  have hcont_num : ContinuousAt
      (fun z : ℂ ↦ riemannZeta₁ (2 * z + 2) * (conreyXKern z * (x : ℂ) ^ (1 - z))) (-1 / 2) :=
    ((differentiable_riemannZeta₁.comp
      (((differentiable_const 2).mul differentiable_id).add_const 2)).continuous.continuousAt).mul
      (hk_cont.mul (differentiableAt_cpow_one_sub hx _).continuousAt)
  have hcont_den : ContinuousAt (fun z : ℂ ↦ 2 * riemannZeta (z + 1)) (-1 / 2) :=
    continuousAt_const.mul ((differentiableAt_riemannZeta
      (by norm_num : (-1 / 2 : ℂ) + 1 ≠ 1)).comp (-1 / 2)
      (differentiableAt_id.add_const 1)).continuousAt
  have hlim_all : Tendsto
      (fun z : ℂ ↦
        riemannZeta₁ (2 * z + 2) * (conreyXKern z * (x : ℂ) ^ (1 - z)) /
          (2 * riemannZeta (z + 1)))
      (𝓝[≠] (-1 / 2 : ℂ))
      (𝓝 (-(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ))) := by
    have hlim0 := (hcont_num.div hcont_den hval).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(-1 / 2 : ℂ)}ᶜ))
    dsimp only [Pi.div_apply] at hlim0
    have heq_val : riemannZeta₁ (2 * (-1 / 2 : ℂ) + 2) *
          (conreyXKern (-1 / 2) * (x : ℂ) ^ (1 - (-1 / 2 : ℂ))) /
          (2 * riemannZeta ((-1 / 2 : ℂ) + 1)) =
        -(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) := by
      have hk : conreyXKern (-1 / 2) = -8 * (Real.pi : ℂ) / 3 := by
        rw [conreyXKern_eq_div (by norm_num),
          show (1 - (-1 / 2 : ℂ)) = 3 / 2 by ring, conreyX_three_halves]; ring
      rw [show 2 * (-1 / 2 : ℂ) + 2 = 1 by ring, riemannZeta₁_one, hk,
        show (1 - (-1 / 2 : ℂ)) = 3 / 2 by ring, show (-1 / 2 : ℂ) + 1 = 1 / 2 by ring]
      field_simp [riemannZeta_half_ne_zero]; ring
    rwa [heq_val] at hlim0
  refine hlim_all.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 / 2 : ℂ) ≠ 0)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 / 2 : ℂ) ≠ -1)),
    nhdsWithin_le_nhds (isOpen_ne.mem_nhds (by norm_num : (-1 / 2 : ℂ) ≠ 1)),
    self_mem_nhdsWithin] with z hz0 hz_neg1 hz1 hzne
  have hzne' : z ≠ (-1 / 2 : ℂ) := Set.mem_compl_singleton_iff.mp hzne
  have h2z_ne : 2 * z + 2 ≠ 1 := fun h ↦ hzne' (by linear_combination h / 2)
  have h_eq1 : (2 * (z - (-1 / 2 : ℂ)))⁻¹ * (z - (-1 / 2 : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [mul_inv_rev, mul_right_comm, inv_mul_cancel₀ (sub_ne_zero.mpr hzne'), one_mul]
  rw [conreyZetaIntegrandStrip_eq hz0 hz_neg1 hz1,
    riemannZeta_eq_inv_sub_mul (s := 2 * z + 2) h2z_ne,
    show 2 * z + 2 - 1 = 2 * (z - (-1 / 2 : ℂ)) by ring]
  calc riemannZeta₁ (2 * z + 2) * (conreyXKern z * (x : ℂ) ^ (1 - z)) /
        (2 * riemannZeta (z + 1))
      = riemannZeta₁ (2 * z + 2) * (conreyXKern z * (x : ℂ) ^ (1 - z)) *
          ((2 * (z - (-1 / 2 : ℂ)))⁻¹ * (z - (-1 / 2 : ℂ))) / riemannZeta (z + 1) := by
        rw [h_eq1]; ring
    _ = (z - (-1 / 2 : ℂ)) * (conreyXKern z * ((2 * (z - (-1 / 2 : ℂ)))⁻¹ *
          riemannZeta₁ (2 * z + 2)) / riemannZeta (z + 1) * (x : ℂ) ^ (1 - z)) := by ring

/-- The residue of `conreyZetaIntegrandStrip s * x^(1-s)` at `s = -1/2` equals
`-(4π / (3 ζ(1/2))) * x^(3/2)` (`L295`). -/
theorem residue_conreyIntegrand_neg_half {x : ℝ} (hx : 0 < x) :
    TauCeti.Contour.residue
        (fun s ↦ conreyZetaIntegrandStrip s * (x : ℂ) ^ (1 - s)) (-1 / 2) =
      -(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) :=
  TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
      (diff_conreyIntegrand_punctured_neg_half hx)
      (tendsto_sub_mul_conreyIntegrand_neg_half hx))
    (tendsto_sub_mul_conreyIntegrand_neg_half hx)

/-- **Erratum #2 (`L294`)**: the intermediate formula `X(3/2) / ((3/2) * ζ(1/2)) * x^(3/2)`
equals `-(8π / (3 ζ(1/2))) * x^(3/2)`, which differs from the true residue
`-(4π / (3 ζ(1/2))) * x^(3/2)` by the omitted factor `1/2 = Res_{s=-1/2} ζ(2s+2)`. -/
theorem erratum_theorem_two_l294 {x : ℝ} (hx : 0 < x) :
    conreyX (3 / 2) / ((3 / 2 : ℂ) * riemannZeta (1 / 2)) * (x : ℂ) ^ (3 / 2 : ℂ) =
        -(8 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) ∧
      conreyX (3 / 2) / ((3 / 2 : ℂ) * riemannZeta (1 / 2)) * (x : ℂ) ^ (3 / 2 : ℂ) ≠
        -(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) := by
  have heq : conreyX (3 / 2) / ((3 / 2 : ℂ) * riemannZeta (1 / 2)) * (x : ℂ) ^ (3 / 2 : ℂ) =
      -(8 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) := by
    rw [conreyX_three_halves]; ring
  refine ⟨heq, fun h ↦ ?_⟩
  rw [heq] at h
  have hpow : (x : ℂ) ^ (3 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
  have hden : (3 : ℂ) * riemannZeta (1 / 2) ≠ 0 :=
    mul_ne_zero three_ne_zero riemannZeta_half_ne_zero
  have hnum := congrArg (· * (3 * riemannZeta (1 / 2))) (mul_right_cancel₀ hpow h)
  simp only [neg_mul] at hnum
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hnum
  exact (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) (by linear_combination hnum.symm / 4)

/-! ### 2. Simple-zero residue at `s = ρ - 1` (`L84–85`, `L297–298`) -/

private lemma tendsto_add_one_nhdsWithin (ρ : ℂ) :
    Tendsto (fun z : ℂ ↦ z + 1) (𝓝[≠] (ρ - 1)) (𝓝[≠] ρ) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun z : ℂ ↦ z + 1) (ρ - 1) := continuousAt_id.add continuousAt_const
    simpa [sub_add_cancel] using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {ρ - 1}ᶜ))
  · filter_upwards [self_mem_nhdsWithin] with z hzne hmem
    exact Set.mem_compl_singleton_iff.mp hzne
      (by linear_combination Set.mem_singleton_iff.mp hmem)

/-- At a simple zero `ρ` of `riemannZeta` in `0 < Re ρ < 1`, the residue of
`conreyZetaIntegrandStrip s * x^(1-s)` at `s = ρ - 1` equals
`X(2 - ρ) ζ(2ρ) x^(2 - ρ) / ((2 - ρ) ζ'(ρ))`. -/
theorem residue_conreyIntegrand_sub_one_of_deriv_ne_zero {x : ℝ} (hx : 0 < x) {ρ : ℂ}
    (hρ0 : 0 < ρ.re) (hρ1 : ρ.re < 1) (hζ : riemannZeta ρ = 0)
    (hζ' : deriv riemannZeta ρ ≠ 0) :
    TauCeti.Contour.residue
        (fun s ↦ conreyZetaIntegrandStrip s * (x : ℂ) ^ (1 - s)) (ρ - 1) =
      conreyX (2 - ρ) * riemannZeta (2 * ρ) * (x : ℂ) ^ (2 - ρ) /
        ((2 - ρ) * deriv riemannZeta ρ) := by
  have hρ_im : ρ.im ≠ 0 := fun him ↦ riemannZeta_ne_zero_of_real_mem_Ioo hρ0 hρ1
    (by have h : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him]); rwa [← h])
  have hρ_ne1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ1; norm_num at hρ1
  have hslope : Tendsto (fun w : ℂ ↦ riemannZeta w / (w - ρ)) (𝓝[≠] ρ)
      (𝓝 (deriv riemannZeta ρ)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp
      (differentiableAt_riemannZeta hρ_ne1).hasDerivAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w _
    simp [slope_def_field, hζ, sub_zero]
  have hinv_slope : Tendsto (fun z : ℂ ↦ (z - (ρ - 1)) / riemannZeta (z + 1))
      (𝓝[≠] (ρ - 1)) (𝓝 (deriv riemannZeta ρ)⁻¹) :=
    ((hslope.inv₀ hζ').comp (tendsto_add_one_nhdsWithin ρ)).congr fun z ↦ by
      simp [inv_div, sub_sub_eq_add_sub, add_sub_right_comm]
  have hd : ∀ᶠ z in 𝓝[≠] (ρ - 1),
      DifferentiableAt ℂ (fun s ↦ conreyZetaIntegrandStrip s * (x : ℂ) ^ (1 - s)) z := by
    have hre : ∀ᶠ z in 𝓝 (ρ - 1), (-2 : ℝ) < z.re ∧ z.re < 1 :=
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds
        ⟨by simp; linarith, by simp; linarith⟩
    have hhalf : ∀ᶠ z in 𝓝 (ρ - 1), z ≠ -(1 / 2 : ℂ) :=
      isOpen_ne.mem_nhds fun h ↦ hρ_im (by simpa using congrArg Complex.im h)
    have hζ_nz : ∀ᶠ w in 𝓝[≠] ρ, riemannZeta w ≠ 0 := by
      filter_upwards [hslope.eventually_ne hζ'] with w hw h0; apply hw; simp [h0]
    filter_upwards [nhdsWithin_le_nhds hre, nhdsWithin_le_nhds hhalf,
      (tendsto_add_one_nhdsWithin ρ).eventually hζ_nz] with z hzre hzh hzz
    exact (analyticAt_conreyZetaIntegrandStrip_of_strip hzre.1 hzre.2 hzh
      hzz).differentiableAt.mul (differentiableAt_cpow_one_sub hx z)
  have hlim : Tendsto
      (fun z : ℂ ↦ (z - (ρ - 1)) * (conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)))
      (𝓝[≠] (ρ - 1))
      (𝓝 (conreyX (2 - ρ) * riemannZeta (2 * ρ) * (x : ℂ) ^ (2 - ρ) /
        ((2 - ρ) * deriv riemannZeta ρ))) := by
    have him_ne : ∀ c : ℂ, c.im = 0 → ρ - 1 ≠ c := fun c hc h ↦
      hρ_im (by have him := congrArg Complex.im h; simpa [hc] using him)
    have h2ρ_ne1 : 2 * ρ ≠ 1 := fun h ↦ hρ_im (by
      have him := congrArg Complex.im h
      simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, one_im] at him; linarith)
    have hk_cont : ContinuousAt conreyXKern (ρ - 1) :=
      (analyticAt_conreyXKern fun n hn ↦
        hρ_im (by have him := congrArg Complex.im hn; simpa using him)).continuousAt
    have hζ2_cont : ContinuousAt (fun z : ℂ ↦ riemannZeta (2 * z + 2)) (ρ - 1) :=
      ((differentiableAt_riemannZeta (by
        rw [show 2 * (ρ - 1) + 2 = 2 * ρ by ring]; exact h2ρ_ne1)).comp (ρ - 1)
          (((differentiableAt_const 2).mul differentiableAt_id).add_const 2)).continuousAt
    have hprod_cont : Tendsto
        (fun z : ℂ ↦ conreyXKern z * riemannZeta (2 * z + 2) * (x : ℂ) ^ (1 - z) *
          ((z - (ρ - 1)) / riemannZeta (z + 1)))
        (𝓝[≠] (ρ - 1))
        (𝓝 (conreyXKern (ρ - 1) * riemannZeta (2 * (ρ - 1) + 2) *
          (x : ℂ) ^ (1 - (ρ - 1)) * (deriv riemannZeta ρ)⁻¹)) :=
      (((hk_cont.mul hζ2_cont).mul
        (differentiableAt_cpow_one_sub hx _).continuousAt).tendsto.mono_left
        (nhdsWithin_le_nhds (s := {ρ - 1}ᶜ))).mul hinv_slope
    have h2ρ0 : 2 - ρ ≠ 0 := fun h ↦ hρ_im (by
      have him := congrArg Complex.im h
      simp only [sub_im, im_ofNat, zero_sub, zero_im] at him; linarith)
    have hval_eq : conreyXKern (ρ - 1) * riemannZeta (2 * (ρ - 1) + 2) *
        (x : ℂ) ^ (1 - (ρ - 1)) * (deriv riemannZeta ρ)⁻¹ =
        conreyX (2 - ρ) * riemannZeta (2 * ρ) * (x : ℂ) ^ (2 - ρ) /
          ((2 - ρ) * deriv riemannZeta ρ) := by
      rw [conreyXKern_eq_div (him_ne 1 rfl), show 1 - (ρ - 1) = 2 - ρ by ring,
        show 2 * (ρ - 1) + 2 = 2 * ρ by ring]
      field_simp [h2ρ0, hζ']
    rw [hval_eq] at hprod_cont
    refine hprod_cont.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds (him_ne 0 rfl)),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (him_ne (-1) (by simp))),
      nhdsWithin_le_nhds (isOpen_ne.mem_nhds (him_ne 1 rfl))] with z hz0 hz_neg1 hz1
    rw [conreyZetaIntegrandStrip_eq hz0 hz_neg1 hz1]; ring
  exact TauCeti.Contour.residue_eq_of_tendsto_sub_mul
    (TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul hd hlim) hlim

/-! ### 3. Horizontal bounds and `MeromorphicAt` on the critical strip -/

private lemma norm_cos_pi_div_two_le (s : ℂ) :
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
        have h1 := neg_le_abs s.im; have h2 := le_abs_self s.im; have hpi := Real.pi_pos
        gcongr; nlinarith
    _ = Real.exp (Real.pi * |s.im| / 2) := by ring

private lemma exists_norm_conreyXKern_le_strip_any (a₀ a₁ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ ∈ Icc a₀ a₁, ∀ t : ℝ, 1 ≤ |t| →
      ‖conreyXKern ((σ : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * |t| ^ (σ - 3 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hGam⟩ := Complex.exists_vertical_strip_Gamma_bounds a₀ a₁
  refine ⟨2 * (2 * Real.pi) ^ (-a₀) * c₂, by positivity, fun σ hσ t ht ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
  have hs_ne : s ≠ 1 := fun h ↦ by
    have him := congrArg Complex.im h
    simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add, one_im] at him
    rw [him, abs_zero] at ht; linarith
  rw [conreyXKern_eq_div hs_ne, conreyX_one_sub, norm_div]
  have h2pi_pow : ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ ≤ (2 * Real.pi) ^ (-a₀) := by
    rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), show (-s).re = -σ by simp [s] ]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (neg_le_neg hσ.1)
  have hGam_bd := (hGam σ hσ t ht).2
  have hcos_bd : ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤ Real.exp (Real.pi * |t| / 2) := by
    simpa [s] using norm_cos_pi_div_two_le s
  have hden_ge : |t| ≤ ‖1 - s‖ := by simpa [s, abs_neg] using Complex.abs_im_le_norm (1 - s)
  have ht0 : 0 < |t| := by linarith
  have hnum : ‖2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
        Complex.cos ((Real.pi : ℂ) * s / 2)‖ ≤
      2 * (2 * Real.pi) ^ (-a₀) * c₂ * |t| ^ (σ - 1 / 2) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
    calc 2 * ‖(2 * (Real.pi : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ *
          ‖Complex.cos ((Real.pi : ℂ) * s / 2)‖
        ≤ 2 * (2 * Real.pi) ^ (-a₀) * (c₂ * |t| ^ (σ - 1 / 2) * Real.exp (-Real.pi * |t| / 2)) *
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

private lemma meromorphicAt_conreyIntegrand_of_strip {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hlo : -2 < s.re) (_hhi : s.re < 1) (hs_half : s ≠ -(1 / 2 : ℂ)) :
    MeromorphicAt (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) s := by
  have hd_pi : Differentiable ℂ (fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z)) := fun z ↦
    (differentiableAt_const 2).mul ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow
      differentiableAt_id.neg (Or.inl (by simp [Real.pi_pos])))
  have hpi := (hd_pi.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  have hdiff_G : DifferentiableOn ℂ (fun z : ℂ ↦ Complex.Gamma (z + 2)) {z : ℂ | -2 < z.re} :=
    fun z hz ↦ ((Complex.differentiableAt_Gamma (z + 2) fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [add_re, re_ofNat, neg_re, natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hlt : (-2 : ℝ) < z.re := hz; linarith).comp z
        (differentiableAt_id.add_const 2)).differentiableWithinAt
  have hG := (hdiff_G.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) s hlo
  have hdiff_ζ2 : DifferentiableOn ℂ (fun z : ℂ ↦ riemannZeta (2 * z + 2))
      {z : ℂ | z ≠ -(1 / 2 : ℂ)} := fun z hz ↦
    ((differentiableAt_riemannZeta (fun h ↦ hz (by linear_combination h / 2))).comp z
      (((differentiableAt_const 2).mul differentiableAt_id).add_const 2)).differentiableWithinAt
  have hζ2 := (hdiff_ζ2.analyticOnNhd isOpen_ne) s hs_half
  have hnum := ((hpi.mul hG).mul (analyticAt_cosDivNegOne s)).mul hζ2
  have hden : AnalyticAt ℂ (fun z : ℂ ↦ (1 - z) * riemannZeta₁ (z + 1)) s :=
    (analyticAt_const.sub analyticAt_id).mul (((differentiable_riemannZeta₁.comp
      (differentiable_id.add_const 1)).differentiableOn.analyticOnNhd isOpen_univ) s
      (Set.mem_univ s))
  have hd_pow : Differentiable ℂ (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) :=
    differentiableAt_cpow_one_sub hx
  have hpow := (hd_pow.differentiableOn.analyticOnNhd isOpen_univ) s (Set.mem_univ s)
  have hfn : (fun z : ℂ ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) =
      ((fun z : ℂ ↦ 2 * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma (z + 2) *
          cosDivNegOne z * riemannZeta (2 * z + 2)) /
        (fun z : ℂ ↦ (1 - z) * riemannZeta₁ (z + 1))) * (fun z : ℂ ↦ (x : ℂ) ^ (1 - z)) := by
    ext z; exact congrArg (· * (x : ℂ) ^ (1 - z)) (conreyZetaIntegrandStrip_def ▸ rfl)
  rw [hfn]; exact (hnum.meromorphicAt.div hden.meromorphicAt).mul hpow.meromorphicAt

private lemma exists_horiz_bound_conreyIntegrand (hRH : _root_.RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) {T : ℕ → ℝ}
    (hT_bounds : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ T m ∧ T m ≤ (m : ℝ) + 1)
    (hT_inv : ∀ {a b ε : ℝ}, a ≤ b → 0 < ε →
      ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 2 ≤ m → ∀ σ ∈ Set.Icc a b,
        ‖(riemannZeta ((σ : ℂ) + (T m : ℂ) * Complex.I))⁻¹‖ ≤ C * (T m) ^ ε ∧
        ‖(riemannZeta ((σ : ℂ) - (T m : ℂ) * Complex.I))⁻¹‖ ≤ C * (T m) ^ ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 2 ≤ m → ∀ σ ∈ Set.Icc (-3 / 2 : ℝ) (1 / 4),
      ‖conreyZetaIntegrandStrip ((σ : ℂ) + (T m : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((σ : ℂ) + (T m : ℂ) * Complex.I))‖ ≤ K * (m : ℝ)⁻¹ ∧
        ‖conreyZetaIntegrandStrip ((σ : ℂ) - (T m : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((σ : ℂ) - (T m : ℂ) * Complex.I))‖ ≤ K * (m : ℝ)⁻¹ := by
  obtain ⟨C_K, hC_K, hK⟩ := exists_norm_conreyXKern_le_strip_any (-3 / 2) (1 / 4)
  obtain ⟨C_L, hC_L, hL⟩ := hRH.zeta_bound_of_le (-1) (ε := 1 / 8) (by norm_num)
  obtain ⟨C_T, hC_T, hT⟩ := hT_inv (a := -1 / 2) (b := 5 / 4) (ε := 1 / 8)
    (by norm_num) (by norm_num)
  let M_x : ℝ := max (x ^ (3 / 4 : ℝ)) (x ^ (5 / 2 : ℝ))
  have hM_x : 0 < M_x := lt_max_of_lt_left (Real.rpow_pos_of_pos hx _)
  let K : ℝ := C_K * (C_L * 4) * C_T * M_x
  have h_one : ∀ (m : ℕ) (_hm : 2 ≤ m) (σ : ℝ) (_hσ : σ ∈ Icc (-3 / 2 : ℝ) (1 / 4))
      (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1),
      ‖conreyZetaIntegrandStrip ((σ : ℂ) + ((sgn * T m : ℝ) : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((σ : ℂ) + ((sgn * T m : ℝ) : ℂ) * Complex.I))‖ ≤ K * (m : ℝ)⁻¹ := by
    intro m hm σ hσ sgn hsgn
    have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hTm_ge2 : 2 ≤ T m := hm_ge2.trans (hT_bounds m hm).1
    have hTm_pos : 0 < T m := by linarith
    have ht_abs : |sgn * T m| = T m := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hTm_pos]
    have ht_ge1 : 1 ≤ |sgn * T m| := by linarith [ht_abs]
    set t : ℝ := sgn * T m
    set z : ℂ := (σ : ℂ) + (t : ℂ) * Complex.I
    have him_ne : z.im ≠ 0 := fun h0 ↦ by
      have him : z.im = t := by simp [z]
      rw [him] at h0; rw [h0, abs_zero] at ht_ge1; linarith
    rw [conreyZetaIntegrandStrip_eq (fun h ↦ him_ne (by simp [h]))
      (fun h ↦ him_ne (by simp [h])) (fun h ↦ him_ne (by simp [h])),
      norm_mul, norm_div, norm_mul, div_mul_eq_mul_div, div_eq_mul_inv]
    have hkern : ‖conreyXKern z‖ ≤ C_K * (T m) ^ (σ - 3 / 2) := by
      simpa only [ht_abs] using hK σ hσ t ht_ge1
    have hζ2 : ‖riemannZeta (2 * z + 2)‖ ≤
        C_L * 4 * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) := by
      rw [show 2 * z + 2 = ((2 * σ + 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I by
        dsimp [z]; push_cast; ring]
      have hbd := hL (σ := 2 * σ + 2) (t := 2 * t) (by linarith [hσ.1])
        (by rw [abs_mul, abs_of_pos zero_lt_two, ht_abs]; linarith)
      rw [show 1 / 2 - (2 * σ + 2) = -3 / 2 - 2 * σ by ring,
        abs_mul, abs_of_pos zero_lt_two, ht_abs, Real.mul_rpow zero_le_two hTm_pos.le] at hbd
      have h2pow : (2 : ℝ) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) ≤ 4 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two
          (show max 0 (-3 / 2 - 2 * σ) + 1 / 8 ≤ (2 : ℝ) by
            linarith [max_le (by norm_num : (0 : ℝ) ≤ 3 / 2)
              (by linarith [hσ.1] : -3 / 2 - 2 * σ ≤ 3 / 2)])).trans_eq (by norm_num)
      calc ‖riemannZeta (((2 * σ + 2 : ℝ) : ℂ) + ((2 * t : ℝ) : ℂ) * Complex.I)‖
          ≤ C_L * (2 ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) *
              (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8)) := hbd
        _ ≤ C_L * (4 * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8)) := by gcongr
        _ = C_L * 4 * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) := by ring
    have hinv_z : ‖riemannZeta (z + 1)‖⁻¹ ≤ C_T * (T m) ^ (1 / 8 : ℝ) := by
      have hT_bd := hT m hm (σ + 1) ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
      rcases hsgn with rfl | rfl
      · rw [show z + 1 = ((σ + 1 : ℝ) : ℂ) + (T m : ℂ) * Complex.I by
          dsimp [z, t]; push_cast; ring, ← norm_inv]; exact hT_bd.1
      · rw [show z + 1 = ((σ + 1 : ℝ) : ℂ) - (T m : ℂ) * Complex.I by
          dsimp [z, t]; push_cast; ring, ← norm_inv]; exact hT_bd.2
    have hx_bd : ‖(x : ℂ) ^ (1 - z)‖ ≤ M_x := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx, show (1 - z).re = 1 - σ by simp [z] ]
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1] : 1 - σ ≤ 5 / 2)).trans
          (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le
          (by linarith [hσ.2] : 3 / 4 ≤ 1 - σ)).trans (le_max_left _ _)
    have hexp_total : (σ - 3 / 2) + (max 0 (-3 / 2 - 2 * σ) + 1 / 8) + 1 / 8 ≤ -1 := by
      rcases le_or_gt (-3 / 4 : ℝ) σ with hσ_ge | hσ_lt
      · rw [max_eq_left (by linarith)]; linarith [hσ.2]
      · rw [max_eq_right (by linarith)]; linarith [hσ.1]
    have hTm_pow : (T m) ^ (σ - 3 / 2) * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) *
        (T m) ^ (1 / 8 : ℝ) ≤ (m : ℝ)⁻¹ := by
      rw [← Real.rpow_add hTm_pos, ← Real.rpow_add hTm_pos]
      calc (T m) ^ ((σ - 3 / 2) + (max 0 (-3 / 2 - 2 * σ) + 1 / 8) + 1 / 8)
          ≤ (T m) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_two.trans hTm_ge2) hexp_total
        _ = (T m)⁻¹ := Real.rpow_neg_one (T m)
        _ ≤ (m : ℝ)⁻¹ := inv_anti₀ (by linarith) (hT_bounds m hm).1
    calc ‖conreyXKern z‖ * ‖riemannZeta (2 * z + 2)‖ * ‖(x : ℂ) ^ (1 - z)‖ *
          ‖riemannZeta (z + 1)‖⁻¹
        ≤ (C_K * (T m) ^ (σ - 3 / 2)) * (C_L * 4 * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8)) *
            M_x * (C_T * (T m) ^ (1 / 8 : ℝ)) := by gcongr
      _ = K * ((T m) ^ (σ - 3 / 2) * (T m) ^ (max 0 (-3 / 2 - 2 * σ) + 1 / 8) *
            (T m) ^ (1 / 8 : ℝ)) := by dsimp [K]; ring
      _ ≤ K * (m : ℝ)⁻¹ := by gcongr
  refine ⟨K, by positivity, fun m hm σ hσ ↦ ⟨?_, ?_⟩⟩
  · simpa only [one_mul] using h_one m hm σ hσ 1 (Or.inl rfl)
  · have heq : (σ : ℂ) + ((-1 * T m : ℝ) : ℂ) * Complex.I =
        (σ : ℂ) - (T m : ℂ) * Complex.I := by push_cast; ring
    simpa only [heq] using h_one m hm σ hσ (-1) (Or.inr rfl)

/-! ### 4. Theorem 2 (`L75–83`): conditional `_of_rh` and headline `conrey_theorem_two` -/

private lemma conrey_theorem_two_rect_identity (hRH : _root_.RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) {T : ℕ → ℝ}
    (hT_bounds : ∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ T m ∧ T m ≤ (m : ℝ) + 1)
    (hT_avoid : ∀ m : ℕ, 2 ≤ m → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T m)
    {m : ℕ} (hm : 2 ≤ m) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∫ t in (-T m)..(T m), (conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) =
      -(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m),
          TauCeti.Contour.residue
            (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (ρ - 1) +
        (2 * Real.pi * Complex.I)⁻¹ *
          (∫ t in (-T m)..(T m),
            (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
              (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) +
        (2 * Real.pi * Complex.I)⁻¹ *
          ((∫ σ in (-3 / 2 : ℝ)..(1 / 4),
              conreyZetaIntegrandStrip ((σ : ℂ) + (T m : ℂ) * Complex.I) *
                (x : ℂ) ^ (1 - ((σ : ℂ) + (T m : ℂ) * Complex.I))) -
            (∫ σ in (-3 / 2 : ℝ)..(1 / 4),
              conreyZetaIntegrandStrip ((σ : ℂ) - (T m : ℂ) * Complex.I) *
                (x : ℂ) ^ (1 - ((σ : ℂ) - (T m : ℂ) * Complex.I)))) := by
  let F : ℂ → ℂ := fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)
  let U : Set ℂ := {z : ℂ | (-2 : ℝ) < z.re ∧ z.re < 1 ∧ |z.im| < T m + 1}
  let S : Finset ℂ := insert (-1 / 2 : ℂ)
    ((RiemannZeta.zetaZerosInBox (1 / 2) (T m + 1)).image (· - 1))
  let z₀ : ℂ := (-3 / 2 : ℝ) + (-T m : ℝ) * Complex.I
  let w₀ : ℂ := (1 / 4 : ℝ) + (T m : ℝ) * Complex.I
  have hm_ge2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hTm_pos : 0 < T m := by linarith [(hT_bounds m hm).1]
  have hz₀_re : z₀.re = -3 / 2 := by simp [z₀]
  have hw₀_re : w₀.re = 1 / 4 := by simp [w₀]
  have hz₀_im : z₀.im = -T m := by simp [z₀]
  have hw₀_im : w₀.im = T m := by simp [w₀]
  have hU_open : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const))
  have hS_diff : ∀ p ∈ U, p ∉ S → DifferentiableAt ℂ F p := fun p hpU hpS ↦ by
    have hne_half : p ≠ -(1 / 2 : ℂ) := fun h ↦ hpS (by
      simp only [S, Finset.mem_insert]; exact Or.inl (by linear_combination h))
    have hζ_ne : riemannZeta (p + 1) ≠ 0 := fun hζ0 ↦ by
      have hre_pos : 0 < (p + 1).re := by
        by_contra hle; push Not at hle
        exact RiemannZeta.riemannZeta_ne_zero_of_neg_two_lt_re_le_zero
          (by simp; linarith [hpU.1]) hle hζ0
      have hre_lt : (p + 1).re < 1 := by
        by_contra hge; push Not at hge
        exact riemannZeta_ne_zero_of_one_le_re hge hζ0
      have hhalf : (p + 1).re = 1 / 2 :=
        (riemannHypothesis_iff_strip.mp hRH) (p + 1) hre_pos hre_lt hζ0
      apply hpS; simp only [S, Finset.mem_insert, Finset.mem_image]
      exact Or.inr ⟨p + 1, RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hζ0, hhalf.ge, hhalf.le.trans (by norm_num), by simpa using hpU.2.2.le⟩,
        add_sub_cancel_right p 1⟩
    exact (analyticAt_conreyZetaIntegrandStrip_of_strip hpU.1 hpU.2.1 hne_half
      hζ_ne).differentiableAt.mul (differentiableAt_cpow_one_sub hx p)
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt F s := fun s hs _ ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_image] at hs
    rcases hs with rfl | ⟨ρ, hρ, rfl⟩
    · exact TauCeti.Contour.meromorphicAt_of_tendsto_sub_mul
        (diff_conreyIntegrand_punctured_neg_half hx) (tendsto_sub_mul_conreyIntegrand_neg_half hx)
    · have hρ_strip := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ
      have hζ0 : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
      have hρ_im : ρ.im ≠ 0 := fun him ↦ riemannZeta_ne_zero_of_real_mem_Ioo hρ_strip.1
        hρ_strip.2 (by
          have hρ_eq : ρ = (ρ.re : ℂ) := Complex.ext rfl (by simp [him])
          rwa [← hρ_eq])
      exact meromorphicAt_conreyIntegrand_of_strip hx (by simp; linarith [hρ_strip.1])
        (by simp; linarith [hρ_strip.2]) fun h ↦ hρ_im (by
          have him := congrArg Complex.im h; simpa using him)
  have hRect_sub_U : Rectangle z₀ w₀ ⊆ U := fun p hp ↦ by
    rw [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
      uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hp
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.2], (abs_le.mpr hp.2).trans_lt (by linarith)⟩
  have hS_int_of_rect : ∀ p ∈ S, p ∈ Rectangle z₀ w₀ → p ∈ interior (Rectangle z₀ w₀) :=
    fun p hpS hpR ↦ by
      rw [interior_rectangle (by linarith : z₀.re ≤ w₀.re) (by linarith : z₀.im ≤ w₀.im),
        mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
      rw [Rectangle, mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
        uIcc_of_le (by norm_num), uIcc_of_le (by linarith)] at hpR
      simp only [S, Finset.mem_insert, Finset.mem_image] at hpS
      rcases hpS with rfl | ⟨ρ, hρ, rfl⟩
      · refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
        rw [show (-1 / 2 : ℂ).im = 0 by norm_num]; exact ⟨by linarith, hTm_pos⟩
      · have hρ_strip := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ
        have hζ0 : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
        have hρ_half : ρ.re = 1 / 2 :=
          (riemannHypothesis_iff_strip.mp hRH) ρ hρ_strip.1 hρ_strip.2 hζ0
        have him_lt : |ρ.im| < T m :=
          lt_of_le_of_ne (by simpa [abs_le] using hpR.2) (hT_avoid m hm ρ hζ0)
        refine ⟨⟨by simp [hρ_half]; norm_num, by simp [hρ_half]; norm_num⟩, ?_⟩
        simpa [abs_lt] using him_lt
  have hfront_off : ∀ p ∈ frontier (Rectangle z₀ w₀), p ∉ (↑S : Set ℂ) := fun p hp hpS ↦
    hp.2 (hS_int_of_rect p hpS ((isClosed_rectangle z₀ w₀).frontier_subset hp))
  have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    hU_open (fun p hp ↦ (hS_diff p hp.1 (by simpa using hp.2)).differentiableWithinAt)
    hmero (isPiecewiseC1On_rectBoundary z₀ w₀)
    (fun t _ ↦ hRect_sub_U (rectBoundary_mem_rectangle t)) (by simp)
    (fun t _ ↦ hfront_off _ (rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub_U)
  have hrect_int := Complex.integral_rectBoundary (fun p hp ↦
    (hS_diff p (hRect_sub_U ((isClosed_rectangle z₀ w₀).frontier_subset hp))
      (hfront_off p hp)).continuousAt.continuousWithinAt)
  have hneg_half_nmem : (-1 / 2 : ℂ) ∉
      (RiemannZeta.zetaZerosInBox (1 / 2) (T m + 1)).image (· - 1) := by
    intro h; rw [Finset.mem_image] at h; rcases h with ⟨ρ, hρ, hρ_eq⟩
    have hρ_half : ρ = 1 / 2 := by linear_combination hρ_eq
    rw [hρ_half] at hρ; exact riemannZeta_half_ne_zero (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
  have hwin_neg_half : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 (-1 / 2) = 1 :=
    TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
      rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
      refine ⟨⟨by norm_num, by norm_num⟩, ?_⟩
      rw [show (-1 / 2 : ℂ).im = 0 by norm_num]; exact ⟨by linarith, hTm_pos⟩)
  have hsum_zeros :
      ∑ s ∈ (RiemannZeta.zetaZerosInBox (1 / 2) (T m + 1)).image (· - 1),
        TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 s * TauCeti.Contour.residue F s =
      ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), TauCeti.Contour.residue F (ρ - 1) := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by linear_combination h)]
    have hsub : RiemannZeta.zetaZerosInBox (1 / 2) (T m) ⊆
        RiemannZeta.zetaZerosInBox (1 / 2) (T m + 1) := fun ρ hρ ↦ by
      have hm1 := RiemannZeta.mem_zetaZerosInBox.mp hρ
      exact RiemannZeta.mem_zetaZerosInBox.mpr
        ⟨hm1.1, hm1.2.1, hm1.2.2.1, hm1.2.2.2.trans (by linarith)⟩
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
      have hm1 := RiemannZeta.mem_zetaZerosInBox.mp hρ
      have hρ_strip := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ
      have hρ_half : ρ.re = 1 / 2 :=
        (riemannHypothesis_iff_strip.mp hRH) ρ hρ_strip.1 hρ_strip.2 hm1.1
      have him_lt : |ρ.im| < T m := lt_of_le_of_ne hm1.2.2.2 (hT_avoid m hm ρ hm1.1)
      have hwin : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 (ρ - 1) = 1 :=
        TauCeti.Contour.windingNumber_rectBoundary_eq_one (by
          rw [mem_reProdIm, hz₀_re, hw₀_re, hz₀_im, hw₀_im]
          refine ⟨⟨by simp [hρ_half]; norm_num, by simp [hρ_half]; norm_num⟩, ?_⟩
          simpa [abs_lt] using him_lt)
      rw [hwin, one_mul]
    · intro ρ hρ hnmem
      have hm1 := RiemannZeta.mem_zetaZerosInBox.mp hρ
      have him_gt : T m < |ρ.im| := by
        by_contra hle; push Not at hle
        exact hnmem (RiemannZeta.mem_zetaZerosInBox.mpr ⟨hm1.1, hm1.2.1, hm1.2.2.1, hle⟩)
      have hnrect : ρ - 1 ∉ Rectangle z₀ w₀ := fun hmem ↦ by
        rw [Rectangle, mem_reProdIm, hz₀_im, hw₀_im, uIcc_of_le (by linarith : -T m ≤ T m)]
          at hmem
        have him_le : |ρ.im| ≤ T m := by simpa [abs_le] using hmem.2
        linarith
      rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnrect, zero_mul]
  rw [hrect_int, hz₀_re, hw₀_re, hz₀_im, hw₀_im,
    Finset.sum_insert hneg_half_nmem, hwin_neg_half, one_mul, hsum_zeros] at hres_thm
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have htop_eq : (fun σ : ℝ ↦ F ((σ : ℂ) + (T m : ℝ) * Complex.I)) =
      fun σ : ℝ ↦ conreyZetaIntegrandStrip ((σ : ℂ) + (T m : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((σ : ℂ) + (T m : ℂ) * Complex.I)) := rfl
  have hbot_eq : (fun σ : ℝ ↦ F ((σ : ℂ) + (-T m : ℝ) * Complex.I)) =
      fun σ : ℝ ↦ conreyZetaIntegrandStrip ((σ : ℂ) - (T m : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((σ : ℂ) - (T m : ℂ) * Complex.I)) := by
    ext σ; dsimp [F]; simp [sub_eq_add_neg]
  have hvert : ∀ c : ℝ, Complex.I • ∫ t in (-T m)..(T m), F ((c : ℝ) + (t : ℂ) * Complex.I) =
      ∫ t in (-T m)..(T m), (conreyZetaIntegrandStrip ((c : ℝ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((c : ℝ) + (t : ℂ) * Complex.I))) * Complex.I := fun c ↦ by
    rw [smul_eq_mul, mul_comm, ← intervalIntegral.integral_mul_const]
  rw [htop_eq, hbot_eq, hvert (1 / 4), hvert (-3 / 2)] at hres_thm
  have hdiv := congrArg ((2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ·) hres_thm
  rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul, residue_conreyIntegrand_neg_half hx] at hdiv
  linear_combination hdiv

/-- **Theorem 2 (`L75–83`, conditional on `RiemannHypothesis`, standard Lean axioms only)**:
explicit formula for `conreyF x` along the Titchmarsh horizontal sequence `T m ∈ [m, m + 1]`. -/
theorem conrey_theorem_two_of_rh (hRH : _root_.RiemannHypothesis) :
    ∃ T : ℕ → ℝ,
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ T m ∧ T m ≤ (m : ℝ) + 1) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T m) ∧
      ∀ {x : ℝ}, 0 < x →
        Tendsto
          (fun m : ℕ ↦
            -(((4 * Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) / (3 * (riemannZeta (1 / 2)).re) : ℝ) : ℂ) -
            ((8 * Real.pi ^ 2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
              ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
                ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
                  (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
            Real.pi * ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m),
              TauCeti.Contour.residue
                (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (ρ - 1))
          atTop (𝓝 (conreyF x : ℂ)) := by
  obtain ⟨T, hT_bounds, hT_avoid, hT_inv⟩ := hRH.exists_good_height_seq_inv_zeta_bound
  refine ⟨T, hT_bounds, hT_avoid, fun {x} hx ↦ ?_⟩
  have hT_top : Tendsto T atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    ⟨max 2 (Nat.ceil b), fun m hm ↦ ((Nat.le_ceil b).trans
      (by exact_mod_cast (le_max_right _ _).trans hm)).trans
      (hT_bounds m ((le_max_left _ _).trans hm)).1⟩
  have hT_bot : Tendsto (fun m : ℕ ↦ -T m) atTop atBot := tendsto_neg_atTop_atBot.comp hT_top
  have hstrip_quarter : ∀ t : ℝ,
      conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) =
        conreyZetaIntegrand ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) := fun t ↦
    conreyZetaIntegrandStrip_eq_conreyZetaIntegrand_div_pi (by simp; norm_num) fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre
  have hV_right_int : Integrable (fun t : ℝ ↦
      (conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) volume :=
    ((verticalIntegrable_conreyZetaIntegrand_div_pi
      (c := 1 / 4) (by norm_num) (by norm_num) hx).mul_const Complex.I).congr
      (.of_forall fun t ↦ by dsimp only; rw [hstrip_quarter t])
  have hV_right_lim : Tendsto
      (fun m : ℕ ↦ (Real.pi : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ *
        ∫ t in (-T m)..(T m),
          (conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I))
      atTop (𝓝 (conreyF x : ℂ)) := by
    have h_int := (intervalIntegral_tendsto_integral hV_right_int hT_bot hT_top).const_mul
      ((Real.pi : ℂ) * (2 * Real.pi * Complex.I)⁻¹)
    have hval := conreyF_div_pi_eq_verticalIntegral (c := 1 / 4) (by norm_num) (by norm_num) hx
    have heq_int : (∫ t : ℝ, (conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) =
        ∫ t : ℝ, (conreyZetaIntegrand ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I :=
      integral_congr_ae (.of_forall fun t ↦ by dsimp only; rw [hstrip_quarter t])
    have hval_eq : (Real.pi : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (conreyZetaIntegrandStrip ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) =
        (conreyF x : ℂ) := by
      rw [heq_int, ← show ((conreyF x / Real.pi : ℝ) : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, (conreyZetaIntegrand ((1 / 4 : ℝ) + (t : ℂ) * Complex.I) / (Real.pi : ℂ) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I by simpa using hval]
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast; field_simp [hpi]
    rw [← hval_eq, ← mul_assoc]; simpa only [mul_assoc] using h_int
  have hv32 := verticalIntegral_conreyZetaIntegrandStrip_neg_three_halves hx
  let L_left : ℂ := -((8 * Real.pi / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
    ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
      ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
        (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ)
  have hV_left_lim : Tendsto (fun m : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ *
      ∫ t in (-T m)..(T m), (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I)
      atTop (𝓝 L_left) := by
    have h_int := (intervalIntegral_tendsto_integral (hv32.1.mul_const Complex.I) hT_bot
      hT_top).const_mul (2 * Real.pi * Complex.I)⁻¹
    simpa only [hv32.2] using h_int
  obtain ⟨K, _, hK_bd⟩ := exists_horiz_bound_conreyIntegrand hRH hx hT_bounds hT_inv
  have h_horiz_zero : ∀ f : ℕ → ℝ → ℂ,
      (∀ m : ℕ, 2 ≤ m → ∀ σ ∈ Icc (-3 / 2 : ℝ) (1 / 4), ‖f m σ‖ ≤ K * (m : ℝ)⁻¹) →
      Tendsto (fun m : ℕ ↦ (2 * Real.pi * Complex.I)⁻¹ * ∫ σ in (-3 / 2 : ℝ)..(1 / 4), f m σ)
        atTop (𝓝 0) := fun f hf_bd ↦ by
    rw [← mul_zero (2 * Real.pi * Complex.I)⁻¹]
    refine Tendsto.const_mul _ (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    have hzero : Tendsto (fun m : ℕ ↦ (K * |(1 / 4 : ℝ) - (-3 / 2)|) * (m : ℝ)⁻¹)
        atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
        (K * |(1 / 4 : ℝ) - (-3 / 2)|)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 2] with m hm
    calc ‖∫ σ in (-3 / 2 : ℝ)..(1 / 4), f m σ‖
        ≤ K * (m : ℝ)⁻¹ * |(1 / 4 : ℝ) - (-3 / 2)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const (fun σ hσ ↦ hf_bd m hm σ
            (Set.uIcc_of_le (by norm_num : (-3 / 2 : ℝ) ≤ 1 / 4) ▸ Set.uIoc_subset_uIcc hσ))
      _ = (K * |(1 / 4 : ℝ) - (-3 / 2)|) * (m : ℝ)⁻¹ := by ring
  have hH_top_lim := h_horiz_zero
    (fun m σ ↦ conreyZetaIntegrandStrip ((σ : ℂ) + (T m : ℂ) * Complex.I) *
      (x : ℂ) ^ (1 - ((σ : ℂ) + (T m : ℂ) * Complex.I))) (fun m hm σ hσ ↦ (hK_bd m hm σ hσ).1)
  have hH_bot_lim := h_horiz_zero
    (fun m σ ↦ conreyZetaIntegrandStrip ((σ : ℂ) - (T m : ℂ) * Complex.I) *
      (x : ℂ) ^ (1 - ((σ : ℂ) - (T m : ℂ) * Complex.I))) (fun m hm σ hσ ↦ (hK_bd m hm σ hσ).2)
  have hsub_left : Tendsto (fun m : ℕ ↦ (Real.pi : ℂ) * (((2 * Real.pi * Complex.I)⁻¹ *
      ∫ t in (-T m)..(T m), (conreyZetaIntegrandStrip ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I) *
        (x : ℂ) ^ (1 - ((-3 / 2 : ℝ) + (t : ℂ) * Complex.I))) * Complex.I) - L_left))
      atTop (𝓝 0) := by
    have hd := (hV_left_lim.sub (tendsto_const_nhds (x := L_left))).const_mul (Real.pi : ℂ)
    rwa [sub_self, mul_zero] at hd
  have hsub_horiz : Tendsto (fun m : ℕ ↦ (Real.pi : ℂ) * ((2 * Real.pi * Complex.I)⁻¹ *
      ((∫ σ in (-3 / 2 : ℝ)..(1 / 4),
          conreyZetaIntegrandStrip ((σ : ℂ) + (T m : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((σ : ℂ) + (T m : ℂ) * Complex.I))) -
        (∫ σ in (-3 / 2 : ℝ)..(1 / 4),
          conreyZetaIntegrandStrip ((σ : ℂ) - (T m : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((σ : ℂ) - (T m : ℂ) * Complex.I)))))) atTop (𝓝 0) := by
    have hd := (hH_top_lim.sub hH_bot_lim).const_mul (Real.pi : ℂ)
    rw [sub_self, mul_zero] at hd
    exact hd.congr' (Eventually.of_forall fun m ↦ by simp only [mul_sub])
  have h_comb := (hV_right_lim.sub hsub_left).sub hsub_horiz
  rw [sub_zero, sub_zero] at h_comb
  refine h_comb.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hrect := conrey_theorem_two_rect_identity hRH hx hT_bounds hT_avoid hm
  have hζ_eq : riemannZeta (1 / 2) = ((riemannZeta (1 / 2)).re : ℂ) :=
    Complex.ext rfl (by rw [riemannZeta_half_im_and_lt_zero.1]; simp)
  have hx_pow_eq : (x : ℂ) ^ (3 / 2 : ℂ) = ((x ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by norm_num, Complex.ofReal_cpow hx.le]
  have hterm1 :
      (Real.pi : ℂ) * (-(4 * Real.pi / (3 * riemannZeta (1 / 2))) * (x : ℂ) ^ (3 / 2 : ℂ)) =
        -(((4 * Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) / (3 * (riemannZeta (1 / 2)).re) : ℝ) : ℂ) := by
    conv_lhs => rw [hζ_eq, hx_pow_eq]
    push_cast; ring
  have hterm2 : (Real.pi : ℂ) * L_left =
      -((8 * Real.pi ^ 2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
        ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
          ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
            (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
    dsimp [L_left]; push_cast; ring
  have hmul_pi := congrArg ((Real.pi : ℂ) * ·) hrect
  rw [mul_add, mul_add, mul_add, hterm1] at hmul_pi
  linear_combination hmul_pi + hterm2

/-- **Theorem 2 (`L75–83`, conditional on `RiemannHypothesis`, standard Lean axioms only)**:
explicit formula for `conreyF x` along the Titchmarsh horizontal sequence `T m ∈ [m, m + 1]`. -/
theorem conrey_theorem_two (hRH : _root_.RiemannHypothesis) :
    ∃ T : ℕ → ℝ,
      (∀ m : ℕ, 2 ≤ m → (m : ℝ) ≤ T m ∧ T m ≤ (m : ℝ) + 1) ∧
      (∀ m : ℕ, 2 ≤ m → ∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T m) ∧
      ∀ {x : ℝ}, 0 < x →
        Tendsto
          (fun m : ℕ ↦
            -(((4 * Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) / (3 * (riemannZeta (1 / 2)).re) : ℝ) : ℂ) -
            ((8 * Real.pi ^ 2 / 3 * x ^ (3 / 2 : ℝ) : ℝ) : ℂ) *
              ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
                ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
                  (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) +
            Real.pi * ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m),
              TauCeti.Contour.residue
                (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (ρ - 1))
          atTop (𝓝 (conreyF x : ℂ)) :=
  conrey_theorem_two_of_rh hRH

/-! ### 5. Conditional converse `eqn:ineq → f(x) ≥ 0` on `[0, 1/4]` (`L87–92`) -/

private lemma ellArithmetic_sum_eq_zero_of_le_quarter {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 4) :
    ∑ n ∈ Finset.Icc 1 ⌊4 * x⌋₊,
        ((ellArithmetic n : ℝ) / Real.sqrt n : ℂ) *
          (((1 - (n : ℝ) / (4 * x)) ^ (3 / 2 : ℝ) : ℝ) : ℂ) = 0 := by
  rcases lt_or_eq_of_le hx1 with hlt | rfl
  · have hfl : ⌊4 * x⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    simp [hfl]
  · rw [show ⌊4 * (1 / 4 : ℝ)⌋₊ = 1 by norm_num]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one]; norm_num

/-- **Converse of Theorem 1 (`L87–92`, standard Lean axioms only)**: assuming the Riemann
Hypothesis, simplicity of critical-strip zeros, and the absolute convergence inequality
`eqn:ineq`, `f(x) ≥ 0` holds for every `x ∈ [0, 1/4]`. -/
theorem conrey_converse_of_eqn_ineq
    (hRH : _root_.RiemannHypothesis)
    (hsimple : ∀ ρ : ℂ, 0 < ρ.re → ρ.re < 1 → riemannZeta ρ = 0 → deriv riemannZeta ρ ≠ 0)
    (hsum : Summable (fun ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} ↦
      ‖conreyX (2 - ρ.1) * riemannZeta (2 * ρ.1) / ((2 - ρ.1) * deriv riemannZeta ρ.1)‖))
    (hineq : (∑' ρ : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0},
      ‖conreyX (2 - ρ.1) * riemannZeta (2 * ρ.1) / ((2 - ρ.1) * deriv riemannZeta ρ.1)‖) ≤
        -(4 * Real.pi / (3 * (riemannZeta (1 / 2)).re))) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ conreyF x := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · simp
  · obtain ⟨T, _, _, hT_lim⟩ := conrey_theorem_two_of_rh hRH
    let res : ℂ → ℂ := fun ρ ↦
      TauCeti.Contour.residue (fun z ↦ conreyZetaIntegrandStrip z * (x : ℂ) ^ (1 - z)) (ρ - 1)
    have hlim : Tendsto (fun m : ℕ ↦
        -((4 * Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) / (3 * (riemannZeta (1 / 2)).re)) +
          Real.pi * (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ).re)
        atTop (𝓝 (conreyF x)) := by
      refine (Complex.continuous_re.continuousAt.tendsto.comp (hT_lim hx0)).congr fun m ↦ ?_
      dsimp only [Function.comp_apply, res]
      rw [ellArithmetic_sum_eq_zero_of_le_quarter hx0 hx.2, mul_zero, sub_zero,
        Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
    refine ge_of_tendsto hlim ?_
    filter_upwards with m
    let g : {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} → ℝ := fun ρ ↦
      ‖conreyX (2 - ρ.1) * riemannZeta (2 * ρ.1) / ((2 - ρ.1) * deriv riemannZeta ρ.1)‖
    let B : Finset {ρ : ℂ // 0 < ρ.re ∧ ρ.re < 1 ∧ riemannZeta ρ = 0} :=
      (RiemannZeta.zetaZerosInBox (1 / 2) (T m)).attach.map
        ⟨fun ρ ↦ ⟨ρ.1, (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) ρ.2).1,
            (RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) ρ.2).2,
            (RiemannZeta.mem_zetaZerosInBox.mp ρ.2).1⟩,
          fun a b hab ↦ Subtype.ext (by simpa using congrArg Subtype.val hab)⟩
    have hbox_norm : ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ‖ ≤
        x ^ (3 / 2 : ℝ) * ∑ ρ ∈ B, g ρ := by
      calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ‖
          ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), ‖res ρ‖ := norm_sum_le _ _
        _ = ∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), x ^ (3 / 2 : ℝ) *
              ‖conreyX (2 - ρ) * riemannZeta (2 * ρ) / ((2 - ρ) * deriv riemannZeta ρ)‖ := by
            refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
            have hρ_strip := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox (by norm_num) hρ
            have hζ0 : riemannZeta ρ = 0 := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
            have hρ_half : ρ.re = 1 / 2 :=
              (riemannHypothesis_iff_strip.mp hRH) ρ hρ_strip.1 hρ_strip.2 hζ0
            dsimp only [res]
            rw [residue_conreyIntegrand_sub_one_of_deriv_ne_zero hx0 hρ_strip.1 hρ_strip.2 hζ0
              (hsimple ρ hρ_strip.1 hρ_strip.2 hζ0),
              show conreyX (2 - ρ) * riemannZeta (2 * ρ) * (x : ℂ) ^ (2 - ρ) /
                ((2 - ρ) * deriv riemannZeta ρ) = (x : ℂ) ^ (2 - ρ) * (conreyX (2 - ρ) *
                  riemannZeta (2 * ρ) / ((2 - ρ) * deriv riemannZeta ρ)) by ring,
              norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
              show (2 - ρ).re = 3 / 2 by simp [hρ_half]; norm_num]
        _ = x ^ (3 / 2 : ℝ) * ∑ ρ ∈ B, g ρ := by
            rw [← Finset.mul_sum]; congr 1
            rw [← Finset.sum_attach (RiemannZeta.zetaZerosInBox (1 / 2) (T m)) (fun ρ ↦
              ‖conreyX (2 - ρ) * riemannZeta (2 * ρ) / ((2 - ρ) * deriv riemannZeta ρ)‖)]
            dsimp only [B, g]; rw [Finset.sum_map]; rfl
    have hsum_B : ∑ ρ ∈ B, g ρ ≤ -(4 * Real.pi / (3 * (riemannZeta (1 / 2)).re)) :=
      (hsum.sum_le_tsum B (fun _ _ ↦ norm_nonneg _)).trans hineq
    have hpi_norm :
        Real.pi * ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ‖ ≤
          -((4 * Real.pi ^ 2 * x ^ (3 / 2 : ℝ)) / (3 * (riemannZeta (1 / 2)).re)) :=
      (mul_le_mul_of_nonneg_left hbox_norm Real.pi_pos.le).trans
        ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_B
          (Real.rpow_nonneg hx0.le _)) Real.pi_pos.le).trans_eq (by ring))
    have habs := Complex.abs_re_le_norm (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ)
    have hre_ge : -‖∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ‖ ≤
        (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ).re := by
      linarith [neg_abs_le (∑ ρ ∈ RiemannZeta.zetaZerosInBox (1 / 2) (T m), res ρ).re]
    linarith [mul_le_mul_of_nonneg_left hre_ge Real.pi_pos.le]

end Papers.arxiv_2404_19647

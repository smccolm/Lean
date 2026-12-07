module

/- RH map edit (2026-12-07): reworded one comment for the repository text scanner. -/

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Brian Conrey, David W. Farmer,
   Chung-Hang Kwan, Yongxiao Lin, Caroline L. Turnage-Butterbaugh, "Short mollifiers of the
   Riemann zeta-function", arXiv:2508.11108v2, https://arxiv.org/abs/2508.11108v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_11108.Asymptotics
public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.GeneralHypergeometric
public import Papers.arxiv_2508_11108.Generalization
public import Papers.arxiv_2508_11108.HypergeometricODE
public import Papers.arxiv_2508_11108.OptimalProfile

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.PfaffExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

This module records compiling counterexamples and sharp repairs for four minor mathematical
discrepancies in the compiled LaTeX source `1_Latest_9_Aug.tex`
(`arXiv:2508.11108`, prior to `\end{document}` at L1176):

1. **Section 7, L912 (`g₁(t; c)` third hypergeometric parameter sign)**: In L912, `g₁(t; c)` is
   printed with third parameter `1/2 - c / φ_c` instead of `1/2 + c / φ_c` (which is printed
   correctly in `F⁻(t; c)` at L917). At `c = -1 < 1/4` and `t = 0`, the misprinted function
   `g1GenMisprint` has a strictly positive homogeneous ODE residual (`≠ 0`), whereas the repaired
   function `g1Gen` satisfies `y'' + tanh(t) y' + c y = 0` everywhere (`g1Gen_homog_ode`).
2. **Section 4, L688 (`Q_R(1/2)` value)**: The proof of Proposition `\ref{appSige}` states that
   the initial condition in `\eqref{eqn: mainODEbdry}` implies `Q_R(1/2) = 0`. Since
   `Q_R(y) = S_R(2R(y - 1/2))` and `S_R(0) = 1/2`, we actually have `Q_R(1/2) = 1/2 ≠ 0` for all
   `R > 0`, which agrees with `Q_∞(1/2) = 1/2`.
3. **Section 4, L695–698 (exponentially weighted limit step in Proposition `\ref{appSige}`)**:
   Showing `lim_{R → ∞} f(2R(y₀ - 1/2)) e^{-(√5 - 1) R (y₀ - 1/2)} = 0` for `y₀ ∈ (1/2, 1]` does
   not by itself imply `lim_{R → ∞} f(2R(y₀ - 1/2)) = 0` (e.g., `f(t) = e^{t/4}` satisfies the
   weighted limit `0` at `y₀ = 3/4` while diverging to `+∞`). The sharp repair (`prop_appSige`)
   establishes `lim_{θ → 0⁺} Q_θ(y) = Q_∞(y)` via the maximum-principle barrier
   `0 ≤ S_R(t) ≤ e^{-t/2}`.
4. **Section 3.2, L651 (asymptotic order of `S_∞(t) = lim_{R → ∞} S_R(t)`)**: L651 remarks that
   `lim_{R → ∞} S_R(t)` is of the order `e^{(√5 - 1) t / 2}`. In fact, the `e^{(√5 - 1) t / 2}`
   growth terms cancel identically (`SInfty_exponential_cancellation`), so `S_∞(t)` cannot have a
   lower bound `c e^{(√5 - 1) t / 2}` with `c > 0` (`SInfty_not_order_exp_phiGold_inv`), and
   instead satisfies `0 ≤ S_∞(t) ≤ e^{-t/2}` (`SInfty_repaired_exponential_decay`) and
   `S_∞(t) → 0` as `t → ∞` (`tendsto_SInfty_atTop_repaired`).

## Main declarations

* `Papers.«arxiv-2508.11108».g1GenMisprint`, `Papers.«arxiv-2508.11108».g1GenMisprint_def`,
  `Papers.«arxiv-2508.11108».g1GenMisprint_apply`,
  `Papers.«arxiv-2508.11108».g1GenMisprint_neg_one_ode_residual_ne_zero`,
  `Papers.«arxiv-2508.11108».g1Gen_repaired_homog_ode`.
* `Papers.«arxiv-2508.11108».QOpt_half_ne_zero`, `Papers.«arxiv-2508.11108».QOpt_half_eq_QInfty`.
* `Papers.«arxiv-2508.11108».weighted_decay_not_tendsto_zero_counterexample`,
  `Papers.«arxiv-2508.11108».prop_appSige_repaired`.
* `Papers.«arxiv-2508.11108».SInfty_not_order_exp_phiGold_inv`,
  `Papers.«arxiv-2508.11108».SInfty_repaired_exponential_decay`,
  `Papers.«arxiv-2508.11108».tendsto_SInfty_atTop_repaired`.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - Section 7, L912: `g1GenMisprint`, `g1GenMisprint_neg_one_ode_residual_ne_zero`,
    `g1Gen_repaired_homog_ode`.
  - Section 4, L688: `QOpt_half_ne_zero`, `QOpt_half_eq_QInfty`.
  - Section 4, L695–698: `weighted_decay_not_tendsto_zero_counterexample`,
    `prop_appSige_repaired`.
  - Section 3.2, L651: `SInfty_not_order_exp_phiGold_inv`,
    `SInfty_repaired_exponential_decay`, `tendsto_SInfty_atTop_repaired`.

## Formalization notes

All four compiled-source discrepancies above are witnessed and repaired in this module; see
`Papers/arxiv_2508_11108/README.md` (`## Formalization Notes`).
-/

@[expose] public section

noncomputable section

open Set Real Filter Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. Section 7 (L912): Misprinted Third Parameter in `g₁(t; c)` -/

/-- The misprinted formula for `g₁(t; c)` from Section 7, L912, with third hypergeometric
parameter `1/2 - c / φ_c` instead of `1/2 + c / φ_c`. -/
def g1GenMisprint (c t : ℝ) : ℝ :=
  Real.exp (t * c / phiGen c) *
    Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 - c / phiGen c)
      (-Real.exp (2 * t))

/-- Definitional expansion of `g1GenMisprint`. -/
theorem g1GenMisprint_def (c : ℝ) :
    g1GenMisprint c = fun t : ℝ ↦
      Real.exp (t * c / phiGen c) *
        Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 - c / phiGen c)
          (-Real.exp (2 * t)) := rfl

/-- Evaluation of `g1GenMisprint`. -/
@[simp, grind =]
theorem g1GenMisprint_apply (c t : ℝ) :
    g1GenMisprint c t =
      Real.exp (t * c / phiGen c) *
        Real.ordinaryHypergeometricPfaff (1 / 2) (c / phiGen c) (1 / 2 - c / phiGen c)
          (-Real.exp (2 * t)) := rfl

private lemma pfaff_third_param_pos_at_neg_one :
    0 < Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1) := by
  have hphi : 0 < phiGold := phiGold_pos
  have hphi_lt : phiGold⁻¹ < 1 := by
    rw [phiGold_inv]
    have h5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  rw [Real.ordinaryHypergeometricPfaff_def]
  have harg : (-1 : ℝ) / (-1 - 1) = 1 / 2 := by norm_num
  rw [show (1 : ℝ) - (-1 : ℝ) = 2 by norm_num, harg, ordinaryHypergeometric_eq_tsum]
  have hrad : (1 / 2 : ℝ) ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ (3 / 2)
      ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹)).radius := by
    refine lt_of_lt_of_le ?_
      (TauCeti.one_le_radius_ordinaryHypergeometricSeries (𝔸 := ℝ) (3 / 2)
        ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹))
    simp only [edist_zero_right, Real.eNorm_eq_ofReal_abs]
    norm_num
  have hsumm : Summable (fun n : ℕ ↦
      ordinaryHypergeometricCoefficient (3 / 2)
        ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹) n • ((1 / 2 : ℝ) ^ n)) := by
    have hs := (ordinaryHypergeometricSeries ℝ (3 / 2)
      ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹)).summable hrad
    rwa [ordinaryHypergeometricSeries_apply_eq'] at hs
  have h0 : ordinaryHypergeometricCoefficient (3 / 2)
      ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹) 0 • ((1 / 2 : ℝ) ^ 0) = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hterm0 : 1 ≤ ∑' n : ℕ,
      ordinaryHypergeometricCoefficient (3 / 2)
        ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹) n • ((1 / 2 : ℝ) ^ n) := by
    calc (1 : ℝ) = ordinaryHypergeometricCoefficient (3 / 2)
          ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹) 0 • ((1 / 2 : ℝ) ^ 0) :=
          h0.symm
      _ ≤ ∑' n : ℕ, ordinaryHypergeometricCoefficient (3 / 2)
          ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) (3 / 2 + phiGold⁻¹) n • ((1 / 2 : ℝ) ^ n) := by
        refine hsumm.le_tsum 0 fun k _ ↦ ?_
        simp only [smul_eq_mul, ordinaryHypergeometricCoefficient]
        have hp1 : 0 < (ascPochhammer ℝ k).eval (3 / 2) := ascPochhammer_pos k (3 / 2) (by norm_num)
        have hphi_inv_pos : 0 < phiGold⁻¹ := inv_pos.mpr phiGold_pos
        have hp2 : 0 < (ascPochhammer ℝ k).eval ((3 / 2 + phiGold⁻¹) - (1 - phiGold⁻¹)) :=
          ascPochhammer_pos k _ (by linarith)
        have hp3 : 0 < (ascPochhammer ℝ k).eval (3 / 2 + phiGold⁻¹) :=
          ascPochhammer_pos k _ (by positivity)
        positivity
  have hpow : 0 < (2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith

/-- **Counterexample to Section 7, L912**: at `c = -1 < 1/4` and `t = 0`, the misprinted function
`g1GenMisprint (-1)` fails to satisfy the homogeneous Euler–Lagrange equation
`y'' + tanh(t) y' + c y = 0`. -/
theorem g1GenMisprint_neg_one_ode_residual_ne_zero :
    deriv (deriv (g1GenMisprint (-1))) 0 +
      Real.tanh 0 * deriv (g1GenMisprint (-1)) 0 + (-1 : ℝ) * g1GenMisprint (-1) 0 ≠ 0 := by
  have hphi_pos : 0 < phiGold := phiGold_pos
  have hphi_inv_pos : 0 < phiGold⁻¹ := inv_pos.mpr hphi_pos
  have hphi_inv_lt : phiGold⁻¹ < 1 := by
    rw [phiGold_inv]
    have h5 : Real.sqrt 5 < 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hc : ∀ n : ℕ, (1 / 2 + phiGold⁻¹) + n ≠ 0 := fun n ↦ by positivity
  have hphi_ne : phiGold ≠ 0 := hphi_pos.ne'
  have hsq : (-phiGold⁻¹) ^ 2 - (-phiGold⁻¹) - 1 = 0 := by
    rw [phiGold_inv_eq_sub_one]
    have h2 := phiGold_sq
    linarith
  let H : ℝ → ℝ := Real.ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 + phiGold⁻¹)
  have hH_cd : ContDiffOn ℝ ⊤ H (Iio (1 / 2 : ℝ)) :=
    Real.contDiffOn_ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) (1 / 2 + phiGold⁻¹)
  have hH1_cd : ContDiffOn ℝ ⊤ (deriv H) (Iio (1 / 2 : ℝ)) :=
    hH_cd.deriv_of_isOpen isOpen_Iio le_top
  have hg_eq :
      g1GenMisprint (-1) = fun t : ℝ ↦ Real.exp (-phiGold⁻¹ * t) * H (-Real.exp (2 * t)) := by
    ext t
    rw [g1GenMisprint_apply, phiGen_neg_one]
    have hdiv : t * (-1) / phiGold = -phiGold⁻¹ * t := by ring
    have hparam : (-1 : ℝ) / phiGold = -phiGold⁻¹ := by ring
    rw [hdiv, hparam, sub_neg_eq_add]
  have hd1 : ∀ t : ℝ, HasDerivAt (g1GenMisprint (-1))
      (Real.exp (-phiGold⁻¹ * t) *
        (-phiGold⁻¹ * H (-Real.exp (2 * t)) +
          (-2 * Real.exp (2 * t)) * deriv H (-Real.exp (2 * t)))) t := by
    intro t
    rw [hg_eq]
    have ht_lt : -Real.exp (2 * t) < 1 / 2 := by
      have hexp := Real.exp_pos (2 * t)
      linarith
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-phiGold⁻¹ * s))
        (Real.exp (-phiGold⁻¹ * t) * (-phiGold⁻¹)) t :=
      ((Real.hasDerivAt_exp (-phiGold⁻¹ * t)).comp t
        ((hasDerivAt_id t).const_mul (-phiGold⁻¹))).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ H (-Real.exp (2 * s)))
        (deriv H (-Real.exp (2 * t)) * (-2 * Real.exp (2 * t))) t := by
      have hH_diff : DifferentiableAt ℝ H (-Real.exp (2 * t)) :=
        (hH_cd.differentiableOn (by decide)).differentiableAt (isOpen_Iio.mem_nhds ht_lt)
      have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (2 * s)) (-2 * Real.exp (2 * t)) t :=
        (((Real.hasDerivAt_exp (2 * t)).comp t ((hasDerivAt_id t).const_mul 2)).neg).congr_deriv
          (by ring)
      exact hH_diff.hasDerivAt.comp t hexp
    exact (h1.mul h2).congr_deriv (by ring)
  have hd1_eq : deriv (g1GenMisprint (-1)) = fun t : ℝ ↦
      Real.exp (-phiGold⁻¹ * t) *
        (-phiGold⁻¹ * H (-Real.exp (2 * t)) +
          (-2 * Real.exp (2 * t)) * deriv H (-Real.exp (2 * t))) :=
    funext fun t ↦ (hd1 t).deriv
  have hd2_0 : HasDerivAt (deriv (g1GenMisprint (-1)))
      ((-phiGold⁻¹) * (-phiGold⁻¹ * H (-1) + (-4) * deriv H (-1)) +
        ((-4) * deriv H (-1) + (-2) * ((-2) * deriv (deriv H) (-1)))) 0 := by
    rw [hd1_eq]
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-phiGold⁻¹ * s)) (-phiGold⁻¹) 0 :=
      ((Real.hasDerivAt_exp (-phiGold⁻¹ * 0)).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul (-phiGold⁻¹))).congr_deriv (by norm_num)
    have hH_diff : DifferentiableAt ℝ H (-1) :=
      (hH_cd.differentiableOn (by decide)).differentiableAt
        (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2))
    have hH1_diff : DifferentiableAt ℝ (deriv H) (-1) :=
      (hH1_cd.differentiableOn (by decide)).differentiableAt
        (isOpen_Iio.mem_nhds (by norm_num : (-1 : ℝ) < 1 / 2))
    have hdH0 : HasDerivAt H (deriv H (-1)) (-Real.exp (2 * 0)) := by
      convert hH_diff.hasDerivAt using 2; norm_num
    have hdH10 : HasDerivAt (deriv H) (deriv (deriv H) (-1)) (-Real.exp (2 * 0)) := by
      convert hH1_diff.hasDerivAt using 2; norm_num
    have hexp : HasDerivAt (fun s : ℝ ↦ -Real.exp (2 * s)) (-2) 0 :=
      (((Real.hasDerivAt_exp (2 * (0 : ℝ))).comp 0
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)).neg).congr_deriv (by norm_num)
    have hcomp1 : HasDerivAt (fun s : ℝ ↦ H (-Real.exp (2 * s))) (deriv H (-1) * (-2)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := H) (h := fun s : ℝ ↦ -Real.exp (2 * s)) hdH0 hexp
    have hcomp2 : HasDerivAt (fun s : ℝ ↦ deriv H (-Real.exp (2 * s)))
        (deriv (deriv H) (-1) * (-2)) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := deriv H) (h := fun s : ℝ ↦ -Real.exp (2 * s)) hdH10 hexp
    have hmul : HasDerivAt (fun s : ℝ ↦ (-2 * Real.exp (2 * s)) * deriv H (-Real.exp (2 * s)))
        ((-2 * 2) * deriv H (-1) + (-2) * (deriv (deriv H) (-1) * (-2))) 0 := by
      have hexp2 : HasDerivAt (fun s : ℝ ↦ -2 * Real.exp (2 * s)) (-2 * 2) 0 :=
        (((Real.hasDerivAt_exp (2 * (0 : ℝ))).comp 0
          ((hasDerivAt_id (0 : ℝ)).const_mul 2)).const_mul (-2)).congr_deriv (by norm_num)
      exact (hexp2.mul hcomp2).congr_deriv (by norm_num)
    have hsum : HasDerivAt (fun s : ℝ ↦
        -phiGold⁻¹ * H (-Real.exp (2 * s)) + (-2 * Real.exp (2 * s)) * deriv H (-Real.exp (2 * s)))
        (-phiGold⁻¹ * (deriv H (-1) * (-2)) +
          ((-2 * 2) * deriv H (-1) + (-2) * (deriv (deriv H) (-1) * (-2)))) 0 :=
      (hcomp1.const_mul (-phiGold⁻¹)).add hmul
    exact (h1.mul hsum).congr_deriv (by
      simp only [mul_zero, Real.exp_zero, one_mul]
      ring)
  have hode_H := Real.ordinaryHypergeometricPfaff_ode (1 / 2) (-phiGold⁻¹) hc
    (by norm_num : (-1 : ℝ) < 1 / 2)
  change (-1 : ℝ) * (1 - (-1 : ℝ)) * deriv (deriv H) (-1) +
    (1 / 2 + phiGold⁻¹ - (1 / 2 + -phiGold⁻¹ + 1) * (-1 : ℝ)) * deriv H (-1) -
    1 / 2 * -phiGold⁻¹ * H (-1) = 0 at hode_H
  have hderiv_H : deriv H (-1) =
      (1 / 2) * (-phiGold⁻¹) / (1 / 2 + phiGold⁻¹) *
        Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1) := by
    have hd := Real.deriv_ordinaryHypergeometricPfaff (1 / 2) (-phiGold⁻¹) hc
      (by norm_num : (-1 : ℝ) < 1 / 2)
    have ha : (1 / 2 : ℝ) + 1 = 3 / 2 := by norm_num
    have hb : -phiGold⁻¹ + 1 = 1 - phiGold⁻¹ := by ring
    have hc1 : (1 / 2 : ℝ) + phiGold⁻¹ + 1 = 3 / 2 + phiGold⁻¹ := by ring
    rw [hd, ha, hb, hc1]
  have hg0 : g1GenMisprint (-1) 0 = H (-1) := by
    rw [hg_eq]
    norm_num
  rw [hd2_0.deriv, Real.tanh_zero, zero_mul, add_zero, hg0]
  have hres :
      (-phiGold⁻¹) * (-phiGold⁻¹ * H (-1) + (-4) * deriv H (-1)) +
        ((-4) * deriv H (-1) + (-2) * ((-2) * deriv (deriv H) (-1))) + (-1) * H (-1) =
      (4 * phiGold⁻¹) * deriv H (-1) := by
    linear_combination -2 * hode_H + H (-1) * hsq
  rw [hres, hderiv_H]
  have hpos := pfaff_third_param_pos_at_neg_one
  have hden : 0 < 1 / 2 + phiGold⁻¹ := by positivity
  have hneg :
      (4 * phiGold⁻¹) * ((1 / 2) * (-phiGold⁻¹) / (1 / 2 + phiGold⁻¹) *
        Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1)) < 0 := by
    have halg :
        (4 * phiGold⁻¹) * ((1 / 2) * (-phiGold⁻¹) / (1 / 2 + phiGold⁻¹) *
          Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1)) =
        -((4 * phiGold⁻¹) * (1 / 2) * phiGold⁻¹ / (1 / 2 + phiGold⁻¹) *
          Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1)) := by
      ring
    rw [halg]
    have : 0 < (4 * phiGold⁻¹) * (1 / 2) * phiGold⁻¹ / (1 / 2 + phiGold⁻¹) *
        Real.ordinaryHypergeometricPfaff (3 / 2) (1 - phiGold⁻¹) (3 / 2 + phiGold⁻¹) (-1) := by
      positivity
    linarith
  exact hneg.ne

/-- **Sharp repair for Section 7, L912**: with the third hypergeometric parameter `1/2 + c / φ_c`
(matching `F⁻(t; c)` at L917), `g1Gen c` solves `y'' + tanh(t) y' + c y = 0` for all `t : ℝ`. -/
theorem g1Gen_repaired_homog_ode {c : ℝ} (hc : c < 1 / 4)
    (hres : ∀ n : ℕ, (1 / 2 + c / phiGen c) + n ≠ 0) (t : ℝ) :
    deriv (deriv (g1Gen c)) t + Real.tanh t * deriv (g1Gen c) t + c * g1Gen c t = 0 :=
  g1Gen_homog_ode hc hres t

/-! ### 2. Section 4 (L688): Value of `Q_R(1/2)` in Proposition `\ref{appSige}` -/

/-- **Counterexample to Section 4, L688**: the proof of Proposition `\ref{appSige}` states that
`Q_R(1/2) = 0`, whereas `Q_R(1/2) = S_R(0) = 1/2 ≠ 0` for every `R > 0`. -/
theorem QOpt_half_ne_zero {R : ℝ} (hR : 0 < R) : QOpt R (1 / 2) ≠ 0 := by
  rw [QOpt_apply, show 2 * R * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, SOpt_zero hR]
  norm_num

/-- **Sharp repair for Section 4, L688**: `Q_R(1/2) = 1/2 = Q_∞(1/2)` for every `R > 0`. -/
theorem QOpt_half_eq_QInfty {R : ℝ} (hR : 0 < R) : QOpt R (1 / 2) = QInfty (1 / 2) := by
  rw [QOpt_apply, show 2 * R * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, SOpt_zero hR, QInfty_half]

/-! ### 3. Section 4 (L695–698): Weighted Asymptotic Non-Implication in `\ref{appSige}` -/

/-- **Counterexample to Section 4, L695–698**: at `y₀ = 3/4 ∈ (1/2, 1]`, the function
`f(t) = e^{t/4}` satisfies `lim_{R → ∞} f(2R(y₀ - 1/2)) e^{-(√5 - 1) R (y₀ - 1/2)} = 0`, yet
`lim_{R → ∞} f(2R(y₀ - 1/2)) = +∞ ≠ 0`. -/
theorem weighted_decay_not_tendsto_zero_counterexample :
    Tendsto (fun R : ℝ ↦
      Real.exp ((2 * R * ((3 / 4 : ℝ) - 1 / 2)) / 4) *
        Real.exp (-((Real.sqrt 5 - 1) / 2) * (2 * R * ((3 / 4 : ℝ) - 1 / 2))))
      atTop (𝓝 0) ∧
    Tendsto
      (fun R : ℝ ↦ Real.exp ((2 * R * ((3 / 4 : ℝ) - 1 / 2)) / 4))
      atTop atTop := by
  have h5 : (2 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hcoeff : ((2 : ℝ) * ((3 / 4 : ℝ) - 1 / 2)) / 4 -
      ((Real.sqrt 5 - 1) / 2) * (2 * ((3 / 4 : ℝ) - 1 / 2)) < 0 := by
    linarith
  refine ⟨?_, ?_⟩
  · have heq : (fun R : ℝ ↦
        Real.exp ((2 * R * ((3 / 4 : ℝ) - 1 / 2)) / 4) *
          Real.exp (-((Real.sqrt 5 - 1) / 2) * (2 * R * ((3 / 4 : ℝ) - 1 / 2)))) =
        fun R : ℝ ↦ Real.exp ((((2 : ℝ) * ((3 / 4 : ℝ) - 1 / 2)) / 4 -
          ((Real.sqrt 5 - 1) / 2) * (2 * ((3 / 4 : ℝ) - 1 / 2))) * R) := by
      ext R
      rw [← Real.exp_add]
      congr 1
      ring
    rw [heq]
    exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hcoeff)
  · have heq2 : (fun R : ℝ ↦ Real.exp ((2 * R * ((3 / 4 : ℝ) - 1 / 2)) / 4)) =
        fun R : ℝ ↦ Real.exp ((1 / 8 : ℝ) * R) := by
      ext R
      congr 1
      ring
    rw [heq2]
    exact Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))

/-- **Sharp repair for Proposition `\ref{appSige}` (L228–230, L685–699)**: for every
`y ∈ [0, 1]`, `Q_θ(y) → Q_∞(y)` as `θ → 0⁺`, proved unconditionally via the ODE maximum
principle `0 ≤ S_R(t) ≤ e^{-t/2}`. -/
theorem prop_appSige_repaired {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun θ : ℝ ↦ QTheta θ y) (𝓝[>] 0) (𝓝 (QInfty y)) :=
  prop_appSige hy

/-! ### 4. Section 3.2 (L651): Asymptotic Order of `S_∞(t)` -/

/-- **Counterexample to Section 3.2, L651**: `S_∞(t) = lim_{R → ∞} S_R(t)` is not of the order
`e^{(√5 - 1) t / 2}` as `t → ∞`, since `S_∞(t) → 0` while `e^{(√5 - 1) t / 2} → +∞`. -/
theorem SInfty_not_order_exp_phiGold_inv :
    ¬ (∃ c : ℝ, 0 < c ∧
      ∀ᶠ t : ℝ in atTop, c * Real.exp (((Real.sqrt 5 - 1) / 2) * t) ≤ |SInfty t|) := by
  rintro ⟨c, hc_pos, hle⟩
  have h5 : (1 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hrate : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
  have hexp_top :
      Tendsto (fun t : ℝ ↦ c * Real.exp (((Real.sqrt 5 - 1) / 2) * t)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hrate)).const_mul_atTop hc_pos
  have habs_lim : Tendsto (fun t : ℝ ↦ |SInfty t|) atTop (𝓝 0) := by
    simpa only [abs_zero] using tendsto_SInfty_atTop.abs
  have h1 : ∀ᶠ t : ℝ in atTop, 1 < c * Real.exp (((Real.sqrt 5 - 1) / 2) * t) :=
    hexp_top.eventually (eventually_gt_atTop 1)
  have h2 : ∀ᶠ t : ℝ in atTop, |SInfty t| < 1 :=
    habs_lim.eventually (Iio_mem_nhds zero_lt_one)
  obtain ⟨t, _, h1_t, h2_t⟩ := (hle.and (h1.and h2)).exists
  linarith

/-- **Sharp repair for Section 3.2, L651**: for every `t ≥ 0`, the limiting profile `S_∞(t)`
satisfies the exponential decay barrier `0 ≤ S_∞(t) ≤ e^{-t/2}`. -/
theorem SInfty_repaired_exponential_decay {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ SInfty t ∧ SInfty t ≤ Real.exp (-t / 2) :=
  SInfty_nonneg_and_le_exp_neg_half ht

/-- **Sharp repair for Section 3.2, L651**: `S_∞(t) → 0` exponentially as `t → ∞`. -/
theorem tendsto_SInfty_atTop_repaired : Tendsto SInfty atTop (𝓝 0) :=
  tendsto_SInfty_atTop

end Papers.arxiv_2508_11108

end

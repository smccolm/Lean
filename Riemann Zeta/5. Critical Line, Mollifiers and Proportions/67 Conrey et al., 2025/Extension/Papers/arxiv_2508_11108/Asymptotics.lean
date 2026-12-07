module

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

public import Papers.arxiv_2508_11108.Defs
public import Papers.arxiv_2508_11108.HypergeometricODE
public import Papers.arxiv_2508_11108.OptimalProfile

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Large-Argument Asymptotics of `S_R(t)` and Convergence to Siegel's Step Function

This module formalizes Section 3.2 (*Evaluating the components of `S_R(t)`*, L598–652) and
Section 4 / Section 1.3 **Proposition 1** (`\label{appSige}`, L228–230 and L685–699) of
J. B. Conrey, D. W. Farmer, C.-H. Kwan, Y. Lin, and C. L. Turnage-Butterbaugh,
*Short mollifiers of the Riemann zeta-function* (`arXiv:2508.11108`), proving under standard
Lean axioms:

1. **DLMF 15.8.2 inversion and full asymptotic series**: `DLMF_inversion_neg_exp` (`\label{DLMFeq}`)
   and `fullasymp_series` (`\label{fullasymp}`) expand
   `Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))` for `t > 0`, yielding the big-O
   decay bound `ordinaryHypergeometricPfaff_neg_exp_isBigO` (`O(e^{-2t min{a, b}})` as `t → ∞`).
2. **Closed-form asymptotic constants and component limits**:
   - `constAPlus := Γ(1/2 + φ) Γ(√5/2) / Γ(φ)²` (`1.2427...`) and
     `constAMinus := (sin(√5 π / 2))⁻¹ = Γ(1/2 - φ⁻¹) Γ(√5/2) / Γ(1/2)²` (`-2.75957...`)
     (Remark 1, L635–637), together with `constA1Plus` and `constA1Minus`.
   - Exact limits for `FPlus`, `FMinus`, `F1Plus`, `F1Minus`, `g1`, `g2`, `fFun`, `g0Fun`,
     `v1Fun`, and `v2Fun` as `t, u → ∞`.
   - Integrability of `v1Fun` and `v2Fun` on `(0, ∞)`, convergence of `w1Fun R` and `w2Fun R` to
     `w1Infty` and `w2Infty`, and convergence of `C1Val R` to `constC1Infty`
     (`\label{eqn: C1limit}`).
3. **Maximum-principle exponential barrier and Proposition 1 (`\label{appSige}`)**:
   - `SOpt_nonneg_and_le_exp_neg_half`: for every `R > 0` and `t ∈ [0, R]`,
     `0 ≤ SOpt R t ≤ Real.exp (-t / 2)`, proved directly from the ODE `SOpt_ode` and boundary
     values `SOpt_zero`, `SOpt_right` via the maximum principle on `[0, R]` with the super-solution
     barrier `B(t) = Real.exp (-t / 2)`.
   - `tendsto_QOpt_atTop` and `prop_appSige`: for every `y ∈ [0, 1]`, `QOpt R y → QInfty y` as
     `R → ∞`, and `QTheta θ y → QInfty y` as `θ → 0⁺`.
4. **Limiting profile `S_∞(t) = lim_{R → ∞} S_R(t)` and exponential cancellation**:
   - `SInfty`: pointwise limit of `SOpt R t` as `R → ∞` (`tendsto_SOpt_atTop`), satisfying
     `SInfty_zero` (`SInfty 0 = 1 / 2`), `SInfty_add_neg`, `0 ≤ SInfty t ≤ Real.exp (-t / 2)` for
     `t ≥ 0` (`SInfty_nonneg_and_le_exp_neg_half`), `tendsto_SInfty_atTop` (`SInfty t → 0` as
     `t → ∞`), and exact cancellation of the `e^{(√5 - 1) t / 2}` growth mode
     (`SInfty_exponential_cancellation`).

## Main declarations

* `Papers.«arxiv-2508.11108».DLMF_inversion_neg_exp`,
  `Papers.«arxiv-2508.11108».fullasymp_series`,
  `Papers.«arxiv-2508.11108».ordinaryHypergeometricPfaff_neg_exp_isBigO`.
* `Papers.«arxiv-2508.11108».constAPlus`, `Papers.«arxiv-2508.11108».constAMinus`,
  `Papers.«arxiv-2508.11108».constA1Plus`, `Papers.«arxiv-2508.11108».constA1Minus`,
  `Papers.«arxiv-2508.11108».constAMinus_eq_gamma`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_FPlus_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_FMinus_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_F1Plus_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_F1Minus_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_g1_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_g2_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_fFun_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_g0Fun_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_v1Fun_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_exp_mul_v2Fun_atTop`.
* `Papers.«arxiv-2508.11108».w1Infty`, `Papers.«arxiv-2508.11108».w2Infty`,
  `Papers.«arxiv-2508.11108».constC1Infty`,
  `Papers.«arxiv-2508.11108».integrableOn_v1Fun_Ioi`,
  `Papers.«arxiv-2508.11108».integrableOn_v2Fun_Ioi`,
  `Papers.«arxiv-2508.11108».tendsto_w1Fun_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_w2Fun_atTop`,
  `Papers.«arxiv-2508.11108».tendsto_C1Val_atTop`.
* `Papers.«arxiv-2508.11108».SOpt_nonneg_and_le_exp_neg_half`,
  `Papers.«arxiv-2508.11108».tendsto_QOpt_atTop`,
  `Papers.«arxiv-2508.11108».prop_appSige`.
* `Papers.«arxiv-2508.11108».SInfty`,
  `Papers.«arxiv-2508.11108».SInfty_def`, `Papers.«arxiv-2508.11108».SInfty_of_nonneg`,
  `Papers.«arxiv-2508.11108».SInfty_of_neg`, `Papers.«arxiv-2508.11108».SInfty_add_neg`,
  `Papers.«arxiv-2508.11108».SInfty_zero`, `Papers.«arxiv-2508.11108».tendsto_SOpt_atTop`,
  `Papers.«arxiv-2508.11108».SInfty_nonneg_and_le_exp_neg_half`,
  `Papers.«arxiv-2508.11108».tendsto_SInfty_atTop`,
  `Papers.«arxiv-2508.11108».SInfty_exponential_cancellation`.

## Source correspondence

* `1_Latest_9_Aug.tex`:
  - `\label{DLMFeq}` (L599–603): `DLMF_inversion_neg_exp`.
  - `\label{fullasymp}` (L606–612): `fullasymp_series`,
    `ordinaryHypergeometricPfaff_neg_exp_isBigO`.
  - Leading asymptotics and Remark 1 (L614–637): `constAPlus`, `constAMinus`, `constA1Plus`,
    `constA1Minus`, `constAMinus_eq_gamma`, `tendsto_exp_mul_FPlus_atTop`,
    `tendsto_exp_mul_FMinus_atTop`, `tendsto_exp_mul_F1Plus_atTop`,
    `tendsto_exp_mul_F1Minus_atTop`, `tendsto_exp_mul_g1_atTop`, `tendsto_exp_mul_g2_atTop`,
    `tendsto_exp_mul_fFun_atTop`, `tendsto_exp_mul_g0Fun_atTop`, `tendsto_exp_mul_v1Fun_atTop`,
    `tendsto_exp_mul_v2Fun_atTop`, `integrableOn_v1Fun_Ioi`, `integrableOn_v2Fun_Ioi`,
    `tendsto_w1Fun_atTop`, `tendsto_w2Fun_atTop`.
  - `\label{eqn: C1limit}` (L642–651): `w1Infty`, `w2Infty`, `constC1Infty`,
    `tendsto_C1Val_atTop`.
  - Limiting profile `\lim_{R \to \infty} S_R(t)` (L582, L651, L665): `SInfty`, `SInfty_def`,
    `SInfty_of_nonneg`, `SInfty_of_neg`, `SInfty_add_neg`, `SInfty_zero`, `tendsto_SOpt_atTop`,
    `SInfty_nonneg_and_le_exp_neg_half`, `tendsto_SInfty_atTop`,
    `SInfty_exponential_cancellation`.
  - Proposition 1 `\label{appSige}` (L228–230, L685–699): `SOpt_nonneg_and_le_exp_neg_half`,
    `tendsto_QOpt_atTop`, `prop_appSige`.

## Formalization notes

* Section 3.2 (L651) remarks that `\lim_{R \to \infty} S_R(t)` is of the order
  `e^{(\sqrt{5} - 1) t / 2}`, whereas the `e^{(\sqrt{5} - 1) t / 2}` growth coefficient vanishes
  identically (`SInfty_exponential_cancellation`), and by `SInfty_nonneg_and_le_exp_neg_half` and
  `tendsto_SInfty_atTop` one in fact has `0 ≤ SInfty t ≤ e^{-t/2}` (`SInfty t → 0` as `t → ∞`).
* Section 4 (L695–698) deduces `Q_R(y₀) → 0` for `y₀ ∈ (1/2, 1]` from
  `S_R(t) e^{-(√5 - 1)t/2} |_{t = 2R(y₀ - 1/2)} → 0`, which is insufficient since
  `e^{(√5 - 1)R(y₀ - 1/2)} → ∞`. `prop_appSige` proves Proposition 1 unconditionally via the
  ODE maximum-principle exponential barrier `0 ≤ S_R(t) ≤ e^{-t/2}` on `[0, R]`.
-/

@[expose] public section

noncomputable section

open Set Real MeasureTheory intervalIntegral Filter Asymptotics
open scoped Real Topology

namespace Papers.arxiv_2508_11108

/-! ### 1. DLMF 15.8.2 Inversion and Full Asymptotic Series (`\label{DLMFeq}`) -/

private lemma neg_exp_two_mul_lt_neg_one {t : ℝ} (ht : 0 < t) : -Real.exp (2 * t) < -1 := by
  have hexp : 1 < Real.exp (2 * t) := Real.one_lt_exp_iff.mpr (by linarith)
  linarith

private lemma neg_exp_two_mul_lt_half' (t : ℝ) : -Real.exp (2 * t) < 1 / 2 := by
  linarith [Real.exp_pos (2 * t)]

private lemma ascPochhammer_mul_Gamma {α : ℝ} (hα : ∀ n : ℕ, α + n ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval α * Real.Gamma α = Real.Gamma (α + n) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, mul_right_comm, ih, Nat.cast_succ, ← add_assoc,
      mul_comm _ (α + (m : ℝ)), ← Real.Gamma_add_one (hα m)]

private lemma gamma_ne_zero_of_add_nat_ne_zero {α : ℝ} (hα : ∀ n : ℕ, α + n ≠ 0) :
    Real.Gamma α ≠ 0 := by
  rw [Ne, Real.Gamma_eq_zero_iff]
  rintro ⟨m, hm⟩
  exact hα m (by linarith)

private lemma pi_div_Gamma_eq_sin_mul_Gamma {s : ℝ} (h1s : ∀ n : ℕ, (1 - s) + n ≠ 0) :
    Real.pi / Real.Gamma s = Real.sin (Real.pi * s) * Real.Gamma (1 - s) := by
  by_cases hs : Real.Gamma s = 0
  · have hs' := hs
    rw [Real.Gamma_eq_zero_iff] at hs'
    obtain ⟨m, rfl⟩ := hs'
    rw [hs, div_zero, mul_neg, Real.sin_neg, mul_comm Real.pi, Real.sin_nat_mul_pi,
      neg_zero, zero_mul]
  · have hrefl := Real.Gamma_mul_Gamma_one_sub s
    have hsin_ne : Real.sin (Real.pi * s) ≠ 0 := by
      intro hsin
      rw [Real.sin_eq_zero_iff] at hsin
      obtain ⟨k, hk⟩ := hsin
      have hsk : s = (k : ℝ) := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
      rcases le_or_gt k 0 with hle | hgt
      · lift -k to ℕ using (by omega) with m hm
        have hkm : (k : ℝ) = -(m : ℝ) := by
          have h1 : ((-k : ℤ) : ℝ) = ((m : ℕ) : ℝ) := Int.cast_inj.mpr hm.symm
          push_cast at h1; linarith
        exact hs (by rw [hsk, hkm]; exact Real.Gamma_neg_nat_eq_zero m)
      · lift (k - 1) to ℕ using (by omega) with m hm
        have h1 : ((k - 1 : ℤ) : ℝ) = ((m : ℕ) : ℝ) := Int.cast_inj.mpr hm.symm
        push_cast at h1
        exact h1s m (by linarith)
    calc Real.pi / Real.Gamma s
        = (Real.sin (Real.pi * s) * (Real.pi / Real.sin (Real.pi * s))) / Real.Gamma s := by
          rw [mul_div_cancel₀ _ hsin_ne]
      _ = (Real.sin (Real.pi * s) * (Real.Gamma s * Real.Gamma (1 - s))) / Real.Gamma s := by
          rw [hrefl]
      _ = Real.sin (Real.pi * s) * Real.Gamma (1 - s) := by
          field_simp [hs]

private lemma gamma_refl_tsum_eq {α β γ : ℝ}
    (hα : ∀ n : ℕ, α + n ≠ 0) (hβ : ∀ n : ℕ, β + n ≠ 0) (hγ : ∀ n : ℕ, γ + n ≠ 0) (z : ℝ) :
    (Real.pi / (Real.Gamma (1 - β) * Real.Gamma γ)) * ordinaryHypergeometric α β γ z =
      Real.sin (Real.pi * (1 - β)) / Real.Gamma α *
        ∑' n : ℕ, (Real.Gamma (α + n) * Real.Gamma (β + n) / Real.Gamma (γ + n)) *
          (z ^ n / n.factorial) := by
  have hGa : Real.Gamma α ≠ 0 := gamma_ne_zero_of_add_nat_ne_zero hα
  have hGc : Real.Gamma γ ≠ 0 := gamma_ne_zero_of_add_nat_ne_zero hγ
  rw [ordinaryHypergeometric_eq_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul]
  have hGcn : Real.Gamma (γ + n) ≠ 0 := by
    refine gamma_ne_zero_of_add_nat_ne_zero fun m ↦ ?_
    simpa [add_assoc, Nat.cast_add] using hγ (n + m)
  have hp_a : (ascPochhammer ℝ n).eval α = Real.Gamma (α + n) / Real.Gamma α :=
    eq_div_of_mul_eq hGa (ascPochhammer_mul_Gamma hα n)
  have hp_b : (ascPochhammer ℝ n).eval β * Real.Gamma β = Real.Gamma (β + n) :=
    ascPochhammer_mul_Gamma hβ n
  have hp_c : (ascPochhammer ℝ n).eval γ * Real.Gamma γ = Real.Gamma (γ + n) :=
    ascPochhammer_mul_Gamma hγ n
  have hrefl : Real.pi / Real.Gamma (1 - β) = Real.sin (Real.pi * (1 - β)) * Real.Gamma β := by
    have h1 : ∀ m : ℕ, (1 - (1 - β)) + m ≠ 0 := by simpa using hβ
    simpa using pi_div_Gamma_eq_sin_mul_Gamma h1
  calc (Real.pi / (Real.Gamma (1 - β) * Real.Gamma γ)) *
        (ordinaryHypergeometricCoefficient α β γ n * z ^ n)
      = (Real.pi / Real.Gamma (1 - β)) * ((ascPochhammer ℝ n).eval β) *
          (ascPochhammer ℝ n).eval α *
          (((ascPochhammer ℝ n).eval γ * Real.Gamma γ)⁻¹) * (z ^ n / n.factorial) := by
        simp only [ordinaryHypergeometricCoefficient]
        rw [mul_inv, div_eq_mul_inv (z ^ n)]
        ring
    _ = (Real.sin (Real.pi * (1 - β)) * Real.Gamma β * (ascPochhammer ℝ n).eval β) *
          (Real.Gamma (α + n) / Real.Gamma α) *
          (Real.Gamma (γ + n))⁻¹ * (z ^ n / n.factorial) := by
        rw [hrefl, hp_a, hp_c]
    _ = (Real.sin (Real.pi * (1 - β)) * Real.Gamma (β + n)) *
          (Real.Gamma (α + n) / Real.Gamma α) *
          (Real.Gamma (γ + n))⁻¹ * (z ^ n / n.factorial) := by
        have hb' : Real.Gamma β * (ascPochhammer ℝ n).eval β = Real.Gamma (β + n) := by
          rw [mul_comm, hp_b]
        rw [mul_assoc (Real.sin _), hb']
    _ = Real.sin (Real.pi * (1 - β)) / Real.Gamma α *
          ((Real.Gamma (α + n) * Real.Gamma (β + n) / Real.Gamma (γ + n)) *
            (z ^ n / n.factorial)) := by
        field_simp [hGa, hGcn]

/-- **DLMF 15.8.2 inversion formula** at `z = -e^{2t}` (`t > 0`) when `c + n ≠ 0` (`∀ n : ℕ`)
and `b - a ∉ ℤ` (`\label{DLMFeq}`, L599–603). -/
theorem DLMF_inversion_neg_exp {a b c t : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (ht : 0 < t) :
    Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
        Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) =
      Real.exp (-2 * t * a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
          ordinaryHypergeometric a (a - c + 1) (a - b + 1) (-Real.exp (-2 * t)) -
        Real.exp (-2 * t * b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
          ordinaryHypergeometric b (b - c + 1) (b - a + 1) (-Real.exp (-2 * t)) := by
  have hinv := Real.ordinaryHypergeometricPfaff_inv_lt_neg_one hc hba
    (neg_exp_two_mul_lt_neg_one ht)
  have hpa : (-(-Real.exp (2 * t))) ^ (-a) = Real.exp (-2 * t * a) := by
    rw [neg_neg, ← Real.exp_mul]; ring_nf
  have hpb : (-(-Real.exp (2 * t))) ^ (-b) = Real.exp (-2 * t * b) := by
    rw [neg_neg, ← Real.exp_mul]; ring_nf
  have hdiv : 1 / (-Real.exp (2 * t)) = -Real.exp (-2 * t) := by
    rw [one_div, inv_neg, ← Real.exp_neg, neg_mul]
  rwa [hpa, hpb, hdiv] at hinv

/-- **Full large-argument asymptotic series** of `₂F₁(a, b; c; -e^{2t})` for `t > 0` when
`a, b, c ∉ -ℕ` and `b - a, c - a, c - b ∉ ℤ` (`\label{fullasymp}`, L606–611). -/
theorem fullasymp_series {a b c t : ℝ}
    (ha : ∀ n : ℕ, a + n ≠ 0) (hb : ∀ n : ℕ, b + n ≠ 0) (hc : ∀ n : ℕ, c + n ≠ 0)
    (hba : ∀ k : ℤ, b - a ≠ k) (hca : ∀ k : ℤ, c - a ≠ k) (hcb : ∀ k : ℤ, c - b ≠ k)
    (ht : 0 < t) :
    Real.sin (Real.pi * (b - a)) / Real.Gamma c *
        Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) =
      (Real.exp (-2 * t * a) * Real.sin (Real.pi * (c - a)) / (Real.Gamma a * Real.Gamma b)) *
          (∑' n : ℕ, (Real.Gamma (a + n) * Real.Gamma (a - c + 1 + n) /
            Real.Gamma (a - b + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) -
        (Real.exp (-2 * t * b) * Real.sin (Real.pi * (c - b)) / (Real.Gamma a * Real.Gamma b)) *
          (∑' n : ℕ, (Real.Gamma (b + n) * Real.Gamma (b - c + 1 + n) /
            Real.Gamma (b - a + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) := by
  have hb1 : ∀ n : ℕ, (a - c + 1) + n ≠ 0 := fun n hn ↦
    hca ((n : ℤ) + 1) (by push_cast; linarith)
  have hb2 : ∀ n : ℕ, (b - c + 1) + n ≠ 0 := fun n hn ↦
    hcb ((n : ℤ) + 1) (by push_cast; linarith)
  have hc1 : ∀ n : ℕ, (a - b + 1) + n ≠ 0 := fun n hn ↦
    hba ((n : ℤ) + 1) (by push_cast; linarith)
  have hc2 : ∀ n : ℕ, (b - a + 1) + n ≠ 0 := fun n hn ↦
    hba (-(n + 1 : ℤ)) (by push_cast; linarith)
  have h1 := gamma_refl_tsum_eq ha hb1 hc1 (-Real.exp (-2 * t))
  have h2 := gamma_refl_tsum_eq hb hb2 hc2 (-Real.exp (-2 * t))
  have h1b : 1 - (a - c + 1) = c - a := by ring
  have h2b : 1 - (b - c + 1) = c - b := by ring
  rw [h1b] at h1
  rw [h2b] at h2
  have hlhs : Real.pi * (Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
      Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))) =
      Real.sin (Real.pi * (b - a)) / Real.Gamma c *
        Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) := by
    calc Real.pi * (Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
          Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)))
        = ((Real.pi * Real.sin (Real.pi * (b - a))) / (Real.pi * Real.Gamma c)) *
            Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) := by ring
      _ = (Real.sin (Real.pi * (b - a)) / Real.Gamma c) *
            Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) := by
          rw [mul_div_mul_left _ _ Real.pi_ne_zero]
  have hinv : Real.sin (Real.pi * (b - a)) / Real.Gamma c *
      Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)) =
      Real.pi *
        (Real.exp (-2 * t * a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
          ordinaryHypergeometric a (a - c + 1) (a - b + 1) (-Real.exp (-2 * t))) -
      Real.pi *
        (Real.exp (-2 * t * b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
          ordinaryHypergeometric b (b - c + 1) (b - a + 1) (-Real.exp (-2 * t))) := by
    calc Real.sin (Real.pi * (b - a)) / Real.Gamma c *
          Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))
        = Real.pi * (Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
            Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))) := hlhs.symm
      _ = _ := by rw [DLMF_inversion_neg_exp hc hba ht, mul_sub]
  have ht1 : Real.pi *
      (Real.exp (-2 * t * a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
        ordinaryHypergeometric a (a - c + 1) (a - b + 1) (-Real.exp (-2 * t))) =
      (Real.exp (-2 * t * a) * Real.sin (Real.pi * (c - a)) / (Real.Gamma a * Real.Gamma b)) *
        (∑' n : ℕ, (Real.Gamma (a + n) * Real.Gamma (a - c + 1 + n) /
          Real.Gamma (a - b + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) := by
    calc Real.pi *
          (Real.exp (-2 * t * a) /
              (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
            ordinaryHypergeometric a (a - c + 1) (a - b + 1) (-Real.exp (-2 * t)))
        = (Real.exp (-2 * t * a) / Real.Gamma b) *
            ((Real.pi / (Real.Gamma (c - a) * Real.Gamma (a - b + 1))) *
              ordinaryHypergeometric a (a - c + 1) (a - b + 1) (-Real.exp (-2 * t))) := by
          ring
      _ = (Real.exp (-2 * t * a) / Real.Gamma b) *
            (Real.sin (Real.pi * (c - a)) / Real.Gamma a *
              ∑' n : ℕ, (Real.Gamma (a + n) * Real.Gamma (a - c + 1 + n) /
                Real.Gamma (a - b + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) := by
          rw [h1]
      _ = _ := by ring
  have ht2 : Real.pi *
      (Real.exp (-2 * t * b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
        ordinaryHypergeometric b (b - c + 1) (b - a + 1) (-Real.exp (-2 * t))) =
      (Real.exp (-2 * t * b) * Real.sin (Real.pi * (c - b)) / (Real.Gamma a * Real.Gamma b)) *
        (∑' n : ℕ, (Real.Gamma (b + n) * Real.Gamma (b - c + 1 + n) /
          Real.Gamma (b - a + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) := by
    calc Real.pi *
          (Real.exp (-2 * t * b) /
              (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
            ordinaryHypergeometric b (b - c + 1) (b - a + 1) (-Real.exp (-2 * t)))
        = (Real.exp (-2 * t * b) / Real.Gamma a) *
            ((Real.pi / (Real.Gamma (c - b) * Real.Gamma (b - a + 1))) *
              ordinaryHypergeometric b (b - c + 1) (b - a + 1) (-Real.exp (-2 * t))) := by
          ring
      _ = (Real.exp (-2 * t * b) / Real.Gamma a) *
            (Real.sin (Real.pi * (c - b)) / Real.Gamma b *
              ∑' n : ℕ, (Real.Gamma (b + n) * Real.Gamma (b - c + 1 + n) /
                Real.Gamma (b - a + 1 + n)) * ((-Real.exp (-2 * t)) ^ n / n.factorial)) := by
          rw [h2]
      _ = _ := by ring
  rw [hinv, ht1, ht2]

private lemma tendsto_exp_mul_pfaff_neg_exp_of_lt {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hab : a < b) :
    Tendsto
      (fun t : ℝ ↦ Real.exp (2 * t * a) *
        Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t)))
      atTop (𝓝 (Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b))) := by
  have hlim := Real.tendsto_rpow_mul_ordinaryHypergeometricPfaff_atBot hc hba hab
  have hneg : Tendsto (fun t : ℝ ↦ -Real.exp (2 * t)) atTop atBot :=
    tendsto_neg_atTop_atBot.comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num)))
  have hcomp := hlim.comp hneg
  refine hcomp.congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [neg_neg, ← Real.exp_mul]

/-- Big-O asymptotic bound `₂F₁(a, b; c; -e^{2t}) = O(e^{-2t min{a, b}})` as `t → ∞` when
`c + n ≠ 0` (`∀ n : ℕ`) and `b - a ∉ ℤ` (L612). -/
theorem ordinaryHypergeometricPfaff_neg_exp_isBigO {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) :
    (fun t : ℝ ↦ Real.ordinaryHypergeometricPfaff a b c (-Real.exp (2 * t))) =O[atTop]
      fun t : ℝ ↦ Real.exp (-2 * t * min a b) := by
  have hne : a ≠ b := fun h ↦ hba 0 (by simp [h])
  rcases hne.lt_or_gt with hab | hba_lt
  · rw [min_eq_left hab.le]
    have hbo := (tendsto_exp_mul_pfaff_neg_exp_of_lt hc hba hab).isBigO_one ℝ
    have hmul := (isBigO_refl (fun t : ℝ ↦ Real.exp (-2 * t * a)) atTop).mul hbo
    refine hmul.congr (fun t ↦ ?_) (fun t ↦ mul_one _)
    rw [← mul_assoc, ← Real.exp_add, show -2 * t * a + 2 * t * a = 0 by ring,
      Real.exp_zero, one_mul]
  · rw [min_eq_right hba_lt.le]
    have hab' : ∀ k : ℤ, a - b ≠ k := fun k hk ↦ hba (-k) (by push_cast; linarith)
    have hbo := (tendsto_exp_mul_pfaff_neg_exp_of_lt hc hab' hba_lt).isBigO_one ℝ
    have hmul := (isBigO_refl (fun t : ℝ ↦ Real.exp (-2 * t * b)) atTop).mul hbo
    refine hmul.congr (fun t ↦ ?_) (fun t ↦ mul_one _)
    rw [← mul_assoc, ← Real.exp_add, show -2 * t * b + 2 * t * b = 0 by ring,
      Real.exp_zero, one_mul,
      Real.ordinaryHypergeometricPfaff_symm a b hc (neg_exp_two_mul_lt_half' t)]

/-! ### 2. Closed-Form Asymptotic Constants and Component Limits (L614–652) -/

/-- Closed-form leading constant `A⁺ := Γ(1/2 + φ) Γ(√5/2) / Γ(φ)² ≈ 1.2427` for `e^t F⁺(t)`
(Remark 1, L636). -/
def constAPlus : ℝ :=
  Real.Gamma (1 / 2 + phiGold) * Real.Gamma (Real.sqrt 5 / 2) / Real.Gamma phiGold ^ 2

/-- Definitional expansion of `constAPlus`. -/
theorem constAPlus_def :
    constAPlus =
      Real.Gamma (1 / 2 + phiGold) * Real.Gamma (Real.sqrt 5 / 2) / Real.Gamma phiGold ^ 2 := rfl

/-- Remark 1 form `constAPlus = Γ(1 + √5/2) Γ(√5/2) / Γ((1 + √5)/2)²` (L636). -/
theorem constAPlus_eq_remark1 :
    constAPlus =
      Real.Gamma (1 + Real.sqrt 5 / 2) * Real.Gamma (Real.sqrt 5 / 2) /
        Real.Gamma ((1 + Real.sqrt 5) / 2) ^ 2 := by
  rw [constAPlus_def, phiGold_def]
  congr 3
  ring

/-- Positivity `constAPlus > 0`. -/
theorem constAPlus_pos : 0 < constAPlus := by
  rw [constAPlus_def]
  have h1 : 0 < Real.Gamma (1 / 2 + phiGold) :=
    Real.Gamma_pos_of_pos (by linarith [phiGold_pos])
  have h2 : 0 < Real.Gamma (Real.sqrt 5 / 2) := Real.Gamma_pos_of_pos (by positivity)
  have h3 : 0 < Real.Gamma phiGold := Real.Gamma_pos_of_pos phiGold_pos
  positivity

/-- Closed-form leading constant `A⁻ := (sin(√5 π / 2))⁻¹ ≈ -2.75957` for `e^{(1 - √5) t} F⁻(t)`
(Remark 1, L636). -/
def constAMinus : ℝ :=
  1 / Real.sin (Real.sqrt 5 * Real.pi / 2)

/-- Definitional expansion of `constAMinus`. -/
theorem constAMinus_def : constAMinus = 1 / Real.sin (Real.sqrt 5 * Real.pi / 2) := rfl

/-- Closed-form Gamma representation `constAMinus = Γ(1/2 - φ⁻¹) Γ(√5/2) / Γ(1/2)²` (L636). -/
theorem constAMinus_eq_gamma :
    constAMinus =
      Real.Gamma (1 / 2 - phiGold⁻¹) * Real.Gamma (Real.sqrt 5 / 2) / Real.Gamma (1 / 2) ^ 2 := by
  have hsub : 1 - (1 / 2 - phiGold⁻¹) = Real.sqrt 5 / 2 := by
    rw [phiGold_inv]; ring
  have harg : Real.pi * (1 / 2 - phiGold⁻¹) = Real.pi - Real.sqrt 5 * Real.pi / 2 := by
    rw [phiGold_inv]; ring
  have hrefl := Real.Gamma_mul_Gamma_one_sub (1 / 2 - phiGold⁻¹)
  rw [hsub, harg, Real.sin_pi_sub] at hrefl
  rw [constAMinus_def, hrefl, Real.Gamma_one_half_eq, Real.sq_sqrt Real.pi_pos.le]
  field_simp [Real.pi_ne_zero]

/-- Negativity `constAMinus < 0`. -/
theorem constAMinus_neg : constAMinus < 0 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hlo5 : 2 < Real.sqrt 5 := by nlinarith
  have hhi5 : Real.sqrt 5 < 4 := by nlinarith
  have hpi := Real.pi_pos
  have ha1 : 0 < Real.sqrt 5 * Real.pi / 2 - Real.pi := by nlinarith
  have ha2 : Real.sqrt 5 * Real.pi / 2 - Real.pi < Real.pi := by nlinarith
  have hsin_pos : 0 < Real.sin (Real.sqrt 5 * Real.pi / 2 - Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi ha1 ha2
  have hsin_neg : Real.sin (Real.sqrt 5 * Real.pi / 2) < 0 := by
    have h := Real.sin_add_pi (Real.sqrt 5 * Real.pi / 2 - Real.pi)
    rw [show Real.sqrt 5 * Real.pi / 2 - Real.pi + Real.pi = Real.sqrt 5 * Real.pi / 2 by ring] at h
    linarith
  rw [constAMinus_def]
  exact div_neg_of_pos_of_neg zero_lt_one hsin_neg

/-- Closed-form leading constant `A₁⁺ := Γ(1/2 + φ)² / (Γ(φ) Γ(1 + φ)) ≈ 0.85875` for `e^u F₁⁺(u)`
(L627). -/
def constA1Plus : ℝ :=
  Real.Gamma (1 / 2 + phiGold) ^ 2 / (Real.Gamma phiGold * Real.Gamma (1 + phiGold))

/-- Definitional expansion of `constA1Plus`. -/
theorem constA1Plus_def :
    constA1Plus =
      Real.Gamma (1 / 2 + phiGold) ^ 2 / (Real.Gamma phiGold * Real.Gamma (1 + phiGold)) := rfl

/-- Closed-form leading constant `A₁⁻ := Γ(1/2 - φ⁻¹) Γ(1 + √5/2) / (Γ(1/2) Γ(3/2)) ≈ -6.17059`
for `e^{(1 - √5) u} F₁⁻(u)` (L627). -/
def constA1Minus : ℝ :=
  Real.Gamma (1 / 2 - phiGold⁻¹) * Real.Gamma (1 + Real.sqrt 5 / 2) /
    (Real.Gamma (1 / 2) * Real.Gamma (3 / 2))

/-- Definitional expansion of `constA1Minus`. -/
theorem constA1Minus_def :
    constA1Minus =
      Real.Gamma (1 / 2 - phiGold⁻¹) * Real.Gamma (1 + Real.sqrt 5 / 2) /
        (Real.Gamma (1 / 2) * Real.Gamma (3 / 2)) := rfl

private lemma one_lt_phiGold : (1 : ℝ) < phiGold := by
  have hsq : phiGold ^ 2 = phiGold + 1 := phiGold_sq
  have hp : 0 < phiGold := phiGold_pos
  nlinarith

private lemma phiGold_lt_two' : phiGold < 2 := by
  have hsq : phiGold ^ 2 = phiGold + 1 := phiGold_sq
  have hp : 0 < phiGold := phiGold_pos
  nlinarith

private lemma phiGold_inv_lt_one' : phiGold⁻¹ < 1 := by
  rw [phiGold_inv_eq_sub_one]; linarith [phiGold_lt_two']

private lemma phiGold_inv_ne_half' : phiGold⁻¹ ≠ 1 / 2 := by
  intro h; have h1 := mul_inv_cancel₀ phiGold_pos.ne'; rw [h] at h1; linarith [phiGold_lt_two']

private lemma half_add_phiGold_add_nat_ne_zero' (n : ℕ) : (1 / 2 + phiGold) + n ≠ 0 := by
  have hp : 0 < phiGold := phiGold_pos; positivity

private lemma half_sub_phiGold_inv_add_nat_ne_zero' (n : ℕ) : (1 / 2 - phiGold⁻¹) + n ≠ 0 := by
  cases n with
  | zero => simp only [Nat.cast_zero, add_zero, sub_ne_zero]; exact Ne.symm phiGold_inv_ne_half'
  | succ m =>
    have h1 := phiGold_inv_lt_one'; have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m; push_cast; linarith

private lemma phiGold_sub_half_not_int (k : ℤ) : phiGold - 1 / 2 ≠ k := by
  intro hk
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h2k : Real.sqrt 5 = 2 * (k : ℝ) := by
    rw [phiGold_def] at hk; linear_combination 2 * hk
  have hk2 : 4 * (k : ℝ) ^ 2 = 5 := by linear_combination hsq5 - (Real.sqrt 5 + 2 * (k : ℝ)) * h2k
  have hk2Z : (4 * k ^ 2 : ℤ) = 5 := by exact_mod_cast hk2
  omega

private lemma half_add_phiGold_inv_not_int (k : ℤ) : 1 / 2 - -phiGold⁻¹ ≠ k := by
  intro hk
  apply phiGold_sub_half_not_int k
  have heq : 1 / 2 - -phiGold⁻¹ = phiGold - 1 / 2 := by
    rw [phiGold_inv_eq_sub_one]; ring
  linarith

private lemma one_add_phiGold_sub_half_not_int (k : ℤ) : (1 + phiGold) - 1 / 2 ≠ k := by
  intro hk
  apply phiGold_sub_half_not_int (k - 1)
  push_cast; linarith

private lemma three_halves_add_phiGold_inv_not_int (k : ℤ) : 3 / 2 - -phiGold⁻¹ ≠ k := by
  intro hk
  apply phiGold_sub_half_not_int (k - 1)
  have heq : 3 / 2 - -phiGold⁻¹ = phiGold + 1 / 2 := by
    rw [phiGold_inv_eq_sub_one]; ring
  push_cast; linarith

/-- Leading asymptotic `e^t F⁺(t) → constAPlus` (`1.2427...`) as `t → ∞` (L614). -/
theorem tendsto_exp_mul_FPlus_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp t * FPlus t) atTop (𝓝 constAPlus) := by
  have hlim := tendsto_exp_mul_pfaff_neg_exp_of_lt
    half_add_phiGold_add_nat_ne_zero' phiGold_sub_half_not_int
    (by linarith [one_lt_phiGold] : (1 / 2 : ℝ) < phiGold)
  have hc : Real.Gamma (1 / 2 + phiGold) * Real.Gamma (phiGold - 1 / 2) /
      (Real.Gamma (1 / 2 + phiGold - 1 / 2) * Real.Gamma phiGold) = constAPlus := by
    rw [constAPlus_def, show phiGold - 1 / 2 = Real.sqrt 5 / 2 by rw [phiGold_def]; ring,
      show 1 / 2 + phiGold - 1 / 2 = phiGold by ring, sq]
  rw [hc] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [FPlus_apply, show 2 * t * (1 / 2 : ℝ) = t by ring]

/-- Leading asymptotic `e^{(1 - √5) t} F⁻(t) → constAMinus` (`-2.75957...`) as `t → ∞` (L614). -/
theorem tendsto_exp_mul_FMinus_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp ((1 - Real.sqrt 5) * t) * FMinus t) atTop (𝓝 constAMinus) := by
  have hlim := tendsto_exp_mul_pfaff_neg_exp_of_lt
    half_sub_phiGold_inv_add_nat_ne_zero' half_add_phiGold_inv_not_int
    (by linarith [inv_pos.mpr phiGold_pos] : -phiGold⁻¹ < (1 / 2 : ℝ))
  have hc : Real.Gamma (1 / 2 - phiGold⁻¹) * Real.Gamma (1 / 2 - -phiGold⁻¹) /
      (Real.Gamma (1 / 2 - phiGold⁻¹ - -phiGold⁻¹) * Real.Gamma (1 / 2)) = constAMinus := by
    rw [constAMinus_eq_gamma,
      show 1 / 2 - -phiGold⁻¹ = Real.sqrt 5 / 2 by rw [phiGold_inv]; ring,
      show 1 / 2 - phiGold⁻¹ - -phiGold⁻¹ = 1 / 2 by ring, sq]
  rw [hc] at hlim
  refine hlim.congr fun t ↦ ?_
  rw [FMinus_apply,
    Real.ordinaryHypergeometricPfaff_symm (1 / 2) (-phiGold⁻¹)
      half_sub_phiGold_inv_add_nat_ne_zero' (neg_exp_two_mul_lt_half' t),
    show 2 * t * -phiGold⁻¹ = (1 - Real.sqrt 5) * t by rw [phiGold_inv]; ring]

/-- Leading asymptotic `e^u F₁⁺(u) → constA1Plus` (`0.85875...`) as `u → ∞` (L627). -/
theorem tendsto_exp_mul_F1Plus_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp u * F1Plus u) atTop (𝓝 constA1Plus) := by
  have hlim := tendsto_exp_mul_pfaff_neg_exp_of_lt
    half_add_phiGold_add_nat_ne_zero' one_add_phiGold_sub_half_not_int
    (by linarith [phiGold_pos] : (1 / 2 : ℝ) < 1 + phiGold)
  have hc : Real.Gamma (1 / 2 + phiGold) * Real.Gamma ((1 + phiGold) - 1 / 2) /
      (Real.Gamma (1 / 2 + phiGold - 1 / 2) * Real.Gamma (1 + phiGold)) = constA1Plus := by
    rw [constA1Plus_def, show (1 + phiGold) - 1 / 2 = 1 / 2 + phiGold by ring,
      show 1 / 2 + phiGold - 1 / 2 = phiGold by ring, sq]
  rw [hc] at hlim
  refine hlim.congr fun u ↦ ?_
  rw [F1Plus_apply, show 2 * u * (1 / 2 : ℝ) = u by ring]

/-- Leading asymptotic `e^{(1 - √5) u} F₁⁻(u) → constA1Minus` (`-6.17059...`) as `u → ∞` (L627). -/
theorem tendsto_exp_mul_F1Minus_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp ((1 - Real.sqrt 5) * u) * F1Minus u) atTop (𝓝 constA1Minus) := by
  have hlim := tendsto_exp_mul_pfaff_neg_exp_of_lt
    half_sub_phiGold_inv_add_nat_ne_zero' three_halves_add_phiGold_inv_not_int
    (by linarith [inv_pos.mpr phiGold_pos] : -phiGold⁻¹ < (3 / 2 : ℝ))
  have hc : Real.Gamma (1 / 2 - phiGold⁻¹) * Real.Gamma (3 / 2 - -phiGold⁻¹) /
      (Real.Gamma (1 / 2 - phiGold⁻¹ - -phiGold⁻¹) * Real.Gamma (3 / 2)) = constA1Minus := by
    rw [constA1Minus_def,
      show 3 / 2 - -phiGold⁻¹ = 1 + Real.sqrt 5 / 2 by rw [phiGold_inv]; ring,
      show 1 / 2 - phiGold⁻¹ - -phiGold⁻¹ = 1 / 2 by ring]
  rw [hc] at hlim
  refine hlim.congr fun u ↦ ?_
  rw [F1Minus_apply,
    Real.ordinaryHypergeometricPfaff_symm (3 / 2) (-phiGold⁻¹)
      half_sub_phiGold_inv_add_nat_ne_zero' (neg_exp_two_mul_lt_half' u),
    show 2 * u * -phiGold⁻¹ = (1 - Real.sqrt 5) * u by rw [phiGold_inv]; ring]

/-- Leading asymptotic `e^{-(√5 - 1) t / 2} g₁(t) → constAMinus` as `t → ∞` (L618). -/
theorem tendsto_exp_mul_g1_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g1 t) atTop (𝓝 constAMinus) := by
  refine tendsto_exp_mul_FMinus_atTop.congr fun t ↦ ?_
  rw [g1_apply, ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [phiGold_inv]
  ring

/-- Leading asymptotic `e^{-(√5 - 1) t / 2} g₂(t) → constAPlus` as `t → ∞` (L618). -/
theorem tendsto_exp_mul_g2_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g2 t) atTop (𝓝 constAPlus) := by
  refine tendsto_exp_mul_FPlus_atTop.congr fun t ↦ ?_
  rw [g2_apply, ← mul_assoc, ← Real.exp_add]
  congr 2
  rw [phiGold_def]
  ring

/-- Leading asymptotic `e^{-(√5 - 1) t / 2} f(t) → constAMinus - (g₁(0) / g₂(0)) constAPlus` as
`t → ∞` (L622). -/
theorem tendsto_exp_mul_fFun_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * fFun t) atTop
      (𝓝 (constAMinus - (g1 0 / g2 0) * constAPlus)) := by
  have h := tendsto_exp_mul_g1_atTop.sub (tendsto_exp_mul_g2_atTop.const_mul (g1 0 / g2 0))
  refine h.congr fun t ↦ ?_
  rw [fFun_apply]
  ring

/-- Leading asymptotic `e^{-(√5 - 1) t / 2} g₀(t) → (1 / 2) (constAPlus / g₂(0))` as `t → ∞`
(L622). -/
theorem tendsto_exp_mul_g0Fun_atTop :
    Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g0Fun t) atTop
      (𝓝 ((1 / 2) * (constAPlus / g2 0))) := by
  have h := tendsto_exp_mul_g2_atTop.const_mul ((1 / 2) / g2 0)
  rw [show (1 / 2) * (constAPlus / g2 0) = ((1 / 2) / g2 0) * constAPlus by ring]
  refine h.congr fun t ↦ ?_
  rw [g0Fun_apply]
  ring

private lemma v1Fun_eq_exp_neg_mul_g2 (u : ℝ) :
    v1Fun u = (1 / (2 * wronskianW 0)) * Real.exp (-u) * g2 u := by
  have hw_ne : wronskianW 0 ≠ 0 := wronskianW_zero_pos.ne'
  have he_ne : 1 + Real.exp (2 * u) ≠ 0 := by linarith [Real.exp_pos (2 * u)]
  have hcosh : Real.cosh u = (1 / 2) * Real.exp (-u) * (1 + Real.exp (2 * u)) := by
    rw [Real.cosh_eq, show 2 * u = u + u by ring, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero u]
    ring
  rw [v1Fun_apply, wronskianW_eq_div_cosh u, hcosh]
  field_simp [hw_ne, he_ne]

private lemma v2Fun_eq_neg_exp_neg_mul_g1 (u : ℝ) :
    v2Fun u = -(1 / (2 * wronskianW 0)) * Real.exp (-u) * g1 u := by
  have hw_ne : wronskianW 0 ≠ 0 := wronskianW_zero_pos.ne'
  have he_ne : 1 + Real.exp (2 * u) ≠ 0 := by linarith [Real.exp_pos (2 * u)]
  have hcosh : Real.cosh u = (1 / 2) * Real.exp (-u) * (1 + Real.exp (2 * u)) := by
    rw [Real.cosh_eq, show 2 * u = u + u by ring, Real.exp_add, Real.exp_neg]
    field_simp [Real.exp_ne_zero u]
    ring
  rw [v2Fun_apply, wronskianW_eq_div_cosh u, hcosh]
  field_simp [hw_ne, he_ne]

/-- Leading asymptotic `e^{(3 - √5) u / 2} v₁(u) → constAPlus / (2 𝒲(0))` (`0.55579...`) as
`u → ∞` (L631). -/
theorem tendsto_exp_mul_v1Fun_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp (((3 - Real.sqrt 5) / 2) * u) * v1Fun u) atTop
      (𝓝 (constAPlus / (2 * wronskianW 0))) := by
  have h := tendsto_exp_mul_g2_atTop.const_mul (1 / (2 * wronskianW 0))
  rw [show constAPlus / (2 * wronskianW 0) = (1 / (2 * wronskianW 0)) * constAPlus by ring]
  refine h.congr fun u ↦ ?_
  have hexp : Real.exp (-((Real.sqrt 5 - 1) / 2) * u) =
      Real.exp (((3 - Real.sqrt 5) / 2) * u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [v1Fun_eq_exp_neg_mul_g2 u, hexp]
  ring

/-- Leading asymptotic `e^{(3 - √5) u / 2} v₂(u) → -constAMinus / (2 𝒲(0))` (`1.23411...`) as
`u → ∞` (L631). -/
theorem tendsto_exp_mul_v2Fun_atTop :
    Tendsto (fun u : ℝ ↦ Real.exp (((3 - Real.sqrt 5) / 2) * u) * v2Fun u) atTop
      (𝓝 (-constAMinus / (2 * wronskianW 0))) := by
  have h := tendsto_exp_mul_g1_atTop.const_mul (-(1 / (2 * wronskianW 0)))
  rw [show -constAMinus / (2 * wronskianW 0) = -(1 / (2 * wronskianW 0)) * constAMinus by ring]
  refine h.congr fun u ↦ ?_
  have hexp : Real.exp (-((Real.sqrt 5 - 1) / 2) * u) =
      Real.exp (((3 - Real.sqrt 5) / 2) * u) * Real.exp (-u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [v2Fun_eq_neg_exp_neg_mul_g1 u, hexp]
  ring

/-! ### 3. Convergence of `w₁(R)`, `w₂(R)`, and `C₁(R)` as `R → ∞` (`\label{eqn: C1limit}`) -/

/-- Limiting variation integral `w₁(∞) := ∫_{0}^{∞} v₁(u) du` (`\label{eqn: C1limit}`, L644). -/
def w1Infty : ℝ :=
  ∫ u in Ioi (0 : ℝ), v1Fun u

/-- Definitional expansion of `w1Infty`. -/
theorem w1Infty_def : w1Infty = ∫ u in Ioi (0 : ℝ), v1Fun u := rfl

/-- Limiting variation integral `w₂(∞) := ∫_{0}^{∞} v₂(u) du` (`\label{eqn: C1limit}`, L644). -/
def w2Infty : ℝ :=
  ∫ u in Ioi (0 : ℝ), v2Fun u

/-- Definitional expansion of `w2Infty`. -/
theorem w2Infty_def : w2Infty = ∫ u in Ioi (0 : ℝ), v2Fun u := rfl

private lemma integrableOn_Ioi_of_tendsto_exp_mul {v : ℝ → ℝ} (hv_cont : Continuous v)
    {α L : ℝ} (hα : 0 < α) (hlim : Tendsto (fun u : ℝ ↦ Real.exp (α * u) * v u) atTop (𝓝 L)) :
    IntegrableOn v (Ioi (0 : ℝ)) := by
  have hev : ∀ᶠ u : ℝ in atTop, ‖Real.exp (α * u) * v u - L‖ < 1 :=
    (Metric.tendsto_nhds.mp hlim) 1 zero_lt_one
  rw [eventually_atTop] at hev
  obtain ⟨U₁, hU₁⟩ := hev
  set U₀ : ℝ := max 0 U₁
  have hU₀_nn : 0 ≤ U₀ := le_max_left 0 U₁
  set C : ℝ := ‖L‖ + 1
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ u : ℝ, U₀ ≤ u → ‖v u‖ ≤ C * Real.exp (-α * u) := by
    intro u hu
    have h1 := hU₁ u ((le_max_right 0 U₁).trans hu)
    have h2 : ‖Real.exp (α * u) * v u‖ ≤ C := by
      have htri := norm_sub_norm_le (Real.exp (α * u) * v u) L
      linarith
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    calc ‖v u‖ = Real.exp (-α * u) * (Real.exp (α * u) * ‖v u‖) := by
          rw [← mul_assoc, ← Real.exp_add, show -α * u + α * u = 0 by ring,
            Real.exp_zero, one_mul]
      _ ≤ Real.exp (-α * u) * C := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ = C * Real.exp (-α * u) := mul_comm _ _
  set I : ℝ := (∫ u in (0 : ℝ)..U₀, ‖v u‖) + (C / α) * Real.exp (-α * U₀)
  refine MeasureTheory.integrableOn_Ioi_of_intervalIntegral_norm_bounded (b := fun R : ℝ ↦ R) I 0
    (fun R ↦ hv_cont.integrableOn_Ioc) tendsto_id ?_
  filter_upwards [eventually_ge_atTop U₀] with R hR
  have hsplit : (∫ u in (0 : ℝ)..R, ‖v u‖) =
      (∫ u in (0 : ℝ)..U₀, ‖v u‖) + ∫ u in U₀..R, ‖v u‖ :=
    (integral_add_adjacent_intervals (hv_cont.norm.intervalIntegrable 0 U₀)
      (hv_cont.norm.intervalIntegrable U₀ R)).symm
  have htail_le : (∫ u in U₀..R, ‖v u‖) ≤ ∫ u in U₀..R, C * Real.exp (-α * u) := by
    refine integral_mono_on hR (hv_cont.norm.intervalIntegrable U₀ R)
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable U₀ R) fun u hu ↦ ?_
    exact hbound u hu.1
  have hprim : ∀ u ∈ uIcc U₀ R,
      HasDerivAt (fun s : ℝ ↦ -(C / α) * Real.exp (-α * s)) (C * Real.exp (-α * u)) u :=
    fun u _ ↦ by
      refine (((Real.hasDerivAt_exp (-α * u)).comp u
        ((hasDerivAt_id u).const_mul (-α))).const_mul (-(C / α))).congr_deriv ?_
      field_simp [hα.ne']
  have hexp_int : (∫ u in U₀..R, C * Real.exp (-α * u)) =
      (C / α) * Real.exp (-α * U₀) - (C / α) * Real.exp (-α * R) := by
    rw [integral_eq_sub_of_hasDerivAt hprim
      ((continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable U₀ R)]
    ring
  have hrem_nn : 0 ≤ (C / α) * Real.exp (-α * R) := by positivity
  dsimp only [I]
  linarith

private lemma three_sub_sqrt5_div_two_pos : 0 < (3 - Real.sqrt 5) / 2 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hnn5 : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have hhi5 : Real.sqrt 5 < 3 := by nlinarith
  linarith

/-- `v1Fun` is integrable on `(0, ∞)` (L633). -/
theorem integrableOn_v1Fun_Ioi : IntegrableOn v1Fun (Ioi (0 : ℝ)) := by
  have hcont : Continuous v1Fun := by
    rw [show v1Fun = fun u ↦ (1 / (2 * wronskianW 0)) * Real.exp (-u) * g2 u from
      funext v1Fun_eq_exp_neg_mul_g2]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
      contDiff_g2.continuous
  exact integrableOn_Ioi_of_tendsto_exp_mul hcont three_sub_sqrt5_div_two_pos
    tendsto_exp_mul_v1Fun_atTop

/-- `v2Fun` is integrable on `(0, ∞)` (L633). -/
theorem integrableOn_v2Fun_Ioi : IntegrableOn v2Fun (Ioi (0 : ℝ)) := by
  have hcont : Continuous v2Fun := by
    rw [show v2Fun = fun u ↦ -(1 / (2 * wronskianW 0)) * Real.exp (-u) * g1 u from
      funext v2Fun_eq_neg_exp_neg_mul_g1]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).mul
      contDiff_g1.continuous
  exact integrableOn_Ioi_of_tendsto_exp_mul hcont three_sub_sqrt5_div_two_pos
    tendsto_exp_mul_v2Fun_atTop

/-- Convergence `w₁(R) → w₁(∞)` as `R → ∞` (L633, L644). -/
theorem tendsto_w1Fun_atTop : Tendsto w1Fun atTop (𝓝 w1Infty) := by
  rw [show w1Fun = fun R ↦ ∫ u in (0 : ℝ)..R, v1Fun u from funext w1Fun_apply, w1Infty_def]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 integrableOn_v1Fun_Ioi tendsto_id

/-- Convergence `w₂(R) → w₂(∞)` as `R → ∞` (L633, L644). -/
theorem tendsto_w2Fun_atTop : Tendsto w2Fun atTop (𝓝 w2Infty) := by
  rw [show w2Fun = fun R ↦ ∫ u in (0 : ℝ)..R, v2Fun u from funext w2Fun_apply, w2Infty_def]
  exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 integrableOn_v2Fun_Ioi tendsto_id

/-- Limiting boundary constant `C₁(∞)` as `R → ∞` (`\label{eqn: C1limit}`, L648). -/
def constC1Infty : ℝ :=
  (-2 * constAMinus * FPlus 0 * w1Infty - constAPlus * (1 + 2 * FPlus 0 * w2Infty)) /
    (2 * constAMinus * FPlus 0 - 2 * FMinus 0 * constAPlus)

/-- Definitional expansion of `constC1Infty`. -/
theorem constC1Infty_def :
    constC1Infty =
      (-2 * constAMinus * FPlus 0 * w1Infty - constAPlus * (1 + 2 * FPlus 0 * w2Infty)) /
        (2 * constAMinus * FPlus 0 - 2 * FMinus 0 * constAPlus) := rfl

private lemma constC1Infty_denom_ne_zero :
    2 * constAMinus * FPlus 0 - 2 * FMinus 0 * constAPlus ≠ 0 := by
  have hg10 : g1 0 = FMinus 0 := by rw [g1_apply, mul_zero, Real.exp_zero, one_mul]
  have hg20 : g2 0 = FPlus 0 := by rw [g2_apply, mul_zero, Real.exp_zero, one_mul]
  have hg20_pos : 0 < FPlus 0 := by have h := g2_zero_pos; rwa [hg20] at h
  have hf1 : fFun 1 < 0 := fFun_R_neg zero_lt_one
  rw [fFun_apply, hg10, hg20] at hf1
  have h1_lt : g1 1 / g2 1 < FMinus 0 / FPlus 0 :=
    (div_lt_iff₀ (g2_pos_of_nonneg zero_le_one)).mpr (by linarith)
  have hlim_q : Tendsto (fun t : ℝ ↦ g1 t / g2 t) atTop (𝓝 (constAMinus / constAPlus)) := by
    have hdiv := tendsto_exp_mul_g1_atTop.div tendsto_exp_mul_g2_atTop constAPlus_pos.ne'
    refine hdiv.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he_ne : Real.exp (-((Real.sqrt 5 - 1) / 2) * t) ≠ 0 := Real.exp_ne_zero _
    simp only [Pi.div_apply]
    field_simp [he_ne]
  have hle_q : ∀ᶠ t : ℝ in atTop, g1 t / g2 t ≤ g1 1 / g2 1 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    rcases ht.eq_or_lt with rfl | hgt
    · exact le_rfl
    · have ht_pos : 0 < t := by linarith
      have hft := fFun_R_neg ht_pos
      rw [fFun_apply, hg10, hg20] at hft
      have hq : ∀ s ∈ Icc (1 : ℝ) t, HasDerivAt (fun r ↦ g1 r / g2 r)
          (-wronskianW s / g2 s ^ 2) s := fun s hs ↦ by
        have hs0 : 0 ≤ s := by linarith [hs.1]
        refine (((contDiff_g1.differentiable (by decide) s).hasDerivAt).div
          ((contDiff_g2.differentiable (by decide) s).hasDerivAt)
          (g2_pos_of_nonneg hs0).ne').congr_deriv ?_
        rw [wronskianW_eq_scalarWronskian s]; ring
      have hcont : ContinuousOn (fun r ↦ g1 r / g2 r) (Icc 1 t) :=
        contDiff_g1.continuous.continuousOn.div contDiff_g2.continuous.continuousOn
          fun s hs ↦ (g2_pos_of_nonneg (by linarith [hs.1])).ne'
      have hanti : StrictAntiOn (fun r ↦ g1 r / g2 r) (Icc 1 t) :=
        strictAntiOn_of_deriv_neg (convex_Icc 1 t) hcont fun s hs ↦ by
          rw [interior_Icc] at hs
          rw [(hq s ⟨hs.1.le, hs.2.le⟩).deriv]
          exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (wronskianW_pos s))
            (sq_pos_of_pos (g2_pos_of_nonneg (by linarith [hs.1])))
      exact (hanti ⟨le_rfl, hgt.le⟩ ⟨hgt.le, le_rfl⟩ hgt).le
  have hlim_le : constAMinus / constAPlus ≤ g1 1 / g2 1 :=
    le_of_tendsto hlim_q hle_q
  have hlt_ratio : constAMinus / constAPlus < FMinus 0 / FPlus 0 := lt_of_le_of_lt hlim_le h1_lt
  have hcross : constAMinus * FPlus 0 < FMinus 0 * constAPlus := by
    have hmul := (div_lt_div_iff₀ constAPlus_pos hg20_pos).mp hlt_ratio
    linarith
  linarith

/-- Convergence `C₁(R) → constC1Infty` (`0.674...`) as `R → ∞` (`\label{eqn: C1limit}`, L648). -/
theorem tendsto_C1Val_atTop : Tendsto C1Val atTop (𝓝 constC1Infty) := by
  have h2 : Tendsto (fun R : ℝ ↦ Real.exp ((1 - Real.sqrt 5) * R) *
      (Real.exp (Real.sqrt 5 * R) * FPlus R)) atTop (𝓝 constAPlus) := by
    refine tendsto_exp_mul_FPlus_atTop.congr fun R ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hnum : Tendsto (fun R : ℝ ↦
      -2 * (Real.exp ((1 - Real.sqrt 5) * R) * FMinus R) * FPlus 0 * w1Fun R -
        (Real.exp ((1 - Real.sqrt 5) * R) * (Real.exp (Real.sqrt 5 * R) * FPlus R)) *
          (1 + 2 * FPlus 0 * w2Fun R)) atTop
      (𝓝 (-2 * constAMinus * FPlus 0 * w1Infty - constAPlus * (1 + 2 * FPlus 0 * w2Infty))) :=
    (((tendsto_exp_mul_FMinus_atTop.const_mul (-2)).mul_const (FPlus 0)).mul
      tendsto_w1Fun_atTop).sub
      (h2.mul (tendsto_const_nhds.add ((tendsto_w2Fun_atTop.const_mul (2 * FPlus 0)))))
  have hden : Tendsto (fun R : ℝ ↦
      2 * (Real.exp ((1 - Real.sqrt 5) * R) * FMinus R) * FPlus 0 -
        2 * FMinus 0 * (Real.exp ((1 - Real.sqrt 5) * R) * (Real.exp (Real.sqrt 5 * R) * FPlus R)))
      atTop (𝓝 (2 * constAMinus * FPlus 0 - 2 * FMinus 0 * constAPlus)) :=
    ((tendsto_exp_mul_FMinus_atTop.const_mul 2).mul_const (FPlus 0)).sub
      (h2.const_mul (2 * FMinus 0))
  have hdiv := hnum.div hden constC1Infty_denom_ne_zero
  rw [← constC1Infty_def] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  have he_ne : Real.exp ((1 - Real.sqrt 5) * R) ≠ 0 := Real.exp_ne_zero _
  have hD_ne : 2 * FMinus R * FPlus 0 - 2 * Real.exp (Real.sqrt 5 * R) * FMinus 0 * FPlus R ≠ 0 :=
    C1Val_denom_ne_zero hR
  simp only [Pi.div_apply]
  rw [C1Val_def]
  field_simp [he_ne, hD_ne]

/-! ### 4. Maximum-Principle Exponential Barrier and Proposition 1 (`\label{appSige}`) -/

private lemma barrier_exp_neg_half_strict_super {t : ℝ} (ht : 0 ≤ t) :
    let B : ℝ → ℝ := fun s ↦ Real.exp (-s / 2)
    deriv (deriv B) t + Real.tanh t * deriv B t - B t + (1 + Real.exp (2 * t))⁻¹ < 0 := by
  intro B
  have hB1 : ∀ s : ℝ, HasDerivAt B ((-1 / 2) * Real.exp (-s / 2)) s := fun s ↦ by
    dsimp only [B]
    refine ((Real.hasDerivAt_exp (-s / 2)).comp s
      ((hasDerivAt_id s).neg.div_const 2)).congr_deriv ?_
    ring
  have hB1_eq : deriv B = fun s : ℝ ↦ (-1 / 2) * Real.exp (-s / 2) :=
    funext fun s ↦ (hB1 s).deriv
  have hB2 : HasDerivAt (deriv B) ((1 / 4) * Real.exp (-t / 2)) t := by
    rw [hB1_eq]
    refine (((Real.hasDerivAt_exp (-t / 2)).comp t
      ((hasDerivAt_id t).neg.div_const 2)).const_mul (-1 / 2)).congr_deriv ?_
    ring
  rw [hB2.deriv, hB1_eq]
  dsimp only [B]
  have htanh_nn : 0 ≤ Real.tanh t := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
    exact div_nonneg (by linarith [Real.exp_le_exp.mpr (by linarith : -t ≤ t)])
      (Real.cosh_pos t).le
  have htanh_term : Real.tanh t * ((-1 / 2) * Real.exp (-t / 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos htanh_nn
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.exp_pos _).le)
  set s : ℝ := Real.exp (t / 2)
  have hs_ge1 : 1 ≤ s := Real.one_le_exp (by linarith)
  have hs_pos : 0 < s := Real.exp_pos _
  have hexp2t : Real.exp (2 * t) = s ^ 4 := by
    dsimp only [s]
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hexp_neg : Real.exp (-t / 2) = s⁻¹ := by
    dsimp only [s]
    rw [← Real.exp_neg]
    congr 1
    ring
  have hpoly : 4 * s < 3 * (1 + s ^ 4) := by
    nlinarith [sq_nonneg (s ^ 2 - 1), sq_nonneg (s - 1)]
  have hinv_lt : (1 + Real.exp (2 * t))⁻¹ < (3 / 4) * Real.exp (-t / 2) := by
    rw [hexp2t, hexp_neg]
    rw [inv_lt_comm₀ (by positivity) (by positivity)]
    have hinv_eq : ((3 / 4 : ℝ) * s⁻¹)⁻¹ = (4 / 3) * s := by
      field_simp [hs_pos.ne']
    rw [hinv_eq]
    linarith
  linarith

/-- **Maximum-principle exponential barrier**: for every `R > 0` and every `t ∈ [0, R]`,
`0 ≤ S_R(t) ≤ e^{-t/2}` (`\label{eqn: mainODEbdry}`, L433–438). -/
theorem SOpt_nonneg_and_le_exp_neg_half {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) R) :
    0 ≤ SOpt R t ∧ SOpt R t ≤ Real.exp (-t / 2) := by
  have hcont_S : ContinuousOn (SOpt R) (Icc 0 R) := (contDiffOn_SOpt_Icc hR).continuousOn
  constructor
  · obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨(0 : ℝ), left_mem_Icc.mpr hR.le⟩ hcont_S
    suffices h0 : 0 ≤ SOpt R t₀ from le_trans h0 (ht₀_min ht)
    rcases ht₀_mem.1.eq_or_lt with hleft | hgt0
    · rw [← hleft, SOpt_zero hR]; norm_num
    · rcases ht₀_mem.2.eq_or_lt with hright | hltR
      · rw [hright, SOpt_right hR]
      · have hloc : IsLocalMin (SOpt R) t₀ := ht₀_min.isLocalMin (Icc_mem_nhds hgt0 hltR)
        have hd1 : deriv (SOpt R) t₀ = 0 := hloc.deriv_eq_zero
        have hd2 : 0 ≤ deriv (deriv (SOpt R)) t₀ :=
          TauCeti.deriv_deriv_nonneg_of_isLocalMin
            (hcont_S.continuousAt (Icc_mem_nhds hgt0 hltR)) hloc
        have hode := SOpt_ode hR ht₀_mem
        rw [hd1, mul_zero, add_zero] at hode
        have hforce : 0 < (1 + Real.exp (2 * t₀))⁻¹ := by positivity
        linarith
  · let B : ℝ → ℝ := fun s ↦ Real.exp (-s / 2)
    let D : ℝ → ℝ := fun s ↦ SOpt R s - B s
    have hcont_B : Continuous B := Real.continuous_exp.comp (continuous_neg.div_const 2)
    have hcont_D : ContinuousOn D (Icc 0 R) := hcont_S.sub hcont_B.continuousOn
    obtain ⟨t₀, ht₀_mem, ht₀_max⟩ :=
      isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr hR.le⟩ hcont_D
    suffices hneg : D t₀ ≤ 0 by
      have hle : D t ≤ D t₀ := ht₀_max ht
      dsimp only [D, B] at hle hneg
      linarith
    rcases ht₀_mem.1.eq_or_lt with hleft | hgt0
    · dsimp only [D, B]
      rw [← hleft, SOpt_zero hR, neg_zero, zero_div, Real.exp_zero]
      norm_num
    · rcases ht₀_mem.2.eq_or_lt with hright | hltR
      · dsimp only [D, B]
        rw [hright, SOpt_right hR]
        linarith [Real.exp_pos (-R / 2)]
      · have hloc : IsLocalMax D t₀ := ht₀_max.isLocalMax (Icc_mem_nhds hgt0 hltR)
        have hd1_D : deriv D t₀ = 0 := hloc.deriv_eq_zero
        have hd2_D : deriv (deriv D) t₀ ≤ 0 :=
          TauCeti.deriv_deriv_nonpos_of_isLocalMax
            (hcont_D.continuousAt (Icc_mem_nhds hgt0 hltR)) hloc
        have hB_cd : ContDiff ℝ ⊤ B :=
          Real.contDiff_exp.comp (contDiff_id.neg.div_const 2)
        have hdiff_S1 : ∀ s ∈ Ioo (0 : ℝ) R, HasDerivAt (SOpt R) (deriv (SOpt R) s) s := fun s hs ↦
          ((contDiffOn_SOpt_Icc hR).differentiableOn (by decide) |>.differentiableAt
            (Icc_mem_nhds hs.1 hs.2)).hasDerivAt
        have hdiff_D1 : ∀ s ∈ Ioo (0 : ℝ) R, HasDerivAt D (deriv (SOpt R) s - deriv B s) s :=
          fun s hs ↦ (hdiff_S1 s hs).sub ((hB_cd.differentiable (by decide) s).hasDerivAt)
        have hd1_eq : deriv (SOpt R) t₀ = deriv B t₀ := by
          have h1 := (hdiff_D1 t₀ ⟨hgt0, hltR⟩).deriv
          linarith
        have hdiff_S2 : HasDerivAt (deriv (SOpt R)) (deriv (deriv (SOpt R)) t₀) t₀ := by
          have hv1_cd : ContDiff ℝ ⊤ v1Fun := by
            rw [show v1Fun = fun u ↦ (1 / (2 * wronskianW 0)) * Real.exp (-u) * g2 u from
              funext v1Fun_eq_exp_neg_mul_g2]
            exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul contDiff_g2
          have hv2_cd : ContDiff ℝ ⊤ v2Fun := by
            rw [show v2Fun = fun u ↦ -(1 / (2 * wronskianW 0)) * Real.exp (-u) * g1 u from
              funext v2Fun_eq_neg_exp_neg_mul_g1]
            exact (contDiff_const.mul (Real.contDiff_exp.comp contDiff_neg)).mul contDiff_g1
          have hw1_hd : ∀ s : ℝ, HasDerivAt w1Fun (v1Fun s) s := fun s ↦ by
            rw [show w1Fun = fun r ↦ ∫ u in (0 : ℝ)..r, v1Fun u from funext w1Fun_apply]
            have hc := hv1_cd.continuous
            exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
              (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
          have hw2_hd : ∀ s : ℝ, HasDerivAt w2Fun (v2Fun s) s := fun s ↦ by
            rw [show w2Fun = fun r ↦ ∫ u in (0 : ℝ)..r, v2Fun u from funext w2Fun_apply]
            have hc := hv2_cd.continuous
            exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 s)
              (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
          let SPlus' : ℝ → ℝ := fun s ↦
            C1Val R * fFun s + g0Fun s + g1 s * w1Fun s + g2 s * w2Fun s
          have hSP'_hd : ∀ s : ℝ, HasDerivAt SPlus'
              (C1Val R * deriv fFun s + deriv g0Fun s +
                (deriv g1 s * w1Fun s + g1 s * v1Fun s) +
                (deriv g2 s * w2Fun s + g2 s * v2Fun s)) s := by
            intro s
            have h1 :=
              (((contDiff_fFun.differentiable (by decide) s).hasDerivAt.const_mul (C1Val R)).add
                (contDiff_g0Fun.differentiable (by decide) s).hasDerivAt).add
                (((contDiff_g1.differentiable (by decide) s).hasDerivAt.mul (hw1_hd s)).add
                  ((contDiff_g2.differentiable (by decide) s).hasDerivAt.mul (hw2_hd s)))
            have hfn : ((fun y ↦ C1Val R * fFun y) + g0Fun + (g1 * w1Fun + g2 * w2Fun)) =
                SPlus' := by
              ext r; dsimp only [SPlus', Pi.add_apply, Pi.mul_apply]; ring
            rw [hfn] at h1
            exact h1.congr_deriv (by ring)
          have hev_S : SOpt R =ᶠ[𝓝 t₀] SPlus' := by
            filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt0, hltR⟩] with s hs
            exact SOpt_of_nonneg hs.1.le
          have hd_f : Differentiable ℝ (deriv fFun) :=
            ((contDiff_fFun.of_le le_top : ContDiff ℝ (1 + 1) fFun).deriv').differentiable
              (by decide)
          have hd_g0 : Differentiable ℝ (deriv g0Fun) :=
            ((contDiff_g0Fun.of_le le_top : ContDiff ℝ (1 + 1) g0Fun).deriv').differentiable
              (by decide)
          have hd_g1 : Differentiable ℝ (deriv g1) :=
            ((contDiff_g1.of_le le_top : ContDiff ℝ (1 + 1) g1).deriv').differentiable
              (by decide)
          have hd_g2 : Differentiable ℝ (deriv g2) :=
            ((contDiff_g2.of_le le_top : ContDiff ℝ (1 + 1) g2).deriv').differentiable
              (by decide)
          have hdiff_SP'1 : Differentiable ℝ (deriv SPlus') := by
            have h1 := ((hd_f.const_mul (C1Val R)).add hd_g0).add
              (((hd_g1.mul fun s ↦ (hw1_hd s).differentiableAt).add
                  ((contDiff_g1.differentiable (by decide)).mul
                    (hv1_cd.differentiable (by decide)))).add
                ((hd_g2.mul fun s ↦ (hw2_hd s).differentiableAt).add
                  ((contDiff_g2.differentiable (by decide)).mul
                    (hv2_cd.differentiable (by decide)))))
            have hfn : ((fun y ↦ C1Val R * deriv fFun y) + deriv g0Fun +
                (deriv g1 * w1Fun + g1 * v1Fun + (deriv g2 * w2Fun + g2 * v2Fun))) =
                deriv SPlus' := by
              ext s
              rw [(hSP'_hd s).deriv]
              dsimp only [Pi.add_apply, Pi.mul_apply]
              ring
            rwa [hfn] at h1
          have hd2_SP' : HasDerivAt (deriv SPlus') (deriv (deriv SPlus') t₀) t₀ :=
            (hdiff_SP'1 t₀).hasDerivAt
          have hd2_S := hd2_SP'.congr_of_eventuallyEq hev_S.deriv
          rwa [hd2_S.deriv]
        have hdiff_B2 : HasDerivAt (deriv B) (deriv (deriv B) t₀) t₀ := by
          have hcd1 : ContDiff ℝ (1 + 1) B := hB_cd.of_le le_top
          exact (hcd1.deriv'.differentiable (by decide) t₀).hasDerivAt
        have hev_D1 : deriv D =ᶠ[𝓝 t₀] fun s ↦ deriv (SOpt R) s - deriv B s := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hgt0, hltR⟩] with s hs
          exact (hdiff_D1 s hs).deriv
        have hd2_D_eq : deriv (deriv D) t₀ = deriv (deriv (SOpt R)) t₀ - deriv (deriv B) t₀ := by
          rw [hev_D1.deriv_eq]
          exact (hdiff_S2.sub hdiff_B2).deriv
        have hode_S := SOpt_ode hR ht₀_mem
        rw [hd1_eq] at hode_S
        have hode_B : deriv (deriv B) t₀ + Real.tanh t₀ * deriv B t₀ - B t₀ +
            (1 + Real.exp (2 * t₀))⁻¹ < 0 :=
          barrier_exp_neg_half_strict_super ht₀_mem.1
        change SOpt R t₀ - B t₀ ≤ 0
        linarith

/-- Pointwise convergence `Q_R(y) → Q_∞(y)` as `R → ∞` for every `y ∈ [0, 1]` (L688–698). -/
theorem tendsto_QOpt_atTop {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun R : ℝ ↦ QOpt R y) atTop (𝓝 (QInfty y)) := by
  rcases lt_trichotomy y (1 / 2) with hlt | rfl | hgt
  · rw [QInfty_of_lt_half hlt]
    have hsymm : Tendsto (fun R : ℝ ↦ QOpt R (1 - y)) atTop (𝓝 (QInfty (1 - y))) := by
      have h1y_mem : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hy.2], by linarith [hy.1]⟩
      have h1y_gt : 1 / 2 < 1 - y := by linarith
      rw [QInfty_of_half_lt h1y_gt]
      set c : ℝ := 2 * (1 - y - 1 / 2)
      have hc_pos : 0 < c := by dsimp only [c]; linarith
      have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith [hy.1]
      have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-(c / 2) * R)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have ht_mem : 2 * R * (1 - y - 1 / 2) ∈ Icc (0 : ℝ) R := by
          have heq : 2 * R * (1 - y - 1 / 2) = c * R := by dsimp only [c]; ring
          rw [heq]
          exact ⟨by nlinarith, by nlinarith⟩
        rw [QOpt_apply]
        exact (SOpt_nonneg_and_le_exp_neg_half hR ht_mem).1
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have ht_mem : 2 * R * (1 - y - 1 / 2) ∈ Icc (0 : ℝ) R := by
          have heq : 2 * R * (1 - y - 1 / 2) = c * R := by dsimp only [c]; ring
          rw [heq]
          exact ⟨by nlinarith, by nlinarith⟩
        rw [QOpt_apply]
        have hle := (SOpt_nonneg_and_le_exp_neg_half hR ht_mem).2
        refine hle.trans_eq ?_
        congr 1
        dsimp only [c]
        ring
    rw [QInfty_of_half_lt (by linarith : 1 / 2 < 1 - y)] at hsymm
    rw [show (1 : ℝ) = 1 - 0 by norm_num]
    refine (tendsto_const_nhds (x := (1 : ℝ)).sub hsymm).congr fun R ↦ ?_
    rw [QOpt_apply, QOpt_apply,
      show 2 * R * (1 - y - 1 / 2) = -(2 * R * (y - 1 / 2)) by ring]
    linarith [SOpt_add_neg R (2 * R * (y - 1 / 2))]
  · rw [QInfty_half]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [QOpt_apply, show 2 * R * ((1 / 2 : ℝ) - 1 / 2) = 0 by ring, SOpt_zero hR]
  · rw [QInfty_of_half_lt hgt]
    set c : ℝ := 2 * (y - 1 / 2)
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hc_le1 : c ≤ 1 := by dsimp only [c]; linarith [hy.2]
    have hexp_lim : Tendsto (fun R : ℝ ↦ Real.exp (-(c / 2) * R)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have ht_mem : 2 * R * (y - 1 / 2) ∈ Icc (0 : ℝ) R := by
        have heq : 2 * R * (y - 1 / 2) = c * R := by dsimp only [c]; ring
        rw [heq]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [QOpt_apply]
      exact (SOpt_nonneg_and_le_exp_neg_half hR ht_mem).1
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      have ht_mem : 2 * R * (y - 1 / 2) ∈ Icc (0 : ℝ) R := by
        have heq : 2 * R * (y - 1 / 2) = c * R := by dsimp only [c]; ring
        rw [heq]
        exact ⟨by nlinarith, by nlinarith⟩
      rw [QOpt_apply]
      have hle := (SOpt_nonneg_and_le_exp_neg_half hR ht_mem).2
      refine hle.trans_eq ?_
      congr 1
      dsimp only [c]
      ring

/-- **Proposition 1 (`\label{appSige}`, L228–230, L685–699)**: for every `y ∈ [0, 1]`,
`Q_θ(y) → Q_∞(y)` as `θ → 0⁺`. -/
theorem prop_appSige {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun θ : ℝ ↦ QTheta θ y) (𝓝[>] (0 : ℝ)) (𝓝 (QInfty y)) := by
  have hR_lim : Tendsto RFromTheta (𝓝[>] (0 : ℝ)) atTop := by
    rw [show RFromTheta = fun θ : ℝ ↦ θ⁻¹ * Real.sqrt (3 / 5) by rfl]
    exact tendsto_inv_nhdsGT_zero.atTop_mul_const (by positivity)
  refine (tendsto_QOpt_atTop hy).comp hR_lim |>.congr fun θ ↦ ?_
  rw [Function.comp_apply, QTheta_apply]

/-! ### 5. Limiting Profile `S_∞(t) = lim_{R → ∞} S_R(t)` and Exponential Cancellation -/

/-- Limiting optimal profile `S_∞(t) := lim_{R → ∞} S_R(t)` obtained by replacing `C₁(R)` in
`SOpt R t` with `constC1Infty` (L582, L651, L665). -/
def SInfty (t : ℝ) : ℝ :=
  if 0 ≤ t then
    constC1Infty * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t
  else
    1 - (constC1Infty * fFun (-t) + g0Fun (-t) + g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t))

/-- Definitional expansion of `SInfty`. -/
theorem SInfty_def :
    SInfty = fun t : ℝ ↦
      if 0 ≤ t then
        constC1Infty * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t
      else
        1 - (constC1Infty * fFun (-t) + g0Fun (-t) + g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t)) :=
  rfl

/-- Formula for `SInfty t` when `0 ≤ t`. -/
theorem SInfty_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    SInfty t = constC1Infty * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t := by
  simp [SInfty, ht]

/-- Reflection formula `SInfty t = 1 - SInfty (-t)` when `t < 0`. -/
theorem SInfty_of_neg {t : ℝ} (ht : t < 0) :
    SInfty t = 1 - SInfty (-t) := by
  have hnt : 0 ≤ -t := by linarith
  simp [SInfty, not_le.mpr ht, hnt]

/-- Reflection identity `S_∞(t) + S_∞(-t) = 1` for all `t : ℝ`. -/
theorem SInfty_add_neg (t : ℝ) : SInfty t + SInfty (-t) = 1 := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · rw [SInfty_of_neg hlt]
    ring
  · have hg2 : g2 0 ≠ 0 := g2_zero_pos.ne'
    rw [neg_zero, SInfty_of_nonneg le_rfl, fFun_apply, g0Fun_apply, w1Fun_apply, w2Fun_apply]
    simp only [integral_same, mul_zero, add_zero]
    field_simp [hg2]
    ring
  · have hnt : -t < 0 := by linarith
    rw [SInfty_of_neg hnt, neg_neg]
    ring

/-- Center value `S_∞(0) = 1 / 2`. -/
theorem SInfty_zero : SInfty 0 = 1 / 2 := by
  have h := SInfty_add_neg 0
  rw [neg_zero] at h
  linarith

/-- Pointwise convergence `S_R(t) → S_∞(t)` as `R → ∞` for every `t : ℝ` (L582, L651, L665). -/
theorem tendsto_SOpt_atTop (t : ℝ) :
    Tendsto (fun R : ℝ ↦ SOpt R t) atTop (𝓝 (SInfty t)) := by
  by_cases ht : 0 ≤ t
  · rw [SInfty_of_nonneg ht]
    have hlim : Tendsto (fun R : ℝ ↦
        C1Val R * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t) atTop
        (𝓝 (constC1Infty * fFun t + g0Fun t + g1 t * w1Fun t + g2 t * w2Fun t)) :=
      (((tendsto_C1Val_atTop.mul_const (fFun t)).add tendsto_const_nhds).add
        tendsto_const_nhds).add tendsto_const_nhds
    refine hlim.congr fun R ↦ ?_
    exact (SOpt_of_nonneg ht).symm
  · have hlt : t < 0 := lt_of_not_ge ht
    have hnt : 0 ≤ -t := by linarith
    rw [SInfty_of_neg hlt, SInfty_of_nonneg hnt]
    have hlim : Tendsto (fun R : ℝ ↦
        1 - (C1Val R * fFun (-t) + g0Fun (-t) + g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t))) atTop
        (𝓝 (1 - (constC1Infty * fFun (-t) + g0Fun (-t) +
          g1 (-t) * w1Fun (-t) + g2 (-t) * w2Fun (-t)))) :=
      tendsto_const_nhds.sub
        ((((tendsto_C1Val_atTop.mul_const (fFun (-t))).add tendsto_const_nhds).add
          tendsto_const_nhds).add tendsto_const_nhds)
    refine hlim.congr fun R ↦ ?_
    rw [SOpt_of_neg hlt, SOpt_of_nonneg hnt]

/-- Exponential decay barrier for the limiting profile: for every `t ≥ 0`,
`0 ≤ S_∞(t) ≤ e^{-t/2}` (improving the remark at L651). -/
theorem SInfty_nonneg_and_le_exp_neg_half {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ SInfty t ∧ SInfty t ≤ Real.exp (-t / 2) := by
  have hlim := tendsto_SOpt_atTop t
  have hge0 : ∀ᶠ R : ℝ in atTop, 0 ≤ SOpt R t := by
    filter_upwards [eventually_gt_atTop (max t 0)] with R hR
    have hRpos : 0 < R := lt_of_le_of_lt (le_max_right t 0) hR
    have htR : t ≤ R := (le_max_left t 0).trans hR.le
    exact (SOpt_nonneg_and_le_exp_neg_half hRpos ⟨ht, htR⟩).1
  have hleExp : ∀ᶠ R : ℝ in atTop, SOpt R t ≤ Real.exp (-t / 2) := by
    filter_upwards [eventually_gt_atTop (max t 0)] with R hR
    have hRpos : 0 < R := lt_of_le_of_lt (le_max_right t 0) hR
    have htR : t ≤ R := (le_max_left t 0).trans hR.le
    exact (SOpt_nonneg_and_le_exp_neg_half hRpos ⟨ht, htR⟩).2
  exact ⟨ge_of_tendsto hlim hge0, le_of_tendsto hlim hleExp⟩

/-- Exponential decay `S_∞(t) → 0` as `t → ∞`. -/
theorem tendsto_SInfty_atTop : Tendsto SInfty atTop (𝓝 0) := by
  have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-t / 2)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-1 / 2 : ℝ) < 0))
    refine h.congr fun t ↦ ?_
    dsimp only [Function.comp_apply, id_eq]
    congr 1
    ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (SInfty_nonneg_and_le_exp_neg_half ht).1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (SInfty_nonneg_and_le_exp_neg_half ht).2

/-- **Exact exponential cancellation** in `S_∞(t)` (L651): the coefficient of the
`e^{(√5 - 1) t / 2}` asymptotic mode in `S_∞(t)` vanishes identically. -/
theorem SInfty_exponential_cancellation :
    constC1Infty * (constAMinus - (g1 0 / g2 0) * constAPlus) +
      (1 / 2) * (constAPlus / g2 0) + constAMinus * w1Infty + constAPlus * w2Infty = 0 := by
  have hsq5_gt1 : 1 < Real.sqrt 5 := by
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hnn : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
    nlinarith
  have hexp_mul_zero :
      Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * SInfty t) atTop (𝓝 0) := by
    have hneg : -((Real.sqrt 5 - 1) / 2) < 0 := by linarith
    have hexp_lim : Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hneg)
    have hmul : Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * SInfty t)
        atTop (𝓝 (0 * 0)) := hexp_lim.mul tendsto_SInfty_atTop
    simpa only [mul_zero] using hmul
  have hexp_mul_rhs :
      Tendsto (fun t : ℝ ↦ Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * SInfty t) atTop
        (𝓝 (constC1Infty * (constAMinus - (g1 0 / g2 0) * constAPlus) +
          (1 / 2) * (constAPlus / g2 0) + constAMinus * w1Infty + constAPlus * w2Infty)) := by
    have hcomb :
        Tendsto (fun t : ℝ ↦
          constC1Infty * (Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * fFun t) +
            Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g0Fun t +
            (Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g1 t) * w1Fun t +
            (Real.exp (-((Real.sqrt 5 - 1) / 2) * t) * g2 t) * w2Fun t) atTop
          (𝓝 (constC1Infty * (constAMinus - (g1 0 / g2 0) * constAPlus) +
            (1 / 2) * (constAPlus / g2 0) + constAMinus * w1Infty + constAPlus * w2Infty)) :=
      (((tendsto_exp_mul_fFun_atTop.const_mul constC1Infty).add tendsto_exp_mul_g0Fun_atTop).add
        (tendsto_exp_mul_g1_atTop.mul tendsto_w1Fun_atTop)).add
        (tendsto_exp_mul_g2_atTop.mul tendsto_w2Fun_atTop)
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [SInfty_of_nonneg ht]
    ring
  exact tendsto_nhds_unique hexp_mul_rhs hexp_mul_zero

end Papers.arxiv_2508_11108

end

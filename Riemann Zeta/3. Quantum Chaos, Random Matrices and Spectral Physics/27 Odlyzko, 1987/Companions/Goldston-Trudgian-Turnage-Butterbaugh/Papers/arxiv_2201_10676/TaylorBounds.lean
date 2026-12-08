module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel A. Goldston, Timothy S. Trudgian,
   Caroline L. Turnage-Butterbaugh, "On the Montgomery–Odlyzko method regarding gaps between
   zeros of the zeta-function", arXiv:2201.10676, https://arxiv.org/abs/2201.10676, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127548. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SineIntegral

import PaperLib.Analysis.SpecialFunctions.Sinc
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Alternating Taylor Polynomials and Rigorous Bounds (`arXiv:2201.10676`)

This module defines the Taylor polynomial partial sums for `Real.cos`, `Real.sin`, `Real.sinc`,
and `Real.sineIntegral`, establishes their termwise derivative identities, and proves the
classical alternating Taylor inequalities on `[0, ∞)` used to certify explicit bounds in
`arXiv:2201.10676`.

## Main declarations

* `Papers.«arxiv-2201.10676».cosTaylor`,
  `Papers.«arxiv-2201.10676».sinTaylor`,
  `Papers.«arxiv-2201.10676».sincTaylor`,
  `Papers.«arxiv-2201.10676».sineIntegralTaylor`:
  Taylor polynomial partial sums for `Real.cos`, `Real.sin`, `Real.sinc`, and `Real.sineIntegral`.
* `Papers.«arxiv-2201.10676».trigTaylor_bounds`,
  `Papers.«arxiv-2201.10676».sinTaylor_le_sin_of_even`,
  `Papers.«arxiv-2201.10676».sin_le_sinTaylor_of_odd`,
  `Papers.«arxiv-2201.10676».sineIntegralTaylor_le_sineIntegral`,
  `Papers.«arxiv-2201.10676».sineIntegral_le_sineIntegralTaylor`:
  rigorous even-lower / odd-upper Taylor inequalities on `[0, ∞)`.

## Source correspondence

* Infrastructure supporting the numerical certifications in
  `main.tex` (lines 100–106 and 172–173).

## Formalization notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2201_10676

/-- Taylor polynomial partial sum for `Real.cos` (degree at most `2 * n - 2` for `n ≥ 1`, `0` for
`n = 0`): $\sum_{k=0}^{n-1} (-1)^k x^{2k} / (2k)!$. -/
noncomputable def cosTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Defining equation for `cosTaylor`. -/
lemma cosTaylor_def (n : ℕ) (x : ℝ) :
    cosTaylor n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) :=
  rfl

/-- Taylor polynomial partial sum for `Real.sin` (degree at most `2 * n - 1` for `n ≥ 1`, `0` for
`n = 0`): $\sum_{k=0}^{n-1} (-1)^k x^{2k+1} / (2k+1)!$. -/
noncomputable def sinTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ)

/-- Defining equation for `sinTaylor`. -/
lemma sinTaylor_def (n : ℕ) (x : ℝ) :
    sinTaylor n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ) :=
  rfl

/-- Taylor polynomial partial sum for `Real.sinc` (degree at most `2 * n - 2` for `n ≥ 1`, `0`
for `n = 0`): $\sum_{k=0}^{n-1} (-1)^k x^{2k} / (2k+1)!$. -/
noncomputable def sincTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ)

/-- Defining equation for `sincTaylor`. -/
lemma sincTaylor_def (n : ℕ) (x : ℝ) :
    sincTaylor n x =
      ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * x ^ (2 * k) / (Nat.factorial (2 * k + 1) : ℝ) :=
  rfl

/-- Taylor polynomial partial sum for `Real.sineIntegral` (degree at most `2 * n - 1` for `n ≥ 1`,
`0` for `n = 0`): $\sum_{k=0}^{n-1} (-1)^k x^{2k+1} / ((2k+1) \cdot (2k+1)!)$. -/
noncomputable def sineIntegralTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
      (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ))

/-- Defining equation for `sineIntegralTaylor`. -/
lemma sineIntegralTaylor_def (n : ℕ) (x : ℝ) :
    sineIntegralTaylor n x =
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) /
          (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)) :=
  rfl

@[simp, grind =]
lemma cosTaylor_zero (x : ℝ) : cosTaylor 0 x = 0 := by simp [cosTaylor_def]

@[simp, grind =]
lemma cosTaylor_eval_zero {n : ℕ} (hn : 1 ≤ n) : cosTaylor n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [cosTaylor_def, Finset.sum_range_succ']
  simp

@[simp, grind =]
lemma sinTaylor_zero_arg (n : ℕ) : sinTaylor n 0 = 0 := by
  simp [sinTaylor_def]

@[simp, grind =]
lemma sincTaylor_eval_zero {n : ℕ} (hn : 1 ≤ n) : sincTaylor n 0 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sincTaylor_def, Finset.sum_range_succ']
  simp

@[simp, grind =]
lemma sineIntegralTaylor_eval_zero (n : ℕ) : sineIntegralTaylor n 0 = 0 := by
  simp [sineIntegralTaylor_def]

/-- Identity `x * sincTaylor n x = sinTaylor n x`. -/
lemma mul_sincTaylor_eq_sinTaylor (n : ℕ) (x : ℝ) : x * sincTaylor n x = sinTaylor n x := by
  rw [sincTaylor_def, sinTaylor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ']
  ring

private lemma hasDerivAt_sinTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sinTaylor n) (cosTaylor n x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * y ^ (2 * k + 1) / (Nat.factorial (2 * k + 1) : ℝ))
      (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) /
          (Nat.factorial (2 * k + 1) : ℝ)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_pow (2 * k + 1) x).const_mul _).div_const _).congr_deriv (by
      simp only [Nat.add_one_sub_one])
  refine h.congr_deriv ?_
  rw [cosTaylor_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfac : (Nat.factorial (2 * k + 1) : ℝ) =
      ((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k) : ℝ) := by
    exact_mod_cast Nat.factorial_succ (2 * k)
  have hpos : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hpos]

private lemma hasDerivAt_cosTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (cosTaylor (n + 1)) (-sinTaylor n x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ k * y ^ (2 * k) / (Nat.factorial (2 * k) : ℝ))
      (∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k * (((2 * k : ℕ) : ℝ) * x ^ (2 * k - 1)) /
          (Nat.factorial (2 * k) : ℝ)) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_pow (2 * k) x).const_mul _).div_const _).congr_deriv (by ring)
  refine h.congr_deriv ?_
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
  rw [sinTaylor_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_mul : 2 * (k + 1) = 2 * k + 1 + 1 := by ring
  have hfac : (Nat.factorial (2 * (k + 1)) : ℝ) =
      ((2 * (k + 1) : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ) := by
    rw [hk_mul]
    exact_mod_cast Nat.factorial_succ (2 * k + 1)
  have hpos : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := by positivity
  rw [hfac, hk_mul, Nat.add_sub_cancel, pow_succ]
  field_simp [hpos]

private lemma hasDerivAt_sineIntegralTaylor (n : ℕ) (x : ℝ) :
    HasDerivAt (sineIntegralTaylor n) (sincTaylor n x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * y ^ (2 * k + 1) /
        (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ)))
      (∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * x ^ (2 * k)) /
          (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial (2 * k + 1) : ℝ))) x := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (((hasDerivAt_pow (2 * k + 1) x).const_mul _).div_const _).congr_deriv (by
      simp only [Nat.add_one_sub_one])
  refine h.congr_deriv ?_
  rw [sincTaylor_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hpos : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hpos]

private lemma le_of_zero_le_deriv_le {f g f' g' : ℝ → ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (f' t) t) (hg : ∀ t : ℝ, HasDerivAt g (g' t) t)
    (h0 : g 0 ≤ f 0) (hderiv : ∀ ⦃t : ℝ⦄, 0 < t → g' t ≤ f' t) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x → g x ≤ f x := by
  intro x hx
  have hm : MonotoneOn (fun t : ℝ ↦ f t - g t) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun t ↦ ((hf t).sub (hg t)).continuousAt).continuousOn
      (fun t _ ↦ ((hf t).sub (hg t)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Ici] at ht
        have hd : HasDerivAt (fun u : ℝ ↦ f u - g u) (f' t - g' t) t := (hf t).sub (hg t)
        rw [hd.deriv]
        exact sub_nonneg.mpr (hderiv ht)
  have hval := hm (Set.mem_Ici.mpr le_rfl) hx hx
  linarith

/-- Alternating Taylor inequalities for `Real.cos` and `Real.sin` on `0 ≤ x`: for every `m : ℕ`,
`cosTaylor (2 * m + 2) x ≤ cos x ≤ cosTaylor (2 * m + 1) x` and
`sinTaylor (2 * m + 2) x ≤ sin x ≤ sinTaylor (2 * m + 1) x`. -/
theorem trigTaylor_bounds (m : ℕ) :
    ∀ ⦃x : ℝ⦄, 0 ≤ x →
      cosTaylor (2 * m + 2) x ≤ Real.cos x ∧ Real.cos x ≤ cosTaylor (2 * m + 1) x ∧
      sinTaylor (2 * m + 2) x ≤ Real.sin x ∧ Real.sin x ≤ sinTaylor (2 * m + 1) x := by
  have lift_sin_upper : ∀ k ≥ 1, (∀ t ≥ (0 : ℝ), Real.cos t ≤ cosTaylor k t) →
      ∀ x ≥ (0 : ℝ), Real.sin x ≤ sinTaylor k x := fun k _ hcos x hx ↦
    le_of_zero_le_deriv_le (hasDerivAt_sinTaylor k) Real.hasDerivAt_sin
      (by simp) (fun t ht ↦ hcos t ht.le) hx
  have lift_cos_lower : ∀ k ≥ 1, (∀ t ≥ (0 : ℝ), Real.sin t ≤ sinTaylor k t) →
      ∀ x ≥ (0 : ℝ), cosTaylor (k + 1) x ≤ Real.cos x := fun k _ hsin x hx ↦
    le_of_zero_le_deriv_le Real.hasDerivAt_cos (hasDerivAt_cosTaylor k)
      (by simp [cosTaylor_eval_zero (Nat.le_add_left 1 k)])
      (fun t ht ↦ by linarith [hsin t ht.le]) hx
  have lift_sin_lower : ∀ k ≥ 1, (∀ t ≥ (0 : ℝ), cosTaylor k t ≤ Real.cos t) →
      ∀ x ≥ (0 : ℝ), sinTaylor k x ≤ Real.sin x := fun k _ hcos x hx ↦
    le_of_zero_le_deriv_le Real.hasDerivAt_sin (hasDerivAt_sinTaylor k)
      (by simp) (fun t ht ↦ hcos t ht.le) hx
  have lift_cos_upper : ∀ k ≥ 1, (∀ t ≥ (0 : ℝ), sinTaylor k t ≤ Real.sin t) →
      ∀ x ≥ (0 : ℝ), Real.cos x ≤ cosTaylor (k + 1) x := fun k _ hsin x hx ↦
    le_of_zero_le_deriv_le (hasDerivAt_cosTaylor k) Real.hasDerivAt_cos
      (by simp [cosTaylor_eval_zero (Nat.le_add_left 1 k)])
      (fun t ht ↦ by linarith [hsin t ht.le]) hx
  induction m with
  | zero =>
    have hcu : ∀ t ≥ (0 : ℝ), Real.cos t ≤ cosTaylor 1 t := fun t _ ↦ by
      rw [cosTaylor_def]; simp [Real.cos_le_one t]
    have hsu : ∀ t ≥ (0 : ℝ), Real.sin t ≤ sinTaylor 1 t := lift_sin_upper 1 le_rfl hcu
    have hcl : ∀ t ≥ (0 : ℝ), cosTaylor 2 t ≤ Real.cos t := lift_cos_lower 1 le_rfl hsu
    have hsl : ∀ t ≥ (0 : ℝ), sinTaylor 2 t ≤ Real.sin t := lift_sin_lower 2 (by omega) hcl
    intro x hx
    exact ⟨hcl x hx, hcu x hx, hsl x hx, hsu x hx⟩
  | succ m ih =>
    have hcu : ∀ t ≥ (0 : ℝ), Real.cos t ≤ cosTaylor (2 * (m + 1) + 1) t := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by ring]
      exact lift_cos_upper (2 * m + 2) (by omega) fun t ht ↦ (ih ht).2.2.1
    have hsu : ∀ t ≥ (0 : ℝ), Real.sin t ≤ sinTaylor (2 * (m + 1) + 1) t :=
      lift_sin_upper (2 * (m + 1) + 1) (by omega) hcu
    have hcl : ∀ t ≥ (0 : ℝ), cosTaylor (2 * (m + 1) + 2) t ≤ Real.cos t :=
      lift_cos_lower (2 * (m + 1) + 1) (by omega) hsu
    have hsl : ∀ t ≥ (0 : ℝ), sinTaylor (2 * (m + 1) + 2) t ≤ Real.sin t :=
      lift_sin_lower (2 * (m + 1) + 2) (by omega) hcl
    intro x hx
    exact ⟨hcl x hx, hcu x hx, hsl x hx, hsu x hx⟩

/-- Alternating Taylor lower bound for `Real.sin` on `0 ≤ x`. -/
theorem sinTaylor_le_sin_of_even {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    sinTaylor (2 * m + 2) x ≤ Real.sin x :=
  (trigTaylor_bounds m hx).2.2.1

/-- Alternating Taylor upper bound for `Real.sin` on `0 ≤ x`. -/
theorem sin_le_sinTaylor_of_odd {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ sinTaylor (2 * m + 1) x :=
  (trigTaylor_bounds m hx).2.2.2

/-- Alternating Taylor lower bound for `Real.sineIntegral` on `0 ≤ x`. -/
theorem sineIntegralTaylor_le_sineIntegral {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    sineIntegralTaylor (2 * m + 2) x ≤ Real.sineIntegral x :=
  le_of_zero_le_deriv_le Real.hasDerivAt_sineIntegral (hasDerivAt_sineIntegralTaylor (2 * m + 2))
    (by simp) (fun t ht ↦ by
      rw [Real.sinc_of_ne_zero ht.ne', ← mul_le_mul_iff_right₀ ht, mul_sincTaylor_eq_sinTaylor,
        mul_div_cancel₀ _ ht.ne']
      exact sinTaylor_le_sin_of_even ht.le) hx

/-- Alternating Taylor upper bound for `Real.sineIntegral` on `0 ≤ x`. -/
theorem sineIntegral_le_sineIntegralTaylor {m : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Real.sineIntegral x ≤ sineIntegralTaylor (2 * m + 1) x :=
  le_of_zero_le_deriv_le (hasDerivAt_sineIntegralTaylor (2 * m + 1)) Real.hasDerivAt_sineIntegral
    (by simp) (fun t ht ↦ by
      rw [Real.sinc_of_ne_zero ht.ne', ← mul_le_mul_iff_right₀ ht, mul_sincTaylor_eq_sinTaylor,
        mul_div_cancel₀ _ ht.ne']
      exact sin_le_sinTaylor_of_odd ht.le) hx

end Papers.arxiv_2201_10676

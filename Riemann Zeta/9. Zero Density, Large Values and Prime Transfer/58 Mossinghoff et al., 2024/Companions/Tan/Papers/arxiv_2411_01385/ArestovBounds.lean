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

public import Papers.arxiv_2411_01385.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2411_01385.DualCerts

/-!
# Arestov–Kondrat'ev Lower Bounds and Interval Pruning

This module establishes the Arestov–Kondrat'ev positive linear functional lower bounds for the
extremal cosine-polynomial functional `chi n a`, monotonicity properties of the ratio
`(A * a - B) / (√a - 1)^2`, sharp algebraic and rational enclosures for `fejerBound n`, and
interval pruning bounds for degrees `4 ≤ n ≤ 8`.

## Main declarations

* Positive linear functional lower-bound principle:
  `eval_zero_sub_one_ge_of_pos_functional`, `chi_ge_of_pos_functional`,
  `eval_zero_sub_one_ge_of_integral_weight`.
* Arestov–Kondrat'ev lower bounds on `chi n a`:
  `eval_zero_sub_one_ge_two_mul_sub_one`, `chi_ge_two_mul_sub_one`,
  `chi_ge_arestov_c1`, `chi_ge_arestov_c2`, `chi_arestov_bounds`.
* Ratio monotonicity, `fejerBound` enclosures, and interval pruning:
  `arestovRatio_anti_of_le`, `arestovRatio_anti_above_peak`, `arestovRatio_mono_below_peak`,
  `fejerBound_mono`, `fejerBound_strictMono`, `fejerBound_four_eq`, `fejerBound_four_bounds`,
  `fejerBound_five_mem_Ioo`, `fejerBound_six_eq`, `fejerBound_six_gt`, `fejerBound_ge_six_gt`,
  `fejerBound_eight_gt`, `chi_ratio_gt_four_left`, `chi_ratio_gt_five_left`,
  `chi_ratio_gt_six_right`, `chi_ratio_gt_six_right'`, `chi_ratio_gt_eight_left`,
  `chi_ratio_gt_eight_right`, `csInf_image_Ioc_eq_Icc_of_pruning`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 4.1 (`\label{th4.1}`,
  lines 924--1000): positive functional method, linear lower bounds on $\chi_n(a)$, ratio
  monotonicity, and degree-4 left interval pruning.
* `arXiv:2411.01385v2`, Sections 5--8 (`\label{th5.1}`, and
  Section 8.1 interval reduction, lines 1141--1161, 1356--1407, 1640--1642, 1876--1899):
  left and right interval pruning bounds for $V_5, V_6, V_7, V_8$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_01385

open scoped Polynomial

/-! ### Part 1: Nonemptiness Witness and Positive Linear Functional Lower-Bound Principle -/

private noncomputable def autocorrCoeff (n k : ℕ) (x : ℕ → ℝ) : ℝ :=
  if k = 0 then ∑ j ∈ Finset.range (n + 1), x j ^ 2
  else 2 * ∑ j ∈ Finset.range (n + 1 - k), x j * x (j + k)

private lemma sq_sum_cos_add_sq_sum_sin_eq (n : ℕ) (x : ℕ → ℝ) (φ : ℝ) :
    (∑ j ∈ Finset.range (n + 1), x j * Real.cos ((j : ℝ) * φ)) ^ 2 +
      (∑ j ∈ Finset.range (n + 1), x j * Real.sin ((j : ℝ) * φ)) ^ 2 =
    ∑ k ∈ Finset.range (n + 1), autocorrCoeff n k x * Real.cos ((k : ℝ) * φ) := by
  induction n with
  | zero => simp [autocorrCoeff]
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun j ↦ x j * Real.sin ((j : ℝ) * φ))]
    set Sc := ∑ j ∈ Finset.range (m + 1), x j * Real.cos ((j : ℝ) * φ)
    set Ss := ∑ j ∈ Finset.range (m + 1), x j * Real.sin ((j : ℝ) * φ)
    have hcs : Real.cos (((m + 1 : ℕ) : ℝ) * φ) ^ 2 +
        Real.sin (((m + 1 : ℕ) : ℝ) * φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    have hcross : Sc * Real.cos (((m + 1 : ℕ) : ℝ) * φ) +
        Ss * Real.sin (((m + 1 : ℕ) : ℝ) * φ) =
        ∑ j ∈ Finset.range (m + 1), x j * Real.cos (((m + 1 - j : ℕ) : ℝ) * φ) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
      have hsub : ((m + 1 - j : ℕ) : ℝ) * φ = ((m + 1 : ℕ) : ℝ) * φ - (j : ℝ) * φ := by
        rw [Nat.cast_sub hjm]; ring
      rw [hsub, Real.cos_sub]; ring
    have hexp :
        (Sc + x (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ)) ^ 2 +
          (Ss + x (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * φ)) ^ 2 =
        (Sc ^ 2 + Ss ^ 2) + x (m + 1) ^ 2 +
          2 * x (m + 1) * ∑ j ∈ Finset.range (m + 1),
            x j * Real.cos (((m + 1 - j : ℕ) : ℝ) * φ) := by
      calc (Sc + x (m + 1) * Real.cos (((m + 1 : ℕ) : ℝ) * φ)) ^ 2 +
            (Ss + x (m + 1) * Real.sin (((m + 1 : ℕ) : ℝ) * φ)) ^ 2
          = (Sc ^ 2 + Ss ^ 2) + x (m + 1) ^ 2 *
              (Real.cos (((m + 1 : ℕ) : ℝ) * φ) ^ 2 + Real.sin (((m + 1 : ℕ) : ℝ) * φ) ^ 2) +
            2 * x (m + 1) * (Sc * Real.cos (((m + 1 : ℕ) : ℝ) * φ) +
              Ss * Real.sin (((m + 1 : ℕ) : ℝ) * φ)) := by ring
        _ = _ := by rw [hcs, mul_one, hcross]
    rw [hexp, ih]
    have hreindex :
        (∑ j ∈ Finset.range (m + 1), x j * Real.cos (((m + 1 - j : ℕ) : ℝ) * φ)) =
        ∑ k ∈ Finset.Icc 1 (m + 1), x (m + 1 - k) * Real.cos ((k : ℝ) * φ) := by
      refine Finset.sum_bij (fun j _ ↦ m + 1 - j)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by grind, by omega⟩)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by grind)
        (fun k hk ↦ ⟨m + 1 - k, Finset.mem_range.mpr (by grind), by grind⟩)
        (fun j hj ↦ by rw [show m + 1 - (m + 1 - j) = j by grind])
    rw [hreindex]
    have hsplitL : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hsplitR : Finset.range (m + 2) = insert 0 (Finset.Icc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hcoeff0 : autocorrCoeff m 0 x + x (m + 1) ^ 2 = autocorrCoeff (m + 1) 0 x := by
      simp [autocorrCoeff, Finset.sum_range_succ]
    have hcoeffTop : 2 * x (m + 1) * x 0 = autocorrCoeff (m + 1) (m + 1) x := by
      simp [autocorrCoeff, show m + 1 + 1 - (m + 1) = 1 by omega]
      ring
    have htail :
        (∑ k ∈ Finset.Icc 1 m, autocorrCoeff m k x * Real.cos ((k : ℝ) * φ)) +
          2 * x (m + 1) * ∑ k ∈ Finset.Icc 1 m, x (m + 1 - k) * Real.cos ((k : ℝ) * φ) =
        ∑ k ∈ Finset.Icc 1 m, autocorrCoeff (m + 1) k x * Real.cos ((k : ℝ) * φ) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      simp only [autocorrCoeff, ite_eq_right (by omega : k ≠ 0)]
      rw [show m + 1 + 1 - k = (m + 1 - k) + 1 by omega, Finset.sum_range_succ,
        show m + 1 - k + k = m + 1 by omega]
      ring
    rw [hsplitL, hsplitR, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.sub_self]
    linear_combination hcoeff0 + htail + hcoeffTop * Real.cos (((m + 1 : ℕ) : ℝ) * φ)

private lemma fejer_eigenvector_sum {n : ℕ} :
    let θ := Real.pi / ((n : ℝ) + 2)
    let v : ℕ → ℝ := fun j ↦ Real.sin (((j + 1 : ℕ) : ℝ) * θ)
    2 * (∑ j ∈ Finset.range n, v j * v (j + 1)) =
      fejerBound n * ∑ j ∈ Finset.range (n + 1), v j ^ 2 := by
  intro θ v
  rw [fejerBound_def]
  have hθ : ((n + 2 : ℕ) : ℝ) * θ = Real.pi := by
    dsimp only [θ]; push_cast; field_simp [show ((n : ℝ) + 2) ≠ 0 by positivity]
  have hstep : ∀ j : ℕ, 2 * Real.cos θ * v j =
      Real.sin (((j + 2 : ℕ) : ℝ) * θ) + Real.sin ((j : ℝ) * θ) := fun j ↦ by
    dsimp only [v]
    rw [show (((j + 2 : ℕ) : ℝ) * θ) = (((j + 1 : ℕ) : ℝ) * θ) + θ by push_cast; ring,
      show ((j : ℝ) * θ) = (((j + 1 : ℕ) : ℝ) * θ) - θ by push_cast; ring,
      Real.sin_add, Real.sin_sub]
    ring
  have hR : (2 * Real.cos θ) * (∑ j ∈ Finset.range (n + 1), v j ^ 2) =
      ∑ j ∈ Finset.range (n + 1),
        (v j * Real.sin (((j + 2 : ℕ) : ℝ) * θ) + v j * Real.sin ((j : ℝ) * θ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination v j * hstep j
  rw [hR, Finset.sum_add_distrib]
  have hs1 : (∑ j ∈ Finset.range (n + 1), v j * Real.sin (((j + 2 : ℕ) : ℝ) * θ)) =
      ∑ j ∈ Finset.range n, v j * v (j + 1) := by
    rw [Finset.sum_range_succ, hθ, Real.sin_pi, mul_zero, add_zero]
  have hs2 : (∑ j ∈ Finset.range (n + 1), v j * Real.sin ((j : ℝ) * θ)) =
      ∑ j ∈ Finset.range n, v j * v (j + 1) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp only [v]; ring
  rw [hs1, hs2]; ring

private lemma normalizedCosinePolySet_nonempty_aux {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) : (normalizedCosinePolySet n a).Nonempty := by
  let θ := Real.pi / ((n : ℝ) + 2)
  let v : ℕ → ℝ := fun j ↦ if j ≤ n then Real.sin (((j + 1 : ℕ) : ℝ) * θ) else 0
  have hv_pos : ∀ j ≤ n, 0 < v j := by
    intro j hj
    simp only [v, hj, ↓reduceIte]
    have harg_pos : 0 < ((j + 1 : ℕ) : ℝ) * θ :=
      mul_pos (by positivity) (div_pos Real.pi_pos (by positivity))
    refine Real.sin_pos_of_pos_of_lt_pi harg_pos ?_
    dsimp only [θ]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
    have hjn : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    push_cast; nlinarith [Real.pi_pos]
  let w : ℝ → ℕ → ℝ := fun t j ↦ (1 - t) * (if j = 0 then 1 else 0) + t * v j
  let N : ℝ → ℝ := fun t ↦ 2 * ∑ j ∈ Finset.range n, w t j * w t (j + 1)
  let D : ℝ → ℝ := fun t ↦ ∑ j ∈ Finset.range (n + 1), w t j ^ 2
  have hD_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < D t := by
    intro t ht
    have hw0 : 0 < w t 0 := by
      dsimp only [w]; simp only [↓reduceIte, mul_one]
      have hv0 : 0 < v 0 := hv_pos 0 (by omega)
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · linarith
      · linarith [sub_nonneg.mpr ht.2, mul_pos ht0 hv0]
    exact (sq_pos_of_pos hw0).trans_le
      (Finset.single_le_sum (fun j _ ↦ sq_nonneg (w t j)) (Finset.mem_range.mpr (by omega)))
  have hcontR : ContinuousOn (fun t ↦ N t / D t) (Set.Icc 0 1) :=
    (show Continuous N by dsimp only [N, w]; fun_prop).continuousOn.div
      (show Continuous D by dsimp only [D, w]; fun_prop).continuousOn
      fun t ht ↦ (hD_pos t ht).ne'
  have hR0 : N 0 / D 0 = 0 := by
    have hN0 : N 0 = 0 := by dsimp only [N, w]; simp
    rw [hN0, zero_div]
  have hR1 : N 1 / D 1 = fejerBound n := by
    have hN1 : N 1 = 2 * ∑ j ∈ Finset.range n,
        Real.sin (((j + 1 : ℕ) : ℝ) * θ) * Real.sin (((j + 2 : ℕ) : ℝ) * θ) := by
      dsimp only [N, w, v]; rw [sub_self]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjn : j ≤ n := by have := Finset.mem_range.mp hj; omega
      have hj1 : j + 1 ≤ n := by have := Finset.mem_range.mp hj; omega
      simp only [zero_mul, zero_add, one_mul, hjn, hj1, ↓reduceIte]
    have hD1 : D 1 = ∑ j ∈ Finset.range (n + 1), Real.sin (((j + 1 : ℕ) : ℝ) * θ) ^ 2 := by
      dsimp only [D, w, v]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj; simp [show j ≤ n by omega]
    rw [div_eq_iff (hD_pos 1 ⟨zero_le_one, le_rfl⟩).ne', hN1, hD1]
    exact fejer_eigenvector_sum
  obtain ⟨t₀, ht₀, hRt₀⟩ := intermediate_value_Icc zero_le_one hcontR
    (by rw [hR0, hR1]; exact ⟨by linarith [ha.1], ha.2⟩)
  have hDt₀ : 0 < D t₀ := hD_pos t₀ ht₀
  let c : Fin (n + 1) → ℝ := fun k ↦ (D t₀)⁻¹ * autocorrCoeff n k.val (w t₀)
  refine ⟨trigCosinePoly n c, ?_⟩
  have hw_nonneg : ∀ j, 0 ≤ w t₀ j := by
    intro j
    have h1 : 0 ≤ 1 - t₀ := sub_nonneg.mpr ht₀.2
    by_cases hj0 : j = 0
    · subst hj0
      have hv0 : 0 ≤ v 0 := (hv_pos 0 (by omega)).le
      dsimp only [w]
      simp only [↓reduceIte, mul_one]
      exact add_nonneg h1 (mul_nonneg ht₀.1 hv0)
    · by_cases hjn : j ≤ n
      · have hvj : 0 ≤ v j := (hv_pos j hjn).le
        dsimp only [w]
        rw [ite_eq_right hj0, mul_zero, zero_add]
        exact mul_nonneg ht₀.1 hvj
      · dsimp only [w, v]
        rw [ite_eq_right hj0, ite_eq_right hjn]
        linarith
  have hc0 : c 0 = 1 := by
    dsimp only [c, autocorrCoeff, D]
    simp only [Fin.val_zero, ↓reduceIte]
    exact inv_mul_cancel₀ hDt₀.ne'
  have hc1 : c ⟨1, by omega⟩ = a := by
    dsimp only [c, autocorrCoeff]
    simp only [Nat.one_ne_zero, ↓reduceIte, show n + 1 - 1 = n by omega]
    calc (D t₀)⁻¹ * (2 * ∑ j ∈ Finset.range n, w t₀ j * w t₀ (j + 1))
        = N t₀ / D t₀ := by dsimp only [N]; ring
      _ = a := hRt₀
  rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff]
  refine ⟨⟨isCosinePoly_trigCosinePoly n c, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro k hk
    rw [cosineCoeff_trigCosinePoly_lt (by omega : k < n + 1)]
    dsimp only [c, autocorrCoeff]
    refine mul_nonneg (inv_nonneg.mpr hDt₀.le) ?_
    split_ifs
    · exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    · exact mul_nonneg zero_le_two
        (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_nonneg j) (hw_nonneg (j + k)))
  · rw [cosineCoeff_trigCosinePoly_lt (by omega : 0 < n + 1)]
    change 0 < c 0; linarith [hc0]
  · rw [cosineCoeff_trigCosinePoly_lt (by omega : 0 < n + 1),
      cosineCoeff_trigCosinePoly_lt (by omega : 1 < n + 1)]
    change c 0 < c ⟨1, by omega⟩; rw [hc0, hc1]; exact ha.1
  · intro φ
    rw [trigCosinePoly_apply]
    let g : ℕ → ℝ := fun k ↦ (D t₀)⁻¹ * autocorrCoeff n k (w t₀) * Real.cos ((k : ℝ) * φ)
    have hfin : (∑ k : Fin (n + 1), c k * Real.cos ((k : ℝ) * φ)) =
        ∑ k : Fin (n + 1), g k.val := rfl
    rw [hfin, Fin.sum_univ_eq_sum_range]
    have hsum : (∑ k ∈ Finset.range (n + 1), g k) =
        (D t₀)⁻¹ * ∑ k ∈ Finset.range (n + 1),
          autocorrCoeff n k (w t₀) * Real.cos ((k : ℝ) * φ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [g]; ring
    rw [hsum, ← sq_sum_cos_add_sq_sum_sin_eq]
    exact mul_nonneg (inv_nonneg.mpr hDt₀.le) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · rw [cosineCoeff_trigCosinePoly_lt (by omega : 0 < n + 1)]; exact hc0
  · rw [cosineCoeff_trigCosinePoly_lt (by omega : 1 < n + 1)]; exact hc1

/-- Pointwise Arestov–Kondrat'ev lower-bound principle: if `s : ℕ → ℝ` satisfies `s k ≤ 1` for
`2 ≤ k ≤ n` and `0 ≤ s 0 + a * s 1 + ∑_{k=2}^n a_k(f) s(k)` for `f ∈ normalizedCosinePolySet n a`,
then `(1 - s 1) * a - s 0 ≤ f 0 - 1`. -/
theorem eval_zero_sub_one_ge_of_pos_functional {n : ℕ} (hn : 2 ≤ n) {a : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ normalizedCosinePolySet n a) {s : ℕ → ℝ}
    (hpos : 0 ≤ s 0 + a * s 1 + ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f * s k)
    (hle : ∀ k ∈ Finset.Icc 2 n, s k ≤ 1) :
    (1 - s 1) * a - s 0 ≤ f 0 - 1 := by
  rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff] at hf
  rcases hf with ⟨⟨hpoly, hcoeff, _, _, _⟩, ha0, ha1⟩
  have hsum_eq : f 0 - 1 = a + ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f := by
    have hsub := hpoly.eval_zero_sub_cosineCoeff_zero
    rw [ha0] at hsub
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, hIcc, Finset.sum_insert (by simp), ha1]
  have hbound : ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f * s k ≤
      ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    have hck : 0 ≤ cosineCoeff k f := hcoeff k (Finset.mem_Icc.mp hk).2
    nlinarith [hle k hk]
  linarith

/-- Infimum Arestov–Kondrat'ev lower-bound principle: if `s : ℕ → ℝ` satisfies `s k ≤ 1` for
`2 ≤ k ≤ n` and `0 ≤ s 0 + a * s 1 + ∑_{k=2}^n a_k(f) s(k)` for every
`f ∈ normalizedCosinePolySet n a`, then `(1 - s 1) * a - s 0 ≤ chi n a`. -/
theorem chi_ge_of_pos_functional {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) {s : ℕ → ℝ}
    (hpos : ∀ f ∈ normalizedCosinePolySet n a,
      0 ≤ s 0 + a * s 1 + ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f * s k)
    (hle : ∀ k ∈ Finset.Icc 2 n, s k ≤ 1) :
    (1 - s 1) * a - s 0 ≤ chi n a := by
  rw [chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty_aux hn ha).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact eval_zero_sub_one_ge_of_pos_functional hn hf (hpos f hf) hle

/-- Specialization of the positive linear functional lower-bound principle to functionals of the
form `S(f) = c₀ * f(φ₀) + ∫_{α}^{β} w(φ) f(φ) dφ` with `c₀ ≥ 0` and `w ≥ 0` on `[α, β]`. -/
theorem eval_zero_sub_one_ge_of_integral_weight {n : ℕ} (hn : 2 ≤ n) {a : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ normalizedCosinePolySet n a) {c₀ φ₀ α β : ℝ} {w : ℝ → ℝ}
    (hc₀ : 0 ≤ c₀) (hαβ : α ≤ β) (hw_cont : Continuous w)
    (hw_nonneg : ∀ φ ∈ Set.Icc α β, 0 ≤ w φ)
    (hle : ∀ k ∈ Finset.Icc 2 n,
      c₀ * Real.cos ((k : ℝ) * φ₀) +
        (∫ φ in α..β, w φ * Real.cos ((k : ℝ) * φ)) ≤ 1) :
    (1 - (c₀ * Real.cos φ₀ + ∫ φ in α..β, w φ * Real.cos φ)) * a -
      (c₀ + ∫ φ in α..β, w φ) ≤ f 0 - 1 := by
  let s : ℕ → ℝ := fun k ↦
    c₀ * Real.cos ((k : ℝ) * φ₀) + ∫ φ in α..β, w φ * Real.cos ((k : ℝ) * φ)
  have hs0 : s 0 = c₀ + ∫ φ in α..β, w φ := by simp [s]
  have hs1 : s 1 = c₀ * Real.cos φ₀ + ∫ φ in α..β, w φ * Real.cos φ := by simp [s]
  rw [← hs0, ← hs1]
  refine eval_zero_sub_one_ge_of_pos_functional hn hf ?_ hle
  rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff] at hf
  rcases hf with ⟨⟨hpoly, _, _, _, hf_nonneg⟩, ha0, ha1⟩
  have hS_nonneg : 0 ≤ c₀ * f φ₀ + ∫ φ in α..β, w φ * f φ :=
    add_nonneg (mul_nonneg hc₀ (hf_nonneg φ₀))
      (intervalIntegral.integral_nonneg hαβ fun φ hφ ↦ mul_nonneg (hw_nonneg φ hφ) (hf_nonneg φ))
  have hS_eq : c₀ * f φ₀ + (∫ φ in α..β, w φ * f φ) =
      ∑ k ∈ Finset.range (n + 1), cosineCoeff k f * s k := by
    have hfn : (fun φ ↦ w φ * f φ) = fun φ ↦
        ∑ k ∈ Finset.range (n + 1), cosineCoeff k f * (w φ * Real.cos ((k : ℝ) * φ)) := by
      ext φ; rw [hpoly.eq_sum_cosineCoeff φ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hint : ∀ k ∈ Finset.range (n + 1),
        IntervalIntegrable (fun φ ↦ cosineCoeff k f * (w φ * Real.cos ((k : ℝ) * φ)))
          MeasureTheory.volume α β :=
      fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) α β
    rw [hfn, intervalIntegral.integral_finsetSum hint, hpoly.eq_sum_cosineCoeff φ₀,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]; dsimp only [s]; ring
  have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ha0, ha1, one_mul] at hS_eq
  linarith

/-! ### Part 2: Arestov–Kondrat'ev Lower Bounds on `chi n a` -/

/-- Pointwise bound underlying `chi_ge_two_mul_sub_one`: every `f ∈ normalizedCosinePolySet n a`
satisfies `2 * a - 1 ≤ f 0 - 1`. -/
theorem eval_zero_sub_one_ge_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ normalizedCosinePolySet n a) :
    2 * a - 1 ≤ f 0 - 1 := by
  have h := eval_zero_sub_one_ge_of_integral_weight hn hf (c₀ := 1) (φ₀ := Real.pi)
    (α := 0) (β := 0) (w := fun _ ↦ 0) zero_le_one le_rfl continuous_const (fun _ _ ↦ le_rfl) ?_
  · simp only [Real.cos_pi, mul_neg, mul_one, intervalIntegral.integral_same, add_zero] at h
    linarith
  · intro k _
    simp only [one_mul, intervalIntegral.integral_same, add_zero, Real.cos_nat_mul_pi]
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · simp
    · simp [pow_add, pow_mul]

/-- Lower bound `2 * a - 1 ≤ chi n a` for all `n ≥ 2` and `a ∈ (1, fejerBound n]`. -/
theorem chi_ge_two_mul_sub_one {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    2 * a - 1 ≤ chi n a := by
  rw [chi_def]
  refine le_csInf ((normalizedCosinePolySet_nonempty_aux hn ha).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  exact eval_zero_sub_one_ge_two_mul_sub_one hn hf

private lemma sin_nat_mul_pi_div_two (m : ℕ) :
    Real.sin ((m : ℝ) * (Real.pi / 2)) =
      if m % 4 = 1 then 1 else if m % 4 = 3 then -1 else 0 := by
  have hdiv : m = m % 4 + 4 * (m / 4) := (Nat.mod_add_div m 4).symm
  have harg : (m : ℝ) * (Real.pi / 2) =
      ((m % 4 : ℕ) : ℝ) * (Real.pi / 2) + ((m / 4 : ℕ) : ℝ) * (2 * Real.pi) := by
    conv_lhs => rw [hdiv]
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h | h | h | h <;> rw [h]
  · simp
  · simp
  · simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring]
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.cast_ofNat]
    rw [show (3 : ℝ) * (Real.pi / 2) = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]

private noncomputable def cosHalfPiIntegral (m : ℕ) : ℝ :=
  if m = 0 then Real.pi / 2
  else -(if m % 4 = 1 then (1 : ℝ) else if m % 4 = 3 then -1 else 0) / (m : ℝ)

private lemma integral_cos_nat_mul_pi_div_two_pi (m : ℕ) :
    (∫ φ in (Real.pi / 2)..Real.pi, Real.cos ((m : ℝ) * φ)) = cosHalfPiIntegral m := by
  dsimp only [cosHalfPiIntegral]
  by_cases hm : m = 0
  · subst hm; simp [sub_half]
  · rw [ite_eq_right hm, ← sin_nat_mul_pi_div_two]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    apply mul_left_cancel₀ hm_ne
    rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos, Real.sin_nat_mul_pi, zero_sub]
    field_simp [hm_ne]

private lemma cosHalfPiIntegral_nonneg_of_even {m : ℕ} (hm : m % 2 = 0) :
    0 ≤ cosHalfPiIntegral m := by
  dsimp only [cosHalfPiIntegral]
  split_ifs with h0 h1 h3
  · exact Real.pi_div_two_pos.le
  · omega
  · omega
  · simp

private lemma abs_cosHalfPiIntegral_le_inv {m : ℕ} (hm : 1 ≤ m) :
    |cosHalfPiIntegral m| ≤ 1 / (m : ℝ) := by
  dsimp only [cosHalfPiIntegral]
  rw [ite_eq_right (by omega : m ≠ 0), abs_div, abs_neg, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  split_ifs <;> norm_num

private lemma integral_cos_mul_cos_pi_div_two_pi (r k : ℕ) :
    (∫ φ in (Real.pi / 2)..Real.pi, Real.cos ((r : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      (1 / 2 : ℝ) * (cosHalfPiIntegral (k + r) +
        cosHalfPiIntegral (Int.natAbs ((k : ℤ) - r))) := by
  have hfun : (fun φ : ℝ ↦ Real.cos ((r : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      fun φ : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((k + r : ℕ) : ℝ) * φ) +
          Real.cos (((Int.natAbs ((k : ℤ) - r) : ℕ) : ℝ) * φ)) := by
    ext φ
    have hprod : Real.cos ((r : ℝ) * φ) * Real.cos ((k : ℝ) * φ) =
        (Real.cos ((k : ℝ) * φ + (r : ℝ) * φ) + Real.cos ((k : ℝ) * φ - (r : ℝ) * φ)) / 2 := by
      rw [Real.cos_add, Real.cos_sub]; ring
    have hsub : Real.cos ((k : ℝ) * φ - (r : ℝ) * φ) =
        Real.cos (((Int.natAbs ((k : ℤ) - r) : ℕ) : ℝ) * φ) := by
      rcases le_total r k with hrk | hkr
      · rw [show Int.natAbs ((k : ℤ) - r) = k - r by omega, Nat.cast_sub hrk]; ring_nf
      · rw [show Int.natAbs ((k : ℤ) - r) = r - k by omega, Nat.cast_sub hkr, ← Real.cos_neg]
        ring_nf
    rw [hprod, show (k : ℝ) * φ + (r : ℝ) * φ = ((k + r : ℕ) : ℝ) * φ by push_cast; ring, hsub]
    ring
  rw [hfun, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_nat_mul_pi_div_two_pi, integral_cos_nat_mul_pi_div_two_pi]

/-- First Arestov–Kondrat'ev bound (C.1): for all `n ≥ 2` and `a ∈ (1, fejerBound n]`,
`5.8726781 * a - 6.8726781 ≤ chi n a`. -/
theorem chi_ge_arestov_c1 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    (58726781 / 10000000 : ℝ) * a - 68726781 / 10000000 ≤ chi n a := by
  rcases le_total a (3 / 2 : ℝ) with ha_low | ha_high
  · linarith [chi_ge_two_mul_sub_one hn ha]
  · rw [chi_def]
    refine le_csInf ((normalizedCosinePolySet_nonempty_aux hn ha).image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    let A4 : ℝ := 91880639 / 62500000
    let A8 : ℝ := 794000471 / 350000000
    let A0 : ℝ := 6542660247 / 1750000000
    let w : ℝ → ℝ := fun φ ↦
      A0 - A4 * Real.cos (((4 : ℕ) : ℝ) * φ) - A8 * Real.cos (((8 : ℕ) : ℝ) * φ)
    have hw_nonneg : ∀ φ ∈ Set.Icc (Real.pi / 2) Real.pi, 0 ≤ w φ := by
      intro φ _
      have h4 : A4 * Real.cos (((4 : ℕ) : ℝ) * φ) ≤ A4 :=
        mul_le_of_le_one_right (by dsimp only [A4]; norm_num) (Real.cos_le_one _)
      have h8 : A8 * Real.cos (((8 : ℕ) : ℝ) * φ) ≤ A8 :=
        mul_le_of_le_one_right (by dsimp only [A8]; norm_num) (Real.cos_le_one _)
      dsimp only [A0, A4, A8, w] at h4 h8 ⊢
      linarith
    have hw_int : ∀ k : ℕ,
        (∫ φ in (Real.pi / 2)..Real.pi, w φ * Real.cos ((k : ℝ) * φ)) =
        A0 * cosHalfPiIntegral k -
          (A4 / 2) * (cosHalfPiIntegral (k + 4) +
            cosHalfPiIntegral (Int.natAbs ((k : ℤ) - 4))) -
          (A8 / 2) * (cosHalfPiIntegral (k + 8) +
            cosHalfPiIntegral (Int.natAbs ((k : ℤ) - 8))) := by
      intro k
      have hfn : (fun φ ↦ w φ * Real.cos ((k : ℝ) * φ)) = fun φ ↦
          A0 * Real.cos ((k : ℝ) * φ) -
            (A4 * (Real.cos (((4 : ℕ) : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) +
              A8 * (Real.cos (((8 : ℕ) : ℝ) * φ) * Real.cos ((k : ℝ) * φ))) := by
        ext φ; dsimp only [w]; ring
      have hi0 : IntervalIntegrable (fun φ ↦ A0 * Real.cos ((k : ℝ) * φ))
          MeasureTheory.volume (Real.pi / 2) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi4 : IntervalIntegrable
          (fun φ ↦ A4 * (Real.cos (((4 : ℕ) : ℝ) * φ) * Real.cos ((k : ℝ) * φ)))
          MeasureTheory.volume (Real.pi / 2) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      have hi8 : IntervalIntegrable
          (fun φ ↦ A8 * (Real.cos (((8 : ℕ) : ℝ) * φ) * Real.cos ((k : ℝ) * φ)))
          MeasureTheory.volume (Real.pi / 2) Real.pi :=
        Continuous.intervalIntegrable (by fun_prop) _ _
      rw [hfn, intervalIntegral.integral_sub hi0 (hi4.add hi8),
        intervalIntegral.integral_add hi4 hi8, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_cos_nat_mul_pi_div_two_pi, integral_cos_mul_cos_pi_div_two_pi,
        integral_cos_mul_cos_pi_div_two_pi]
      push_cast; ring
    have hle_k : ∀ k ∈ Finset.Icc 2 n,
        (1 : ℝ) * Real.cos ((k : ℝ) * Real.pi) +
          (∫ φ in (Real.pi / 2)..Real.pi, w φ * Real.cos ((k : ℝ) * φ)) ≤ 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rw [one_mul, Real.cos_nat_mul_pi, hw_int k]
      rcases Nat.mod_two_eq_zero_or_one k with heven | hodd
      · have h1pow : (-1 : ℝ) ^ k = 1 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
          simp [pow_mul]
        have hk0 : cosHalfPiIntegral k = 0 := by
          dsimp only [cosHalfPiIntegral]
          rw [ite_eq_right (by omega : k ≠ 0), ite_eq_right (by omega : k % 4 ≠ 1),
            ite_eq_right (by omega : k % 4 ≠ 3)]
          norm_num
        rw [h1pow, hk0, mul_zero]
        have he1 := cosHalfPiIntegral_nonneg_of_even (m := k + 4) (by omega)
        have he2 := cosHalfPiIntegral_nonneg_of_even (m := Int.natAbs ((k : ℤ) - 4)) (by omega)
        have he3 := cosHalfPiIntegral_nonneg_of_even (m := k + 8) (by omega)
        have he4 := cosHalfPiIntegral_nonneg_of_even (m := Int.natAbs ((k : ℤ) - 8)) (by omega)
        dsimp only [A4, A8]; linarith
      · have h1pow : (-1 : ℝ) ^ k = -1 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
          simp [pow_add, pow_mul]
        rw [h1pow]
        rcases lt_or_ge k 13 with hk13 | hk13
        · rcases (by omega : k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 9 ∨ k = 11) with
              rfl | rfl | rfl | rfl | rfl <;>
            (dsimp only [A0, A4, A8, cosHalfPiIntegral]; norm_num)
        · have hb : ∀ m : ℕ, 5 ≤ m → |cosHalfPiIntegral m| ≤ 1 / 5 := fun m hm ↦
            (abs_cosHalfPiIntegral_le_inv (by omega)).trans
              (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by exact_mod_cast hm))
          have hle1 := (le_abs_self _).trans (hb k (by omega))
          have hle2 := neg_le_of_abs_le (hb (k + 4) (by omega))
          have hle3 := neg_le_of_abs_le (hb (Int.natAbs ((k : ℤ) - 4)) (by omega))
          have hle4 := neg_le_of_abs_le (hb (k + 8) (by omega))
          have hle5 := neg_le_of_abs_le (hb (Int.natAbs ((k : ℤ) - 8)) (by omega))
          dsimp only [A0, A4, A8]; linarith
    have hmain := eval_zero_sub_one_ge_of_integral_weight hn hf (c₀ := 1) (φ₀ := Real.pi)
      zero_le_one (by linarith [Real.pi_pos]) (by dsimp only [w]; fun_prop) hw_nonneg hle_k
    have hw0 : (∫ φ in (Real.pi / 2)..Real.pi, w φ) = A0 * (Real.pi / 2) := by
      have h := hw_int 0
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, mul_one] at h
      rw [h]; dsimp only [cosHalfPiIntegral]; norm_num
    have hw1 : (∫ φ in (Real.pi / 2)..Real.pi, w φ * Real.cos φ) =
        -16678232854 / 4306640625 := by
      have h := hw_int 1
      simp only [Nat.cast_one, one_mul] at h
      rw [h]; dsimp only [A0, A4, A8, cosHalfPiIntegral]; norm_num
    rw [Real.cos_pi, one_mul, hw0, hw1] at hmain
    have hpi : Real.pi < 31415926536 / 10000000000 := by
      have h20 := Real.pi_lt_d20; norm_num at h20; linarith
    have ha_lt : a < 2 := ha.2.trans_lt (fejerBound_lt_two n)
    dsimp only [A0] at hmain
    linarith

private def sinBaseLo : ℕ → RatPair
  | 0 => (0, 1) | 1 => (2588, 10000) | 2 => (1, 2) | 3 => (7071, 10000)
  | 4 => (8660, 10000) | 5 => (9659, 10000) | _ => (1, 1)

private def sinBaseHi : ℕ → RatPair
  | 0 => (0, 1) | 1 => (2589, 10000) | 2 => (1, 2) | 3 => (7072, 10000)
  | 4 => (8661, 10000) | 5 => (9660, 10000) | _ => (1, 1)

private def sinPiDiv12Lo (m : ℕ) : RatPair :=
  let r := m % 24
  if r ≤ 6 then sinBaseLo r
  else if r ≤ 12 then sinBaseLo (12 - r)
  else if r ≤ 18 then rpNeg (sinBaseHi (r - 12))
  else rpNeg (sinBaseHi (24 - r))

private def sinPiDiv12Hi (m : ℕ) : RatPair :=
  let r := m % 24
  if r ≤ 6 then sinBaseHi r
  else if r ≤ 12 then sinBaseHi (12 - r)
  else if r ≤ 18 then rpNeg (sinBaseLo (r - 12))
  else rpNeg (sinBaseLo (24 - r))

private lemma sinBase_pos_den (r : ℕ) : 0 < (sinBaseLo r).2 ∧ 0 < (sinBaseHi r).2 := by
  rcases r with _ | _ | _ | _ | _ | _ | _ <;> simp [sinBaseLo, sinBaseHi]

private lemma sinPiDiv12_pos_den (m : ℕ) :
    0 < (sinPiDiv12Lo m).2 ∧ 0 < (sinPiDiv12Hi m).2 := by
  dsimp only [sinPiDiv12Lo, sinPiDiv12Hi]
  split_ifs
  · exact ⟨(sinBase_pos_den _).1, (sinBase_pos_den _).2⟩
  · exact ⟨(sinBase_pos_den _).1, (sinBase_pos_den _).2⟩
  · exact ⟨rpNeg_pos_den (sinBase_pos_den _).2, rpNeg_pos_den (sinBase_pos_den _).1⟩
  · exact ⟨rpNeg_pos_den (sinBase_pos_den _).2, rpNeg_pos_den (sinBase_pos_den _).1⟩

private lemma sinBase_bounds {r : ℕ} (hr : r ≤ 6) :
    ratPairVal (sinBaseLo r) ≤ Real.sin ((r : ℝ) * Real.pi / 12) ∧
      Real.sin ((r : ℝ) * Real.pi / 12) ≤ ratPairVal (sinBaseHi r) := by
  have hs2_lo : (141421 / 100000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs2_hi : Real.sqrt 2 ≤ (141422 / 100000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hs3_lo : (173205 / 100000 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs3_hi : Real.sqrt 3 ≤ (173206 / 100000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hs6_lo : (244948 / 100000 : ℝ) ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  have hs6_hi : Real.sqrt 6 ≤ (244949 / 100000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hs32 : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [sinBaseLo, sinBaseHi]
  · rw [Nat.cast_one, show (1 : ℝ) * Real.pi / 12 = Real.pi / 3 - Real.pi / 4 by ring,
      Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three,
      Real.sin_pi_div_four, Real.cos_pi_div_four,
      show Real.sqrt 3 / 2 * (Real.sqrt 2 / 2) - 1 / 2 * (Real.sqrt 2 / 2) =
        (Real.sqrt 6 - Real.sqrt 2) / 4 by linear_combination (1 / 4 : ℝ) * hs32]
    dsimp only [sinBaseLo, sinBaseHi]; simp only [ratPairVal_mk]
    push_cast; constructor <;> linarith
  · simp [show (2 : ℝ) * Real.pi / 12 = Real.pi / 6 by ring, sinBaseLo, sinBaseHi]
  · rw [Nat.cast_ofNat, show (3 : ℝ) * Real.pi / 12 = Real.pi / 4 by ring, Real.sin_pi_div_four]
    dsimp only [sinBaseLo, sinBaseHi]; simp only [ratPairVal_mk]
    push_cast; constructor <;> linarith
  · rw [Nat.cast_ofNat, show (4 : ℝ) * Real.pi / 12 = Real.pi / 3 by ring, Real.sin_pi_div_three]
    dsimp only [sinBaseLo, sinBaseHi]; simp only [ratPairVal_mk]
    push_cast; constructor <;> linarith
  · rw [Nat.cast_ofNat, show (5 : ℝ) * Real.pi / 12 = Real.pi / 6 + Real.pi / 4 by ring,
      Real.sin_add, Real.sin_pi_div_six, Real.cos_pi_div_six,
      Real.sin_pi_div_four, Real.cos_pi_div_four,
      show 1 / 2 * (Real.sqrt 2 / 2) + Real.sqrt 3 / 2 * (Real.sqrt 2 / 2) =
        (Real.sqrt 6 + Real.sqrt 2) / 4 by linear_combination (1 / 4 : ℝ) * hs32]
    dsimp only [sinBaseLo, sinBaseHi]; simp only [ratPairVal_mk]
    push_cast; constructor <;> linarith
  · simp [show (6 : ℝ) * Real.pi / 12 = Real.pi / 2 by ring, sinBaseLo, sinBaseHi]

private lemma sin_nat_mul_pi_div_twelve_bounds (m : ℕ) :
    ratPairVal (sinPiDiv12Lo m) ≤ Real.sin ((m : ℝ) * Real.pi / 12) ∧
      Real.sin ((m : ℝ) * Real.pi / 12) ≤ ratPairVal (sinPiDiv12Hi m) := by
  have hdiv : m = m % 24 + 24 * (m / 24) := (Nat.mod_add_div m 24).symm
  have hper : Real.sin ((m : ℝ) * Real.pi / 12) =
      Real.sin (((m % 24 : ℕ) : ℝ) * Real.pi / 12) := by
    have harg : (m : ℝ) * Real.pi / 12 =
        ((m % 24 : ℕ) : ℝ) * Real.pi / 12 + ((m / 24 : ℕ) : ℝ) * (2 * Real.pi) := by
      conv_lhs => rw [hdiv]
      push_cast; ring
    rw [harg, Real.sin_add_nat_mul_two_pi]
  rw [hper]
  dsimp only [sinPiDiv12Lo, sinPiDiv12Hi]
  set r := m % 24
  have hr24 : r < 24 := Nat.mod_lt m (by norm_num)
  split_ifs with h6 h12 h18
  · exact sinBase_bounds h6
  · rw [show (r : ℝ) * Real.pi / 12 = Real.pi - ((12 - r : ℕ) : ℝ) * Real.pi / 12 by
        rw [Nat.cast_sub (by omega : r ≤ 12)]; push_cast; ring, Real.sin_pi_sub]
    exact sinBase_bounds (by omega)
  · rw [show (r : ℝ) * Real.pi / 12 = ((r - 12 : ℕ) : ℝ) * Real.pi / 12 + Real.pi by
        rw [Nat.cast_sub (by omega : 12 ≤ r)]; push_cast; ring,
      Real.sin_add_pi, ratPairVal_rpNeg, ratPairVal_rpNeg]
    obtain ⟨hlo, hhi⟩ := sinBase_bounds (r := r - 12) (by omega)
    exact ⟨neg_le_neg hhi, neg_le_neg hlo⟩
  · rw [show (r : ℝ) * Real.pi / 12 = 2 * Real.pi - ((24 - r : ℕ) : ℝ) * Real.pi / 12 by
        rw [Nat.cast_sub (by omega : r ≤ 24)]; push_cast; ring,
      Real.sin_two_pi_sub, ratPairVal_rpNeg, ratPairVal_rpNeg]
    obtain ⟨hlo, hhi⟩ := sinBase_bounds (r := 24 - r) (by omega)
    exact ⟨neg_le_neg hhi, neg_le_neg hlo⟩

private def c2Weight : Fin 8 → RatPair
  | 0 => (19, 8) | 1 => (453, 50) | 2 => (9047, 1000) | 3 => (10419, 1000)
  | 4 => (2827, 200) | 5 => (8547, 500) | 6 => (17679, 1000) | 7 => (17713, 1000)

private lemma c2Weight_pos_den (i : Fin 8) : 0 < (c2Weight i).2 := by
  fin_cases i <;> decide

private def sumFin8 (g : Fin 8 → RatPair) : RatPair :=
  rpAdd (rpAdd (rpAdd (g 0) (g 1)) (rpAdd (g 2) (g 3)))
    (rpAdd (rpAdd (g 4) (g 5)) (rpAdd (g 6) (g 7)))

private lemma sumFin8_pos_den {g : Fin 8 → RatPair} (hg : ∀ i : Fin 8, 0 < (g i).2) :
    0 < (sumFin8 g).2 := by
  dsimp only [sumFin8]
  exact rpAdd_pos_den
    (rpAdd_pos_den (rpAdd_pos_den (hg 0) (hg 1)) (rpAdd_pos_den (hg 2) (hg 3)))
    (rpAdd_pos_den (rpAdd_pos_den (hg 4) (hg 5)) (rpAdd_pos_den (hg 6) (hg 7)))

private lemma ratPairVal_sumFin8 {g : Fin 8 → RatPair} (hg : ∀ i : Fin 8, 0 < (g i).2) :
    ratPairVal (sumFin8 g) = ∑ i : Fin 8, ratPairVal (g i) := by
  dsimp only [sumFin8]
  rw [Fin.sum_univ_eight,
    ratPairVal_rpAdd (rpAdd_pos_den (rpAdd_pos_den (hg 0) (hg 1)) (rpAdd_pos_den (hg 2) (hg 3)))
      (rpAdd_pos_den (rpAdd_pos_den (hg 4) (hg 5)) (rpAdd_pos_den (hg 6) (hg 7))),
    ratPairVal_rpAdd (rpAdd_pos_den (hg 0) (hg 1)) (rpAdd_pos_den (hg 2) (hg 3)),
    ratPairVal_rpAdd (rpAdd_pos_den (hg 4) (hg 5)) (rpAdd_pos_den (hg 6) (hg 7)),
    ratPairVal_rpAdd (hg 0) (hg 1), ratPairVal_rpAdd (hg 2) (hg 3),
    ratPairVal_rpAdd (hg 4) (hg 5), ratPairVal_rpAdd (hg 6) (hg 7)]
  ring

private def s2UpperQ (k : ℕ) : RatPair :=
  rpMul (1, k) (sumFin8 (fun i ↦
    rpMul (c2Weight i) (rpSub (sinPiDiv12Hi ((5 + i.val) * k)) (sinPiDiv12Lo ((4 + i.val) * k)))))

private lemma s2UpperQ_pos_den {k : ℕ} (hk : 1 ≤ k) : 0 < (s2UpperQ k).2 := by
  dsimp only [s2UpperQ]
  refine rpMul_pos_den hk (sumFin8_pos_den fun i ↦ rpMul_pos_den (c2Weight_pos_den i) ?_)
  exact rpSub_pos_den (sinPiDiv12_pos_den ((5 + i.val) * k)).2
    (sinPiDiv12_pos_den ((4 + i.val) * k)).1

private lemma s2UpperQ_le_one_check :
    ((List.range' 2 16).all (fun k ↦ rpLe (s2UpperQ k) (1, 1))) = true := by
  decide

private lemma s2UpperQ_one_le : rpLe (s2UpperQ 1) (-1543, 100) = true := by
  decide

/-- Second Arestov–Kondrat'ev bound (C.2): for all `n ≥ 2` and `a ∈ (1, fejerBound n]`,
`16.5 * a - 25.8011608 ≤ chi n a`. -/
theorem chi_ge_arestov_c2 {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    (33 / 2 : ℝ) * a - 258011608 / 10000000 ≤ chi n a := by
  rcases le_total a (17811 / 10000 : ℝ) with ha_low | ha_high
  · linarith [chi_ge_arestov_c1 hn ha]
  · let α : Fin 8 → ℝ := fun i ↦ ((4 + i.val : ℕ) : ℝ) * Real.pi / 12
    let β : Fin 8 → ℝ := fun i ↦ ((5 + i.val : ℕ) : ℝ) * Real.pi / 12
    let s : ℕ → ℝ := fun k ↦
      ∑ i : Fin 8, ratPairVal (c2Weight i) * ∫ φ in (α i)..(β i), Real.cos ((k : ℝ) * φ)
    have hw_nonneg : ∀ i : Fin 8, 0 ≤ ratPairVal (c2Weight i) := by
      intro i; fin_cases i <;> (dsimp only [c2Weight]; rw [ratPairVal_mk]; norm_num)
    have hαβ : ∀ i : Fin 8, α i ≤ β i := by
      intro i; dsimp only [α, β]
      have hle : ((4 + i.val : ℕ) : ℝ) ≤ ((5 + i.val : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [Real.pi_pos]
    have hs0 : s 0 = (48761 / 500 : ℝ) * (Real.pi / 12) := by
      dsimp only [s, α, β]
      simp only [Nat.cast_zero, zero_mul, Real.cos_zero, intervalIntegral.integral_const,
        smul_eq_mul, mul_one]
      rw [Fin.sum_univ_eight]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
        show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
        show (7 : Fin 8).val = 7 from rfl, c2Weight, ratPairVal_mk]
      norm_num; ring
    have hs_pos : ∀ {k : ℕ}, 1 ≤ k →
        s k = (1 / (k : ℝ)) * ∑ i : Fin 8, ratPairVal (c2Weight i) *
          (Real.sin (((5 + i.val) * k : ℕ) * Real.pi / 12) -
            Real.sin (((4 + i.val) * k : ℕ) * Real.pi / 12)) := by
      intro k hk
      have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp only [s, α, β]; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hint : (∫ φ in (((4 + i.val : ℕ) : ℝ) * Real.pi / 12)..
            (((5 + i.val : ℕ) : ℝ) * Real.pi / 12), Real.cos ((k : ℝ) * φ)) =
          (Real.sin (((5 + i.val) * k : ℕ) * Real.pi / 12) -
            Real.sin (((4 + i.val) * k : ℕ) * Real.pi / 12)) / (k : ℝ) := by
        apply mul_left_cancel₀ hk_ne
        rw [intervalIntegral.mul_integral_comp_mul_left, integral_cos,
          show (k : ℝ) * (((5 + i.val : ℕ) : ℝ) * Real.pi / 12) =
            (((5 + i.val) * k : ℕ) : ℝ) * Real.pi / 12 by push_cast; ring,
          show (k : ℝ) * (((4 + i.val : ℕ) : ℝ) * Real.pi / 12) =
            (((4 + i.val) * k : ℕ) : ℝ) * Real.pi / 12 by push_cast; ring]
        field_simp [hk_ne]
      rw [hint]; ring
    have hs_le_upper : ∀ {k : ℕ}, 1 ≤ k → s k ≤ ratPairVal (s2UpperQ k) := by
      intro k hk
      rw [hs_pos hk]
      have hcast_sum : ratPairVal (s2UpperQ k) = (1 / (k : ℝ)) * ∑ i : Fin 8,
          ratPairVal (c2Weight i) * (ratPairVal (sinPiDiv12Hi ((5 + i.val) * k)) -
            ratPairVal (sinPiDiv12Lo ((4 + i.val) * k))) := by
        dsimp only [s2UpperQ]
        have hterm_den : ∀ i : Fin 8,
            0 < (rpMul (c2Weight i) (rpSub (sinPiDiv12Hi ((5 + i.val) * k))
              (sinPiDiv12Lo ((4 + i.val) * k)))).2 := fun i ↦
          rpMul_pos_den (c2Weight_pos_den i)
            (rpSub_pos_den (sinPiDiv12_pos_den ((5 + i.val) * k)).2
              (sinPiDiv12_pos_den ((4 + i.val) * k)).1)
        have hsum := sumFin8_pos_den hterm_den
        rw [ratPairVal_rpMul (by omega : 0 < (1, k).2) hsum, ratPairVal_sumFin8 hterm_den]
        have h1k : ratPairVal (1, k) = 1 / (k : ℝ) := by simp
        rw [h1k]; congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [ratPairVal_rpMul (c2Weight_pos_den i)
            (rpSub_pos_den (sinPiDiv12_pos_den ((5 + i.val) * k)).2
              (sinPiDiv12_pos_den ((4 + i.val) * k)).1),
          ratPairVal_rpSub (sinPiDiv12_pos_den ((5 + i.val) * k)).2
            (sinPiDiv12_pos_den ((4 + i.val) * k)).1]
      rw [hcast_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg i)
      linarith [(sin_nat_mul_pi_div_twelve_bounds ((5 + i.val) * k)).2,
        (sin_nat_mul_pi_div_twelve_bounds ((4 + i.val) * k)).1]
    have hpos_func : ∀ f ∈ normalizedCosinePolySet n a,
        0 ≤ s 0 + a * s 1 + ∑ k ∈ Finset.Icc 2 n, cosineCoeff k f * s k := by
      intro f hf
      rw [mem_normalizedCosinePolySet_iff, mem_cosinePolySet_iff] at hf
      rcases hf with ⟨⟨hpoly, _, _, _, hf_nonneg⟩, ha0, ha1⟩
      have hS_nonneg : 0 ≤ ∑ i : Fin 8, ratPairVal (c2Weight i) * ∫ φ in (α i)..(β i), f φ :=
        Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw_nonneg i)
          (intervalIntegral.integral_nonneg (hαβ i) fun φ _ ↦ hf_nonneg φ)
      have hS_eq : (∑ i : Fin 8, ratPairVal (c2Weight i) * ∫ φ in (α i)..(β i), f φ) =
          ∑ k ∈ Finset.range (n + 1), cosineCoeff k f * s k := by
        have hterm : ∀ i : Fin 8, ratPairVal (c2Weight i) * (∫ φ in (α i)..(β i), f φ) =
            ∑ k ∈ Finset.range (n + 1), cosineCoeff k f *
              (ratPairVal (c2Weight i) * ∫ φ in (α i)..(β i), Real.cos ((k : ℝ) * φ)) := by
          intro i
          have hfn : f = fun φ ↦
              ∑ k ∈ Finset.range (n + 1), cosineCoeff k f * Real.cos ((k : ℝ) * φ) :=
            funext hpoly.eq_sum_cosineCoeff
          have hint : ∀ k ∈ Finset.range (n + 1),
              IntervalIntegrable (fun φ ↦ cosineCoeff k f * Real.cos ((k : ℝ) * φ))
                MeasureTheory.volume (α i) (β i) :=
            fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _
          conv_lhs => rw [hfn]
          rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]; ring
        simp_rw [hterm]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
      have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        ha0, ha1, one_mul] at hS_eq
      linarith
    have hsk_le : ∀ k ∈ Finset.Icc 2 n, s k ≤ 1 := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      rcases lt_or_ge k 18 with hk18 | hk18
      · have hmem : k ∈ List.range' 2 16 := List.mem_range'.mpr ⟨k - 2, by omega, by omega⟩
        have hq : ratPairVal (s2UpperQ k) ≤ ratPairVal (1, 1) :=
          rpLe_sound (s2UpperQ_pos_den (by omega)) zero_lt_one
            (List.all_eq_true.mp s2UpperQ_le_one_check k hmem)
        have h1 : ratPairVal (1, 1) = 1 := by norm_num
        exact (hs_le_upper (by omega)).trans (hq.trans h1.le)
      · rw [hs_pos (by omega)]
        let b : ℕ → ℝ := fun j ↦ Real.sin (((4 + j) * k : ℕ) * Real.pi / 12)
        have hb8 : b 8 = 0 := by
          dsimp only [b]
          rw [show (((4 + 8) * k : ℕ) : ℝ) * Real.pi / 12 = (k : ℝ) * Real.pi by push_cast; ring,
            Real.sin_nat_mul_pi]
        have hsbp : (∑ i : Fin 8, ratPairVal (c2Weight i) * (b (i.val + 1) - b i.val)) =
            -(19 / 8 : ℝ) * b 0 - (6685 / 1000 : ℝ) * b 1 + (13 / 1000 : ℝ) * b 2 -
              (1372 / 1000 : ℝ) * b 3 - (3716 / 1000 : ℝ) * b 4 - (2959 / 1000 : ℝ) * b 5 -
              (585 / 1000 : ℝ) * b 6 - (34 / 1000 : ℝ) * b 7 +
              (17713 / 1000 : ℝ) * b 8 := by
          rw [Fin.sum_univ_eight]
          simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
            show (3 : Fin 8).val = 3 from rfl, show (4 : Fin 8).val = 4 from rfl,
            show (5 : Fin 8).val = 5 from rfl, show (6 : Fin 8).val = 6 from rfl,
            show (7 : Fin 8).val = 7 from rfl, c2Weight, ratPairVal_mk]
          norm_num; ring
        have hsum_eq : (∑ i : Fin 8, ratPairVal (c2Weight i) *
            (Real.sin (((5 + i.val) * k : ℕ) * Real.pi / 12) -
              Real.sin (((4 + i.val) * k : ℕ) * Real.pi / 12))) =
            ∑ i : Fin 8, ratPairVal (c2Weight i) * (b (i.val + 1) - b i.val) :=
          Finset.sum_congr rfl fun i _ ↦ by
            dsimp only [b]; rw [show 5 + i.val = 4 + (i.val + 1) by omega]
        rw [hsum_eq, hsbp, hb8, mul_zero, add_zero]
        have hb_neg : ∀ j, -1 ≤ b j := fun j ↦
          neg_le_of_abs_le (Real.abs_sin_le_one (((4 + j) * k : ℕ) * Real.pi / 12))
        have hb2 : b 2 ≤ 1 := Real.sin_le_one _
        have htv : -(19 / 8 : ℝ) * b 0 - (6685 / 1000 : ℝ) * b 1 + (13 / 1000 : ℝ) * b 2 -
            (1372 / 1000 : ℝ) * b 3 - (3716 / 1000 : ℝ) * b 4 - (2959 / 1000 : ℝ) * b 5 -
            (585 / 1000 : ℝ) * b 6 - (34 / 1000 : ℝ) * b 7 ≤ 17739 / 1000 := by
          linarith [hb_neg 0, hb_neg 1, hb2, hb_neg 3, hb_neg 4, hb_neg 5, hb_neg 6, hb_neg 7]
        have hk_real : (18 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk18
        rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < k)]
        linarith
    have hmain := chi_ge_of_pos_functional hn ha hpos_func hsk_le
    have hs1_le : s 1 ≤ -1543 / 100 := by
      have hq := rpLe_sound (s2UpperQ_pos_den le_rfl) (by norm_num) s2UpperQ_one_le
      have hr : ratPairVal (-1543, 100) = -1543 / 100 := by rw [ratPairVal_mk]; norm_num
      exact (hs_le_upper le_rfl).trans (hq.trans hr.le)
    have hpi : Real.pi < 3141593 / 1000000 := by
      have hd6 := Real.pi_lt_d6; norm_num at hd6; exact hd6
    have ha_lt : a < 2 := ha.2.trans_lt (fejerBound_lt_two n)
    rw [hs0] at hmain
    nlinarith

/-- Combined Arestov–Kondrat'ev inequalities (C.1 and C.2) for `chi n a` across all `n ≥ 2` and
`a ∈ (1, fejerBound n]`. -/
theorem chi_arestov_bounds {n : ℕ} (hn : 2 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (fejerBound n)) :
    (58726781 / 10000000 : ℝ) * a - 68726781 / 10000000 ≤ chi n a ∧
      (33 / 2 : ℝ) * a - 258011608 / 10000000 ≤ chi n a :=
  ⟨chi_ge_arestov_c1 hn ha, chi_ge_arestov_c2 hn ha⟩

/-! ### Part 3: Ratio Monotonicity, `fejerBound` Enclosures, and Interval Pruning -/

private lemma arestovRatio_cross_diff (A B u₁ u₂ : ℝ) :
    (A * u₂ ^ 2 - B) * (u₁ - 1) ^ 2 - (A * u₁ ^ 2 - B) * (u₂ - 1) ^ 2 =
      (u₂ - u₁) * ((u₁ - 1) * (B - A * u₂) + (u₂ - 1) * (B - A * u₁)) := by
  ring

private lemma arestovRatio_anti_of_sqrt_bound {A B a₁ a₂ : ℝ} (ha₁ : 1 < a₁) (ha₁₂ : a₁ ≤ a₂)
    (h1 : A * Real.sqrt a₁ ≥ B) (h2 : A * Real.sqrt a₂ ≥ B) :
    (A * a₂ - B) / (Real.sqrt a₂ - 1) ^ 2 ≤ (A * a₁ - B) / (Real.sqrt a₁ - 1) ^ 2 := by
  set u₁ := Real.sqrt a₁
  set u₂ := Real.sqrt a₂
  have hu₁ : 1 < u₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha₁
  have hu₁₂ : u₁ ≤ u₂ := Real.sqrt_le_sqrt ha₁₂
  have hd₁ : 0 < (u₁ - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd₂ : 0 < (u₂ - 1) ^ 2 := sq_pos_of_pos (by linarith)
  rw [div_le_div_iff₀ hd₂ hd₁, ← Real.sq_sqrt (by linarith : 0 ≤ a₁),
    ← Real.sq_sqrt (by linarith : 0 ≤ a₂), ← sub_nonpos, arestovRatio_cross_diff]
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith)
    (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)))

/-- Antitonicity of `(A * a - B) / (√a - 1)^2` on `(1, ∞)` when `0 ≤ A` and `B ≤ A`. -/
theorem arestovRatio_anti_of_le {A B a₁ a₂ : ℝ} (hA : 0 ≤ A) (hBA : B ≤ A)
    (ha₁ : 1 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    (A * a₂ - B) / (Real.sqrt a₂ - 1) ^ 2 ≤ (A * a₁ - B) / (Real.sqrt a₁ - 1) ^ 2 := by
  have hu₁ : 1 < Real.sqrt a₁ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha₁
  have hu₁₂ : Real.sqrt a₁ ≤ Real.sqrt a₂ := Real.sqrt_le_sqrt ha₁₂
  exact arestovRatio_anti_of_sqrt_bound ha₁ ha₁₂ (by nlinarith) (by nlinarith)

/-- Antitonicity of `(A * a - B) / (√a - 1)^2` above its peak `(B / A)^2 ≤ a₁` for `0 < A`. -/
theorem arestovRatio_anti_above_peak {A B a₁ a₂ : ℝ} (hA : 0 < A) (hpeak : (B / A) ^ 2 ≤ a₁)
    (ha₁ : 1 < a₁) (ha₁₂ : a₁ ≤ a₂) :
    (A * a₂ - B) / (Real.sqrt a₂ - 1) ^ 2 ≤ (A * a₁ - B) / (Real.sqrt a₁ - 1) ^ 2 := by
  have hu₁₂ : Real.sqrt a₁ ≤ Real.sqrt a₂ := Real.sqrt_le_sqrt ha₁₂
  have hBu₁ : B ≤ A * Real.sqrt a₁ := by
    rcases le_or_gt B 0 with hB | hB
    · have : 0 ≤ Real.sqrt a₁ := Real.sqrt_nonneg _
      nlinarith
    · linarith [(div_le_iff₀ hA).mp (Real.le_sqrt_of_sq_le hpeak)]
  exact arestovRatio_anti_of_sqrt_bound ha₁ ha₁₂ hBu₁ (by nlinarith)

/-- Monotonicity of `(A * a - B) / (√a - 1)^2` below its peak `a₂ ≤ (B / A)^2` for `0 < A < B`. -/
theorem arestovRatio_mono_below_peak {A B a₁ a₂ : ℝ} (hA : 0 < A) (hAB : A < B)
    (ha₁ : 1 < a₁) (ha₁₂ : a₁ ≤ a₂) (hpeak : a₂ ≤ (B / A) ^ 2) :
    (A * a₁ - B) / (Real.sqrt a₁ - 1) ^ 2 ≤ (A * a₂ - B) / (Real.sqrt a₂ - 1) ^ 2 := by
  set u₁ := Real.sqrt a₁
  set u₂ := Real.sqrt a₂
  have hu₁ : 1 < u₁ := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha₁
  have hu₁₂ : u₁ ≤ u₂ := Real.sqrt_le_sqrt ha₁₂
  have hd₁ : 0 < (u₁ - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hd₂ : 0 < (u₂ - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hu₂B : A * u₂ ≤ B := by
    have hdiv : u₂ ≤ B / A := (Real.sqrt_le_left (div_nonneg (by linarith) hA.le)).mpr hpeak
    linarith [(le_div_iff₀ hA).mp hdiv]
  rw [div_le_div_iff₀ hd₁ hd₂, ← Real.sq_sqrt (by linarith : 0 ≤ a₁),
    ← Real.sq_sqrt (by linarith : 0 ≤ a₂), ← sub_nonneg, arestovRatio_cross_diff]
  exact mul_nonneg (by linarith)
    (add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by linarith) (by nlinarith)))

/-- Monotonicity of `fejerBound` with respect to degree `m ≤ n`. -/
theorem fejerBound_mono {m n : ℕ} (hmn : m ≤ n) : fejerBound m ≤ fejerBound n := by
  rw [fejerBound_def, fejerBound_def]
  have hle : Real.pi / ((n : ℝ) + 2) ≤ Real.pi / ((m : ℝ) + 2) :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      (by linarith [show (m : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hmn])
  linarith [Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])) hle]

/-- Strict monotonicity of `fejerBound` with respect to degree `m < n`. -/
theorem fejerBound_strictMono {m n : ℕ} (hmn : m < n) : fejerBound m < fejerBound n := by
  rw [fejerBound_def, fejerBound_def]
  have hlt : Real.pi / ((n : ℝ) + 2) < Real.pi / ((m : ℝ) + 2) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity)
      (by linarith [show (m : ℝ) < (n : ℝ) from Nat.cast_lt.mpr hmn])
  linarith [Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity)
    (div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) m])) hlt]

/-- Closed-form identity `fejerBound 4 = √3`. -/
theorem fejerBound_four_eq : fejerBound 4 = Real.sqrt 3 := by
  rw [fejerBound_def, show ((4 : ℕ) : ℝ) + 2 = 6 by norm_num, Real.cos_pi_div_six]; ring

/-- Sharp 7-decimal rational enclosure `1.7320508 < fejerBound 4 < 1.7320509`. -/
theorem fejerBound_four_bounds :
    (17320508 / 10000000 : ℝ) < fejerBound 4 ∧ fejerBound 4 < 17320509 / 10000000 := by
  rw [fejerBound_four_eq]
  exact ⟨Real.lt_sqrt_of_sq_lt (by norm_num), (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)⟩

/-- Sharp rational enclosure `fejerBound 5 ∈ (1.801937, 1.8019378)` obtained via the exact minimal
cubic `u^3 - u^2 - 2 u + 1 = 0` of `u = 2 cos(π / 7)`. -/
theorem fejerBound_five_mem_Ioo :
    fejerBound 5 ∈ Set.Ioo (1801937 / 1000000 : ℝ) (18019378 / 10000000) := by
  set θ := Real.pi / 7
  set u := fejerBound 5
  have hu_def : u = 2 * Real.cos θ := by dsimp only [u, θ]; rw [fejerBound_def]; norm_num
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp only [θ]; positivity)
      (by dsimp only [θ]; linarith [Real.pi_pos])
  have hsin_eq : Real.sin (4 * θ) = Real.sin (3 * θ) := by
    rw [show 4 * θ = Real.pi - 3 * θ by dsimp only [θ]; ring, Real.sin_pi_sub]
  have hsin4 : Real.sin (4 * θ) = Real.sin θ * (u ^ 3 - 2 * u) := by
    rw [show 4 * θ = 2 * (2 * θ) by ring, Real.sin_two_mul, Real.sin_two_mul,
      Real.cos_two_mul, hu_def]; ring
  have hsin3 : Real.sin (3 * θ) = Real.sin θ * (u ^ 2 - 1) := by
    rw [show 3 * θ = 2 * θ + θ by ring, Real.sin_add, Real.sin_two_mul,
      Real.cos_two_mul, hu_def]; ring
  have hcubic : u ^ 3 - u ^ 2 - 2 * u + 1 = 0 := by
    have hmul : Real.sin θ * (u ^ 3 - 2 * u) = Real.sin θ * (u ^ 2 - 1) := by
      rw [← hsin4, ← hsin3, hsin_eq]
    linarith [mul_left_cancel₀ hsin_pos.ne' hmul]
  have hu_gt : (17 / 10 : ℝ) < u := by
    linarith [fejerBound_mono (m := 4) (n := 5) (by norm_num), fejerBound_four_bounds.1]
  constructor
  · let r₁ : ℝ := 1801937 / 1000000
    have hr₁ : r₁ ^ 3 - r₁ ^ 2 - 2 * r₁ + 1 < 0 := by dsimp only [r₁]; norm_num
    have hfac : (u - r₁) * (u ^ 2 + (r₁ - 1) * u + r₁ ^ 2 - r₁ - 2) =
        (u ^ 3 - u ^ 2 - 2 * u + 1) - (r₁ ^ 3 - r₁ ^ 2 - 2 * r₁ + 1) := by ring
    have hpos_q : 0 < u ^ 2 + (r₁ - 1) * u + r₁ ^ 2 - r₁ - 2 := by dsimp only [r₁]; nlinarith
    nlinarith
  · let r₂ : ℝ := 18019378 / 10000000
    have hr₂ : 0 < r₂ ^ 3 - r₂ ^ 2 - 2 * r₂ + 1 := by dsimp only [r₂]; norm_num
    have hfac : (r₂ - u) * (u ^ 2 + (r₂ - 1) * u + r₂ ^ 2 - r₂ - 2) =
        (r₂ ^ 3 - r₂ ^ 2 - 2 * r₂ + 1) - (u ^ 3 - u ^ 2 - 2 * u + 1) := by ring
    have hpos_q : 0 < u ^ 2 + (r₂ - 1) * u + r₂ ^ 2 - r₂ - 2 := by dsimp only [r₂]; nlinarith
    nlinarith

/-- Closed-form identity `fejerBound 6 = √(2 + √2)`. -/
theorem fejerBound_six_eq : fejerBound 6 = Real.sqrt (2 + Real.sqrt 2) := by
  rw [fejerBound_def, show ((6 : ℕ) : ℝ) + 2 = 8 by norm_num, Real.cos_pi_div_eight]; ring

/-- Strict lower bound `1.8231801 < fejerBound 6`. -/
theorem fejerBound_six_gt : (18231801 / 10000000 : ℝ) < fejerBound 6 := by
  rw [fejerBound_six_eq]
  have hs2 : (141 / 100 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  exact Real.lt_sqrt_of_sq_lt (by linarith)

/-- Strict lower bound `1.8231801 < fejerBound n` for every `n ≥ 6`. -/
theorem fejerBound_ge_six_gt {n : ℕ} (hn : 6 ≤ n) :
    (18231801 / 10000000 : ℝ) < fejerBound n :=
  fejerBound_six_gt.trans_le (fejerBound_mono hn)

/-- Strict lower bound `1.8191095 < fejerBound 8`. -/
theorem fejerBound_eight_gt : (18191095 / 10000000 : ℝ) < fejerBound 8 := by
  linarith [fejerBound_ge_six_gt (n := 8) (by norm_num)]

private lemma lt_arestovRatio_of_sq_lt {A B a K : ℝ} (ha : 1 < a) (hK : 0 < K)
    (hsq : (K * (a + 1) + B - A * a) ^ 2 < 4 * K ^ 2 * a) :
    K < (A * a - B) / (Real.sqrt a - 1) ^ 2 := by
  set u := Real.sqrt a
  have hu : 1 < u := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha
  have hu_sq : u ^ 2 = a := Real.sq_sqrt (by linarith)
  rw [lt_div_iff₀ (sq_pos_of_pos (by linarith : 0 < u - 1))]
  have h2Ku : 0 < 2 * K * u := by positivity
  have hlt : K * (a + 1) + B - A * a < 2 * K * u := by
    by_contra! hge
    nlinarith [pow_le_pow_left₀ h2Ku.le hge 2, hu_sq]
  nlinarith [hu_sq]

/-- Degree-4 left pruning bound: for `a ∈ (1, 1.5597515]`,
`36.919992 < chi 4 a / (√a - 1)^2`. -/
theorem chi_ratio_gt_four_left {a : ℝ} (ha : a ∈ Set.Ioc 1 (15597515 / 10000000)) :
    (36919992 / 1000000 : ℝ) < chi 4 a / (Real.sqrt a - 1) ^ 2 := by
  have hfej : a ∈ Set.Ioc 1 (fejerBound 4) :=
    ⟨ha.1, ha.2.trans (by linarith [fejerBound_four_bounds.1])⟩
  have hd : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha.1))
  rcases le_total a (15275169 / 10000000 : ℝ) with h1 | h2
  · exact (lt_arestovRatio_of_sq_lt (A := 2) (B := 1) (a := 15275169 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_of_le (by norm_num) (by norm_num) ha.1 h1).trans
        (div_le_div_of_nonneg_right (chi_ge_two_mul_sub_one (by norm_num) hfej) hd.le))
  · exact (lt_arestovRatio_of_sq_lt (A := 58726781 / 10000000) (B := 68726781 / 10000000)
        (a := 15597515 / 10000000) (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_above_peak (by norm_num) (by
          have hp : ((68726781 / 10000000 : ℝ) / (58726781 / 10000000)) ^ 2 ≤
              15275169 / 10000000 := by norm_num
          linarith) ha.1 ha.2).trans
        (div_le_div_of_nonneg_right (chi_ge_arestov_c1 (by norm_num) hfej) hd.le))

/-- Left pruning bound for all `n ≥ 5`: for `a ∈ (1, 1.6456659]`,
`34.899226 < chi n a / (√a - 1)^2`. -/
theorem chi_ratio_gt_five_left {n : ℕ} (hn : 5 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Ioc 1 (16456659 / 10000000)) :
    (34899226 / 1000000 : ℝ) < chi n a / (Real.sqrt a - 1) ^ 2 := by
  have hfej : a ∈ Set.Ioc 1 (fejerBound n) :=
    ⟨ha.1, ha.2.trans (by linarith [fejerBound_five_mem_Ioo.1, fejerBound_mono hn])⟩
  have hd : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha.1))
  rcases le_total a (15510971 / 10000000 : ℝ) with h1 | h2
  · exact (lt_arestovRatio_of_sq_lt (A := 2) (B := 1) (a := 15510971 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_of_le (by norm_num) (by norm_num) ha.1 h1).trans
        (div_le_div_of_nonneg_right (chi_ge_two_mul_sub_one (by omega) hfej) hd.le))
  · exact (lt_arestovRatio_of_sq_lt (A := 58726781 / 10000000) (B := 68726781 / 10000000)
        (a := 16456659 / 10000000) (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_above_peak (by norm_num) (by
          have hp : ((68726781 / 10000000 : ℝ) / (58726781 / 10000000)) ^ 2 ≤
              15510971 / 10000000 := by norm_num
          linarith) ha.1 ha.2).trans
        (div_le_div_of_nonneg_right (chi_ge_arestov_c1 (by omega) hfej) hd.le))

/-- Right pruning bound for all `n ≥ 6`: for `a ∈ [1.8231801, fejerBound n]`,
`34.89923 < chi n a / (√a - 1)^2`. -/
theorem chi_ratio_gt_six_right {n : ℕ} (hn : 6 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (18231801 / 10000000) (fejerBound n)) :
    (3489923 / 100000 : ℝ) < chi n a / (Real.sqrt a - 1) ^ 2 := by
  have ha1 : 1 < a := by linarith [ha.1]
  have ha_lt2 : a ≤ ((258011608 / 10000000 : ℝ) / (33 / 2)) ^ 2 :=
    (ha.2.trans (fejerBound_lt_two n).le).trans (by norm_num)
  have hd : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha1))
  exact (lt_arestovRatio_of_sq_lt (A := 33 / 2) (B := 258011608 / 10000000)
      (a := 18231801 / 10000000) (by norm_num) (by norm_num) (by norm_num)).trans_le
    ((arestovRatio_mono_below_peak (by norm_num) (by norm_num) (by norm_num) ha.1 ha_lt2).trans
      (div_le_div_of_nonneg_right (chi_ge_arestov_c2 (by omega) ⟨ha1, ha.2⟩) hd.le))

/-- Right pruning bound for all `n ≥ 6` at the uniform `34.899226` threshold matching
`chi_ratio_gt_five_left`. -/
theorem chi_ratio_gt_six_right' {n : ℕ} (hn : 6 ≤ n) {a : ℝ}
    (ha : a ∈ Set.Icc (18231801 / 10000000) (fejerBound n)) :
    (34899226 / 1000000 : ℝ) < chi n a / (Real.sqrt a - 1) ^ 2 := by
  linarith [chi_ratio_gt_six_right hn ha]

/-- Degree-8 left pruning bound: for `a ∈ (1, 1.6566924]`,
`34.649489 < chi 8 a / (√a - 1)^2`. -/
theorem chi_ratio_gt_eight_left {a : ℝ} (ha : a ∈ Set.Ioc 1 (16566924 / 10000000)) :
    (34649489 / 1000000 : ℝ) < chi 8 a / (Real.sqrt a - 1) ^ 2 := by
  have hfej : a ∈ Set.Ioc 1 (fejerBound 8) :=
    ⟨ha.1, ha.2.trans (by linarith [fejerBound_eight_gt])⟩
  have hd : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha.1))
  rcases le_total a (15542038 / 10000000 : ℝ) with h1 | h2
  · exact (lt_arestovRatio_of_sq_lt (A := 2) (B := 1) (a := 15542038 / 10000000)
        (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_of_le (by norm_num) (by norm_num) ha.1 h1).trans
        (div_le_div_of_nonneg_right (chi_ge_two_mul_sub_one (by norm_num) hfej) hd.le))
  · exact (lt_arestovRatio_of_sq_lt (A := 58726781 / 10000000) (B := 68726781 / 10000000)
        (a := 16566924 / 10000000) (by norm_num) (by norm_num) (by norm_num)).trans_le
      ((arestovRatio_anti_above_peak (by norm_num) (by
          have hp : ((68726781 / 10000000 : ℝ) / (58726781 / 10000000)) ^ 2 ≤
              15542038 / 10000000 := by norm_num
          linarith) ha.1 ha.2).trans
        (div_le_div_of_nonneg_right (chi_ge_arestov_c1 (by norm_num) hfej) hd.le))

/-- Degree-8 right pruning bound: for `a ∈ [1.8191095, fejerBound 8]`,
`34.649489 < chi 8 a / (√a - 1)^2`. -/
theorem chi_ratio_gt_eight_right {a : ℝ} (ha : a ∈ Set.Icc (18191095 / 10000000) (fejerBound 8)) :
    (34649489 / 1000000 : ℝ) < chi 8 a / (Real.sqrt a - 1) ^ 2 := by
  have ha1 : 1 < a := by linarith [ha.1]
  have ha_lt2 : a ≤ ((258011608 / 10000000 : ℝ) / (33 / 2)) ^ 2 :=
    (ha.2.trans (fejerBound_lt_two 8).le).trans (by norm_num)
  have hd : 0 < (Real.sqrt a - 1) ^ 2 :=
    sq_pos_of_pos (sub_pos.mpr (by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ha1))
  exact (lt_arestovRatio_of_sq_lt (A := 33 / 2) (B := 258011608 / 10000000)
      (a := 18191095 / 10000000) (by norm_num) (by norm_num) (by norm_num)).trans_le
    ((arestovRatio_mono_below_peak (by norm_num) (by norm_num) (by norm_num) ha.1 ha_lt2).trans
      (div_le_div_of_nonneg_right (chi_ge_arestov_c2 (by norm_num) ⟨ha1, ha.2⟩) hd.le))

/-- Infimum interval-pruning identity: if `sInf (F '' (1, B]) < M` and `F ≥ M` on both `(1, L]`
and `[U, B]` (when `U < B`), then `sInf (F '' (1, B]) = sInf (F '' [L, U])`. -/
theorem csInf_image_Ioc_eq_Icc_of_pruning {F : ℝ → ℝ} {B L U M : ℝ}
    (h1L : 1 < L) (hLU : L ≤ U) (hUB : U ≤ B)
    (hbdd : BddBelow (F '' Set.Ioc 1 B))
    (hV : sInf (F '' Set.Ioc 1 B) < M)
    (hleft : ∀ a ∈ Set.Ioc 1 L, M ≤ F a)
    (hright : ∀ a ∈ Set.Icc U B, U < B → M ≤ F a) :
    sInf (F '' Set.Ioc 1 B) = sInf (F '' Set.Icc L U) := by
  have hsub : Set.Icc L U ⊆ Set.Ioc 1 B := fun a ha ↦ ⟨h1L.trans_le ha.1, ha.2.trans hUB⟩
  have hle : sInf (F '' Set.Ioc 1 B) ≤ sInf (F '' Set.Icc L U) :=
    csInf_le_csInf hbdd ⟨F L, L, ⟨le_rfl, hLU⟩, rfl⟩ (Set.image_mono hsub)
  have hmin : min M (sInf (F '' Set.Icc L U)) ≤ sInf (F '' Set.Ioc 1 B) := by
    refine le_csInf ⟨F L, L, hsub ⟨le_rfl, hLU⟩, rfl⟩ ?_
    rintro _ ⟨a, ha, rfl⟩
    rcases lt_or_ge a L with haL | hLa
    · exact (min_le_left _ _).trans (hleft a ⟨ha.1, haL.le⟩)
    · rcases le_or_gt a U with haU | hUa
      · exact (min_le_right _ _).trans
          (csInf_le (hbdd.mono (Set.image_mono hsub)) ⟨a, ⟨hLa, haU⟩, rfl⟩)
      · exact (min_le_left _ _).trans (hright a ⟨hUa.le, ha.2⟩ (hUa.trans_le ha.2))
  rcases min_le_iff.mp hmin with hMV | hWV
  · linarith
  · exact le_antisymm hle hWV

end Papers.arxiv_2411_01385

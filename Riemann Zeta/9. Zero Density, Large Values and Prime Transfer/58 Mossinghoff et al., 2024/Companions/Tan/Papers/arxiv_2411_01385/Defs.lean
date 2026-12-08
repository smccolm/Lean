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

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Order.Interval.Set.Infinite

/-!
# Cosine Polynomials, Chebyshev Representations, and Extremal Functionals

This module defines the trigonometric cosine polynomial carrier, Fourier cosine coefficient
extraction on `[0, 2π]`, unique Chebyshev algebraic polynomial representations on `[-1, 1]`,
admissible nonnegative cosine polynomial classes, double cosine roots, and extremal functionals
associated with classical zero-free regions of the Riemann zeta function.

## Main declarations

* Trigonometric cosine polynomials: `trigCosinePoly`, `IsCosinePoly`, `IsCosinePoly.continuous`,
  `IsCosinePoly.periodic`, `IsCosinePoly.even`, `IsCosinePoly.mono`, `isCosinePoly_const`,
  `isCosinePoly_cos_nat_mul`, `IsCosinePoly.add`, `IsCosinePoly.sub`, `IsCosinePoly.smul`,
  `IsCosinePoly.mul_cos`, `IsCosinePoly.mul_cos_add_const`.
* Fourier cosine coefficients and orthogonality: `cosineCoeff`,
  `integral_cos_nat_mul_zero_two_pi`, `integral_cos_nat_mul_cos_nat_mul_zero_two_pi`,
  `cosineCoeff_trigCosinePoly_lt`, `cosineCoeff_trigCosinePoly_fin`,
  `cosineCoeff_trigCosinePoly_gt`, `IsCosinePoly.eq_sum_cosineCoeff`,
  `IsCosinePoly.ext_cosineCoeff`, `cosineCoeff_add_mul_cos_add_const`,
  `cosineCoeff_mul_cos_zero`, `cosineCoeff_mul_cos_one`, `cosineCoeff_mul_cos_ge_two`.
* Chebyshev algebraic polynomial representation: `chebyshevPoly`,
  `IsCosinePoly.eval_chebyshevPoly_cos`, `IsCosinePoly.eval_chebyshevPoly_of_mem_Icc`,
  `natDegree_chebyshevPoly_le`, `IsCosinePoly.eq_chebyshevPoly_of_eval_cos`,
  `chebyshevPoly_eq_of_isCosinePoly`, `isCosinePoly_eval_cos_of_natDegree_le`,
  `chebyshevPoly_eval_cos_of_natDegree_le`.
* Admissible classes, double roots, and extremal functionals: `HasDoubleCosineRoot`,
  `hasDoubleCosineRoot_iff_exists_Ico_two_pi`, `cosinePolySet`, `cosinePolyZeroSet`,
  `vFunctional`, `VConst`, `VInf`, `fejerBound`, `normalizedCosinePolySet`, `chi`,
  `mem_cosinePolyZeroSet_two_cos_add_one_sq`, `cosinePolyZeroSet_nonempty`,
  `cosinePolySet_nonempty`, `VConst_anti`, `VInf_le_VConst`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 1 (`\label{sec1}`, lines 108--165): admissible set $C_n$
  (`cosinePolySet`), functional $v(f)$ (`vFunctional`),
  extremal constants $V_n$ (`VConst`) and $V$ (`VInf`), Fejér bound $A(n)$ (`fejerBound`),
  normalized slice (`normalizedCosinePolySet`), and $\chi_n(a)$ (`chi`).
* `arXiv:2411.01385v2`, Section 2.1 (`\label{df2.1}`, lines 371--382): double-root admissible subset
  $C_n^0$ (`cosinePolyZeroSet`) and `HasDoubleCosineRoot`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_01385

open scoped Polynomial

/-! ### Part 1: Trigonometric Cosine Polynomials and Algebraic Closure -/

/-- The cosine polynomial `∑_{k = 0}^n a_k cos(k φ)` of formal degree `n` with coefficient vector
`a : Fin (n + 1) → ℝ`. -/
noncomputable def trigCosinePoly (n : ℕ) (a : Fin (n + 1) → ℝ) (φ : ℝ) : ℝ :=
  ∑ k : Fin (n + 1), a k * Real.cos ((k : ℝ) * φ)

theorem trigCosinePoly_def (n : ℕ) (a : Fin (n + 1) → ℝ) :
    trigCosinePoly n a = fun φ ↦ ∑ k : Fin (n + 1), a k * Real.cos ((k : ℝ) * φ) := by
  rfl

@[simp, grind =]
theorem trigCosinePoly_apply (n : ℕ) (a : Fin (n + 1) → ℝ) (φ : ℝ) :
    trigCosinePoly n a φ = ∑ k : Fin (n + 1), a k * Real.cos ((k : ℝ) * φ) := by
  rfl

/-- Every trigonometric cosine polynomial is continuous on `ℝ`. -/
theorem continuous_trigCosinePoly (n : ℕ) (a : Fin (n + 1) → ℝ) :
    Continuous (trigCosinePoly n a) := by
  rw [trigCosinePoly_def]
  fun_prop

/-- Evaluating `trigCosinePoly n a` at `0` yields the sum of its coefficients. -/
theorem trigCosinePoly_zero (n : ℕ) (a : Fin (n + 1) → ℝ) :
    trigCosinePoly n a 0 = ∑ k : Fin (n + 1), a k := by
  simp

/-- Evaluating `trigCosinePoly n a` at `π` yields the alternating sum of its coefficients. -/
theorem trigCosinePoly_pi (n : ℕ) (a : Fin (n + 1) → ℝ) :
    trigCosinePoly n a Real.pi = ∑ k : Fin (n + 1), (-1 : ℝ) ^ (k : ℕ) * a k := by
  rw [trigCosinePoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.cos_nat_mul_pi, mul_comm]

/-- Every trigonometric cosine polynomial is an even function. -/
theorem trigCosinePoly_neg (n : ℕ) (a : Fin (n + 1) → ℝ) (φ : ℝ) :
    trigCosinePoly n a (-φ) = trigCosinePoly n a φ := by
  simp [mul_neg, Real.cos_neg]

/-- Every trigonometric cosine polynomial has period `2π`. -/
theorem trigCosinePoly_add_two_pi (n : ℕ) (a : Fin (n + 1) → ℝ) (φ : ℝ) :
    trigCosinePoly n a (φ + 2 * Real.pi) = trigCosinePoly n a φ := by
  rw [trigCosinePoly_apply, trigCosinePoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (k : ℝ) * (φ + 2 * Real.pi) = (k : ℝ) * φ + (k : ℕ) * (2 * Real.pi) := by ring
  rw [hmul, Real.cos_add_nat_mul_two_pi]

/-- Predicate asserting that `f : ℝ → ℝ` is representable as a cosine polynomial of degree at
most `n`. -/
def IsCosinePoly (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ a : Fin (n + 1) → ℝ, ∀ φ : ℝ, f φ = trigCosinePoly n a φ

theorem isCosinePoly_def (n : ℕ) (f : ℝ → ℝ) :
    IsCosinePoly n f = (∃ a : Fin (n + 1) → ℝ, ∀ φ : ℝ, f φ = trigCosinePoly n a φ) := by
  rfl

theorem isCosinePoly_iff {n : ℕ} {f : ℝ → ℝ} :
    IsCosinePoly n f ↔ ∃ a : Fin (n + 1) → ℝ, ∀ φ : ℝ, f φ = trigCosinePoly n a φ := by
  rfl

/-- `trigCosinePoly n a` is a cosine polynomial of degree at most `n`. -/
theorem isCosinePoly_trigCosinePoly (n : ℕ) (a : Fin (n + 1) → ℝ) :
    IsCosinePoly n (trigCosinePoly n a) := by
  exact ⟨a, fun _ ↦ rfl⟩

/-- Every cosine polynomial is continuous on `ℝ`. -/
theorem IsCosinePoly.continuous {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) : Continuous f := by
  obtain ⟨a, ha⟩ := hf
  have hfeq : f = trigCosinePoly n a := funext ha
  rw [hfeq]
  exact continuous_trigCosinePoly n a

/-- Every cosine polynomial is `2π`-periodic. -/
theorem IsCosinePoly.periodic {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    Function.Periodic f (2 * Real.pi) := by
  obtain ⟨a, ha⟩ := hf
  intro φ
  rw [ha (φ + 2 * Real.pi), ha φ, trigCosinePoly_add_two_pi]

/-- Every cosine polynomial is an even function. -/
theorem IsCosinePoly.even {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (φ : ℝ) :
    f (-φ) = f φ := by
  obtain ⟨a, ha⟩ := hf
  rw [ha (-φ), ha φ, trigCosinePoly_neg]

/-- Degree monotonicity for cosine polynomials: if `m ≤ n`, every cosine polynomial of degree at
most `m` is also a cosine polynomial of degree at most `n`. -/
theorem IsCosinePoly.mono {m n : ℕ} (hmn : m ≤ n) {f : ℝ → ℝ} (hf : IsCosinePoly m f) :
    IsCosinePoly n f := by
  obtain ⟨a, ha⟩ := hf
  let b : Fin (n + 1) → ℝ := fun k ↦ if hk : (k : ℕ) < m + 1 then a ⟨k, hk⟩ else 0
  refine ⟨b, fun φ ↦ ?_⟩
  let g : ℕ → ℝ := fun j ↦ (if hj : j < m + 1 then a ⟨j, hj⟩ else 0) * Real.cos ((j : ℝ) * φ)
  rw [ha φ, trigCosinePoly_apply, trigCosinePoly_apply]
  have hL : (∑ k : Fin (m + 1), a k * Real.cos ((k : ℝ) * φ)) = ∑ k : Fin (m + 1), g k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [g]
    rw [dite_eq_left k.isLt]
  have hR : (∑ k : Fin (n + 1), b k * Real.cos ((k : ℝ) * φ)) = ∑ k : Fin (n + 1), g k.val :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hL, hR, Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hmn)) fun j _ hjm ↦ ?_
  have hjlt : ¬ j < m + 1 := by simpa using hjm
  dsimp only [g]
  rw [dite_eq_right hjlt, zero_mul]

/-- Any constant function is a cosine polynomial of degree at most `n`. -/
theorem isCosinePoly_const (n : ℕ) (c : ℝ) : IsCosinePoly n (fun _ ↦ c) := by
  refine ⟨fun k ↦ if k = 0 then c else 0, fun φ ↦ ?_⟩
  dsimp only
  rw [trigCosinePoly_apply, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp
  · intro b _ hb0
    simp [hb0]
  · simp

/-- For `d ≤ n`, `φ ↦ cos(d φ)` is a cosine polynomial of degree at most `n`. -/
theorem isCosinePoly_cos_nat_mul {d n : ℕ} (hd : d ≤ n) :
    IsCosinePoly n (fun φ ↦ Real.cos ((d : ℝ) * φ)) := by
  let d₀ : Fin (n + 1) := ⟨d, Nat.lt_succ_of_le hd⟩
  refine ⟨fun k ↦ if k = d₀ then 1 else 0, fun φ ↦ ?_⟩
  dsimp only
  rw [trigCosinePoly_apply, Finset.sum_eq_single d₀]
  · simp [d₀]
  · intro b _ hbd
    simp [hbd]
  · simp

/-- Cosine polynomials of degree at most `n` are closed under pointwise addition. -/
theorem IsCosinePoly.add {n : ℕ} {f g : ℝ → ℝ} (hf : IsCosinePoly n f) (hg : IsCosinePoly n g) :
    IsCosinePoly n (fun φ ↦ f φ + g φ) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun k ↦ a k + b k, fun φ ↦ ?_⟩
  simp [ha φ, hb φ, add_mul, Finset.sum_add_distrib]

/-- Cosine polynomials of degree at most `n` are closed under pointwise subtraction. -/
theorem IsCosinePoly.sub {n : ℕ} {f g : ℝ → ℝ} (hf : IsCosinePoly n f) (hg : IsCosinePoly n g) :
    IsCosinePoly n (fun φ ↦ f φ - g φ) := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨fun k ↦ a k - b k, fun φ ↦ ?_⟩
  simp [ha φ, hb φ, sub_mul, Finset.sum_sub_distrib]

/-- Cosine polynomials of degree at most `n` are closed under real scalar multiplication. -/
theorem IsCosinePoly.smul {n : ℕ} (c : ℝ) {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    IsCosinePoly n (fun φ ↦ c * f φ) := by
  obtain ⟨a, ha⟩ := hf
  refine ⟨fun k ↦ c * a k, fun φ ↦ ?_⟩
  simp [ha φ, mul_assoc, Finset.mul_sum]

/-- Cosine polynomials of degree at most `n` are closed under adding a constant. -/
theorem IsCosinePoly.add_const {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (c : ℝ) :
    IsCosinePoly n (fun φ ↦ f φ + c) :=
  hf.add (isCosinePoly_const n c)

/-- Cosine polynomials of degree at most `n` are closed under subtracting a constant. -/
theorem IsCosinePoly.sub_const {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (c : ℝ) :
    IsCosinePoly n (fun φ ↦ f φ - c) :=
  hf.sub (isCosinePoly_const n c)

private lemma isCosinePoly_finset_sum {ι : Type*} (s : Finset ι) {n : ℕ} {F : ι → ℝ → ℝ}
    (hF : ∀ i ∈ s, IsCosinePoly n (F i)) :
    IsCosinePoly n (fun φ ↦ ∑ i ∈ s, F i φ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isCosinePoly_const n 0
  | @insert a s has ih =>
    have ha : IsCosinePoly n (F a) := hF a (Finset.mem_insert_self a s)
    have hs : IsCosinePoly n (fun φ ↦ ∑ i ∈ s, F i φ) :=
      ih (fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))
    simpa [Finset.sum_insert has] using ha.add hs

private lemma cos_mul_cos_eq_half_add (α β : ℝ) :
    Real.cos α * Real.cos β = (Real.cos (α + β) + Real.cos (α - β)) / 2 := by
  rw [Real.cos_add, Real.cos_sub]
  ring

/-- Multiplying a cosine polynomial of degree at most `m` by `cos φ` produces a cosine polynomial
of degree at most `m + 1`. -/
theorem IsCosinePoly.mul_cos {m : ℕ} {g : ℝ → ℝ} (hg : IsCosinePoly m g) :
    IsCosinePoly (m + 1) (fun φ ↦ Real.cos φ * g φ) := by
  obtain ⟨b, hb⟩ := hg
  have hterm : ∀ k : Fin (m + 1),
      IsCosinePoly (m + 1) (fun φ ↦ b k * (Real.cos φ * Real.cos ((k : ℝ) * φ))) := by
    intro ⟨k, hk⟩
    cases k with
    | zero =>
      have h1 : IsCosinePoly (m + 1) (fun φ ↦ Real.cos ((1 : ℕ) * φ)) :=
        isCosinePoly_cos_nat_mul (by omega)
      simpa using h1.smul (b ⟨0, hk⟩)
    | succ j =>
      have hprod : (fun φ ↦ Real.cos φ * Real.cos (((j + 1 : ℕ) : ℝ) * φ)) =
          fun φ ↦ (1 / 2 : ℝ) *
            (Real.cos (((j + 2 : ℕ) : ℝ) * φ) + Real.cos ((j : ℝ) * φ)) := by
        ext φ
        rw [mul_comm (Real.cos φ), cos_mul_cos_eq_half_add (((j + 1 : ℕ) : ℝ) * φ) φ]
        have h1 : ((j + 1 : ℕ) : ℝ) * φ + φ = ((j + 2 : ℕ) : ℝ) * φ := by push_cast; ring
        have h2 : ((j + 1 : ℕ) : ℝ) * φ - φ = (j : ℝ) * φ := by push_cast; ring
        rw [h1, h2]
        ring
      have hj1 : IsCosinePoly (m + 1) (fun φ ↦ Real.cos (((j + 2 : ℕ) : ℝ) * φ)) :=
        isCosinePoly_cos_nat_mul (by omega)
      have hj2 : IsCosinePoly (m + 1) (fun φ ↦ Real.cos ((j : ℝ) * φ)) :=
        isCosinePoly_cos_nat_mul (by omega)
      have hsum := (hj1.add hj2).smul (1 / 2 : ℝ)
      rw [← hprod] at hsum
      exact hsum.smul (b ⟨j + 1, hk⟩)
  have hall := isCosinePoly_finset_sum Finset.univ (fun k _ ↦ hterm k)
  obtain ⟨a, ha⟩ := hall
  refine ⟨a, fun φ ↦ ?_⟩
  dsimp only
  rw [hb φ, trigCosinePoly_apply, Finset.mul_sum, ← ha φ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Multiplying a cosine polynomial of degree at most `m` by `cos φ + c` produces a cosine
polynomial of degree at most `m + 1`. -/
theorem IsCosinePoly.mul_cos_add_const {m : ℕ} (c : ℝ) {g : ℝ → ℝ} (hg : IsCosinePoly m g) :
    IsCosinePoly (m + 1) (fun φ ↦ (Real.cos φ + c) * g φ) := by
  have h1 : IsCosinePoly (m + 1) (fun φ ↦ Real.cos φ * g φ) := hg.mul_cos
  have h2 : IsCosinePoly (m + 1) (fun φ ↦ c * g φ) := (hg.smul c).mono (Nat.le_succ m)
  have hsum := h1.add h2
  simpa [add_mul] using hsum

/-! ### Part 2: Fourier Cosine Coefficients and Orthogonality on `[0, 2π]` -/

/-- The `k`-th Fourier cosine coefficient of `f : ℝ → ℝ` on `[0, 2π]`, normalized so that
`cosineCoeff k (fun φ ↦ cos(k φ)) = 1` for every `k : ℕ`. -/
noncomputable def cosineCoeff (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  if k = 0 then
    (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ
  else
    Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((k : ℝ) * φ)

theorem cosineCoeff_def (k : ℕ) (f : ℝ → ℝ) :
    cosineCoeff k f =
      if k = 0 then
        (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ
      else
        Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((k : ℝ) * φ) := by
  rfl

theorem cosineCoeff_zero_def (f : ℝ → ℝ) :
    cosineCoeff 0 f = (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ := by
  rfl

theorem cosineCoeff_pos_def {k : ℕ} (hk : 0 < k) (f : ℝ → ℝ) :
    cosineCoeff k f = Real.pi⁻¹ * ∫ φ in (0 : ℝ)..(2 * Real.pi), f φ * Real.cos ((k : ℝ) * φ) := by
  rw [cosineCoeff_def]
  simp [hk.ne']

/-- Integral of `cos(m φ)` over `[0, 2π]` for `m : ℕ`: equals `2π` at `m = 0` and `0` otherwise. -/
theorem integral_cos_nat_mul_zero_two_pi (m : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ)) =
      if m = 0 then 2 * Real.pi else 0 := by
  split_ifs with hm
  · subst hm
    simp
  · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    have hmul : (m : ℝ) * (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ)) = 0 := by
      rw [intervalIntegral.mul_integral_comp_mul_left, mul_zero, integral_cos, Real.sin_zero,
        sub_zero]
      have harg : (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [harg, Real.sin_nat_mul_pi]
    exact (mul_eq_zero.mp hmul).resolve_left hm_ne

/-- Orthogonality of `cos(m φ)` and `cos(k φ)` over `[0, 2π]` for `m, k : ℕ`. -/
theorem integral_cos_nat_mul_cos_nat_mul_zero_two_pi (m k : ℕ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      if m = k then (if k = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hfun : (fun φ : ℝ ↦ Real.cos ((m : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) =
      fun φ : ℝ ↦ (1 / 2 : ℝ) *
        (Real.cos (((m + k : ℕ) : ℝ) * φ) +
          Real.cos (((Int.natAbs ((m : ℤ) - k) : ℕ) : ℝ) * φ)) := by
    ext φ
    rw [cos_mul_cos_eq_half_add]
    have hadd : (m : ℝ) * φ + (k : ℝ) * φ = ((m + k : ℕ) : ℝ) * φ := by push_cast; ring
    have hsub : Real.cos ((m : ℝ) * φ - (k : ℝ) * φ) =
        Real.cos (((Int.natAbs ((m : ℤ) - k) : ℕ) : ℝ) * φ) := by
      rcases le_total k m with hkm | hmk
      · have habs : Int.natAbs ((m : ℤ) - k) = m - k := by omega
        rw [habs, Nat.cast_sub hkm]
        ring_nf
      · have habs : Int.natAbs ((m : ℤ) - k) = k - m := by omega
        rw [habs, Nat.cast_sub hmk, ← Real.cos_neg]
        ring_nf
    rw [hadd, hsub]
    ring
  have hint1 : IntervalIntegrable (fun φ : ℝ ↦ Real.cos (((m + k : ℕ) : ℝ) * φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  have hint2 : IntervalIntegrable
      (fun φ : ℝ ↦ Real.cos (((Int.natAbs ((m : ℤ) - k) : ℕ) : ℝ) * φ))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [hfun, intervalIntegral.integral_const_mul, intervalIntegral.integral_add hint1 hint2,
    integral_cos_nat_mul_zero_two_pi, integral_cos_nat_mul_zero_two_pi]
  split_ifs with hmk hk hsum habs habs2 hsum2 habs3
  all_goals first | omega | ring

/-- Extracting `cosineCoeff k` from `trigCosinePoly n a` for `k < n + 1` recovers `a ⟨k, hk⟩`. -/
@[simp]
theorem cosineCoeff_trigCosinePoly_lt {n k : ℕ} (hk : k < n + 1) (a : Fin (n + 1) → ℝ) :
    cosineCoeff k (trigCosinePoly n a) = a ⟨k, hk⟩ := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [cosineCoeff_zero_def]
    have hint : ∀ i : Fin (n + 1),
        IntervalIntegrable (fun φ : ℝ ↦ a i * Real.cos ((i : ℝ) * φ))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    have hsum_int : (∫ φ in (0 : ℝ)..(2 * Real.pi), trigCosinePoly n a φ) =
        ∑ i : Fin (n + 1), a i * ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((i : ℝ) * φ) := by
      simp_rw [trigCosinePoly_apply]
      rw [intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hsum_int]
    simp_rw [integral_cos_nat_mul_zero_two_pi]
    rw [Finset.sum_eq_single ⟨0, hk⟩]
    · simp only [↓reduceIte]
      field_simp [hpi_ne]
    · intro b _ hb
      have hb0 : (b : ℕ) ≠ 0 := fun h ↦ hb (Fin.ext h)
      simp [hb0]
    · simp
  · rw [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0)]
    have hint : ∀ i : Fin (n + 1),
        IntervalIntegrable
          (fun φ : ℝ ↦ a i * (Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ)))
          MeasureTheory.volume 0 (2 * Real.pi) :=
      fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    have hsum_int :
        (∫ φ in (0 : ℝ)..(2 * Real.pi), trigCosinePoly n a φ * Real.cos ((k : ℝ) * φ)) =
        ∑ i : Fin (n + 1), a i *
          ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ) := by
      have hfn : (fun φ : ℝ ↦ trigCosinePoly n a φ * Real.cos ((k : ℝ) * φ)) =
          fun φ : ℝ ↦ ∑ i : Fin (n + 1),
            a i * (Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) := by
        ext φ
        rw [trigCosinePoly_apply, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
      rw [hfn, intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
      exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral.integral_const_mul _ _
    rw [hsum_int]
    simp_rw [integral_cos_nat_mul_cos_nat_mul_zero_two_pi]
    rw [Finset.sum_eq_single ⟨k, hk⟩]
    · simp only [↓reduceIte, hk0]
      field_simp [hpi_ne]
    · intro b _ hb
      have hbk : (b : ℕ) ≠ k := fun h ↦ hb (Fin.ext h)
      simp [hbk]
    · simp

/-- Extracting `cosineCoeff k.val` from `trigCosinePoly n a` for `k : Fin (n + 1)` recovers
`a k`. -/
@[simp]
theorem cosineCoeff_trigCosinePoly_fin {n : ℕ} (k : Fin (n + 1)) (a : Fin (n + 1) → ℝ) :
    cosineCoeff k.val (trigCosinePoly n a) = a k :=
  cosineCoeff_trigCosinePoly_lt k.isLt a

/-- For `k > n`, the `k`-th Fourier cosine coefficient of `trigCosinePoly n a` vanishes. -/
theorem cosineCoeff_trigCosinePoly_gt {n k : ℕ} (hk : n < k) (a : Fin (n + 1) → ℝ) :
    cosineCoeff k (trigCosinePoly n a) = 0 := by
  rw [cosineCoeff_pos_def (by omega)]
  have hint : ∀ i : Fin (n + 1),
      IntervalIntegrable
        (fun φ : ℝ ↦ a i * (Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
    fun _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hfn : (fun φ : ℝ ↦ trigCosinePoly n a φ * Real.cos ((k : ℝ) * φ)) =
      fun φ : ℝ ↦ ∑ i : Fin (n + 1),
        a i * (Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ)) := by
    ext φ
    rw [trigCosinePoly_apply, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_assoc _ _ _
  rw [hfn, intervalIntegral.integral_finsetSum (fun i _ ↦ hint i)]
  have hzero : (∑ i : Fin (n + 1),
      ∫ φ in (0 : ℝ)..(2 * Real.pi),
        a i * (Real.cos ((i : ℝ) * φ) * Real.cos ((k : ℝ) * φ))) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hik : (i : ℕ) ≠ k := by omega
    rw [intervalIntegral.integral_const_mul, integral_cos_nat_mul_cos_nat_mul_zero_two_pi]
    simp [hik]
  rw [hzero, mul_zero]

/-- For `k > n`, the `k`-th Fourier cosine coefficient of any cosine polynomial of degree at most
`n` vanishes. -/
theorem IsCosinePoly.cosineCoeff_eq_zero_of_gt {n k : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f)
    (hk : n < k) : cosineCoeff k f = 0 := by
  obtain ⟨a, ha⟩ := hf
  have hfeq : f = trigCosinePoly n a := funext ha
  rw [hfeq, cosineCoeff_trigCosinePoly_gt hk]

/-- Canonical Fourier expansion of a cosine polynomial of degree at most `n` in terms of its
`cosineCoeff` values. -/
theorem IsCosinePoly.eq_sum_cosineCoeff {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (φ : ℝ) :
    f φ = ∑ k ∈ Finset.range (n + 1), cosineCoeff k f * Real.cos ((k : ℝ) * φ) := by
  obtain ⟨a, ha⟩ := hf
  have hfeq : f = trigCosinePoly n a := funext ha
  subst hfeq
  let g : ℕ → ℝ := fun j ↦ cosineCoeff j (trigCosinePoly n a) * Real.cos ((j : ℝ) * φ)
  rw [trigCosinePoly_apply]
  have hL : (∑ k : Fin (n + 1), a k * Real.cos ((k : ℝ) * φ)) = ∑ k : Fin (n + 1), g k.val := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [g, cosineCoeff_trigCosinePoly_lt k.isLt]
  rw [hL]
  exact Fin.sum_univ_eq_sum_range g (n + 1)

/-- Evaluating a cosine polynomial of degree at most `n` at `0` equals the sum of its Fourier
cosine coefficients `cosineCoeff 0 f + ⋯ + cosineCoeff n f`. -/
theorem IsCosinePoly.eval_zero_eq_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f 0 = ∑ k ∈ Finset.range (n + 1), cosineCoeff k f := by
  simpa using hf.eq_sum_cosineCoeff 0

/-- For any cosine polynomial of degree at most `n`, `f 0 - cosineCoeff 0 f` equals the sum of
higher cosine coefficients `∑ k ∈ Finset.Icc 1 n, cosineCoeff k f`. -/
theorem IsCosinePoly.eval_zero_sub_cosineCoeff_zero {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f 0 - cosineCoeff 0 f = ∑ k ∈ Finset.Icc 1 n, cosineCoeff k f := by
  rw [hf.eval_zero_eq_sum, Finset.range_eq_Ico]
  have hsplit : Finset.Ico 0 (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp)]
  ring

/-- Evaluating a cosine polynomial of degree at most `n` at `π` equals the alternating sum of its
Fourier cosine coefficients. -/
theorem IsCosinePoly.eval_pi_eq_sum {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f Real.pi = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * cosineCoeff k f := by
  rw [hf.eq_sum_cosineCoeff Real.pi]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.cos_nat_mul_pi, mul_comm]

/-- Two cosine polynomials of degree at most `n` with identical Fourier cosine coefficients up to
`n` are equal. -/
theorem IsCosinePoly.ext_cosineCoeff {n : ℕ} {f g : ℝ → ℝ} (hf : IsCosinePoly n f)
    (hg : IsCosinePoly n g) (h : ∀ k ≤ n, cosineCoeff k f = cosineCoeff k g) : f = g := by
  ext φ
  rw [hf.eq_sum_cosineCoeff φ, hg.eq_sum_cosineCoeff φ]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [h k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]

/-- Fourier cosine coefficients of a constant function `c`: `c` at `k = 0`, and `0` for `k ≥ 1`. -/
theorem cosineCoeff_const (k : ℕ) (c : ℝ) :
    cosineCoeff k (fun _ ↦ c) = if k = 0 then c else 0 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [cosineCoeff_zero_def]
    simp only [↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    field_simp [hpi_ne]
  · rw [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0), intervalIntegral.integral_const_mul,
      integral_cos_nat_mul_zero_two_pi]
    simp [hk0]

/-- Fourier cosine coefficients of `φ ↦ cos(m φ)`. -/
theorem cosineCoeff_cos_nat_mul (k m : ℕ) :
    cosineCoeff k (fun φ ↦ Real.cos ((m : ℝ) * φ)) = if k = m then 1 else 0 := by
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  rcases eq_or_ne k 0 with rfl | hk0
  · rw [cosineCoeff_zero_def, integral_cos_nat_mul_zero_two_pi]
    split_ifs with h1 h2 h3
    all_goals first | omega | ring1 | field_simp [hpi_ne]
  · rw [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0),
      integral_cos_nat_mul_cos_nat_mul_zero_two_pi]
    split_ifs with h1 h2
    all_goals first | omega | ring1 | field_simp [hpi_ne]

/-- Additivity of `cosineCoeff k` on continuous functions. -/
theorem cosineCoeff_add (k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cosineCoeff k (fun φ ↦ f φ + g φ) = cosineCoeff k f + cosineCoeff k g := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [cosineCoeff_zero_def]
    rw [intervalIntegral.integral_add (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      mul_add]
  · simp only [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0), add_mul]
    have hf' : IntervalIntegrable (fun φ ↦ f φ * Real.cos ((k : ℝ) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hf.mul (by fun_prop)).intervalIntegrable _ _
    have hg' : IntervalIntegrable (fun φ ↦ g φ * Real.cos ((k : ℝ) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hg.mul (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hf' hg', mul_add]

/-- Subtraction linearity of `cosineCoeff k` on continuous functions. -/
theorem cosineCoeff_sub (k : ℕ) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    cosineCoeff k (fun φ ↦ f φ - g φ) = cosineCoeff k f - cosineCoeff k g := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [cosineCoeff_zero_def]
    rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
      mul_sub]
  · simp only [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0), sub_mul]
    have hf' : IntervalIntegrable (fun φ ↦ f φ * Real.cos ((k : ℝ) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hf.mul (by fun_prop)).intervalIntegrable _ _
    have hg' : IntervalIntegrable (fun φ ↦ g φ * Real.cos ((k : ℝ) * φ))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (hg.mul (by fun_prop)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hf' hg', mul_sub]

/-- Scalar homogeneity of `cosineCoeff k` for any scalar `c : ℝ` and function `f : ℝ → ℝ`. -/
theorem cosineCoeff_smul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    cosineCoeff k (fun φ ↦ c * f φ) = c * cosineCoeff k f := by
  rcases eq_or_ne k 0 with rfl | hk0
  · simp only [cosineCoeff_zero_def, intervalIntegral.integral_const_mul]
    ring
  · simp only [cosineCoeff_pos_def (Nat.pos_of_ne_zero hk0), mul_assoc,
      intervalIntegral.integral_const_mul]
    ring

/-- Adding a constant `c` shifts `cosineCoeff 0` of a continuous function by `c`. -/
theorem cosineCoeff_zero_add_const {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    cosineCoeff 0 (fun φ ↦ f φ + c) = cosineCoeff 0 f + c := by
  simp [cosineCoeff_add 0 hf continuous_const, cosineCoeff_const]

/-- Adding a constant `c` leaves `cosineCoeff k` unchanged for `0 < k` and continuous `f`. -/
theorem cosineCoeff_pos_add_const {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    cosineCoeff k (fun φ ↦ f φ + c) = cosineCoeff k f := by
  simp [cosineCoeff_add k hf continuous_const, cosineCoeff_const, hk.ne']

/-- Subtracting a constant `c` shifts `cosineCoeff 0` of a continuous function by `-c`. -/
theorem cosineCoeff_zero_sub_const {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    cosineCoeff 0 (fun φ ↦ f φ - c) = cosineCoeff 0 f - c := by
  simp [cosineCoeff_sub 0 hf continuous_const, cosineCoeff_const]

/-- Subtracting a constant `c` leaves `cosineCoeff k` unchanged for `0 < k` and continuous `f`. -/
theorem cosineCoeff_pos_sub_const {k : ℕ} (hk : 0 < k) {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    cosineCoeff k (fun φ ↦ f φ - c) = cosineCoeff k f := by
  simp [cosineCoeff_sub k hf continuous_const, cosineCoeff_const, hk.ne']

/-- Nonnegativity of the zeroth Fourier cosine coefficient for nonnegative functions. -/
theorem cosineCoeff_zero_nonneg {f : ℝ → ℝ} (hf : ∀ φ, 0 ≤ f φ) : 0 ≤ cosineCoeff 0 f := by
  rw [cosineCoeff_zero_def]
  refine mul_nonneg (inv_nonneg.mpr (by positivity)) ?_
  exact intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦ hf φ

/-- Explicit Fourier cosine coefficients of `φ ↦ g φ + m * cos φ + c` for continuous `g`. -/
theorem cosineCoeff_add_mul_cos_add_const (k : ℕ) {g : ℝ → ℝ} (hg : Continuous g) (m c : ℝ) :
    cosineCoeff k (fun φ ↦ g φ + m * Real.cos φ + c) =
      cosineCoeff k g + (if k = 1 then m else 0) + (if k = 0 then c else 0) := by
  have hgcos : Continuous (fun φ ↦ g φ + m * Real.cos φ) := by fun_prop
  have hcos : Continuous (fun φ ↦ m * Real.cos φ) := by fun_prop
  have hcos1 : Real.cos = fun φ : ℝ ↦ Real.cos (((1 : ℕ) : ℝ) * φ) := by ext φ; simp
  rw [cosineCoeff_add k hgcos continuous_const, cosineCoeff_add k hg hcos, cosineCoeff_smul,
    hcos1, cosineCoeff_cos_nat_mul, cosineCoeff_const]
  split_ifs <;> ring

/-- Zeroth Fourier cosine coefficient of `φ ↦ cos φ * g φ`. -/
theorem cosineCoeff_mul_cos_zero (g : ℝ → ℝ) :
    cosineCoeff 0 (fun φ ↦ Real.cos φ * g φ) = (1 / 2 : ℝ) * cosineCoeff 1 g := by
  rw [cosineCoeff_zero_def, cosineCoeff_pos_def Nat.one_pos]
  have hfn : (fun φ : ℝ ↦ Real.cos φ * g φ) = fun φ ↦ g φ * Real.cos ((1 : ℕ) * φ) := by
    ext φ; simp [mul_comm]
  rw [hfn]
  ring

/-- First Fourier cosine coefficient of `φ ↦ cos φ * g φ` for continuous `g`. -/
theorem cosineCoeff_mul_cos_one {g : ℝ → ℝ} (hg : Continuous g) :
    cosineCoeff 1 (fun φ ↦ Real.cos φ * g φ) =
      cosineCoeff 0 g + (1 / 2 : ℝ) * cosineCoeff 2 g := by
  rw [cosineCoeff_pos_def Nat.one_pos, cosineCoeff_zero_def, cosineCoeff_pos_def (by omega)]
  have hfn : (fun φ : ℝ ↦ Real.cos φ * g φ * Real.cos ((1 : ℕ) * φ)) =
      fun φ ↦ (1 / 2 : ℝ) * g φ + (1 / 2 : ℝ) * (g φ * Real.cos ((2 : ℕ) * φ)) := by
    ext φ
    have hsq : Real.cos φ * Real.cos ((1 : ℕ) * φ) =
        (1 + Real.cos ((2 : ℕ) * φ)) / 2 := by
      simp only [Nat.cast_one, one_mul]
      rw [cos_mul_cos_eq_half_add φ φ]
      have h2 : φ + φ = ((2 : ℕ) : ℝ) * φ := by push_cast; ring
      simp [h2, add_comm]
    calc Real.cos φ * g φ * Real.cos ((1 : ℕ) * φ)
        = g φ * (Real.cos φ * Real.cos ((1 : ℕ) * φ)) := by ring
      _ = g φ * ((1 + Real.cos ((2 : ℕ) * φ)) / 2) := by rw [hsq]
      _ = (1 / 2 : ℝ) * g φ + (1 / 2 : ℝ) * (g φ * Real.cos ((2 : ℕ) * φ)) := by ring
  have hint1 : IntervalIntegrable (fun φ ↦ (1 / 2 : ℝ) * g φ)
      MeasureTheory.volume 0 (2 * Real.pi) := (hg.const_mul _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun φ ↦ (1 / 2 : ℝ) * (g φ * Real.cos ((2 : ℕ) * φ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hg.mul (by fun_prop)).const_mul _).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hpi_ne]

/-- `k`-th Fourier cosine coefficient of `φ ↦ cos φ * g φ` for `2 ≤ k` and continuous `g`. -/
theorem cosineCoeff_mul_cos_ge_two {k : ℕ} (hk : 2 ≤ k) {g : ℝ → ℝ} (hg : Continuous g) :
    cosineCoeff k (fun φ ↦ Real.cos φ * g φ) =
      (1 / 2 : ℝ) * (cosineCoeff (k + 1) g + cosineCoeff (k - 1) g) := by
  rw [cosineCoeff_pos_def (by omega), cosineCoeff_pos_def (by omega),
    cosineCoeff_pos_def (by omega)]
  have hfn : (fun φ : ℝ ↦ Real.cos φ * g φ * Real.cos ((k : ℝ) * φ)) =
      fun φ ↦ (1 / 2 : ℝ) * (g φ * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) +
        (1 / 2 : ℝ) * (g φ * Real.cos (((k - 1 : ℕ) : ℝ) * φ)) := by
    ext φ
    have hprod : Real.cos ((k : ℝ) * φ) * Real.cos φ =
        (Real.cos (((k + 1 : ℕ) : ℝ) * φ) + Real.cos (((k - 1 : ℕ) : ℝ) * φ)) / 2 := by
      rw [cos_mul_cos_eq_half_add]
      have h1 : (k : ℝ) * φ + φ = ((k + 1 : ℕ) : ℝ) * φ := by push_cast; ring
      have h2 : (k : ℝ) * φ - φ = ((k - 1 : ℕ) : ℝ) * φ := by
        rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      rw [h1, h2]
    calc Real.cos φ * g φ * Real.cos ((k : ℝ) * φ)
        = g φ * (Real.cos ((k : ℝ) * φ) * Real.cos φ) := by ring
      _ = g φ * ((Real.cos (((k + 1 : ℕ) : ℝ) * φ) + Real.cos (((k - 1 : ℕ) : ℝ) * φ)) / 2) := by
          rw [hprod]
      _ = (1 / 2 : ℝ) * (g φ * Real.cos (((k + 1 : ℕ) : ℝ) * φ)) +
            (1 / 2 : ℝ) * (g φ * Real.cos (((k - 1 : ℕ) : ℝ) * φ)) := by ring
  have hint1 : IntervalIntegrable
      (fun φ ↦ (1 / 2 : ℝ) * (g φ * Real.cos (((k + 1 : ℕ) : ℝ) * φ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hg.mul (by fun_prop)).const_mul _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun φ ↦ (1 / 2 : ℝ) * (g φ * Real.cos (((k - 1 : ℕ) : ℝ) * φ)))
      MeasureTheory.volume 0 (2 * Real.pi) :=
    ((hg.mul (by fun_prop)).const_mul _).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Zeroth Fourier cosine coefficient of `φ ↦ (cos φ + c) * g φ` for continuous `g`. -/
theorem cosineCoeff_mul_cos_add_const_zero (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    cosineCoeff 0 (fun φ ↦ (Real.cos φ + c) * g φ) =
      (1 / 2 : ℝ) * cosineCoeff 1 g + c * cosineCoeff 0 g := by
  have hfn : (fun φ ↦ (Real.cos φ + c) * g φ) = fun φ ↦ Real.cos φ * g φ + c * g φ := by
    ext φ; ring
  rw [hfn, cosineCoeff_add 0 (by fun_prop) (by fun_prop), cosineCoeff_mul_cos_zero,
    cosineCoeff_smul]

/-- First Fourier cosine coefficient of `φ ↦ (cos φ + c) * g φ` for continuous `g`. -/
theorem cosineCoeff_mul_cos_add_const_one (c : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    cosineCoeff 1 (fun φ ↦ (Real.cos φ + c) * g φ) =
      cosineCoeff 0 g + c * cosineCoeff 1 g + (1 / 2 : ℝ) * cosineCoeff 2 g := by
  have hfn : (fun φ ↦ (Real.cos φ + c) * g φ) = fun φ ↦ Real.cos φ * g φ + c * g φ := by
    ext φ; ring
  rw [hfn, cosineCoeff_add 1 (by fun_prop) (by fun_prop), cosineCoeff_mul_cos_one hg,
    cosineCoeff_smul]
  ring

/-- `k`-th Fourier cosine coefficient of `φ ↦ (cos φ + c) * g φ` for `2 ≤ k` and continuous `g`. -/
theorem cosineCoeff_mul_cos_add_const_ge_two {k : ℕ} (hk : 2 ≤ k) (c : ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    cosineCoeff k (fun φ ↦ (Real.cos φ + c) * g φ) =
      (1 / 2 : ℝ) * (cosineCoeff (k + 1) g + cosineCoeff (k - 1) g) + c * cosineCoeff k g := by
  have hfn : (fun φ ↦ (Real.cos φ + c) * g φ) = fun φ ↦ Real.cos φ * g φ + c * g φ := by
    ext φ; ring
  rw [hfn, cosineCoeff_add k (by fun_prop) (by fun_prop), cosineCoeff_mul_cos_ge_two hk hg,
    cosineCoeff_smul]

/-! ### Part 3: Unique Chebyshev Algebraic Polynomial Representation -/

/-- The algebraic polynomial `∑_{k = 0}^n a_k(f) T_k(X)` in `ℝ[X]` associated with `f : ℝ → ℝ` at
truncation degree `n`. -/
noncomputable def chebyshevPoly (n : ℕ) (f : ℝ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), Polynomial.C (cosineCoeff k f) * Polynomial.Chebyshev.T ℝ k

theorem chebyshevPoly_def (n : ℕ) (f : ℝ → ℝ) :
    chebyshevPoly n f =
      ∑ k ∈ Finset.range (n + 1), Polynomial.C (cosineCoeff k f) * Polynomial.Chebyshev.T ℝ k := by
  rfl

/-- Scalar linearity of `chebyshevPoly n`. -/
theorem chebyshevPoly_smul (n : ℕ) (c : ℝ) (f : ℝ → ℝ) :
    chebyshevPoly n (fun φ ↦ c * f φ) = c • chebyshevPoly n f := by
  rw [chebyshevPoly_def, chebyshevPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [cosineCoeff_smul, Polynomial.smul_eq_C_mul, ← mul_assoc, ← Polynomial.C_mul]

/-- Evaluating `chebyshevPoly n f` at `cos φ` recovers `f φ` for every cosine polynomial `f` of
degree at most `n`. -/
theorem IsCosinePoly.eval_chebyshevPoly_cos {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (φ : ℝ) :
    (chebyshevPoly n f).eval (Real.cos φ) = f φ := by
  have heval : (chebyshevPoly n f).eval (Real.cos φ) =
      ∑ k ∈ Finset.range (n + 1),
        cosineCoeff k f * (Polynomial.Chebyshev.T ℝ k).eval (Real.cos φ) := by
    have h := congr_arg (Polynomial.evalRingHom (Real.cos φ)) (chebyshevPoly_def n f)
    rw [map_sum] at h
    simpa [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C] using h
  rw [heval, hf.eq_sum_cosineCoeff φ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hT := Polynomial.Chebyshev.T_real_cos φ (k : ℤ)
  simp [hT]

/-- On `[-1, 1]`, evaluating `chebyshevPoly n f` at `x` equals `f (arccos x)` for any cosine
polynomial `f` of degree at most `n`. -/
theorem IsCosinePoly.eval_chebyshevPoly_of_mem_Icc {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    (chebyshevPoly n f).eval x = f (Real.arccos x) := by
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  conv_lhs => rw [← hcos]
  exact hf.eval_chebyshevPoly_cos (Real.arccos x)

/-- The algebraic polynomial `chebyshevPoly n f` has `natDegree` at most `n`. -/
theorem natDegree_chebyshevPoly_le (n : ℕ) (f : ℝ → ℝ) :
    (chebyshevPoly n f).natDegree ≤ n := by
  rw [chebyshevPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  exact (Polynomial.natDegree_le_of_degree_le (Polynomial.Chebyshev.degree_T_le k)).trans hkn

/-- Uniqueness of the algebraic polynomial representation on `[-1, 1]`: if `p : ℝ[X]` satisfies
`p.eval (cos φ) = f φ` for all `φ : ℝ` where `f` is a cosine polynomial of degree at most `n`,
then `p = chebyshevPoly n f`. -/
theorem IsCosinePoly.eq_chebyshevPoly_of_eval_cos {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f)
    {p : ℝ[X]} (hp : ∀ φ : ℝ, p.eval (Real.cos φ) = f φ) :
    p = chebyshevPoly n f := by
  refine Polynomial.eq_of_infinite_eval_eq p (chebyshevPoly n f) ?_
  refine (Set.Icc_infinite (by norm_num : (-1 : ℝ) < 1)).mono fun x hx ↦ ?_
  have hcos : Real.cos (Real.arccos x) = x := Real.cos_arccos hx.1 hx.2
  change p.eval x = (chebyshevPoly n f).eval x
  rw [← hcos, hp, hf.eval_chebyshevPoly_cos]

/-- Degree invariance of `chebyshevPoly`: if `f` is a cosine polynomial of degree at most `m` and
also of degree at most `n`, then `chebyshevPoly m f = chebyshevPoly n f`. -/
theorem chebyshevPoly_eq_of_isCosinePoly {m n : ℕ} {f : ℝ → ℝ} (hm : IsCosinePoly m f)
    (hn : IsCosinePoly n f) : chebyshevPoly m f = chebyshevPoly n f :=
  hn.eq_chebyshevPoly_of_eval_cos hm.eval_chebyshevPoly_cos

/-- Substituting `x = cos φ` into any real polynomial `p` with `p.natDegree ≤ n` produces a cosine
polynomial of degree at most `n`. -/
theorem isCosinePoly_eval_cos_of_natDegree_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    IsCosinePoly n (fun φ ↦ p.eval (Real.cos φ)) := by
  have hp_mem : p ∈ Polynomial.degreeLE ℝ n :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_le_of_natDegree_le hp)
  refine ⟨Polynomial.Chebyshev.chebyshevReprCoeff n p hp_mem, fun φ ↦ ?_⟩
  dsimp only
  rw [Polynomial.Chebyshev.eval_eq_sum_chebyshevReprCoeff_mul_eval_T hp_mem (Real.cos φ),
    trigCosinePoly_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hT := Polynomial.Chebyshev.T_real_cos φ (k : ℤ)
  simp [hT]

/-- For any polynomial `p : ℝ[X]` with `p.natDegree ≤ n`, `chebyshevPoly n (fun φ ↦ p.eval (cos φ))`
recovers `p`. -/
theorem chebyshevPoly_eval_cos_of_natDegree_le {n : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ n) :
    chebyshevPoly n (fun φ ↦ p.eval (Real.cos φ)) = p :=
  ((isCosinePoly_eval_cos_of_natDegree_le hp).eq_chebyshevPoly_of_eval_cos (fun _ ↦ rfl)).symm

/-! ### Part 4: Admissible Classes, Double Roots, and Extremal Functionals -/

/-- Predicate asserting that the algebraic polynomial `chebyshevPoly n f` has a root in `[-1, 1]`
of algebraic multiplicity at least `2`. -/
def HasDoubleCosineRoot (n : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, 2 ≤ (chebyshevPoly n f).rootMultiplicity x₀

theorem hasDoubleCosineRoot_def (n : ℕ) (f : ℝ → ℝ) :
    HasDoubleCosineRoot n f =
      (∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, 2 ≤ (chebyshevPoly n f).rootMultiplicity x₀) := by
  rfl

theorem hasDoubleCosineRoot_iff {n : ℕ} {f : ℝ → ℝ} :
    HasDoubleCosineRoot n f ↔
      ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, 2 ≤ (chebyshevPoly n f).rootMultiplicity x₀ := by
  rfl

/-- Degree invariance of `HasDoubleCosineRoot` across valid cosine polynomial degree bounds. -/
theorem HasDoubleCosineRoot.congr_deg {m n : ℕ} {f : ℝ → ℝ} (hm : IsCosinePoly m f)
    (hn : IsCosinePoly n f) :
    HasDoubleCosineRoot m f ↔ HasDoubleCosineRoot n f := by
  simp only [hasDoubleCosineRoot_iff, chebyshevPoly_eq_of_isCosinePoly hm hn]

/-- Angular characterization of `HasDoubleCosineRoot n f` via `φ₀ ∈ [0, 2π)` and `cos φ₀`. -/
theorem hasDoubleCosineRoot_iff_exists_Ico_two_pi {n : ℕ} {f : ℝ → ℝ} :
    HasDoubleCosineRoot n f ↔
      ∃ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi),
        2 ≤ (chebyshevPoly n f).rootMultiplicity (Real.cos φ₀) := by
  rw [hasDoubleCosineRoot_iff]
  constructor
  · rintro ⟨x₀, hx₀, hmult⟩
    refine ⟨Real.arccos x₀, ⟨Real.arccos_nonneg x₀, ?_⟩, ?_⟩
    · exact (Real.arccos_le_pi x₀).trans_lt (by linarith [Real.pi_pos])
    · rwa [Real.cos_arccos hx₀.1 hx₀.2]
  · rintro ⟨φ₀, _, hmult⟩
    exact ⟨Real.cos φ₀, ⟨Real.neg_one_le_cos φ₀, Real.cos_le_one φ₀⟩, hmult⟩

/-- The admissible class $C_n$ of nonnegative cosine polynomials of degree at most `n` with
nonnegative Fourier cosine coefficients satisfying `0 < a_0 < a_1`. -/
def cosinePolySet (n : ℕ) : Set (ℝ → ℝ) :=
  {f | IsCosinePoly n f ∧ (∀ k ≤ n, 0 ≤ cosineCoeff k f) ∧ 0 < cosineCoeff 0 f ∧
    cosineCoeff 0 f < cosineCoeff 1 f ∧ ∀ φ : ℝ, 0 ≤ f φ}

theorem cosinePolySet_def (n : ℕ) :
    cosinePolySet n =
      {f | IsCosinePoly n f ∧ (∀ k ≤ n, 0 ≤ cosineCoeff k f) ∧ 0 < cosineCoeff 0 f ∧
        cosineCoeff 0 f < cosineCoeff 1 f ∧ ∀ φ : ℝ, 0 ≤ f φ} := by
  rfl

@[simp, grind =]
theorem mem_cosinePolySet_iff {n : ℕ} {f : ℝ → ℝ} :
    f ∈ cosinePolySet n ↔
      IsCosinePoly n f ∧ (∀ k ≤ n, 0 ≤ cosineCoeff k f) ∧ 0 < cosineCoeff 0 f ∧
        cosineCoeff 0 f < cosineCoeff 1 f ∧ ∀ φ : ℝ, 0 ≤ f φ := by
  rfl

/-- Membership in `cosinePolySet n` forces `1 ≤ n` since `0 < a_0 < a_1`. -/
theorem one_le_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) : 1 ≤ n := by
  rcases hf with ⟨hpoly, _, ha0, ha01, _⟩
  by_contra hlt
  have hn0 : n = 0 := by omega
  subst hn0
  have ha1 : cosineCoeff 1 f = 0 := hpoly.cosineCoeff_eq_zero_of_gt Nat.zero_lt_one
  linarith

/-- Monotonicity of `cosinePolySet` with respect to degree `m ≤ n`. -/
theorem cosinePolySet_mono {m n : ℕ} (hmn : m ≤ n) : cosinePolySet m ⊆ cosinePolySet n := by
  intro f hf
  rcases hf with ⟨hpoly, hcoeff, ha0, ha01, hnonneg⟩
  refine ⟨hpoly.mono hmn, fun k hk ↦ ?_, ha0, ha01, hnonneg⟩
  rcases le_or_gt k m with hkm | hmk
  · exact hcoeff k hkm
  · rw [hpoly.cosineCoeff_eq_zero_of_gt hmk]

/-- Positive scalar invariance of `cosinePolySet n`. -/
theorem mem_cosinePolySet_smul {n : ℕ} {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) :
    (fun φ ↦ c * f φ) ∈ cosinePolySet n := by
  rcases hf with ⟨hpoly, hcoeff, ha0, ha01, hnonneg⟩
  refine ⟨hpoly.smul c, fun k hk ↦ ?_, ?_, ?_, fun φ ↦ mul_nonneg hc.le (hnonneg φ)⟩
  · rw [cosineCoeff_smul]
    exact mul_nonneg hc.le (hcoeff k hk)
  · rw [cosineCoeff_smul]
    exact mul_pos hc ha0
  · rw [cosineCoeff_smul, cosineCoeff_smul]
    exact mul_lt_mul_of_pos_left ha01 hc

/-- For `f ∈ cosinePolySet n`, `cosineCoeff 1 f ≤ f 0 - cosineCoeff 0 f`. -/
theorem cosineCoeff_one_le_eval_zero_sub_a0 {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    cosineCoeff 1 f ≤ f 0 - cosineCoeff 0 f := by
  have hn1 : 1 ≤ n := one_le_of_mem_cosinePolySet hf
  rcases hf with ⟨hpoly, hcoeff, _, _, _⟩
  rw [hpoly.eval_zero_sub_cosineCoeff_zero]
  exact Finset.single_le_sum (fun k hk ↦ hcoeff k (Finset.mem_Icc.mp hk).2)
    (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)

/-- For `f ∈ cosinePolySet n`, `0 < f 0 - cosineCoeff 0 f`. -/
theorem eval_zero_sub_a0_pos_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) : 0 < f 0 - cosineCoeff 0 f := by
  have hle := cosineCoeff_one_le_eval_zero_sub_a0 hf
  rcases hf with ⟨_, _, ha0, ha01, _⟩
  linarith

/-- For `f ∈ cosinePolySet n`, `0 < f 0`. -/
theorem eval_zero_pos_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    0 < f 0 := by
  have hsub := eval_zero_sub_a0_pos_of_mem_cosinePolySet hf
  have ha0 : 0 < cosineCoeff 0 f := hf.2.2.1
  linarith

/-- For `f ∈ cosinePolySet n`, `chebyshevPoly n f ≠ 0`. -/
theorem chebyshevPoly_ne_zero_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) : chebyshevPoly n f ≠ 0 := by
  intro hzero
  have heval := hf.1.eval_chebyshevPoly_cos 0
  rw [hzero, Real.cos_zero, Polynomial.eval_zero] at heval
  exact (eval_zero_pos_of_mem_cosinePolySet hf).ne heval

/-- The subset $C_n^0$ of admissible cosine polynomials in $C_n$ whose Chebyshev polynomial admits
a root of multiplicity at least `2` in `[-1, 1]`. -/
def cosinePolyZeroSet (n : ℕ) : Set (ℝ → ℝ) :=
  {f ∈ cosinePolySet n | HasDoubleCosineRoot n f}

theorem cosinePolyZeroSet_def (n : ℕ) :
    cosinePolyZeroSet n = {f ∈ cosinePolySet n | HasDoubleCosineRoot n f} := by
  rfl

@[simp, grind =]
theorem mem_cosinePolyZeroSet_iff {n : ℕ} {f : ℝ → ℝ} :
    f ∈ cosinePolyZeroSet n ↔ f ∈ cosinePolySet n ∧ HasDoubleCosineRoot n f := by
  rfl

/-- Inclusion `cosinePolyZeroSet n ⊆ cosinePolySet n`. -/
theorem cosinePolyZeroSet_subset_cosinePolySet (n : ℕ) :
    cosinePolyZeroSet n ⊆ cosinePolySet n :=
  fun _ hf ↦ hf.1

/-- Monotonicity of `cosinePolyZeroSet` with respect to degree `m ≤ n`. -/
theorem cosinePolyZeroSet_mono {m n : ℕ} (hmn : m ≤ n) :
    cosinePolyZeroSet m ⊆ cosinePolyZeroSet n := by
  intro f ⟨hf, hroot⟩
  exact ⟨cosinePolySet_mono hmn hf, (HasDoubleCosineRoot.congr_deg hf.1 (hf.1.mono hmn)).mp hroot⟩

/-- Positive scalar invariance of `cosinePolyZeroSet n`. -/
theorem mem_cosinePolyZeroSet_smul {n : ℕ} {c : ℝ} (hc : 0 < c) {f : ℝ → ℝ}
    (hf : f ∈ cosinePolyZeroSet n) :
    (fun φ ↦ c * f φ) ∈ cosinePolyZeroSet n := by
  rcases hf with ⟨hf_set, x₀, hx₀, hmult⟩
  have hsmul_set : (fun φ ↦ c * f φ) ∈ cosinePolySet n := mem_cosinePolySet_smul hc hf_set
  refine ⟨hsmul_set, x₀, hx₀, ?_⟩
  have hp0 : chebyshevPoly n f ≠ 0 := chebyshevPoly_ne_zero_of_mem_cosinePolySet hf_set
  have hcp0 : chebyshevPoly n (fun φ ↦ c * f φ) ≠ 0 :=
    chebyshevPoly_ne_zero_of_mem_cosinePolySet hsmul_set
  rw [Polynomial.le_rootMultiplicity_iff hcp0, chebyshevPoly_smul, Polynomial.smul_eq_C_mul]
  exact dvd_mul_of_dvd_right ((Polynomial.le_rootMultiplicity_iff hp0).mp hmult) _

/-- The Landau zero-free-region functional
`v(f) = (f(0) - a_0(f)) / (√(a_1(f)) - √(a_0(f)))^2`. -/
noncomputable def vFunctional (f : ℝ → ℝ) : ℝ :=
  (f 0 - cosineCoeff 0 f) / (Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f)) ^ 2

theorem vFunctional_def (f : ℝ → ℝ) :
    vFunctional f =
      (f 0 - cosineCoeff 0 f) /
        (Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f)) ^ 2 := by
  rfl

/-- Strict positivity of `vFunctional f` for every `f ∈ cosinePolySet n`. -/
theorem vFunctional_pos_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    0 < vFunctional f := by
  rw [vFunctional_def]
  have hnum : 0 < f 0 - cosineCoeff 0 f := eval_zero_sub_a0_pos_of_mem_cosinePolySet hf
  have ha0 : 0 < cosineCoeff 0 f := hf.2.2.1
  have ha01 : cosineCoeff 0 f < cosineCoeff 1 f := hf.2.2.2.1
  have hsqrt : Real.sqrt (cosineCoeff 0 f) < Real.sqrt (cosineCoeff 1 f) :=
    Real.sqrt_lt_sqrt ha0.le ha01
  exact div_pos hnum (sq_pos_of_pos (sub_pos.mpr hsqrt))

/-- Positive scalar homogeneity of `vFunctional`: `v(c f) = v(f)` for every `c > 0`. -/
@[simp]
theorem vFunctional_smul {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    vFunctional (fun φ ↦ c * f φ) = vFunctional f := by
  rw [vFunctional_def, vFunctional_def, cosineCoeff_smul, cosineCoeff_smul, Real.sqrt_mul hc.le,
    Real.sqrt_mul hc.le]
  have hnum : c * f 0 - c * cosineCoeff 0 f = c * (f 0 - cosineCoeff 0 f) := by ring
  have hden :
      (Real.sqrt c * Real.sqrt (cosineCoeff 1 f) -
        Real.sqrt c * Real.sqrt (cosineCoeff 0 f)) ^ 2 =
      c * (Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f)) ^ 2 := by
    calc (Real.sqrt c * Real.sqrt (cosineCoeff 1 f) -
            Real.sqrt c * Real.sqrt (cosineCoeff 0 f)) ^ 2
        = (Real.sqrt c) ^ 2 *
            (Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f)) ^ 2 := by ring
      _ = c * (Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f)) ^ 2 := by
          rw [Real.sq_sqrt hc.le]
  rw [hnum, hden, mul_div_mul_left _ _ hc.ne']

/-- The degree-`n` extremal constant $V_n = \inf_{f \in C_n} v(f)$. -/
noncomputable def VConst (n : ℕ) : ℝ :=
  sInf (vFunctional '' cosinePolySet n)

theorem VConst_def (n : ℕ) : VConst n = sInf (vFunctional '' cosinePolySet n) := by
  rfl

/-- The image `vFunctional '' cosinePolySet n` is bounded below by `0`. -/
theorem bddBelow_vFunctional_cosinePolySet (n : ℕ) :
    BddBelow (vFunctional '' cosinePolySet n) := by
  refine ⟨0, ?_⟩
  rintro y ⟨f, hf, rfl⟩
  exact (vFunctional_pos_of_mem_cosinePolySet hf).le

/-- Nonnegativity of `VConst n`. -/
theorem VConst_nonneg (n : ℕ) : 0 ≤ VConst n := by
  rw [VConst_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨f, hf, rfl⟩
  exact (vFunctional_pos_of_mem_cosinePolySet hf).le

/-- Every admissible cosine polynomial `f ∈ cosinePolySet n` satisfies
`VConst n ≤ vFunctional f`. -/
theorem VConst_le_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    VConst n ≤ vFunctional f :=
  csInf_le (bddBelow_vFunctional_cosinePolySet n) ⟨f, hf, rfl⟩

/-- Explicit non-vacuity witness at degree `2`: `φ ↦ (cos φ + 1)^2` lies in
`cosinePolyZeroSet 2`. -/
theorem mem_cosinePolyZeroSet_two_cos_add_one_sq :
    (fun φ : ℝ ↦ (Real.cos φ + 1) ^ 2) ∈ cosinePolyZeroSet 2 := by
  let a : Fin 3 → ℝ := ![3 / 2, 2, 1 / 2]
  have ha0 : a 0 = 3 / 2 := rfl
  have ha1 : a 1 = 2 := rfl
  have ha2 : a 2 = 1 / 2 := rfl
  have htrig : ∀ φ : ℝ, (Real.cos φ + 1) ^ 2 = trigCosinePoly 2 a φ := by
    intro φ
    rw [trigCosinePoly_apply, Fin.sum_univ_three, ha0, ha1, ha2]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero, zero_mul, Real.cos_zero,
      Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [Real.cos_two_mul]
    ring
  have hfeq : (fun φ : ℝ ↦ (Real.cos φ + 1) ^ 2) = trigCosinePoly 2 a := funext htrig
  have hmem_set : (fun φ : ℝ ↦ (Real.cos φ + 1) ^ 2) ∈ cosinePolySet 2 := by
    rw [mem_cosinePolySet_iff]
    refine ⟨⟨a, htrig⟩, fun k hk ↦ ?_, ?_, ?_, fun φ ↦ sq_nonneg _⟩
    · rw [hfeq, cosineCoeff_trigCosinePoly_lt (by omega : k < 3)]
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · change 0 ≤ a 0; rw [ha0]; norm_num
      · change 0 ≤ a 1; rw [ha1]; norm_num
      · change 0 ≤ a 2; rw [ha2]; norm_num
    · rw [hfeq, cosineCoeff_trigCosinePoly_lt (by omega : 0 < 3)]
      change 0 < a 0
      rw [ha0]
      norm_num
    · rw [hfeq, cosineCoeff_trigCosinePoly_lt (by omega : 0 < 3),
        cosineCoeff_trigCosinePoly_lt (by omega : 1 < 3)]
      change a 0 < a 1
      rw [ha0, ha1]
      norm_num
  refine ⟨hmem_set, -1, by norm_num, ?_⟩
  have hcheb : chebyshevPoly 2 (fun φ : ℝ ↦ (Real.cos φ + 1) ^ 2) = (Polynomial.X + 1) ^ 2 := by
    symm
    refine hmem_set.1.eq_chebyshevPoly_of_eval_cos fun φ ↦ ?_
    simp
  have hp0 : ((Polynomial.X + 1) ^ 2 : ℝ[X]) ≠ 0 := by
    rw [← hcheb]
    exact chebyshevPoly_ne_zero_of_mem_cosinePolySet hmem_set
  rw [hcheb, Polynomial.le_rootMultiplicity_iff hp0]
  have hsub : Polynomial.X - Polynomial.C (-1 : ℝ) = Polynomial.X + 1 := by
    rw [map_neg, map_one, sub_neg_eq_add]
  rw [hsub]

/-- For every `n ≥ 2`, the double-root admissible class `cosinePolyZeroSet n` is nonempty. -/
theorem cosinePolyZeroSet_nonempty {n : ℕ} (hn : 2 ≤ n) : (cosinePolyZeroSet n).Nonempty :=
  ⟨fun φ ↦ (Real.cos φ + 1) ^ 2,
    cosinePolyZeroSet_mono hn mem_cosinePolyZeroSet_two_cos_add_one_sq⟩

/-- For every `n ≥ 2`, the admissible class `cosinePolySet n` is nonempty. -/
theorem cosinePolySet_nonempty {n : ℕ} (hn : 2 ≤ n) : (cosinePolySet n).Nonempty :=
  (cosinePolyZeroSet_nonempty hn).mono (cosinePolyZeroSet_subset_cosinePolySet n)

/-- Antitonicity of the extremal constants: for `2 ≤ m ≤ n`, `VConst n ≤ VConst m`. -/
theorem VConst_anti {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n) : VConst n ≤ VConst m :=
  csInf_le_csInf (bddBelow_vFunctional_cosinePolySet n)
    ((cosinePolySet_nonempty hm).image vFunctional)
    (Set.image_mono (cosinePolySet_mono hmn))

/-- The global extremal constant $V = \inf_{n \ge 2} V_n$. -/
noncomputable def VInf : ℝ :=
  sInf (VConst '' Set.Ici 2)

theorem VInf_def : VInf = sInf (VConst '' Set.Ici 2) := by
  rfl

/-- The set `{V_n | n ≥ 2}` is bounded below by `0`. -/
theorem bddBelow_VConst_Ici : BddBelow (VConst '' Set.Ici 2) := by
  refine ⟨0, ?_⟩
  rintro y ⟨n, _, rfl⟩
  exact VConst_nonneg n

/-- Nonnegativity of `VInf`. -/
theorem VInf_nonneg : 0 ≤ VInf := by
  rw [VInf_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨n, _, rfl⟩
  exact VConst_nonneg n

/-- For every `n ≥ 2`, `VInf ≤ VConst n`. -/
theorem VInf_le_VConst {n : ℕ} (hn : 2 ≤ n) : VInf ≤ VConst n :=
  csInf_le bddBelow_VConst_Ici ⟨n, hn, rfl⟩

/-- The Fejér first-coefficient upper bound $A(n) = 2 \cos(\pi / (n + 2))$. -/
noncomputable def fejerBound (n : ℕ) : ℝ :=
  2 * Real.cos (Real.pi / ((n : ℝ) + 2))

theorem fejerBound_def (n : ℕ) : fejerBound n = 2 * Real.cos (Real.pi / ((n : ℝ) + 2)) := by
  rfl

/-- For `n ≥ 2`, `1 < fejerBound n`. -/
theorem one_lt_fejerBound {n : ℕ} (hn : 2 ≤ n) : 1 < fejerBound n := by
  rw [fejerBound_def]
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hlt : Real.pi / ((n : ℝ) + 2) < Real.pi / 3 := by
    refine div_lt_div_of_pos_left Real.pi_pos (by norm_num) ?_
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hmem1 : Real.pi / ((n : ℝ) + 2) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hmem2 : Real.pi / 3 ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hcos : Real.cos (Real.pi / 3) < Real.cos (Real.pi / ((n : ℝ) + 2)) :=
    Real.strictAntiOn_cos hmem1 hmem2 hlt
  rw [Real.cos_pi_div_three] at hcos
  linarith

/-- For every `n : ℕ`, `fejerBound n < 2`. -/
theorem fejerBound_lt_two (n : ℕ) : fejerBound n < 2 := by
  rw [fejerBound_def]
  have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hpos : 0 < Real.pi / ((n : ℝ) + 2) := div_pos Real.pi_pos hn2_pos
  have hle : Real.pi / ((n : ℝ) + 2) ≤ Real.pi :=
    div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hcos : Real.cos (Real.pi / ((n : ℝ) + 2)) < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hpos.le, hle⟩ hpos
  rw [Real.cos_zero] at hcos
  linarith

/-- The normalized slice `{f ∈ C_n | a_0(f) = 1 ∧ a_1(f) = a}` of admissible cosine polynomials. -/
def normalizedCosinePolySet (n : ℕ) (a : ℝ) : Set (ℝ → ℝ) :=
  {f ∈ cosinePolySet n | cosineCoeff 0 f = 1 ∧ cosineCoeff 1 f = a}

theorem normalizedCosinePolySet_def (n : ℕ) (a : ℝ) :
    normalizedCosinePolySet n a =
      {f ∈ cosinePolySet n | cosineCoeff 0 f = 1 ∧ cosineCoeff 1 f = a} := by
  rfl

@[simp, grind =]
theorem mem_normalizedCosinePolySet_iff {n : ℕ} {a : ℝ} {f : ℝ → ℝ} :
    f ∈ normalizedCosinePolySet n a ↔
      f ∈ cosinePolySet n ∧ cosineCoeff 0 f = 1 ∧ cosineCoeff 1 f = a := by
  rfl

/-- For every `f ∈ normalizedCosinePolySet n a`, `1 < a` and `a ≤ f 0 - 1`. -/
theorem le_eval_zero_sub_one_of_mem_normalizedCosinePolySet {n : ℕ} {a : ℝ} {f : ℝ → ℝ}
    (hf : f ∈ normalizedCosinePolySet n a) :
    1 < a ∧ a ≤ f 0 - 1 := by
  rcases hf with ⟨hf_set, ha0, ha1⟩
  have hle := cosineCoeff_one_le_eval_zero_sub_a0 hf_set
  have hlt : cosineCoeff 0 f < cosineCoeff 1 f := hf_set.2.2.2.1
  rw [ha0, ha1] at hle hlt
  exact ⟨hlt, hle⟩

/-- The Arestov extremal functional
$\chi_n(a) = \inf \{f(0) - 1 \mid f \in C_n,\, a_0(f) = 1,\, a_1(f) = a\}$. -/
noncomputable def chi (n : ℕ) (a : ℝ) : ℝ :=
  sInf ((fun f : ℝ → ℝ ↦ f 0 - 1) '' normalizedCosinePolySet n a)

theorem chi_def (n : ℕ) (a : ℝ) :
    chi n a = sInf ((fun f : ℝ → ℝ ↦ f 0 - 1) '' normalizedCosinePolySet n a) := by
  rfl

/-- The image `(fun f ↦ f 0 - 1) '' normalizedCosinePolySet n a` is bounded below. -/
theorem bddBelow_chi_set (n : ℕ) (a : ℝ) :
    BddBelow ((fun f : ℝ → ℝ ↦ f 0 - 1) '' normalizedCosinePolySet n a) := by
  refine ⟨0, ?_⟩
  rintro y ⟨f, hf, rfl⟩
  have h := le_eval_zero_sub_one_of_mem_normalizedCosinePolySet hf
  linarith

/-- Nonnegativity of `chi n a`. -/
theorem chi_nonneg (n : ℕ) (a : ℝ) : 0 ≤ chi n a := by
  rw [chi_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨f, hf, rfl⟩
  have h := le_eval_zero_sub_one_of_mem_normalizedCosinePolySet hf
  linarith

end Papers.arxiv_2411_01385

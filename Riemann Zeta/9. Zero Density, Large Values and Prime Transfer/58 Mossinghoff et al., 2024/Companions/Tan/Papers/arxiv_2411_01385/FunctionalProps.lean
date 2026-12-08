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

import Mathlib.Algebra.Field.Periodic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Functional Properties of $v(f)$ and Double-Root Reduction

This module establishes the structural properties of the Landau zero-free-region functional $v(f)$
on the admissible cosine polynomial class $C_n$, reducing the infimum $V_n = \inf_{f \in C_n} v(f)$
to the subset $C_n^0$ of admissible cosine polynomials whose Chebyshev algebraic polynomial admits
a root of multiplicity at least $2$ in $[-1, 1]$, together with the elementary ratio and radical
inequalities used to compare candidate polynomials.

## Main declarations

* Periodic minimum and attainment: `cosineMin`, `IsCosinePoly.image_Ico_eq_image_Icc`,
  `IsCosinePoly.image_Icc_eq_range`, `IsCosinePoly.image_Ico_eq_range`,
  `IsCosinePoly.exists_mem_Ico_eq_cosineMin`, `IsCosinePoly.cosineMin_le`,
  `IsCosinePoly.le_cosineMin_iff`, `cosineMin_nonneg_of_mem_cosinePolySet`,
  `IsCosinePoly.cosineMin_sub_const`.
* Constant-shift reduction to zero minimum: `cosineMin_lt_cosineCoeff_zero`,
  `sub_cosineMin_mem_cosinePolySet`, `vFunctional_sub_cosineMin_lt`,
  `sub_cosineMin_mem_and_vFunctional_lt`.
* Root multiplicity of nonnegative cosine polynomials:
  `even_and_two_le_rootMultiplicity_of_nonneg_on_Icc`, `IsCosinePoly.eval_one_chebyshevPoly`,
  `eval_one_chebyshevPoly_pos_of_mem_cosinePolySet`,
  `exists_root_and_pi_or_even_rootMultiplicity`.
* Factorization at $\cos \varphi = -1$ and double-root reduction:
  `mul_cos_add_one_add_const_mem_cosinePolySet_iff`, `vFunctional_mul_cos_add_one_lt`,
  `exists_hasDoubleCosineRoot_vFunctional_lt`, `bddBelow_vFunctional_cosinePolyZeroSet`,
  `VConst_eq_sInf_cosinePolyZeroSet`.
* Ratio and radical comparison inequalities: `div_lt_add_div_add`, `lt_add_div_add_of_lt_div`,
  `sqrt_mul_add_sqrt_mul_le`, `sqrt_mul_add_sqrt_mul_eq_iff`, `sqrt_mul_add_sqrt_mul_lt_of_ne`.

## Source correspondence

* `arXiv:2411.01385v2`, Section 2.1 (`\label{th2.1}`, lines 217--234):
  `cosineMin_lt_cosineCoeff_zero`.
* `arXiv:2411.01385v2`, Section 2.1 (`\label{th2.2}`, lines 236--262):
  `sub_cosineMin_mem_cosinePolySet`, `vFunctional_sub_cosineMin_lt`,
  `sub_cosineMin_mem_and_vFunctional_lt`.
* `arXiv:2411.01385v2`, Section 2.1 (`\label{th2.3}`, lines 264--293):
  `exists_root_and_pi_or_even_rootMultiplicity`.
* `arXiv:2411.01385v2`, Section 2.1 (`\label{th2.4}`, lines 298--343):
  `mul_cos_add_one_add_const_mem_cosinePolySet_iff`, `vFunctional_mul_cos_add_one_lt`.
* `arXiv:2411.01385v2`, Section 2.1 (`\label{th2.5}`, lines 346--383):
  `exists_hasDoubleCosineRoot_vFunctional_lt`, `VConst_eq_sInf_cosinePolyZeroSet`.
* `arXiv:2411.01385v2`, Section 2.3 and Appendix A (`\label{th2.9}`, lines 521--530,
  2154--2171): `div_lt_add_div_add`.
* `arXiv:2411.01385v2`, Section 2.3 and Appendix A (`\label{th2.10}`, lines 532--541,
  2174--2191): `lt_add_div_add_of_lt_div`.
* `arXiv:2411.01385v2`, Section 2.3 and Appendix A (`\label{th2.11}`, lines 543--549, 2193--2211):
  `sqrt_mul_add_sqrt_mul_le`, `sqrt_mul_add_sqrt_mul_eq_iff`, `sqrt_mul_add_sqrt_mul_lt_of_ne`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_01385

open scoped Polynomial

/-! ### Part 1: Periodic Minimum on `[0, 2π)` and Attainment -/

/-- The infimum of `f : ℝ → ℝ` over the fundamental period `[0, 2π)`. -/
noncomputable def cosineMin (f : ℝ → ℝ) : ℝ :=
  sInf (f '' Set.Ico 0 (2 * Real.pi))

theorem cosineMin_def (f : ℝ → ℝ) :
    cosineMin f = sInf (f '' Set.Ico 0 (2 * Real.pi)) := by
  rfl

/-- For any cosine polynomial `f`, its image over `[0, 2π)` coincides with its image over
`[0, 2π]`. -/
theorem IsCosinePoly.image_Ico_eq_image_Icc {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f '' Set.Ico 0 (2 * Real.pi) = f '' Set.Icc 0 (2 * Real.pi) := by
  refine Set.Subset.antisymm (Set.image_mono Set.Ico_subset_Icc_self) ?_
  rintro y ⟨φ, hφ, rfl⟩
  rcases lt_or_eq_of_le hφ.2 with hlt | rfl
  · exact ⟨φ, ⟨hφ.1, hlt⟩, rfl⟩
  · exact ⟨0, ⟨le_rfl, by positivity⟩, hf.periodic.eq.symm⟩

/-- For any cosine polynomial `f`, its image over `[0, 2π]` equals `Set.range f`. -/
theorem IsCosinePoly.image_Icc_eq_range {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f '' Set.Icc 0 (2 * Real.pi) = Set.range f := by
  simpa using hf.periodic.image_Icc (by positivity : 0 < 2 * Real.pi) 0

/-- For any cosine polynomial `f`, its image over `[0, 2π)` equals `Set.range f`. -/
theorem IsCosinePoly.image_Ico_eq_range {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    f '' Set.Ico 0 (2 * Real.pi) = Set.range f :=
  hf.image_Ico_eq_image_Icc.trans hf.image_Icc_eq_range

private lemma exists_mem_Ico_forall_le {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    ∃ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), ∀ φ : ℝ, f φ₀ ≤ f φ := by
  have hne : (Set.Icc (0 : ℝ) (2 * Real.pi)).Nonempty :=
    Set.nonempty_Icc.mpr (by positivity)
  obtain ⟨φ₁, hφ₁, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hf.continuous.continuousOn
  have hle_Icc : ∀ φ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), f φ₁ ≤ f φ :=
    isMinOn_iff.mp hmin
  have hle_all : ∀ φ : ℝ, f φ₁ ≤ f φ := fun φ ↦ by
    have hmem : f φ ∈ f '' Set.Icc 0 (2 * Real.pi) := by
      rw [hf.image_Icc_eq_range]
      exact Set.mem_range_self φ
    obtain ⟨ψ, hψ, hψ_eq⟩ := hmem
    exact hψ_eq ▸ hle_Icc ψ hψ
  rcases lt_or_eq_of_le hφ₁.2 with hlt | rfl
  · exact ⟨φ₁, ⟨hφ₁.1, hlt⟩, hle_all⟩
  · refine ⟨0, ⟨le_rfl, by positivity⟩, fun φ ↦ ?_⟩
    rw [← hf.periodic.eq]
    exact hle_all φ

/-- Every cosine polynomial attains its periodic minimum `cosineMin f` at some angle
`φ₀ ∈ [0, 2π)`. -/
theorem IsCosinePoly.exists_mem_Ico_eq_cosineMin {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    ∃ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f φ₀ = cosineMin f := by
  obtain ⟨φ₀, hφ₀, hle⟩ := exists_mem_Ico_forall_le hf
  refine ⟨φ₀, hφ₀, ?_⟩
  rw [cosineMin_def]
  symm
  refine IsLeast.csInf_eq ⟨⟨φ₀, hφ₀, rfl⟩, ?_⟩
  rintro y ⟨φ, _, rfl⟩
  exact hle φ

/-- For any cosine polynomial `f`, `cosineMin f` bounds `f φ` from below at every real angle `φ`. -/
theorem IsCosinePoly.cosineMin_le {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (φ : ℝ) :
    cosineMin f ≤ f φ := by
  obtain ⟨φ₀, hφ₀, hle⟩ := exists_mem_Ico_forall_le hf
  have hmin : f φ₀ = cosineMin f := by
    rw [cosineMin_def]
    symm
    refine IsLeast.csInf_eq ⟨⟨φ₀, hφ₀, rfl⟩, ?_⟩
    rintro y ⟨ψ, _, rfl⟩
    exact hle ψ
  exact hmin ▸ hle φ

/-- A real bound `m` is at most `cosineMin f` if and only if `m ≤ f φ` for all `φ : ℝ`. -/
theorem IsCosinePoly.le_cosineMin_iff {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) {m : ℝ} :
    m ≤ cosineMin f ↔ ∀ φ : ℝ, m ≤ f φ := by
  refine ⟨fun hm φ ↦ hm.trans (hf.cosineMin_le φ), fun h ↦ ?_⟩
  obtain ⟨φ₀, _, hmin⟩ := hf.exists_mem_Ico_eq_cosineMin
  rw [← hmin]
  exact h φ₀

/-- Every admissible cosine polynomial `f ∈ cosinePolySet n` has nonnegative periodic minimum. -/
theorem cosineMin_nonneg_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    0 ≤ cosineMin f := by
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, _, _, _, hnonneg⟩
  exact (hpoly.le_cosineMin_iff).mpr hnonneg

/-- Subtracting a constant `c` from a cosine polynomial shifts `cosineMin` by `-c`. -/
theorem IsCosinePoly.cosineMin_sub_const {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) (c : ℝ) :
    cosineMin (fun φ ↦ f φ - c) = cosineMin f - c := by
  have hf_sub : IsCosinePoly n (fun φ ↦ f φ - c) := hf.sub_const c
  refine le_antisymm ?_ ?_
  · obtain ⟨φ₀, _, hmin⟩ := hf.exists_mem_Ico_eq_cosineMin
    calc cosineMin (fun φ ↦ f φ - c) ≤ f φ₀ - c := hf_sub.cosineMin_le φ₀
      _ = cosineMin f - c := by rw [hmin]
  · exact (hf_sub.le_cosineMin_iff).mpr fun φ ↦ sub_le_sub_right (hf.cosineMin_le φ) c

/-! ### Part 2: Strict Upper Bound on the Minimum and Constant-Shift Reduction -/

/-- For every admissible cosine polynomial `f ∈ cosinePolySet n`, its periodic minimum satisfies
`cosineMin f < cosineCoeff 0 f`. -/
theorem cosineMin_lt_cosineCoeff_zero {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n) :
    cosineMin f < cosineCoeff 0 f := by
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, _, ha0, ha01, _⟩
  have hsub : cosineCoeff 0 (fun φ ↦ f φ - cosineMin f) = cosineCoeff 0 f - cosineMin f :=
    cosineCoeff_zero_sub_const hpoly.continuous (cosineMin f)
  rw [← sub_pos, ← hsub, cosineCoeff_zero_def]
  refine mul_pos (inv_pos.mpr (by positivity)) ?_
  refine intervalIntegral.integral_pos (by positivity)
    (hpoly.sub_const (cosineMin f)).continuous.continuousOn
    (fun φ _ ↦ sub_nonneg.mpr (hpoly.cosineMin_le φ)) ?_
  by_contra hnot
  have hconst : f = fun _ ↦ cosineMin f := by
    ext φ
    have hmem : f φ ∈ f '' Set.Icc 0 (2 * Real.pi) := by
      rw [hpoly.image_Icc_eq_range]
      exact Set.mem_range_self φ
    obtain ⟨ψ, hψ, hψ_eq⟩ := hmem
    have hle : ¬ 0 < f ψ - cosineMin f := fun hpos ↦ hnot ⟨ψ, hψ, hpos⟩
    have hmin : cosineMin f ≤ f ψ := hpoly.cosineMin_le ψ
    linarith
  have ha1 : cosineCoeff 1 f = 0 := by
    rw [hconst, cosineCoeff_const]
    simp
  linarith

/-- Subtracting a strictly positive periodic minimum `cosineMin f > 0` preserves membership in
`cosinePolySet n`. -/
theorem sub_cosineMin_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n)
    (hm : 0 < cosineMin f) :
    (fun φ ↦ f φ - cosineMin f) ∈ cosinePolySet n := by
  have hlt_a0 : cosineMin f < cosineCoeff 0 f := cosineMin_lt_cosineCoeff_zero hf
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, hcoeff, _, ha01, _⟩
  rw [mem_cosinePolySet_iff]
  refine ⟨hpoly.sub_const (cosineMin f), fun k hk ↦ ?_, ?_, ?_,
    fun φ ↦ sub_nonneg.mpr (hpoly.cosineMin_le φ)⟩
  · rcases eq_or_ne k 0 with rfl | hk0
    · rw [cosineCoeff_zero_sub_const hpoly.continuous]
      linarith
    · rw [cosineCoeff_pos_sub_const (Nat.pos_of_ne_zero hk0) hpoly.continuous]
      exact hcoeff k hk
  · rw [cosineCoeff_zero_sub_const hpoly.continuous]
    linarith
  · rw [cosineCoeff_zero_sub_const hpoly.continuous,
      cosineCoeff_pos_sub_const Nat.one_pos hpoly.continuous]
    exact (sub_lt_self (cosineCoeff 0 f) hm).trans ha01

/-- Subtracting a strictly positive periodic minimum `cosineMin f > 0` strictly decreases
`vFunctional`. -/
theorem vFunctional_sub_cosineMin_lt {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n)
    (hm : 0 < cosineMin f) :
    vFunctional (fun φ ↦ f φ - cosineMin f) < vFunctional f := by
  have hnum_pos : 0 < f 0 - cosineCoeff 0 f := eval_zero_sub_a0_pos_of_mem_cosinePolySet hf
  have hlt_a0 : cosineMin f < cosineCoeff 0 f := cosineMin_lt_cosineCoeff_zero hf
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, _, ha0, ha01, _⟩
  rw [vFunctional_def, vFunctional_def, cosineCoeff_zero_sub_const hpoly.continuous,
    cosineCoeff_pos_sub_const Nat.one_pos hpoly.continuous]
  have hnum_eq : f 0 - cosineMin f - (cosineCoeff 0 f - cosineMin f) = f 0 - cosineCoeff 0 f := by
    ring
  rw [hnum_eq]
  have hs1 : Real.sqrt (cosineCoeff 0 f - cosineMin f) < Real.sqrt (cosineCoeff 0 f) :=
    Real.sqrt_lt_sqrt (by linarith) (sub_lt_self _ hm)
  have hs2 : Real.sqrt (cosineCoeff 0 f) < Real.sqrt (cosineCoeff 1 f) :=
    Real.sqrt_lt_sqrt ha0.le ha01
  have hd_pos : 0 < Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f) := by linarith
  have hd_lt : Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f) <
      Real.sqrt (cosineCoeff 1 f) - Real.sqrt (cosineCoeff 0 f - cosineMin f) := by linarith
  refine div_lt_div_of_pos_left hnum_pos (sq_pos_of_pos hd_pos) ?_
  nlinarith

/-- For `f ∈ cosinePolySet n` with `0 < cosineMin f`, shifting `f` by `-cosineMin f` produces an
admissible cosine polynomial with zero minimum and strictly smaller `vFunctional` value. -/
theorem sub_cosineMin_mem_and_vFunctional_lt {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ cosinePolySet n)
    (hm : 0 < cosineMin f) :
    (fun φ ↦ f φ - cosineMin f) ∈ cosinePolySet n ∧
      cosineMin (fun φ ↦ f φ - cosineMin f) = 0 ∧
      vFunctional (fun φ ↦ f φ - cosineMin f) < vFunctional f := by
  have hpoly : IsCosinePoly n f := (mem_cosinePolySet_iff.mp hf).1
  refine ⟨sub_cosineMin_mem_cosinePolySet hf hm, ?_, vFunctional_sub_cosineMin_lt hf hm⟩
  rw [hpoly.cosineMin_sub_const, sub_self]

/-! ### Part 3: Root Multiplicity of Nonnegative Cosine Polynomials with Zero Minimum -/

/-- Any nonzero real polynomial `p` that is nonnegative throughout `[-1, 1]` must have even root
multiplicity (hence multiplicity at least `2`) at every interior root `x₀ ∈ (-1, 1)`. -/
theorem even_and_two_le_rootMultiplicity_of_nonneg_on_Icc {p : ℝ[X]} (hp0 : p ≠ 0)
    (hnonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ p.eval y) {x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Ioo (-1 : ℝ) 1) (hroot : p.eval x₀ = 0) :
    Even (p.rootMultiplicity x₀) ∧ 2 ≤ p.rootMultiplicity x₀ := by
  have hk1 : 1 ≤ p.rootMultiplicity x₀ := by
    rw [Polynomial.le_rootMultiplicity_iff hp0, pow_one, Polynomial.dvd_iff_isRoot]
    exact hroot
  obtain ⟨q, hpq, hndvd⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp0 x₀
  have hq0 : q.eval x₀ ≠ 0 := by
    rwa [Polynomial.dvd_iff_isRoot] at hndvd
  have heven : Even (p.rootMultiplicity x₀) := by
    by_contra hneven
    obtain ⟨m, hm_eq⟩ : Odd (p.rootMultiplicity x₀) := Nat.not_even_iff_odd.mp hneven
    have hcont : ContinuousAt (fun y : ℝ ↦ q.eval y) x₀ := q.continuous.continuousAt
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousAt_iff.mp hcont |q.eval x₀| (abs_pos.mpr hq0)
    let δ : ℝ := min (δ₁ / 2) (min ((x₀ + 1) / 2) ((1 - x₀) / 2))
    have hδ_pos : 0 < δ :=
      lt_min (by linarith) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
    have hδ_lt : δ < δ₁ := (min_le_left _ _).trans_lt (by linarith)
    have hδ_left : δ ≤ (x₀ + 1) / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have hδ_right : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rcases lt_or_gt_of_ne hq0 with hq_neg | hq_pos
    · let y : ℝ := x₀ + δ
      have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hdist : dist y x₀ < δ₁ := by
        rw [Real.dist_eq, show y - x₀ = δ by ring, abs_of_pos hδ_pos]
        exact hδ_lt
      have hq_dist := hδ₁ hdist
      rw [Real.dist_eq, abs_of_neg hq_neg] at hq_dist
      have hqy_neg : q.eval y < 0 := by linarith [(abs_lt.mp hq_dist).2]
      have hp_eval : p.eval y = δ ^ p.rootMultiplicity x₀ * q.eval y := by
        have h := congr_arg (Polynomial.eval y) hpq
        simpa [y, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] using h
      have hp_neg : p.eval y < 0 := by
        rw [hp_eval]
        exact mul_neg_of_pos_of_neg (pow_pos hδ_pos _) hqy_neg
      linarith [hnonneg y hy_mem]
    · let y : ℝ := x₀ - δ
      have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have hdist : dist y x₀ < δ₁ := by
        rw [Real.dist_eq, show y - x₀ = -δ by ring, abs_neg, abs_of_pos hδ_pos]
        exact hδ_lt
      have hq_dist := hδ₁ hdist
      rw [Real.dist_eq, abs_of_pos hq_pos] at hq_dist
      have hqy_pos : 0 < q.eval y := by linarith [(abs_lt.mp hq_dist).1]
      have hp_eval : p.eval y = (-δ) ^ p.rootMultiplicity x₀ * q.eval y := by
        have h := congr_arg (Polynomial.eval y) hpq
        have hyx : y - x₀ = -δ := by ring
        simpa [hyx, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
          Polynomial.eval_X, Polynomial.eval_C] using h
      have hp_neg : p.eval y < 0 := by
        rw [hp_eval, Odd.neg_pow ⟨m, hm_eq⟩ δ, neg_mul]
        exact neg_lt_zero.mpr (mul_pos (pow_pos hδ_pos _) hqy_pos)
      linarith [hnonneg y hy_mem]
  obtain ⟨r, hr⟩ := heven
  exact ⟨⟨r, hr⟩, by omega⟩

/-- Evaluating `chebyshevPoly n f` at `1` equals `f 0` for any cosine polynomial `f` of degree at
most `n`. -/
theorem IsCosinePoly.eval_one_chebyshevPoly {n : ℕ} {f : ℝ → ℝ} (hf : IsCosinePoly n f) :
    (chebyshevPoly n f).eval 1 = f 0 := by
  simpa using hf.eval_chebyshevPoly_cos 0

/-- For every `f ∈ cosinePolySet n`, `(chebyshevPoly n f).eval 1` is strictly positive, so `1` is
never a root of `chebyshevPoly n f`. -/
theorem eval_one_chebyshevPoly_pos_of_mem_cosinePolySet {n : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) :
    0 < (chebyshevPoly n f).eval 1 := by
  rw [((mem_cosinePolySet_iff.mp hf).1).eval_one_chebyshevPoly]
  exact eval_zero_pos_of_mem_cosinePolySet hf

private lemma eq_pi_of_mem_Ico_of_cos_eq_neg_one {φ₀ : ℝ}
    (hφ₀ : φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (hcos : Real.cos φ₀ = -1) :
    φ₀ = Real.pi := by
  rcases lt_trichotomy φ₀ Real.pi with hlt | rfl | hgt
  · have hlt_cos : Real.cos Real.pi < Real.cos φ₀ :=
      Real.strictAntiOn_cos ⟨hφ₀.1, hlt.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt
    rw [Real.cos_pi, hcos] at hlt_cos
    exact (lt_irrefl _ hlt_cos).elim
  · rfl
  · let ψ : ℝ := 2 * Real.pi - φ₀
    have hψ_mem : ψ ∈ Set.Icc 0 Real.pi := ⟨by linarith [hφ₀.2], by linarith⟩
    have hψ_lt : ψ < Real.pi := by linarith
    have hcos_ψ : Real.cos ψ = -1 := by
      have harg : ψ = -φ₀ + 2 * Real.pi := by ring
      rw [harg, Real.cos_add_two_pi, Real.cos_neg, hcos]
    have hlt_cos : Real.cos Real.pi < Real.cos ψ :=
      Real.strictAntiOn_cos hψ_mem ⟨Real.pi_pos.le, le_rfl⟩ hψ_lt
    rw [Real.cos_pi, hcos_ψ] at hlt_cos
    exact (lt_irrefl _ hlt_cos).elim

/-- Any admissible cosine polynomial `f ∈ cosinePolySet n` with `cosineMin f = 0` has at least one
root `φ₀ ∈ [0, 2π)`, and every root `φ₀ ∈ [0, 2π)` either equals `π` or corresponds to an even-order
root `cos φ₀` of `chebyshevPoly n f` of multiplicity at least `2`. -/
theorem exists_root_and_pi_or_even_rootMultiplicity {n : ℕ} {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) (hm : cosineMin f = 0) :
    (∃ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f φ₀ = 0) ∧
      ∀ φ₀ ∈ Set.Ico (0 : ℝ) (2 * Real.pi), f φ₀ = 0 →
        φ₀ = Real.pi ∨
          (Even ((chebyshevPoly n f).rootMultiplicity (Real.cos φ₀)) ∧
            2 ≤ (chebyshevPoly n f).rootMultiplicity (Real.cos φ₀)) := by
  have hp0 : chebyshevPoly n f ≠ 0 := chebyshevPoly_ne_zero_of_mem_cosinePolySet hf
  have hp1_pos : 0 < (chebyshevPoly n f).eval 1 :=
    eval_one_chebyshevPoly_pos_of_mem_cosinePolySet hf
  rcases mem_cosinePolySet_iff.mp hf with ⟨hpoly, _, _, _, hnonneg⟩
  refine ⟨?_, fun φ₀ hφ₀ hf₀ ↦ ?_⟩
  · obtain ⟨φ₀, hφ₀, hmin⟩ := hpoly.exists_mem_Ico_eq_cosineMin
    exact ⟨φ₀, hφ₀, hmin.trans hm⟩
  · have hp_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (chebyshevPoly n f).eval y := fun y hy ↦ by
      rw [hpoly.eval_chebyshevPoly_of_mem_Icc hy]
      exact hnonneg (Real.arccos y)
    have hp_root : (chebyshevPoly n f).eval (Real.cos φ₀) = 0 := by
      rw [hpoly.eval_chebyshevPoly_cos]
      exact hf₀
    have hcos_ne_one : Real.cos φ₀ ≠ 1 := by
      intro h1
      rw [h1] at hp_root
      linarith
    have hcos_lt_one : Real.cos φ₀ < 1 :=
      lt_of_le_of_ne (Real.cos_le_one φ₀) hcos_ne_one
    rcases eq_or_lt_of_le (Real.neg_one_le_cos φ₀) with hneg | hgt
    · exact Or.inl (eq_pi_of_mem_Ico_of_cos_eq_neg_one hφ₀ hneg.symm)
    · exact Or.inr
        (even_and_two_le_rootMultiplicity_of_nonneg_on_Icc hp0 hp_nonneg ⟨hgt, hcos_lt_one⟩ hp_root)

/-! ### Part 4: Factorization at `cos φ = -1` and Double-Root Reduction -/

/-- For `n ≥ 2`, `m > 0`, and any nonnegative cosine polynomial `g` of degree at most `n - 1`,
`φ ↦ (cos φ + 1) * (g φ + m)` lies in `cosinePolySet n` if and only if
`φ ↦ (cos φ + 1) * g φ` lies in `cosinePolySet n`. -/
theorem mul_cos_add_one_add_const_mem_cosinePolySet_iff {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m)
    {g : ℝ → ℝ} (hg_poly : IsCosinePoly (n - 1) g) (hg_nonneg : ∀ φ, 0 ≤ g φ) :
    (fun φ ↦ (Real.cos φ + 1) * (g φ + m)) ∈ cosinePolySet n ↔
      (fun φ ↦ (Real.cos φ + 1) * g φ) ∈ cosinePolySet n := by
  let fBar : ℝ → ℝ := fun φ ↦ (Real.cos φ + 1) * g φ
  let f : ℝ → ℝ := fun φ ↦ (Real.cos φ + 1) * (g φ + m)
  have hfBar_poly : IsCosinePoly n fBar := by
    have h := hg_poly.mul_cos_add_const 1
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  have hf_eq : f = fun φ ↦ fBar φ + m * Real.cos φ + m := by
    ext φ
    dsimp only [f, fBar]
    ring
  have hf_poly : IsCosinePoly n f := by
    have hcos : IsCosinePoly n Real.cos := by
      simpa using isCosinePoly_cos_nat_mul (by omega : 1 ≤ n)
    rw [hf_eq]
    exact (hfBar_poly.add (hcos.smul m)).add_const m
  have hcoeff0 : cosineCoeff 0 f = cosineCoeff 0 fBar + m := by
    rw [hf_eq, cosineCoeff_add_mul_cos_add_const 0 hfBar_poly.continuous m m]
    simp
  have hcoeff1 : cosineCoeff 1 f = cosineCoeff 1 fBar + m := by
    rw [hf_eq, cosineCoeff_add_mul_cos_add_const 1 hfBar_poly.continuous m m]
    simp
  have hcoeff_ge2 : ∀ k, 2 ≤ k → cosineCoeff k f = cosineCoeff k fBar := fun k hk ↦ by
    rw [hf_eq, cosineCoeff_add_mul_cos_add_const k hfBar_poly.continuous m m]
    have hk0 : k ≠ 0 := by omega
    have hk1 : k ≠ 1 := by omega
    simp [hk0, hk1]
  change f ∈ cosinePolySet n ↔ fBar ∈ cosinePolySet n
  rw [mem_cosinePolySet_iff, mem_cosinePolySet_iff]
  constructor
  · rintro ⟨_, hcoeff, _, ha01, _⟩
    have hfBar_nonneg : ∀ φ : ℝ, 0 ≤ fBar φ := fun φ ↦
      mul_nonneg (by linarith [Real.neg_one_le_cos φ]) (hg_nonneg φ)
    have hdiff : cosineCoeff 0 fBar < cosineCoeff 1 fBar := by linarith
    have ha0_bar : 0 < cosineCoeff 0 fBar := by
      rw [cosineCoeff_zero_def]
      refine mul_pos (inv_pos.mpr (by positivity)) ?_
      refine intervalIntegral.integral_pos (by positivity)
        hfBar_poly.continuous.continuousOn (fun φ _ ↦ hfBar_nonneg φ) ?_
      by_contra hnot
      have hzero : fBar = fun _ ↦ 0 := by
        ext φ
        have hmem : fBar φ ∈ fBar '' Set.Icc 0 (2 * Real.pi) := by
          rw [hfBar_poly.image_Icc_eq_range]
          exact Set.mem_range_self φ
        obtain ⟨ψ, hψ, hψ_eq⟩ := hmem
        have hle : ¬ 0 < fBar ψ := fun hpos ↦ hnot ⟨ψ, hψ, hpos⟩
        have hnn : 0 ≤ fBar ψ := hfBar_nonneg ψ
        linarith
      have h0 : cosineCoeff 0 fBar = 0 := by
        rw [hzero, cosineCoeff_const]
        simp
      have h1 : cosineCoeff 1 fBar = 0 := by
        rw [hzero, cosineCoeff_const]
        simp
      linarith
    refine ⟨hfBar_poly, fun k hk ↦ ?_, ha0_bar, hdiff, hfBar_nonneg⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
    · exact ha0_bar.le
    · linarith
    · rw [← hcoeff_ge2 k hk2]
      exact hcoeff k hk
  · rintro ⟨_, hcoeff, ha0, ha01, _⟩
    refine ⟨hf_poly, fun k hk ↦ ?_, by linarith, by linarith, fun φ ↦ ?_⟩
    · rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | hk2
      · linarith [hcoeff 0 (by omega)]
      · linarith [hcoeff 1 (by omega)]
      · rw [hcoeff_ge2 k hk2]
        exact hcoeff k hk
    · exact mul_nonneg (by linarith [Real.neg_one_le_cos φ]) (by linarith [hg_nonneg φ])

/-- For `n ≥ 2`, `m > 0`, and any nonnegative cosine polynomial `g` of degree at most `n - 1` such
that `φ ↦ (cos φ + 1) * (g φ + m)` lies in `cosinePolySet n`, removing `+ m` strictly reduces
`vFunctional`. -/
theorem vFunctional_mul_cos_add_one_lt {n : ℕ} (hn : 2 ≤ n) {m : ℝ} (hm : 0 < m) {g : ℝ → ℝ}
    (hg_poly : IsCosinePoly (n - 1) g) (hg_nonneg : ∀ φ, 0 ≤ g φ)
    (hf : (fun φ ↦ (Real.cos φ + 1) * (g φ + m)) ∈ cosinePolySet n) :
    vFunctional (fun φ ↦ (Real.cos φ + 1) * g φ) <
      vFunctional (fun φ ↦ (Real.cos φ + 1) * (g φ + m)) := by
  let fBar : ℝ → ℝ := fun φ ↦ (Real.cos φ + 1) * g φ
  let f : ℝ → ℝ := fun φ ↦ (Real.cos φ + 1) * (g φ + m)
  have hfBar : fBar ∈ cosinePolySet n :=
    (mul_cos_add_one_add_const_mem_cosinePolySet_iff hn hm hg_poly hg_nonneg).mp hf
  have hnum_bar_pos : 0 < fBar 0 - cosineCoeff 0 fBar :=
    eval_zero_sub_a0_pos_of_mem_cosinePolySet hfBar
  rcases mem_cosinePolySet_iff.mp hfBar with ⟨hfBar_poly, _, ha0, ha01, _⟩
  have hf_eq : f = fun φ ↦ fBar φ + m * Real.cos φ + m := by
    ext φ
    dsimp only [f, fBar]
    ring
  have hcoeff0 : cosineCoeff 0 f = cosineCoeff 0 fBar + m := by
    rw [hf_eq, cosineCoeff_add_mul_cos_add_const 0 hfBar_poly.continuous m m]
    simp
  have hcoeff1 : cosineCoeff 1 f = cosineCoeff 1 fBar + m := by
    rw [hf_eq, cosineCoeff_add_mul_cos_add_const 1 hfBar_poly.continuous m m]
    simp
  have hf0 : f 0 = fBar 0 + 2 * m := by
    dsimp only [f, fBar]
    rw [Real.cos_zero]
    ring
  let a₀ : ℝ := cosineCoeff 0 fBar
  let a₁ : ℝ := cosineCoeff 1 fBar
  have hs_bar_pos : 0 < Real.sqrt a₁ - Real.sqrt a₀ :=
    sub_pos.mpr (Real.sqrt_lt_sqrt ha0.le ha01)
  have hs_f_pos : 0 < Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m) :=
    sub_pos.mpr (Real.sqrt_lt_sqrt (by linarith) (by linarith))
  have hconj_bar :
      (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) = a₁ - a₀ := by
    nlinarith [Real.sq_sqrt ha0.le, Real.sq_sqrt (ha0.trans ha01).le]
  have hconj_f :
      (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) *
        (Real.sqrt (a₁ + m) + Real.sqrt (a₀ + m)) = a₁ - a₀ := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ a₀ + m),
      Real.sq_sqrt (by linarith : 0 ≤ a₁ + m)]
  have hsum_lt :
      Real.sqrt a₁ + Real.sqrt a₀ < Real.sqrt (a₁ + m) + Real.sqrt (a₀ + m) :=
    add_lt_add (Real.sqrt_lt_sqrt (ha0.trans ha01).le (by linarith))
      (Real.sqrt_lt_sqrt ha0.le (by linarith))
  have hsum_bar_pos : 0 < Real.sqrt a₁ + Real.sqrt a₀ := by positivity
  have hs_lt : Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m) < Real.sqrt a₁ - Real.sqrt a₀ := by
    have hmul_lt :
        (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) * (Real.sqrt a₁ + Real.sqrt a₀) <
          (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) := by
      calc (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) * (Real.sqrt a₁ + Real.sqrt a₀)
          < (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) *
              (Real.sqrt (a₁ + m) + Real.sqrt (a₀ + m)) :=
            mul_lt_mul_of_pos_left hsum_lt hs_f_pos
        _ = (Real.sqrt a₁ - Real.sqrt a₀) * (Real.sqrt a₁ + Real.sqrt a₀) := by
            rw [hconj_f, hconj_bar]
    exact lt_of_mul_lt_mul_right hmul_lt hsum_bar_pos.le
  have hsq_lt :
      (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) ^ 2 < (Real.sqrt a₁ - Real.sqrt a₀) ^ 2 := by
    nlinarith
  change vFunctional fBar < vFunctional f
  rw [vFunctional_def, vFunctional_def, hcoeff0, hcoeff1, hf0]
  have hnum_f : fBar 0 + 2 * m - (a₀ + m) = (fBar 0 - a₀) + m := by ring
  change (fBar 0 - a₀) / (Real.sqrt a₁ - Real.sqrt a₀) ^ 2 <
    (fBar 0 + 2 * m - (a₀ + m)) / (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) ^ 2
  rw [hnum_f]
  calc (fBar 0 - a₀) / (Real.sqrt a₁ - Real.sqrt a₀) ^ 2
      < (fBar 0 - a₀) / (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) ^ 2 :=
        div_lt_div_of_pos_left hnum_bar_pos (sq_pos_of_pos hs_f_pos) hsq_lt
    _ < ((fBar 0 - a₀) + m) / (Real.sqrt (a₁ + m) - Real.sqrt (a₀ + m)) ^ 2 :=
        div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hs_f_pos)

private lemma exists_factor_add_one_pos_on_Icc {n : ℕ} {f₁ : ℝ → ℝ}
    (hf₁ : f₁ ∈ cosinePolySet n) (hm₁ : cosineMin f₁ = 0) (hnd₁ : ¬ HasDoubleCosineRoot n f₁) :
    ∃ q : ℝ[X], chebyshevPoly n f₁ = (Polynomial.X + 1) * q ∧ q.natDegree ≤ n - 1 ∧
      ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 < q.eval x := by
  let p₁ : ℝ[X] := chebyshevPoly n f₁
  have hp₁0 : p₁ ≠ 0 := chebyshevPoly_ne_zero_of_mem_cosinePolySet hf₁
  have hf₁_poly : IsCosinePoly n f₁ := (mem_cosinePolySet_iff.mp hf₁).1
  have hf₁_nonneg : ∀ φ : ℝ, 0 ≤ f₁ φ := (mem_cosinePolySet_iff.mp hf₁).2.2.2.2
  obtain ⟨⟨φ₀, hφ₀, hf₁_φ₀⟩, hroots⟩ := exists_root_and_pi_or_even_rootMultiplicity hf₁ hm₁
  have hno_mult2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1, p₁.rootMultiplicity x < 2 := fun x hx ↦ by
    by_contra hge
    exact hnd₁ (hasDoubleCosineRoot_iff.mpr ⟨x, hx, Nat.not_lt.mp hge⟩)
  have hφ₀_pi : φ₀ = Real.pi := by
    rcases hroots φ₀ hφ₀ hf₁_φ₀ with hpi | ⟨_, hge⟩
    · exact hpi
    · exfalso
      exact (hno_mult2 (Real.cos φ₀) ⟨Real.neg_one_le_cos φ₀, Real.cos_le_one φ₀⟩).not_ge hge
  have hp₁_neg_one : p₁.eval (-1) = 0 := by
    have h := hf₁_poly.eval_chebyshevPoly_cos Real.pi
    rw [Real.cos_pi] at h
    rw [h, ← hφ₀_pi, hf₁_φ₀]
  have hp₁_pos_Ioc : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, 0 < p₁.eval x := fun x hx ↦ by
    have hnn : 0 ≤ p₁.eval x := by
      rw [hf₁_poly.eval_chebyshevPoly_of_mem_Icc ⟨hx.1.le, hx.2⟩]
      exact hf₁_nonneg (Real.arccos x)
    refine lt_of_le_of_ne hnn fun heq ↦ ?_
    let φ : ℝ := Real.arccos x
    have hφ_mem : φ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) :=
      ⟨Real.arccos_nonneg x, (Real.arccos_le_pi x).trans_lt (by linarith [Real.pi_pos])⟩
    have hφ_ne_pi : φ ≠ Real.pi := by
      intro hpi
      have hcos := Real.cos_arccos hx.1.le hx.2
      change Real.cos φ = x at hcos
      rw [hpi, Real.cos_pi] at hcos
      linarith [hx.1]
    have hf₁_φ : f₁ φ = 0 := by
      have h := hf₁_poly.eval_chebyshevPoly_of_mem_Icc ⟨hx.1.le, hx.2⟩
      exact h.symm.trans heq.symm
    rcases hroots φ hφ_mem hf₁_φ with hpi | ⟨_, hge⟩
    · exact hφ_ne_pi hpi
    · exact (hno_mult2 (Real.cos φ) ⟨Real.neg_one_le_cos φ, Real.cos_le_one φ⟩).not_ge hge
  have hX_sub : (Polynomial.X - Polynomial.C (-1 : ℝ)) = Polynomial.X + 1 := by
    rw [map_neg, map_one, sub_neg_eq_add]
  have hdvd₁ : (Polynomial.X + 1) ∣ p₁ := by
    rw [← hX_sub, Polynomial.dvd_iff_isRoot]
    exact hp₁_neg_one
  obtain ⟨q, hp₁_eq⟩ := hdvd₁
  have hX1_ne : (Polynomial.X + 1 : ℝ[X]) ≠ 0 := Polynomial.X_add_C_ne_zero 1
  have hq0 : q ≠ 0 := fun h ↦ hp₁0 (by simp [hp₁_eq, h])
  have hq_deg : q.natDegree ≤ n - 1 := by
    have hdeg : p₁.natDegree ≤ n := natDegree_chebyshevPoly_le n f₁
    rw [hp₁_eq, Polynomial.natDegree_mul hX1_ne hq0,
      show (Polynomial.X + 1 : ℝ[X]) = Polynomial.X + Polynomial.C 1 by simp,
      Polynomial.natDegree_X_add_C] at hdeg
    omega
  have hq_neg_one_ne : q.eval (-1) ≠ 0 := by
    intro hq_zero
    have hdvd_q : (Polynomial.X + 1) ∣ q := by
      rw [← hX_sub, Polynomial.dvd_iff_isRoot]
      exact hq_zero
    obtain ⟨r, hqr⟩ := hdvd_q
    have hdvd_sq : (Polynomial.X - Polynomial.C (-1 : ℝ)) ^ 2 ∣ p₁ := by
      refine ⟨r, ?_⟩
      rw [hX_sub, hp₁_eq, hqr]
      ring
    have hmult2 : 2 ≤ p₁.rootMultiplicity (-1) :=
      (Polynomial.le_rootMultiplicity_iff hp₁0).mpr hdvd_sq
    exact (hno_mult2 (-1) (by norm_num)).not_ge hmult2
  have hq_pos_Ioc : ∀ x ∈ Set.Ioc (-1 : ℝ) 1, 0 < q.eval x := fun x hx ↦ by
    have hp_pos : 0 < (x + 1) * q.eval x := by
      have h := hp₁_pos_Ioc x hx
      rwa [hp₁_eq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_one] at h
    exact pos_of_mul_pos_right hp_pos (by linarith [hx.1])
  refine ⟨q, hp₁_eq, hq_deg, fun x hx ↦ ?_⟩
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · refine lt_of_le_of_ne ?_ hq_neg_one_ne.symm
    by_contra hneg
    have hlt : q.eval (-1) < 0 := lt_of_not_ge hneg
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
      Metric.continuousAt_iff.mp q.continuous.continuousAt (-q.eval (-1)) (by linarith)
    let y : ℝ := -1 + min (δ₁ / 2) 1
    have hpos : 0 < min (δ₁ / 2) 1 := lt_min (by linarith) zero_lt_one
    have hy_mem : y ∈ Set.Ioc (-1 : ℝ) 1 :=
      ⟨by linarith, by linarith [min_le_right (δ₁ / 2) 1]⟩
    have hdist : dist y (-1) < δ₁ := by
      rw [Real.dist_eq, show y - (-1) = min (δ₁ / 2) 1 by ring, abs_of_pos hpos]
      linarith [min_le_left (δ₁ / 2) 1]
    have hq_dist := hδ₁ hdist
    rw [Real.dist_eq] at hq_dist
    linarith [(abs_lt.mp hq_dist).2, hq_pos_Ioc y hy_mem]
  · exact hq_pos_Ioc x ⟨hgt, hx.2⟩

private lemma exists_doubleRoot_lt_of_cosineMin_eq_zero {n : ℕ} (hn : 2 ≤ n) {f₁ : ℝ → ℝ}
    (hf₁ : f₁ ∈ cosinePolySet n) (hm₁ : cosineMin f₁ = 0) (hnd₁ : ¬ HasDoubleCosineRoot n f₁) :
    ∃ fBar ∈ cosinePolyZeroSet n, vFunctional fBar < vFunctional f₁ := by
  have hf₁_poly : IsCosinePoly n f₁ := (mem_cosinePolySet_iff.mp hf₁).1
  obtain ⟨q, hp₁_eq, hq_deg, hq_pos_Icc⟩ := exists_factor_add_one_pos_on_Icc hf₁ hm₁ hnd₁
  let G : ℝ → ℝ := fun φ ↦ q.eval (Real.cos φ)
  have hG_poly : IsCosinePoly (n - 1) G := isCosinePoly_eval_cos_of_natDegree_le hq_deg
  obtain ⟨φ₁, _, hG_φ₁⟩ := hG_poly.exists_mem_Ico_eq_cosineMin
  let m₁ : ℝ := cosineMin G
  have hm₁_pos : 0 < m₁ := by
    change 0 < cosineMin G
    rw [← hG_φ₁]
    exact hq_pos_Icc (Real.cos φ₁) ⟨Real.neg_one_le_cos φ₁, Real.cos_le_one φ₁⟩
  let g : ℝ → ℝ := fun φ ↦ G φ - m₁
  have hg_poly : IsCosinePoly (n - 1) g := hG_poly.sub_const m₁
  have hg_nonneg : ∀ φ : ℝ, 0 ≤ g φ := fun φ ↦ sub_nonneg.mpr (hG_poly.cosineMin_le φ)
  have hf₁_eq : f₁ = fun φ ↦ (Real.cos φ + 1) * (g φ + m₁) := by
    ext φ
    have h := (hf₁_poly.eval_chebyshevPoly_cos φ).symm
    rw [h, hp₁_eq, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_one]
    dsimp only [g, G]
    ring
  let fBar : ℝ → ℝ := fun φ ↦ (Real.cos φ + 1) * g φ
  have hf₁_form : (fun φ ↦ (Real.cos φ + 1) * (g φ + m₁)) ∈ cosinePolySet n := hf₁_eq ▸ hf₁
  have hfBar_mem : fBar ∈ cosinePolySet n :=
    (mul_cos_add_one_add_const_mem_cosinePolySet_iff hn hm₁_pos hg_poly hg_nonneg).mp hf₁_form
  have hvBar_lt : vFunctional fBar < vFunctional f₁ := by
    rw [hf₁_eq]
    exact vFunctional_mul_cos_add_one_lt hn hm₁_pos hg_poly hg_nonneg hf₁_form
  refine ⟨fBar, mem_cosinePolyZeroSet_iff.mpr ⟨hfBar_mem, ?_⟩, hvBar_lt⟩
  let qBar : ℝ[X] := q - Polynomial.C m₁
  let pBar : ℝ[X] := (Polynomial.X + 1) * qBar
  have hcheb_bar : chebyshevPoly n fBar = pBar := by
    symm
    refine ((mem_cosinePolySet_iff.mp hfBar_mem).1).eq_chebyshevPoly_of_eval_cos fun φ ↦ ?_
    simp [pBar, qBar, fBar, g, G]
  have hpBar0 : pBar ≠ 0 := by
    rw [← hcheb_bar]
    exact chebyshevPoly_ne_zero_of_mem_cosinePolySet hfBar_mem
  have hqBar0 : qBar ≠ 0 := fun h ↦ hpBar0 (by simp [pBar, h])
  let x₁ : ℝ := Real.cos φ₁
  have hx₁_mem : x₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_cos φ₁, Real.cos_le_one φ₁⟩
  have hqBar_root : qBar.eval x₁ = 0 := by
    simp [qBar, x₁, ← hG_φ₁, m₁, G]
  have hx₁_ne_one : x₁ ≠ 1 := by
    intro hx1
    have hp1_pos : 0 < (chebyshevPoly n fBar).eval 1 :=
      eval_one_chebyshevPoly_pos_of_mem_cosinePolySet hfBar_mem
    rw [hcheb_bar] at hp1_pos
    have hp1_zero : pBar.eval 1 = 0 := by
      rw [← hx1]
      simp [pBar, hqBar_root]
    linarith
  have hx₁_lt_one : x₁ < 1 := lt_of_le_of_ne hx₁_mem.2 hx₁_ne_one
  have hX_sub : (Polynomial.X - Polynomial.C (-1 : ℝ)) = Polynomial.X + 1 := by
    rw [map_neg, map_one, sub_neg_eq_add]
  rw [hasDoubleCosineRoot_iff, hcheb_bar]
  rcases eq_or_lt_of_le hx₁_mem.1 with hneg | hgt
  · refine ⟨-1, by norm_num, (Polynomial.le_rootMultiplicity_iff hpBar0).mpr ?_⟩
    have hdvd_qBar : (Polynomial.X + 1) ∣ qBar := by
      rw [← hX_sub, Polynomial.dvd_iff_isRoot, hneg]
      exact hqBar_root
    obtain ⟨r, hqr⟩ := hdvd_qBar
    refine ⟨r, ?_⟩
    rw [hX_sub, show pBar = (Polynomial.X + 1) * qBar from rfl, hqr]
    ring
  · have hqBar_nonneg : ∀ y ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ qBar.eval y := fun y hy ↦ by
      have hcos : Real.cos (Real.arccos y) = y := Real.cos_arccos hy.1 hy.2
      have hev : qBar.eval y = g (Real.arccos y) := by
        simp [qBar, g, G, hcos]
      rw [hev]
      exact hg_nonneg (Real.arccos y)
    have hmult_q :=
      (even_and_two_le_rootMultiplicity_of_nonneg_on_Icc hqBar0 hqBar_nonneg ⟨hgt, hx₁_lt_one⟩
        hqBar_root).2
    refine ⟨x₁, hx₁_mem, (Polynomial.le_rootMultiplicity_iff hpBar0).mpr ?_⟩
    exact dvd_mul_of_dvd_right ((Polynomial.le_rootMultiplicity_iff hqBar0).mp hmult_q) _

/-- Given `n ≥ 2` and any admissible cosine polynomial `f ∈ cosinePolySet n` without a root of
multiplicity at least `2` in `[-1, 1]`, there exists `fBar ∈ cosinePolyZeroSet n` with
`vFunctional fBar < vFunctional f`. -/
theorem exists_hasDoubleCosineRoot_vFunctional_lt {n : ℕ} (hn : 2 ≤ n) {f : ℝ → ℝ}
    (hf : f ∈ cosinePolySet n) (hnd : ¬ HasDoubleCosineRoot n f) :
    ∃ fBar ∈ cosinePolyZeroSet n, vFunctional fBar < vFunctional f := by
  let m₀ : ℝ := cosineMin f
  have hm₀_nonneg : 0 ≤ m₀ := cosineMin_nonneg_of_mem_cosinePolySet hf
  rcases eq_or_lt_of_le hm₀_nonneg with hm₀_zero | hm₀_pos
  · exact exists_doubleRoot_lt_of_cosineMin_eq_zero hn hf hm₀_zero.symm hnd
  · let f₁ : ℝ → ℝ := fun φ ↦ f φ - m₀
    obtain ⟨hf₁_mem, hm₁_zero, hv₁_lt⟩ := sub_cosineMin_mem_and_vFunctional_lt hf hm₀_pos
    by_cases hd₁ : HasDoubleCosineRoot n f₁
    · exact ⟨f₁, mem_cosinePolyZeroSet_iff.mpr ⟨hf₁_mem, hd₁⟩, hv₁_lt⟩
    · obtain ⟨fBar, hfBar_mem, hvBar_lt⟩ :=
        exists_doubleRoot_lt_of_cosineMin_eq_zero hn hf₁_mem hm₁_zero hd₁
      exact ⟨fBar, hfBar_mem, hvBar_lt.trans hv₁_lt⟩

/-- The image `vFunctional '' cosinePolyZeroSet n` is bounded below. -/
theorem bddBelow_vFunctional_cosinePolyZeroSet (n : ℕ) :
    BddBelow (vFunctional '' cosinePolyZeroSet n) :=
  (bddBelow_vFunctional_cosinePolySet n).mono
    (Set.image_mono (cosinePolyZeroSet_subset_cosinePolySet n))

/-- For every `n ≥ 2`, the extremal constant `VConst n` over `cosinePolySet n` equals the infimum
of `vFunctional` over the double-root subset `cosinePolyZeroSet n`. -/
theorem VConst_eq_sInf_cosinePolyZeroSet {n : ℕ} (hn : 2 ≤ n) :
    VConst n = sInf (vFunctional '' cosinePolyZeroSet n) := by
  rw [VConst_def]
  refine le_antisymm ?_ ?_
  · exact csInf_le_csInf (bddBelow_vFunctional_cosinePolySet n)
      ((cosinePolyZeroSet_nonempty hn).image vFunctional)
      (Set.image_mono (cosinePolyZeroSet_subset_cosinePolySet n))
  · refine le_csInf ((cosinePolySet_nonempty hn).image vFunctional) ?_
    rintro y ⟨f, hf, rfl⟩
    by_cases hd : HasDoubleCosineRoot n f
    · exact csInf_le (bddBelow_vFunctional_cosinePolyZeroSet n)
        ⟨f, mem_cosinePolyZeroSet_iff.mpr ⟨hf, hd⟩, rfl⟩
    · obtain ⟨fBar, hfBar, hlt⟩ := exists_hasDoubleCosineRoot_vFunctional_lt hn hf hd
      exact (csInf_le (bddBelow_vFunctional_cosinePolyZeroSet n) ⟨fBar, hfBar, rfl⟩).trans hlt.le

/-! ### Part 5: Elementary Ratio and Radical Comparison Inequalities -/

/-- Mediant lower-bound inequality: for positive denominators `b > 0` and `db > 0`, if
`a / b < da / db`, then `a / b < (a + da) / (b + db)`. -/
lemma div_lt_add_div_add {a b da db : ℝ} (hb : 0 < b) (hdb : 0 < db) (h : a / b < da / db) :
    a / b < (a + da) / (b + db) := by
  have hsum : 0 < b + db := add_pos hb hdb
  have hmul : a * db < da * b := (div_lt_div_iff₀ hb hdb).mp h
  rw [div_lt_div_iff₀ hb hsum]
  linarith

/-- If `k < a₁ / b₁` and `k < a₂ / b₂` with positive denominators `b₁ > 0` and `b₂ > 0`, then
`k < (a₁ + a₂) / (b₁ + b₂)`. -/
lemma lt_add_div_add_of_lt_div {a₁ a₂ b₁ b₂ k : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂)
    (h₁ : k < a₁ / b₁) (h₂ : k < a₂ / b₂) :
    k < (a₁ + a₂) / (b₁ + b₂) := by
  rcases lt_trichotomy (a₁ / b₁) (a₂ / b₂) with hlt | heq | hgt
  · exact h₁.trans (div_lt_add_div_add hb₁ hb₂ hlt)
  · have hsum : 0 < b₁ + b₂ := add_pos hb₁ hb₂
    have ha₁_eq : a₁ = (a₂ / b₂) * b₁ := (div_eq_iff hb₁.ne').mp heq
    have hmed : (a₁ + a₂) / (b₁ + b₂) = a₂ / b₂ := by
      rw [div_eq_div_iff hsum.ne' hb₂.ne', ha₁_eq]
      field_simp [hb₂.ne']
    rwa [hmed]
  · have hcomm : (a₁ + a₂) / (b₁ + b₂) = (a₂ + a₁) / (b₂ + b₁) := by
      rw [add_comm a₁ a₂, add_comm b₁ b₂]
    rw [hcomm]
    exact h₂.trans (div_lt_add_div_add hb₂ hb₁ hgt)

private lemma sq_sub_sqrt_mul_identity {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hda : 0 < da) (hdb : 0 < db) :
    (a + da) * (b + db) - (Real.sqrt (a * b) + Real.sqrt (da * db)) ^ 2 =
      (Real.sqrt (a * db) - Real.sqrt (b * da)) ^ 2 := by
  have hab : 0 ≤ a * b := mul_nonneg ha.le hb.le
  have hdad : 0 ≤ da * db := mul_nonneg hda.le hdb.le
  have hadb : 0 ≤ a * db := mul_nonneg ha.le hdb.le
  have hbda : 0 ≤ b * da := mul_nonneg hb.le hda.le
  have hprod : Real.sqrt (a * b) * Real.sqrt (da * db) =
      Real.sqrt (a * db) * Real.sqrt (b * da) := by
    rw [← Real.sqrt_mul hab, ← Real.sqrt_mul hadb]
    exact congr_arg Real.sqrt (by ring)
  calc (a + da) * (b + db) - (Real.sqrt (a * b) + Real.sqrt (da * db)) ^ 2
      = (a + da) * (b + db) -
          ((Real.sqrt (a * b)) ^ 2 + (Real.sqrt (da * db)) ^ 2 +
            2 * (Real.sqrt (a * b) * Real.sqrt (da * db))) := by ring
    _ = a * db + b * da - 2 * (Real.sqrt (a * db) * Real.sqrt (b * da)) := by
        rw [Real.sq_sqrt hab, Real.sq_sqrt hdad, hprod]
        ring
    _ = (Real.sqrt (a * db)) ^ 2 + (Real.sqrt (b * da)) ^ 2 -
          2 * (Real.sqrt (a * db) * Real.sqrt (b * da)) := by
        rw [Real.sq_sqrt hadb, Real.sq_sqrt hbda]
    _ = (Real.sqrt (a * db) - Real.sqrt (b * da)) ^ 2 := by ring

/-- Superadditivity of the geometric mean: for positive real numbers `a, b, da, db > 0`,
`√(a b) + √(da db) ≤ √((a + da)(b + db))`. -/
lemma sqrt_mul_add_sqrt_mul_le {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b) (hda : 0 < da)
    (hdb : 0 < db) :
    Real.sqrt (a * b) + Real.sqrt (da * db) ≤ Real.sqrt ((a + da) * (b + db)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hid := sq_sub_sqrt_mul_identity ha hb hda hdb
  have hsq : 0 ≤ (Real.sqrt (a * db) - Real.sqrt (b * da)) ^ 2 := sq_nonneg _
  linarith

/-- Equality condition in `sqrt_mul_add_sqrt_mul_le`: for `a, b, da, db > 0`,
`√(a b) + √(da db) = √((a + da)(b + db))` holds if and only if `a * db = b * da`. -/
lemma sqrt_mul_add_sqrt_mul_eq_iff {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b) (hda : 0 < da)
    (hdb : 0 < db) :
    Real.sqrt (a * b) + Real.sqrt (da * db) = Real.sqrt ((a + da) * (b + db)) ↔
      a * db = b * da := by
  have hlhs_nonneg : 0 ≤ Real.sqrt (a * b) + Real.sqrt (da * db) := by positivity
  have hrhs_arg : 0 ≤ (a + da) * (b + db) := by positivity
  have hadb : 0 ≤ a * db := mul_nonneg ha.le hdb.le
  have hbda : 0 ≤ b * da := mul_nonneg hb.le hda.le
  have hid := sq_sub_sqrt_mul_identity ha hb hda hdb
  constructor
  · intro heq
    have hsq_eq : (Real.sqrt (a * b) + Real.sqrt (da * db)) ^ 2 = (a + da) * (b + db) := by
      rw [heq, Real.sq_sqrt hrhs_arg]
    have hdiff_sq : (Real.sqrt (a * db) - Real.sqrt (b * da)) ^ 2 = 0 := by linarith
    have hsub_eq : Real.sqrt (a * db) - Real.sqrt (b * da) = 0 := sq_eq_zero_iff.mp hdiff_sq
    exact (Real.sqrt_inj hadb hbda).mp (sub_eq_zero.mp hsub_eq)
  · intro hprop
    have hsqrt_eq : Real.sqrt (a * db) = Real.sqrt (b * da) := congr_arg Real.sqrt hprop
    have hsq_eq : (Real.sqrt (a * b) + Real.sqrt (da * db)) ^ 2 = (a + da) * (b + db) := by
      have : (Real.sqrt (a * db) - Real.sqrt (b * da)) ^ 2 = 0 := by simp [hsqrt_eq]
      linarith
    rw [← hsq_eq, Real.sqrt_sq hlhs_nonneg]

/-- Strict superadditivity of the geometric mean when `a * db ≠ b * da` for `a, b, da, db > 0`. -/
lemma sqrt_mul_add_sqrt_mul_lt_of_ne {a b da db : ℝ} (ha : 0 < a) (hb : 0 < b) (hda : 0 < da)
    (hdb : 0 < db) (hne : a * db ≠ b * da) :
    Real.sqrt (a * b) + Real.sqrt (da * db) < Real.sqrt ((a + da) * (b + db)) :=
  lt_of_le_of_ne (sqrt_mul_add_sqrt_mul_le ha hb hda hdb)
    (mt (sqrt_mul_add_sqrt_mul_eq_iff ha hb hda hdb).mp hne)

end Papers.arxiv_2411_01385

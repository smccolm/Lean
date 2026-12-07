module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Papers.arxiv_2404_19647.Defs
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import PaperLib.NumberTheory.LSeries.HurwitzZetaZero
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2404_19647.CharacterFormulaHelpers
import Papers.arxiv_2404_19647.ExplicitFormulaHelpers
import Papers.arxiv_2404_19647.ZetaKernel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Conjugate
import TauCeti.NumberTheory.LSeries.Quadratic.Character
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.NumberField.Quadratic.Model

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
# Character Sum Explicit Formula and Class Number Identity for `arXiv:2404.19647`

Formalization of Theorem 4, the finite character-sum formula for $L_q(1)$, Dirichlet's class
number relation $h(q) = (\sqrt{q}/\pi) L_q(1) = S_q(q/2)$, Erratum #3, and Corollary 1 from
Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"* (`arXiv:2404.19647`,
compiled lines 134–158 and 317–336), using the analytic helpers in
`Papers/arxiv_2404_19647/CharacterFormulaHelpers.lean`:

- `LFunction_conreyChar_one_im_eq_zero`, `LFunction_conreyChar_one_eq_conreyLqOne`,
  `conreyLqOne_pos`: reality and strict positivity of $L(1, \chi_q)$ for $q \equiv 3 \bmod 4$.
- `conreyLqOne_eq_sum`: finite sum evaluation
  $L_q(1) = -(\pi / q^{3/2}) \sum_{n=1}^q n (n/q)$ for squarefree $q \equiv 3 \bmod 4$.
- `sum_Icc_mul_jacobiSym_eq_half`, `conreyLqOne_eq_half_sum`,
  `conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half`, `erratum_l150_half_sum`: exact half-sum
  identity $L_q(1) = (\pi/\sqrt{q})(\sum_{n \le (q-1)/2} (n/q) - (2/q)\sum_{n \le (q-1)/2} n(n/q))
  = (\pi/\sqrt{q}) S_q(q/2)$ and counterexample at $q = 7$ refuting the half-sum formula on L150.
- `conrey_classNumber_eq`, `conrey_classNumber_eq_conreySq_half`: Dirichlet's class number
  formula $h(\mathbb{Q}(\sqrt{-q})) = (\sqrt{q}/\pi) L_q(1) = S_q(q/2)$ for $q > 3$ squarefree
  with $q \equiv 3 \bmod 4$.
- `conrey_theorem_four_modEq_four`, `conrey_theorem_four`, `conrey_corollary_one_modEq_four`,
  `conrey_corollary_one`: unconditional explicit formula for $f_q(x)$ ($x \ge 0$) via Mellin
  contour shifting from $\mathrm{Re}(s) = 1/4$ to $\mathrm{Re}(s) = -3/2$ and its class-number
  reformulation.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L134–138, L317–330: `conrey_theorem_four_modEq_four`, `conrey_theorem_four`.
- L144: `conrey_classNumber_eq`.
- L148: `conreyLqOne_eq_sum`.
- L150: `conreyLqOne_eq_half_sum`, `erratum_l150_half_sum`.
- L152: `conrey_classNumber_eq_conreySq_half`.
- L155–158: `conrey_corollary_one_modEq_four`, `conrey_corollary_one`.
-/

public section

namespace Papers.arxiv_2404_19647

open Complex Filter MeasureTheory Real Set
open scoped ComplexOrder LSeries.notation Topology

/-! ### 1. Reality, positivity, and finite-sum evaluation of `L_q(1)` (`L148`, `L150`) -/

/-- For `q % 4 = 3`, `(conreyChar q).LFunction 1` is real. -/
theorem LFunction_conreyChar_one_im_eq_zero {q : ℕ} [NeZero q] (hq4 : q % 4 = 3) :
    ((conreyChar q).LFunction 1).im = 0 :=
  DirichletCharacter.LFunction_im_eq_zero_of_isQuadratic (conreyChar_isQuadratic q) 1
    (Or.inr (conreyChar_ne_one hq4))

/-- For `q % 4 = 3`, `(conreyChar q).LFunction 1 = (conreyLqOne q : ℂ)`. -/
theorem LFunction_conreyChar_one_eq_conreyLqOne {q : ℕ} [NeZero q] (hq4 : q % 4 = 3) :
    (conreyChar q).LFunction 1 = (conreyLqOne q : ℂ) := by
  rw [conreyLqOne_apply]
  apply Complex.ext
  · simp
  · simpa using LFunction_conreyChar_one_im_eq_zero hq4

/-- For `q % 4 = 3`, `0 < conreyLqOne q`. -/
theorem conreyLqOne_pos {q : ℕ} (hq4 : q % 4 = 3) : 0 < conreyLqOne q := by
  have : NeZero q := ⟨by omega⟩
  have hpos := DirichletCharacter.LFunction_pos_of_one_le (conreyChar_isQuadratic q)
    (conreyChar_ne_one hq4) (s := 1) le_rfl
  rw [show ((1 : ℝ) : ℂ) = 1 by norm_num, LFunction_conreyChar_one_eq_conreyLqOne hq4] at hpos
  exact (Complex.lt_def.mp hpos).1

private lemma ofReal_sqrt_eq_cpow_half {q : ℕ} :
    ((Real.sqrt q : ℝ) : ℂ) = (q : ℂ) ^ (1 / 2 : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    show (q : ℂ) = ((q : ℝ) : ℂ) by norm_cast,
    ← Complex.ofReal_cpow (Nat.cast_nonneg q), Real.sqrt_eq_rpow]

private lemma sum_Icc_eq_sum_zmod {q : ℕ} [NeZero q] (f : ZMod q → ℂ) :
    ∑ n ∈ Finset.Icc 1 q, f (n : ZMod q) = ∑ j : ZMod q, f j := by
  refine Finset.sum_nbij (fun n : ℕ ↦ (n : ZMod q))
    (fun _ _ ↦ Finset.mem_univ _) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_) (fun j _ ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have hdvd : (q : ℤ) ∣ (n₂ : ℤ) - (n₁ : ℤ) := Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff n₁ n₂ q).mp heq))
    have h0 := Int.eq_zero_of_abs_lt_dvd hdvd
      (abs_lt.mpr ⟨by omega, by omega⟩ : |(n₂ : ℤ) - (n₁ : ℤ)| < (q : ℤ))
    omega
  · rcases eq_or_ne j.val 0 with hj0 | hj0
    · exact ⟨q, Finset.mem_Icc.mpr ⟨NeZero.pos q, le_rfl⟩,
        by dsimp only; rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val j, hj0, Nat.cast_zero]⟩
    · exact ⟨j.val, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hj0, (ZMod.val_lt j).le⟩,
        ZMod.natCast_zmod_val j⟩

/-- Finite character-sum evaluation of `L_q(1)` (`L148`): for squarefree `q ≡ 3 [MOD 4]`,
`conreyLqOne q = -(π / q^(3/2)) * ∑ n ∈ Finset.Icc 1 q, n * (n / q)`. -/
theorem conreyLqOne_eq_sum {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    conreyLqOne q =
      -(Real.pi / (q : ℝ) ^ ((3 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) := by
  have : NeZero q := ⟨by omega⟩
  have hq3 : 3 ≤ q := by omega
  have hq1 : q ≠ 1 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrtC : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hq_pos).ne'
  have hfe := (conreyChar_isPrimitive hqsf hq4).completedLFunction_one_sub 1
  rw [sub_self, show (1 : ℂ) - 1 / 2 = 1 / 2 by norm_num, rootNumber_conreyChar hqsf hq4,
    mul_one, (conreyChar_isQuadratic q).inv] at hfe
  have hL0 : (conreyChar q).LFunction 0 = (conreyChar q).completedLFunction 0 := by
    rw [(conreyChar q).LFunction_eq_completed_div_gammaFactor 0 (Or.inr hq1),
      (conreyChar_odd hq4).gammaFactor_def, zero_add, Complex.Gammaℝ_one, div_one]
  have hL1 : (conreyChar q).completedLFunction 1 =
      (Real.pi : ℂ)⁻¹ * (conreyChar q).LFunction 1 := by
    rw [(conreyChar q).LFunction_eq_completed_div_gammaFactor 1 (Or.inr hq1),
      (conreyChar_odd hq4).gammaFactor_def, show (1 : ℂ) + 1 = 2 by norm_num,
      Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, mul_one,
      show -(2 : ℂ) / 2 = -1 by norm_num, Complex.cpow_neg_one]
    field_simp [hpiC]
  have h01 : (conreyChar q).LFunction 0 =
      ((Real.sqrt q : ℝ) : ℂ) / (Real.pi : ℂ) * (conreyChar q).LFunction 1 := by
    rw [hL0, hfe, hL1, ofReal_sqrt_eq_cpow_half]
    ring
  have hL0_sum : (conreyChar q).LFunction 0 =
      -(1 / (q : ℂ)) * ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * (jacobiSym n q : ℂ) := by
    change ZMod.LFunction (conreyChar q : ZMod q → ℂ) 0 = _
    rw [ZMod.LFunction_def_odd (conreyChar_odd hq4).to_fun 0, neg_zero, Complex.cpow_zero,
      one_mul]
    have hbij :
        ∑ j : ZMod q, conreyChar q j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 0 =
          ∑ n ∈ Finset.Icc 1 q,
            (jacobiSym n q : ℂ) *
              HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (n : ZMod q)) 0 := by
      rw [← sum_Icc_eq_sum_zmod (q := q) (fun j ↦
        conreyChar q j * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle j) 0)]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [conreyChar_apply_nat]
    have hterm (n : ℕ) (hn : n ∈ Finset.Icc 1 q) :
        (jacobiSym n q : ℂ) * HurwitzZeta.hurwitzZetaOdd (ZMod.toAddCircle (n : ZMod q)) 0 =
          (jacobiSym n q : ℂ) * (1 / 2 - (n : ℂ) / (q : ℂ)) := by
      rw [Finset.mem_Icc] at hn
      rcases lt_or_eq_of_le hn.2 with hlt | hnq
      · have ha : (n : ℝ) / (q : ℝ) ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos (Nat.cast_pos.mpr hn.1) hq_pos, (div_lt_one hq_pos).mpr (by exact_mod_cast hlt)⟩
        rw [ZMod.toAddCircle_apply, ZMod.val_natCast_of_lt hlt,
          HurwitzZeta.hurwitzZetaOdd_zero_of_mem_Ioo ha]
        push_cast; rfl
      · rw [hnq]
        have hjj : jacobiSym (q : ℤ) q = 0 :=
          jacobiSym.eq_zero_iff.mpr ⟨by omega, by simp; omega⟩
        simp [hjj]
    have hsum0 : ∑ n ∈ Finset.Icc 1 q, (jacobiSym n q : ℂ) = 0 := by
      have h0 : ∑ j : ZMod q, conreyChar q j = 0 :=
        MulChar.sum_eq_zero_of_ne_one (conreyChar_ne_one hq4)
      rw [← sum_Icc_eq_sum_zmod (q := q) (fun j ↦ conreyChar q j)] at h0
      rw [← h0]; exact Finset.sum_congr rfl fun n _ ↦ by rw [conreyChar_apply_nat]
    rw [hbij, Finset.sum_congr rfl hterm]
    calc ∑ n ∈ Finset.Icc 1 q, (jacobiSym n q : ℂ) * (1 / 2 - (n : ℂ) / (q : ℂ))
        = ∑ n ∈ Finset.Icc 1 q, ((1 / 2 : ℂ) * (jacobiSym n q : ℂ) -
            (1 / (q : ℂ)) * ((n : ℂ) * (jacobiSym n q : ℂ))) :=
          Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = (1 / 2 : ℂ) * (∑ n ∈ Finset.Icc 1 q, (jacobiSym n q : ℂ)) -
            (1 / (q : ℂ)) * ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * (jacobiSym n q : ℂ) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(1 / (q : ℂ)) * ∑ n ∈ Finset.Icc 1 q, (n : ℂ) * (jacobiSym n q : ℂ) := by
          rw [hsum0, mul_zero, zero_sub]; ring
  have hC : ((conreyLqOne q : ℝ) : ℂ) =
      ((-(Real.pi / (q : ℝ) ^ ((3 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) : ℝ) : ℂ) := by
    rw [← LFunction_conreyChar_one_eq_conreyLqOne hq4]
    have hq32 : (((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) = ((Real.sqrt q : ℝ) : ℂ) * (q : ℂ) := by
      have h32 : (q : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt q * (q : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']
        norm_num
      exact_mod_cast h32
    have hsolve : (conreyChar q).LFunction 1 =
        ((Real.pi : ℂ) / ((Real.sqrt q : ℝ) : ℂ)) * (conreyChar q).LFunction 0 := by
      rw [h01]; field_simp [hpiC, hsqrtC]
    rw [hsolve, hL0_sum]
    push_cast
    rw [hq32]
    field_simp [hsqrtC, hqC]
  exact Complex.ofReal_injective hC

private lemma jacobiSym_sub_modEq_four {q n : ℕ} (hq4 : q % 4 = 3) (hn : n ≤ q) :
    jacobiSym (q - n : ℕ) q = -jacobiSym n q := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hmod : (((q - n : ℕ) : ℤ)) % (q : ℤ) = (-(n : ℤ)) % (q : ℤ) := by
    rw [Nat.cast_sub hn]
    exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩)
  rw [jacobiSym.mod_left' hmod, jacobiSym.neg (n : ℤ) hq_odd,
    ZMod.χ₄_nat_three_mod_four hq4]
  ring

private lemma floor_half_eq_pred_div_two {q : ℕ} (hq_odd : Odd q) :
    ⌊(q : ℝ) / 2⌋₊ = (q - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hq_odd
  have h1 : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have h2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [h1, h2]
  exact Nat.floor_eq_iff (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2) |>.mpr
    ⟨by linarith, by linarith⟩

/-- Folding `n` and `q - n` on `[1, q]` for `q ≡ 3 [MOD 4]`:
`∑_{n=1}^q n (n/q) = 2 ∑_{n=1}^{(q-1)/2} n (n/q) - q ∑_{n=1}^{(q-1)/2} (n/q)`. -/
theorem sum_Icc_mul_jacobiSym_eq_half {q : ℕ} (hq4 : q % 4 = 3) :
    ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) =
      2 * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ) -
        (q : ℝ) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) := by
  have hq3 : 3 ≤ q := by omega
  set k : ℕ := (q - 1) / 2
  have hq_eq : q = 2 * k + 1 := by omega
  have hsplit1 : Finset.Icc 1 q = insert q (Finset.Icc 1 (2 * k)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hsplit2 : Finset.Icc 1 (2 * k) = Finset.Icc 1 k ∪ Finset.Icc (k + 1) (2 * k) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 k) (Finset.Icc (k + 1) (2 * k)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have hq_zero : (q : ℝ) * (jacobiSym q q : ℝ) = 0 := by
    have hjj : jacobiSym q q = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, by simp; omega⟩
    simp [hjj]
  have hupper : ∑ n ∈ Finset.Icc (k + 1) (2 * k), (n : ℝ) * (jacobiSym n q : ℝ) =
      ∑ n ∈ Finset.Icc 1 k, -((q - n : ℕ) : ℝ) * (jacobiSym n q : ℝ) := by
    refine Finset.sum_bij (fun n _ ↦ q - n) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ heq ↦ ?_)
      (fun n hn ↦ ?_) (fun n hn ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hn₁ hn₂; omega
    · rw [Finset.mem_Icc] at hn
      refine ⟨q - n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [Finset.mem_Icc] at hn
      have hnq : n ≤ q := by omega
      have hqnn : q - (q - n) = n := Nat.sub_sub_self hnq
      rw [jacobiSym_sub_modEq_four hq4 hnq, hqnn]
      push_cast; ring
  rw [hsplit1, Finset.sum_insert (by simp; omega), hq_zero, zero_add, hsplit2,
    Finset.sum_union hdisj, hupper, ← Finset.sum_add_distrib]
  have hcomb : ∑ n ∈ Finset.Icc 1 k,
      ((n : ℝ) * (jacobiSym n q : ℝ) + -((q - n : ℕ) : ℝ) * (jacobiSym n q : ℝ)) =
      ∑ n ∈ Finset.Icc 1 k,
        (2 * ((n : ℝ) * (jacobiSym n q : ℝ)) - (q : ℝ) * (jacobiSym n q : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn
    rw [Nat.cast_sub (by omega : n ≤ q)]
    ring
  rw [hcomb, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

/-- Exact repaired half-sum formula (`L150` repair): for squarefree `q ≡ 3 [MOD 4]`,
`L_q(1) = (π / √q) * (∑_{n=1}^{(q-1)/2} (n/q) - (2 / q) ∑_{n=1}^{(q-1)/2} n (n/q))`. -/
theorem conreyLqOne_eq_half_sum {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    conreyLqOne q =
      (Real.pi / Real.sqrt q) *
        (∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
          (2 / (q : ℝ)) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have h32 : (q : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt q * (q : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']
    norm_num
  rw [conreyLqOne_eq_sum hqsf hq4, sum_Icc_mul_jacobiSym_eq_half hq4, h32]
  field_simp [hsqrt_pos.ne', hq_pos.ne']
  ring

/-- Identity `L_q(1) = (π / √q) * S_q(q / 2)` for squarefree `q ≡ 3 [MOD 4]`. -/
theorem conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half {q : ℕ} (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) :
    conreyLqOne q = (Real.pi / Real.sqrt q) * conreySq q ((q : ℝ) / 2) := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [conreyLqOne_eq_half_sum hqsf hq4, conreySq_apply, floor_half_eq_pred_div_two hq_odd]
  congr 1
  symm
  calc ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) * (1 - (n : ℝ) / ((q : ℝ) / 2))
      = ∑ n ∈ Finset.Icc 1 ((q - 1) / 2),
          ((jacobiSym n q : ℝ) - (2 / (q : ℝ)) * ((n : ℝ) * (jacobiSym n q : ℝ))) :=
        Finset.sum_congr rfl fun _ _ ↦ by field_simp [hq_pos.ne']
    _ = ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
          (2 / (q : ℝ)) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- **Erratum #3 (`L150`)**: at `q = 7`, `L_7(1) = π / √7 > 0`, whereas the half-sum formula
`-(2π / 7^(3/2)) * ∑_{n=1}^3 n (n/7)` stated on L150 equals `0`. -/
theorem erratum_l150_half_sum :
    Squarefree 7 ∧ 7 % 4 = 3 ∧ conreyLqOne 7 = Real.pi / Real.sqrt 7 ∧
      -(2 * Real.pi / (7 : ℝ) ^ ((3 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (n : ℝ) * (jacobiSym n 7 : ℝ) = 0 ∧
      -(2 * Real.pi / (7 : ℝ) ^ ((3 : ℝ) / 2)) *
        ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (n : ℝ) * (jacobiSym n 7 : ℝ) ≠ conreyLqOne 7 := by
  have hsf7 : Squarefree 7 := (by decide : Nat.Prime 7).squarefree
  have h47 : 7 % 4 = 3 := by norm_num
  have hsum_w :
      ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (n : ℝ) * (jacobiSym n 7 : ℝ) = 0 := by
    rw [show (7 - 1) / 2 = 3 by norm_num, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, Nat.cast_ofNat]
    rw [jacobiSym.one_left 7, show jacobiSym 2 7 = 1 by norm_num,
      show jacobiSym 3 7 = -1 by norm_num]
    norm_num
  have hsum_u : ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (jacobiSym n 7 : ℝ) = 1 := by
    rw [show (7 - 1) / 2 = 3 by norm_num, show Finset.Icc (1 : ℕ) 3 = {1, 2, 3} by decide]
    simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      Nat.cast_one, Nat.cast_ofNat]
    rw [jacobiSym.one_left 7, show jacobiSym 2 7 = 1 by norm_num,
      show jacobiSym 3 7 = -1 by norm_num]
    norm_num
  have hL7 : conreyLqOne 7 = Real.pi / Real.sqrt 7 := by
    rw [conreyLqOne_eq_half_sum hsf7 h47, hsum_u, hsum_w]
    push_cast
    ring
  have h0 : -(2 * Real.pi / (7 : ℝ) ^ ((3 : ℝ) / 2)) *
      ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (n : ℝ) * (jacobiSym n 7 : ℝ) = 0 := by
    rw [hsum_w, mul_zero]
  have hpos : 0 < conreyLqOne 7 := conreyLqOne_pos h47
  exact ⟨hsf7, h47, hL7, h0, by linarith⟩

/-! ### 2. Dirichlet's class number formula (`L144`, `L152`) -/

private lemma discr_quadraticAlgebra_neg_eq {q : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    NumberField.discr (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) = -q := by
  have hd4 : (-q : ℤ) % 4 = 1 := by omega
  have hsfZ : Squarefree (-q : ℤ) := Int.squarefree_natAbs.mp (by simpa using hqsf)
  exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one hsfZ hd4

/-- Dirichlet's class number formula (`L144`): for squarefree `q > 3` with `q ≡ 3 [MOD 4]`,
`h(ℚ(√(-q))) = (√q / π) * L_q(1)`. -/
theorem conrey_classNumber_eq {q : ℕ} [NeZero q] (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (hq3 : 3 < q) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℝ) =
      (Real.sqrt q / Real.pi) * conreyLqOne q := by
  let K := QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0
  have : NumberField.IsTotallyComplex K :=
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by simp [NeZero.pos q])
  have hK_deg : Module.finrank ℚ K = 2 := QuadraticAlgebra.finrank_eq_two _ _
  have hdisc : NumberField.discr K = -q := discr_quadraticAlgebra_neg_eq hqsf hq4
  have h3 : NumberField.discr K ≠ -3 := by rw [hdisc]; omega
  have h4 : NumberField.discr K ≠ -4 := by rw [hdisc]; omega
  have hcf := TauCeti.NumberField.classNumber_eq_LFunction_one_of_discr_ne hK_deg h3 h4
  have hchar_eq :
      (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
        (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK_deg)).ringHomComp
          (Int.castRingHom ℂ) =
        DirichletCharacter.changeLevel (dvd_of_eq (by rw [hdisc]; simp)) (conreyChar q) := by
    have haux : ∀ (m : ℕ) [NeZero m] (hm : m = q) (ψ : DirichletCharacter ℂ m),
        (∀ n : ℤ, ψ (n : ZMod m) = conreyChar q (n : ZMod q)) →
        ψ = DirichletCharacter.changeLevel (dvd_of_eq hm.symm) (conreyChar q) := by
      rintro m _ rfl ψ hψ
      rw [DirichletCharacter.changeLevel_self]
      exact MulChar.ext' fun x ↦ by obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x; exact hψ n
    refine haux (NumberField.discr K).natAbs (by rw [hdisc]; simp) _ fun n ↦ ?_
    rw [MulChar.ringHomComp_apply, Int.coe_castRingHom,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast, hdisc, conreyChar_apply_int]
    have hm1 : (-q : ℤ) ≡ 1 [ZMOD 4] := by change (-q : ℤ) % 4 = (1 : ℤ) % 4; omega
    simpa using TauCeti.kroneckerSym_eq_jacobiSym_natAbs hm1 n
  have hL_eq :
      DirichletCharacter.LFunction
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr K)
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hK_deg)).ringHomComp
            (Int.castRingHom ℂ)) 1 =
        (conreyChar q).LFunction 1 := by
    rw [hchar_eq]
    have haux : ∀ (m : ℕ) [NeZero m] (hm : m = q),
        DirichletCharacter.LFunction
          (DirichletCharacter.changeLevel (dvd_of_eq hm.symm) (conreyChar q)) 1 =
          (conreyChar q).LFunction 1 := by
      rintro m _ rfl
      rw [DirichletCharacter.changeLevel_self]
    exact haux (NumberField.discr K).natAbs (by rw [hdisc]; simp)
  rw [hL_eq, LFunction_conreyChar_one_eq_conreyLqOne hq4, hdisc] at hcf
  have hsqrt_eq : Real.sqrt |((-q : ℤ) : ℝ)| = Real.sqrt q := by
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg q)]
  rw [hsqrt_eq] at hcf
  have hC : ((NumberField.classNumber K : ℝ) : ℂ) =
      (((Real.sqrt q / Real.pi) * conreyLqOne q : ℝ) : ℂ) := by
    rw [show ((NumberField.classNumber K : ℝ) : ℂ) = (NumberField.classNumber K : ℂ) by norm_cast,
      hcf]
    push_cast; ring
  exact Complex.ofReal_injective hC

/-- Class number in terms of the half-modulus weighted sum (`L152`):
`h(ℚ(√(-q))) = S_q(q / 2)` for `q > 3` squarefree with `q ≡ 3 [MOD 4]`. -/
theorem conrey_classNumber_eq_conreySq_half {q : ℕ} [NeZero q] (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) (hq3 : 3 < q) :
    (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℝ) =
      conreySq q ((q : ℝ) / 2) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  rw [conrey_classNumber_eq hqsf hq4 hq3, conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half hqsf hq4]
  field_simp [hsqrt_ne, Real.pi_ne_zero]

/-! ### 3. Theorem 4 and Corollary 1 (`L134–138`, `L155–158`, `L317–330`) -/

/-- **Theorem 4 (general `q ≡ 3 [MOD 4]` form, `L134–138`)**: for `x ≥ 0` and squarefree
`q ≡ 3 [MOD 4]`,
`f_q(x) = 2π x L_q(1) - (2π² x / √q) S_q(q x)`. -/
theorem conrey_theorem_four_modEq_four {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    {x : ℝ} (hx : 0 ≤ x) :
    conreyFq q x =
      2 * Real.pi * x * conreyLqOne q -
        (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x) := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  have : NeZero q := ⟨by omega⟩
  let ψ₀ : ℂ → ℂ := fun s ↦
    2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma (s + 2) * cosDivNegOne s *
      (conreyChar q).LFunction (s + 1)
  let F : ℂ → ℂ := fun s ↦
    dslope (fun z : ℂ ↦ ψ₀ z * (x : ℂ) ^ (1 - z)) 0 s / (1 - s)
  have hψ₀_diff : DifferentiableOn ℂ ψ₀ {s : ℂ | -2 < s.re ∧ s.re < 1 / 2} := by
    intro s hs
    have h2pi_slit : (2 * (Real.pi : ℂ)) ∈ Complex.slitPlane := by
      refine Or.inl ?_
      simp only [mul_re, re_ofNat, ofReal_re, im_ofNat, ofReal_im, mul_zero, sub_zero]
      exact mul_pos two_pos Real.pi_pos
    have hne : ∀ m : ℕ, s + 2 ≠ -(m : ℂ) := fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [add_re, re_ofNat, neg_re, natCast_re] at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hs.1]
    refine ((((((differentiableAt_const (2 : ℂ)).mul
      ((differentiableAt_const (2 * (Real.pi : ℂ))).cpow differentiableAt_id.neg h2pi_slit)).mul
      ((Complex.differentiableAt_Gamma (s + 2) hne).comp s
        (differentiableAt_id.add_const 2))).mul
      (analyticAt_cosDivNegOne s).differentiableAt).mul
      (((DirichletCharacter.differentiable_LFunction (conreyChar_ne_one hq4)).differentiableAt).comp
        s (differentiableAt_id.add_const 1)))).differentiableWithinAt
  have hx_slit : (x : ℂ) ∈ Complex.slitPlane := Or.inl (by rwa [Complex.ofReal_re])
  have hnum_diff : DifferentiableOn ℂ (fun z : ℂ ↦ ψ₀ z * (x : ℂ) ^ (1 - z))
      {s : ℂ | -2 < s.re ∧ s.re < 1 / 2} :=
    hψ₀_diff.mul (fun s _ ↦ ((differentiableAt_const (x : ℂ)).cpow
      ((differentiableAt_const 1).sub differentiableAt_id) hx_slit).differentiableWithinAt)
  have hstrip_open : IsOpen {s : ℂ | (-2 : ℝ) < s.re ∧ s.re < 1 / 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hF_diff : DifferentiableOn ℂ F {s : ℂ | (-2 : ℝ) < s.re ∧ s.re < 1 / 2} := by
    intro s hs
    have hnum_an : AnalyticAt ℂ (fun z : ℂ ↦ ψ₀ z * (x : ℂ) ^ (1 - z)) s :=
      (hnum_diff.analyticOnNhd hstrip_open) s hs
    have h1s : 1 - s ≠ 0 := fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith [hs.2]
    exact ((hnum_an.dslope 0).differentiableAt.div
      ((differentiableAt_const 1).sub differentiableAt_id) h1s).differentiableWithinAt
  have hψ₀_zero : ψ₀ 0 = 2 * (conreyChar q).LFunction 1 := by
    dsimp only [ψ₀]
    rw [neg_zero, Complex.cpow_zero, mul_one, zero_add, show (2 : ℂ) = 1 + 1 by norm_num,
      Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, mul_one, mul_one,
      cosDivNegOne_eq_div (by norm_num : (0 : ℂ) ≠ -1), mul_zero, zero_div, Complex.cos_zero,
      zero_add, div_one, mul_one]
  have hF_eq : ∀ s ∈ {s : ℂ | (-2 : ℝ) < s.re ∧ s.re < 1 / 2}, s ≠ 0 → s ≠ -1 →
      F s = (conreyChar q).LFunction (s + 1) * conreyXKern s * (x : ℂ) ^ (1 - s) -
        (2 * (x : ℂ) * (conreyChar q).LFunction 1) / (s * (1 - s)) := by
    intro s hs hs0 hsm1
    have hs1 : s ≠ 1 := fun h ↦ by
      have hre := hs.2; rw [h, one_re] at hre; norm_num at hre
    have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    dsimp only [F]
    rw [dslope_of_ne _ hs0, slope_def_field, sub_zero, Complex.cpow_one, hψ₀_zero,
      conreyXKern_eq_cosDivNegOne hs0 hs1 hsm1]
    dsimp only [ψ₀]
    field_simp [hs0, h1s]
    ring
  obtain ⟨C_strip, _, hstrip⟩ := conrey_integrand_bound_strip hqsf hq4
  let c_res : ℂ := 2 * (x : ℂ) * (conreyChar q).LFunction 1
  let M_x : ℝ := max (x ^ (3 / 4 : ℝ)) (x ^ (5 / 2 : ℝ))
  have hx_pow_le : ∀ σ ∈ Icc (-3 / 2 : ℝ) (1 / 4 : ℝ), ∀ y : ℝ,
      ‖(x : ℂ) ^ (1 - ((σ : ℂ) + (y : ℂ) * Complex.I))‖ ≤ M_x := fun σ hσ y ↦ by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
    have hre : (1 - ((σ : ℂ) + (y : ℂ) * Complex.I)).re = 1 - σ := by
      simp only [sub_re, one_re, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
        mul_one, sub_self, add_zero]
    rw [hre]
    rcases le_or_gt 1 x with hx1 | hx1
    · exact (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [hσ.1])).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_exponent_ge hx_pos hx1.le (by linarith [hσ.2])).trans
        (le_max_left _ _)
  have hhor_bound : ∀ y : ℝ, 2 ≤ |y| → ∀ σ ∈ Icc (-3 / 2 : ℝ) (1 / 4 : ℝ),
      ‖F ((σ : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (C_strip * M_x + ‖c_res‖) * |y| ^ (-1 / 4 : ℝ) := by
    intro y hy σ hσ
    set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
    have hre : s.re = σ := by
      simp only [s, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero]
    have him : s.im = y := by
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
        add_zero, zero_add]
    have hs_mem : s ∈ {z : ℂ | (-2 : ℝ) < z.re ∧ z.re < 1 / 2} :=
      ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hs0 : s ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.im h; rw [him, zero_im] at h0; rw [h0, abs_zero] at hy; linarith
    have hsm1 : s ≠ -1 := fun h ↦ by
      have h0 := congrArg Complex.im h; rw [him, neg_im, one_im, neg_zero] at h0
      rw [h0, abs_zero] at hy; linarith
    rw [hF_eq s hs_mem hs0 hsm1]
    have hy1 : 1 ≤ |y| := by linarith
    have hy_pos : 0 < |y| := by linarith
    have hterm1 :
        ‖(conreyChar q).LFunction (s + 1) * conreyXKern s * (x : ℂ) ^ (1 - s)‖ ≤
          C_strip * M_x * |y| ^ (-1 / 4 : ℝ) := by
      rw [norm_mul]
      calc ‖(conreyChar q).LFunction (s + 1) * conreyXKern s‖ * ‖(x : ℂ) ^ (1 - s)‖
          ≤ (C_strip * |y| ^ (-1 / 4 : ℝ)) * M_x :=
            mul_le_mul (hstrip σ hσ y hy) (hx_pow_le σ hσ y) (norm_nonneg _) (by positivity)
        _ = C_strip * M_x * |y| ^ (-1 / 4 : ℝ) := by ring
    have hden : |y| ^ 2 ≤ ‖s * (1 - s)‖ := by
      have h1 : |y| ≤ ‖s‖ := by simpa only [him] using Complex.abs_im_le_norm s
      have h2 : |y| ≤ ‖1 - s‖ := by
        simpa only [sub_im, one_im, zero_sub, him, abs_neg] using Complex.abs_im_le_norm (1 - s)
      rw [norm_mul, sq]
      exact mul_le_mul h1 h2 hy_pos.le (norm_nonneg _)
    have hterm2 : ‖c_res / (s * (1 - s))‖ ≤ ‖c_res‖ * |y| ^ (-1 / 4 : ℝ) := by
      rw [norm_div]
      calc ‖c_res‖ / ‖s * (1 - s)‖
          ≤ ‖c_res‖ / |y| ^ 2 := div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hden
        _ = ‖c_res‖ * |y| ^ (-2 : ℝ) := by
            rw [div_eq_mul_inv, Real.rpow_neg hy_pos.le,
              show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ ≤ ‖c_res‖ * |y| ^ (-1 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num))
              (norm_nonneg _)
    calc ‖(conreyChar q).LFunction (s + 1) * conreyXKern s * (x : ℂ) ^ (1 - s) -
          c_res / (s * (1 - s))‖
        ≤ ‖(conreyChar q).LFunction (s + 1) * conreyXKern s * (x : ℂ) ^ (1 - s)‖ +
            ‖c_res / (s * (1 - s))‖ := norm_sub_le _ _
      _ ≤ C_strip * M_x * |y| ^ (-1 / 4 : ℝ) + ‖c_res‖ * |y| ^ (-1 / 4 : ℝ) :=
          add_le_add hterm1 hterm2
      _ = (C_strip * M_x + ‖c_res‖) * |y| ^ (-1 / 4 : ℝ) := by ring
  have hhor_tendsto (sgn : ℝ) (hsgn : sgn = 1 ∨ sgn = -1) :
      Tendsto (fun T : ℝ ↦ ∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ),
        F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hmaj : Tendsto (fun T : ℝ ↦
        (C_strip * M_x + ‖c_res‖) * |(1 / 4 : ℝ) - (-3 / 2 : ℝ)| * T ^ (-(1 / 4 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
          ((C_strip * M_x + ‖c_res‖) * |(1 / 4 : ℝ) - (-3 / 2 : ℝ)|)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with T hT
    have hT_pos : 0 < T := by linarith
    have habs : |sgn * T| = T := by rcases hsgn with rfl | rfl <;> simp [abs_of_pos hT_pos]
    have hconst : ∀ σ ∈ Set.uIoc (-3 / 2 : ℝ) (1 / 4 : ℝ),
        ‖F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤
          (C_strip * M_x + ‖c_res‖) * T ^ (-(1 / 4 : ℝ)) := fun σ hσ ↦ by
      have hσ_mem : σ ∈ Icc (-3 / 2 : ℝ) (1 / 4 : ℝ) := by
        rw [Set.uIoc_of_le (by norm_num)] at hσ; exact ⟨hσ.1.le, hσ.2⟩
      simpa only [habs, neg_div] using hhor_bound (sgn * T) (by linarith [habs]) σ hσ_mem
    calc ‖∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
        ≤ (C_strip * M_x + ‖c_res‖) * T ^ (-(1 / 4 : ℝ)) * |(1 / 4 : ℝ) - (-3 / 2 : ℝ)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hconst
      _ = (C_strip * M_x + ‖c_res‖) * |(1 / 4 : ℝ) - (-3 / 2 : ℝ)| * T ^ (-(1 / 4 : ℝ)) := by
          ring
  let g_R : ℝ → ℂ := fun t ↦
    ((conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
      conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)) -
      c_res * (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
        (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) * Complex.I
  let g_L : ℝ → ℂ := fun t ↦
    ((conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
      conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
      (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      c_res * (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
        (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹) * Complex.I
  have hgR_eq : ∀ t : ℝ, F (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I = g_R t :=
      fun t ↦ by
    have hre : ((1 / 4 : ℂ) + (t : ℂ) * Complex.I).re = 1 / 4 := by simp
    have hs0 : (1 / 4 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.re h; rw [hre, zero_re] at h0; norm_num at h0
    have hsm1 : (1 / 4 : ℂ) + (t : ℂ) * Complex.I ≠ -1 := fun h ↦ by
      have h0 := congrArg Complex.re h; rw [hre, neg_re, one_re] at h0; norm_num at h0
    have hmem : (1 / 4 : ℂ) + (t : ℂ) * Complex.I ∈ {z : ℂ | (-2 : ℝ) < z.re ∧ z.re < 1 / 2} :=
      ⟨by rw [hre]; norm_num, by rw [hre]; norm_num⟩
    rw [show ((1 / 4 : ℝ) : ℂ) = (1 / 4 : ℂ) by norm_num, hF_eq _ hmem hs0 hsm1]
    dsimp only [g_R, c_res]; ring
  have hgL_eq : ∀ t : ℝ, F (((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I) * Complex.I = g_L t :=
      fun t ↦ by
    have hre : ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I).re = -3 / 2 := by simp
    have hs0 : (-3 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ 0 := fun h ↦ by
      have h0 := congrArg Complex.re h; rw [hre, zero_re] at h0; norm_num at h0
    have hsm1 : (-3 / 2 : ℂ) + (t : ℂ) * Complex.I ≠ -1 := fun h ↦ by
      have h0 := congrArg Complex.re h; rw [hre, neg_re, one_re] at h0; norm_num at h0
    have hmem :
        (-3 / 2 : ℂ) + (t : ℂ) * Complex.I ∈ {z : ℂ | (-2 : ℝ) < z.re ∧ z.re < 1 / 2} :=
      ⟨by rw [hre]; norm_num, by rw [hre]; norm_num⟩
    rw [show ((-3 / 2 : ℝ) : ℂ) = (-3 / 2 : ℂ) by norm_num, hF_eq _ hmem hs0 hsm1]
    dsimp only [g_L, c_res]; ring
  have hrect_eq : ∀ T : ℝ,
      (2 * Real.pi * Complex.I)⁻¹ * (∫ t in (-T)..T, g_R t) -
        (2 * Real.pi * Complex.I)⁻¹ * (∫ t in (-T)..T, g_L t) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ((∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (T : ℝ) * Complex.I)) -
          (∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (-T : ℝ) * Complex.I))) := by
    intro T
    let z : ℂ := (-3 / 2 : ℝ) + (-T : ℝ) * Complex.I
    let w : ℂ := (1 / 4 : ℝ) + (T : ℝ) * Complex.I
    have hsub : (Set.uIcc z.re w.re ×ℂ Set.uIcc z.im w.im) ⊆
        {s : ℂ | (-2 : ℝ) < s.re ∧ s.re < 1 / 2} := by
      rintro s ⟨hsre, _⟩
      simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
        sub_self, add_zero] at hsre
      rw [Set.uIcc_of_le (by norm_num)] at hsre
      exact ⟨by linarith [hsre.1], by linarith [hsre.2]⟩
    have hrect :=
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn F z w (hF_diff.mono hsub)
    simp only [z, w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add, smul_eq_mul] at hrect
    have hVR : Complex.I * (∫ t in (-T)..T, F (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t in (-T)..T, g_R t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, hgR_eq t]
    have hVL : Complex.I * (∫ t in (-T)..T, F (((-3 / 2 : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
        ∫ t in (-T)..T, g_L t := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun t _ ↦ by rw [mul_comm, hgL_eq t]
    rw [hVR, hVL] at hrect
    have hdiff : (∫ t in (-T)..T, g_R t) - (∫ t in (-T)..T, g_L t) =
        (∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (T : ℝ) * Complex.I)) -
          (∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (-T : ℝ) * Complex.I)) := by
      linear_combination hrect
    rw [← mul_sub, hdiff]
  have htop : Tendsto (fun T : ℝ ↦
      ∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (T : ℝ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [one_mul] using hhor_tendsto 1 (Or.inl rfl)
  have hbot : Tendsto (fun T : ℝ ↦
      ∫ σ in (-3 / 2 : ℝ)..(1 / 4 : ℝ), F ((σ : ℂ) + (-T : ℝ) * Complex.I)) atTop (𝓝 0) := by
    simpa only [neg_one_mul] using hhor_tendsto (-1) (Or.inr rfl)
  have hgR_int : Integrable g_R volume :=
    ((integrable_conreyFq_vertical hq4 hx_pos).sub
      (integrable_inv_quarter_three_quarter.const_mul c_res)).mul_const Complex.I
  have hgL_int : Integrable g_L volume :=
    ((integrable_conreySq_vertical hqsf hq4 hx_pos).sub
      (integrable_inv_neg_three_half_five_half.const_mul c_res)).mul_const Complex.I
  have hlim_R := (MeasureTheory.intervalIntegral_tendsto_integral hgR_int
    Filter.tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * Real.pi * Complex.I)⁻¹
  have hlim_L := (MeasureTheory.intervalIntegral_tendsto_integral hgL_int
    Filter.tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * Real.pi * Complex.I)⁻¹
  have hval_R : (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, g_R t =
      (conreyFq q x : ℂ) / (Real.pi : ℂ) - c_res := by
    have heq : g_R = fun t : ℝ ↦
        ((conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I -
          c_res * ((((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
            (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I) := by
      ext t; dsimp only [g_R]; ring
    rw [heq, integral_sub ((integrable_conreyFq_vertical hq4 hx_pos).mul_const Complex.I)
      ((integrable_inv_quarter_three_quarter.mul_const Complex.I).const_mul c_res),
      integral_const_mul, mul_sub]
    have h1 : (2 * Real.pi * Complex.I)⁻¹ *
        ∫ t : ℝ, ((conreyChar q).LFunction ((1 / 4 : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
        (conreyFq q x : ℂ) / (Real.pi : ℂ) := by
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      rw [conreyFq_eq_verticalIntegral hx_pos]; field_simp [hpi_ne]
    have h2 : (2 * Real.pi * Complex.I)⁻¹ *
        (c_res * ∫ t : ℝ, (((1 / 4 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((1 / 4 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I) = c_res := by
      rw [mul_left_comm, integral_inv_quarter_three_quarter, mul_one]
    rw [h1, h2]
  have hval_L : (2 * Real.pi * Complex.I)⁻¹ * ∫ t : ℝ, g_L t =
      -2 * (Real.pi : ℂ) *
        (((x / Real.sqrt q : ℝ) : ℂ) * (conreySq q ((q : ℝ) * x) : ℂ)) := by
    have heq : g_L = fun t : ℝ ↦
        ((conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
          conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I -
          c_res * ((((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I) := by
      ext t; dsimp only [g_L]; ring
    rw [heq, integral_sub ((integrable_conreySq_vertical hqsf hq4 hx_pos).mul_const Complex.I)
      ((integrable_inv_neg_three_half_five_half.mul_const Complex.I).const_mul c_res),
      integral_const_mul, mul_sub]
    have h2 : (2 * Real.pi * Complex.I)⁻¹ *
        (c_res * ∫ t : ℝ, (((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
          (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I)))⁻¹ * Complex.I) = 0 := by
      rw [mul_left_comm, integral_inv_neg_three_half_five_half, mul_zero]
    have h1_neg :
        ∫ t : ℝ, ((conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
            conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I =
          (-2 * (Real.pi : ℂ)) *
            ∫ t : ℝ, ((q : ℂ) ^ (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) - 1 / 2) *
              (conreyChar q).LFunction ((3 / 2 : ℂ) + (t : ℂ) * Complex.I) /
              (((3 / 2 : ℂ) + (t : ℂ) * Complex.I) * ((3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1)) *
              (x : ℂ) ^ (1 + ((3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I := by
      rw [← MeasureTheory.integral_neg_eq_self (fun t : ℝ ↦
          ((conreyChar q).LFunction ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I + 1) *
            conreyXKern ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I) *
            (x : ℂ) ^ (1 - ((-3 / 2 : ℂ) + (t : ℂ) * Complex.I))) * Complex.I) volume,
        ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      set u : ℂ := (3 / 2 : ℂ) + (t : ℂ) * Complex.I
      have hu_int : ∀ k : ℤ, u ≠ k := fun k hk ↦ by
        have hre := congrArg Complex.re hk
        simp only [u, add_re, div_ofNat_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, intCast_re] at hre
        have : (3 : ℤ) = 2 * k := by exact_mod_cast (by linarith : (3 : ℝ) = 2 * (k : ℝ))
        omega
      have hmatch : (-3 / 2 : ℂ) + ((-t : ℝ) : ℂ) * Complex.I = -u := by
        apply Complex.ext
        · simp [u]; norm_num
        · simp [u]
      dsimp only
      rw [hmatch, show -u + 1 = 1 - u by ring, show 1 - -u = 1 + u by ring,
        conrey_integrand_functional_eq hqsf hq4 hu_int]
      ring
    rw [h2, sub_zero, h1_neg, mul_left_comm, conreySq_verticalIntegral hx_pos]
  have hzero_lim : Tendsto (fun T : ℝ ↦
      (2 * Real.pi * Complex.I)⁻¹ * (∫ t in (-T)..T, g_R t) -
        (2 * Real.pi * Complex.I)⁻¹ * (∫ t in (-T)..T, g_L t)) atTop (𝓝 0) := by
    have h0 := ((htop.sub hbot).const_mul (2 * Real.pi * Complex.I)⁻¹).congr
      (fun T ↦ (hrect_eq T).symm)
    simpa only [sub_self, mul_zero] using h0
  have heq_zero := tendsto_nhds_unique (hlim_R.sub hlim_L) hzero_lim
  rw [hval_R, hval_L] at heq_zero
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsqrt_ne : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))).ne'
  have hC : (conreyFq q x : ℂ) =
      ((2 * Real.pi * x * conreyLqOne q -
        (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x) : ℝ) : ℂ) := by
    have hres_eq : c_res = 2 * (x : ℂ) * (conreyLqOne q : ℂ) := by
      dsimp only [c_res]; rw [LFunction_conreyChar_one_eq_conreyLqOne hq4]
    rw [hres_eq, Complex.ofReal_div] at heq_zero
    push_cast
    field_simp [hpi_ne, hsqrt_ne] at heq_zero ⊢
    linear_combination heq_zero
  exact Complex.ofReal_injective hC

/-- **Theorem 4 (`L134–138`)**: for `x ≥ 0` and squarefree `q ≡ 3 [MOD 8]`,
`f_q(x) = 2π x L_q(1) - (2π² x / √q) S_q(q x)`. -/
theorem conrey_theorem_four {q : ℕ} (hqsf : Squarefree q) (hq8 : q % 8 = 3)
    {x : ℝ} (hx : 0 ≤ x) :
    conreyFq q x =
      2 * Real.pi * x * conreyLqOne q -
        (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x) :=
  conrey_theorem_four_modEq_four hqsf (by omega) hx

/-- **Corollary 1 (general `q ≡ 3 [MOD 4]` form)**: for `x ≥ 0` and `q > 3` squarefree with
`q ≡ 3 [MOD 4]`, `f_q(x) = (2π² x / √q) * (S_q(q / 2) - S_q(q x))`. -/
theorem conrey_corollary_one_modEq_four {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (_hq3 : 3 < q) {x : ℝ} (hx : 0 ≤ x) :
    conreyFq q x =
      (2 * Real.pi ^ 2 * x / Real.sqrt q) *
        (conreySq q ((q : ℝ) / 2) - conreySq q ((q : ℝ) * x)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr hq_pos).ne'
  rw [conrey_theorem_four_modEq_four hqsf hq4 hx,
    conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half hqsf hq4]
  field_simp [hsqrt_ne]

/-- **Corollary 1 (`L155–158`)**: for `x ≥ 0` and `q > 3` squarefree with `q ≡ 3 [MOD 8]`,
`f_q(x) = (2π² x / √q) * (S_q(q / 2) - S_q(q x))`. -/
theorem conrey_corollary_one {q : ℕ} (hqsf : Squarefree q) (hq8 : q % 8 = 3)
    (hq3 : 3 < q) {x : ℝ} (hx : 0 ≤ x) :
    conreyFq q x =
      (2 * Real.pi ^ 2 * x / Real.sqrt q) *
        (conreySq q ((q : ℝ) / 2) - conreySq q ((q : ℝ) * x)) :=
  conrey_corollary_one_modEq_four hqsf (by omega) hq3 hx

end Papers.arxiv_2404_19647

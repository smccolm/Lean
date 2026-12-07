module

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.Real.Irrational
public import Papers.arxiv_2404_19647.Defs
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2404_19647.CharacterCriterion
import Papers.arxiv_2404_19647.CharacterFormula
import Papers.arxiv_2404_19647.LiouvilleCriterion
import Papers.arxiv_2404_19647.RationalEvaluation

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
# Rational Evaluations at `a / q`, Irrational Zeros, and Errata for `arXiv:2404.19647`

Formalization of the remainder of Section 6 of Brian Conrey's paper *"Character Sums and the
Riemann Hypothesis"* (`arXiv:2404.19647`, compiled lines 481–537):
`conrey_corollary_three`, `conrey_theorem_six`, `two_sub_jacobiSym_two_mul_conreySq_half`,
`sum_Icc_mul_jacobiSym_eq_zero_of_modEq_eight`, `conreySq_half_eq_sum_of_modEq_eight`,
`conrey_fq_div_q_repaired`, `conrey_fq_div_q_mod_eight`, `conrey_sum_comparison_repaired`,
`conrey_sum_comparison_mod_eight`, `erratum_l498_l505`,
`conreyFq_eq_zero_on_half_interval_of_modEq_eight`, `erratum_prop_one_irrational_zero`,
`conrey_prop_one_repaired`, `erratum_l528_f19`, and `conrey_zero_dichotomy`.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L481–486 (`eqn:RH`): `conrey_corollary_three`.
- L489–494: `conrey_theorem_six`.
- L498–505: `two_sub_jacobiSym_two_mul_conreySq_half`,
  `sum_Icc_mul_jacobiSym_eq_zero_of_modEq_eight`, `conreySq_half_eq_sum_of_modEq_eight`,
  `conrey_fq_div_q_repaired`, `conrey_fq_div_q_mod_eight`, `conrey_sum_comparison_repaired`,
  `conrey_sum_comparison_mod_eight`, `erratum_l498_l505`.
- L510–521: `conreyFq_eq_zero_on_half_interval_of_modEq_eight`,
  `erratum_prop_one_irrational_zero`, `conrey_prop_one_repaired`.
- L527–529: `erratum_l528_f19`.
- L532–536: `conrey_zero_dichotomy`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Finset Real Set

/-! ### 1. Corollary 3 (`conrey_corollary_three`) -/

/-- **Corollary 3**: if `conreyTestA a p q > 0` for all primes `p < q` congruent to `3 [MOD 8]`
and all `0 < a < p / 2`, then the Riemann Hypothesis holds. -/
theorem conrey_corollary_three
    (htest : ∀ p q a : ℕ, Nat.Prime p → Nat.Prime q → p % 8 = 3 → q % 8 = 3 →
      p < q → 0 < a → 2 * a < p → 0 < conreyTestA a p q) :
    _root_.RiemannHypothesis := by
  refine conrey_theorem_one fun x ⟨hx0, hx14⟩ ↦ ?_
  rcases hx0.eq_or_lt with rfl | hx_pos
  · simp
  · by_contra hneg
    have hfx : conreyF x < 0 := lt_of_not_ge hneg
    have hfx_pos : 0 < -conreyF x := neg_pos.mpr hfx
    obtain ⟨δ, hδ, hcont⟩ :=
      Metric.continuousAt_iff.mp continuous_conreyF.continuousAt (-conreyF x / 2) (by linarith)
    obtain ⟨Np, hNp⟩ := exists_nat_gt (max (1 / x) (1 / δ))
    obtain ⟨p, hNp_lt, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq Np (by norm_num : 8 ≠ 0) (by decide : Nat.Coprime 3 8)
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
    have hNp_p : (Np : ℝ) < (p : ℝ) := by exact_mod_cast hNp_lt
    set a : ℕ := ⌊x * (p : ℝ)⌋₊
    have hxp_gt1 : 1 < x * (p : ℝ) := by
      have h1x_p : 1 / x < (p : ℝ) := (le_max_left _ _).trans_lt (hNp.trans hNp_p)
      calc (1 : ℝ) = x * (1 / x) := by field_simp [hx_pos.ne']
        _ < x * (p : ℝ) := mul_lt_mul_of_pos_left h1x_p hx_pos
    have ha_pos : 0 < a := Nat.floor_pos.mpr hxp_gt1.le
    have ha_le : (a : ℝ) ≤ x * (p : ℝ) := Nat.floor_le (by positivity)
    have hxp_lt : x * (p : ℝ) < (a : ℝ) + 1 := Nat.lt_floor_add_one _
    have ha2 : 2 * a < p := by exact_mod_cast (by nlinarith : (2 : ℝ) * a < p)
    have hdist : dist ((a : ℝ) / p) x < δ := by
      have hp_inv : 1 / (p : ℝ) < δ :=
        (div_lt_comm₀ hp_pos hδ).mpr ((le_max_right _ _).trans_lt (hNp.trans hNp_p))
      have hdiv_lt : x < (a : ℝ) / p + 1 / p := by
        rw [← add_div, lt_div_iff₀ hp_pos]; exact hxp_lt
      have hdiv_le : (a : ℝ) / p ≤ x := (div_le_iff₀ hp_pos).mpr ha_le
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith
    have hfa : conreyF ((a : ℝ) / p) < conreyF x / 2 := by
      have hfc := hcont hdist; rw [Real.dist_eq, abs_lt] at hfc; linarith
    obtain ⟨Nq_raw, hNq_raw⟩ := exists_nat_gt (4 / (-conreyF x))
    set Nq : ℕ := max p Nq_raw
    have hNq_pos : 1 ≤ Nq := le_trans hp_prime.pos (le_max_left p Nq_raw)
    have h2_lt : 2 / (Nq : ℝ) < -conreyF x / 2 := by
      have h4 : 4 / (Nq : ℝ) < -conreyF x := (div_lt_comm₀ (by positivity) hfx_pos).mpr
        (hNq_raw.trans_le (by exact_mod_cast le_max_right p _))
      rw [show (2 : ℝ) / Nq = (4 / Nq) / 2 by ring]; linarith
    obtain ⟨q, hNq_lt, hq_prime, hq_mod, hmatch⟩ :=
      exists_prime_gt_modEq_eight_jacobiSym_eq_liouville Nq
    have hp8 : p % 8 = 3 := hp_mod
    have hq8 : q % 8 = 3 := hq_mod
    have hpq : p < q := (le_max_left p Nq_raw).trans_lt hNq_lt
    have hdiff := (abs_lt.mp (abs_conreyF_sub_conreyFq_lt hNq_pos hmatch ((a : ℝ) / p))).1
    have hfq_pos : 0 < conreyFq q ((a : ℝ) / p) := by
      rw [conrey_theorem_five hp_prime hq_prime (by omega) (by omega) hpq.ne ha_pos ha2]
      have : (0 : ℝ) < conreyTestA a p q := by
        exact_mod_cast htest p q a hp_prime hq_prime hp8 hq8 hpq ha_pos ha2
      have : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
      positivity
    linarith

/-! ### 2. Helper character-sum identities and Theorem 6 (`conrey_theorem_six`) -/

private lemma conreySq_eq_sub_div (q : ℕ) (y : ℝ) :
    conreySq q y =
      (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (jacobiSym n q : ℝ)) -
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) * (jacobiSym n q : ℝ)) / y := by
  rw [conreySq_apply]
  calc ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (jacobiSym n q : ℝ) * (1 - (n : ℝ) / y)
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ((jacobiSym n q : ℝ) - (n : ℝ) * (jacobiSym n q : ℝ) / y) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.sum_div]

private lemma jacobiSym_neg_of_modEq_four {q : ℕ} (hq4 : q % 4 = 3) (z : ℤ) :
    jacobiSym (-z) q = -jacobiSym z q := by
  rw [jacobiSym.neg z (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four hq4]; ring

private lemma jacobiSym_sub_of_modEq_four {q n : ℕ} (hq4 : q % 4 = 3) (hn : n ≤ q) :
    jacobiSym (q - n : ℕ) q = -jacobiSym n q := by
  have hmod : (((q - n : ℕ) : ℤ)) % (q : ℤ) = (-(n : ℤ)) % (q : ℤ) := by
    rw [Nat.cast_sub hn]; exact (Int.modEq_iff_dvd.mpr ⟨1, by ring⟩).symm
  rw [jacobiSym.mod_left' hmod, jacobiSym_neg_of_modEq_four hq4]

private lemma sum_Icc_reflect {α : Type*} [AddCommMonoid α] (q : ℕ) (f : ℕ → α) :
    ∑ n ∈ Finset.Icc 1 (q - 1), f n = ∑ n ∈ Finset.Icc 1 (q - 1), f (q - n) :=
  Finset.sum_nbij (fun n ↦ q - n) (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
    (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
    (fun n hn ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hn
      exact ⟨q - n, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [show q - (q - n) = n by omega])

private lemma sum_Icc_eq_sum_range_succ {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ k ∈ Finset.range n, f (k + 1) :=
  Finset.sum_nbij (fun k ↦ k - 1)
    (fun _ hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
    (fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨k + 1, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, Nat.add_sub_cancel k 1⟩)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [show k - 1 + 1 = k by omega])

private lemma sum_Icc_pred_jacobiSym_eq_zero {q : ℕ} (hq4 : q % 4 = 3) :
    ∑ n ∈ Finset.Icc 1 (q - 1), jacobiSym n q = 0 := by
  have hneg : ∑ n ∈ Finset.Icc 1 (q - 1), jacobiSym n q =
      -∑ n ∈ Finset.Icc 1 (q - 1), jacobiSym n q := by
    conv_lhs => rw [sum_Icc_reflect q (fun n ↦ jacobiSym n q)]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ jacobiSym_sub_of_modEq_four hq4
      (by rw [Finset.mem_Icc] at hn; omega)
  omega

private lemma sum_Icc_sq_mul_jacobiSym_eq {q : ℕ} (hq4 : q % 4 = 3) :
    ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) ^ 2 * (jacobiSym n q : ℝ) =
      (q : ℝ) * ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) * (jacobiSym n q : ℝ) := by
  have hpair : ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) ^ 2 * (jacobiSym n q : ℝ) =
      ∑ n ∈ Finset.Icc 1 (q - 1), -((q - n : ℕ) : ℝ) ^ 2 * (jacobiSym n q : ℝ) := by
    rw [sum_Icc_reflect q (fun n ↦ (n : ℝ) ^ 2 * (jacobiSym n q : ℝ))]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn; rw [jacobiSym_sub_of_modEq_four hq4 (by omega)]; push_cast; ring
  have h0 : ∑ n ∈ Finset.Icc 1 (q - 1), (jacobiSym n q : ℝ) = 0 := by
    exact_mod_cast sum_Icc_pred_jacobiSym_eq_zero hq4
  have h2 : 2 * ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) ^ 2 * (jacobiSym n q : ℝ) =
      2 * (q : ℝ) * ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) * (jacobiSym n q : ℝ) -
        (q : ℝ) ^ 2 * ∑ n ∈ Finset.Icc 1 (q - 1), (jacobiSym n q : ℝ) := by
    calc 2 * ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) ^ 2 * (jacobiSym n q : ℝ)
        = ∑ n ∈ Finset.Icc 1 (q - 1), ((n : ℝ) ^ 2 * (jacobiSym n q : ℝ) +
            -((q - n : ℕ) : ℝ) ^ 2 * (jacobiSym n q : ℝ)) := by
          rw [Finset.sum_add_distrib, ← hpair]; ring
      _ = ∑ n ∈ Finset.Icc 1 (q - 1),
            (2 * (q : ℝ) * ((n : ℝ) * (jacobiSym n q : ℝ)) -
              (q : ℝ) ^ 2 * (jacobiSym n q : ℝ)) :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [Finset.mem_Icc] at hn; rw [Nat.cast_sub (by omega : n ≤ q)]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [h0, mul_zero, sub_zero] at h2; linarith

private lemma sum_Icc_c_sq_sub_add_jacobiSym_eq {q r : ℕ} (hq4 : q % 4 = 3)
    (hr1 : 1 ≤ r) (hrq : r < q) :
    ∑ c ∈ Finset.Icc 1 (q - 1),
        (c : ℝ) ^ 2 * ((jacobiSym ((c : ℤ) - r) q : ℝ) - (jacobiSym ((c : ℤ) + r) q : ℝ)) =
      4 * (r : ℝ) * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) +
        4 * (q : ℝ) * ∑ n ∈ Finset.Icc 1 r, ((r : ℝ) - n) * (jacobiSym n q : ℝ) +
        (q : ℝ) ^ 2 * (jacobiSym r q : ℝ) := by
  let g : ℕ → ℝ := fun c ↦
    ((c : ℝ) ^ 2 + ((q - c : ℕ) : ℝ) ^ 2) * (jacobiSym ((c : ℤ) - r) q : ℝ)
  let P₁ : ℝ → ℝ := fun n ↦ (n + r) ^ 2 + (q - r - n) ^ 2
  have hcomb :
      ∑ c ∈ Finset.Icc 1 (q - 1),
          (c : ℝ) ^ 2 * ((jacobiSym ((c : ℤ) - r) q : ℝ) - (jacobiSym ((c : ℤ) + r) q : ℝ)) =
        ∑ c ∈ Finset.Icc 1 (q - 1), g c := by
    have hadd_sub :
        ∑ c ∈ Finset.Icc 1 (q - 1), (c : ℝ) ^ 2 * (jacobiSym ((c : ℤ) + r) q : ℝ) =
          -∑ c ∈ Finset.Icc 1 (q - 1),
            ((q - c : ℕ) : ℝ) ^ 2 * (jacobiSym ((c : ℤ) - r) q : ℝ) := by
      rw [sum_Icc_reflect q (fun c ↦ (c : ℝ) ^ 2 * (jacobiSym ((c : ℤ) + r) q : ℝ)),
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      rw [Finset.mem_Icc] at hc
      have hmod : (((q - c : ℕ) : ℤ) + r) % (q : ℤ) = (-((c : ℤ) - r)) % (q : ℤ) := by
        rw [Nat.cast_sub (by omega : c ≤ q)]; exact Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
      rw [jacobiSym.mod_left' hmod, jacobiSym_neg_of_modEq_four hq4]; push_cast; ring
    simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, hadd_sub, sub_neg_eq_add,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [g]; ring
  have hadd0 : ∑ c ∈ Finset.Icc 0 (q - 1), g c =
      (∑ c ∈ Finset.Icc 1 (q - 1), g c) - (q : ℝ) ^ 2 * (jacobiSym r q : ℝ) := by
    have hIcc0 : Finset.Icc 0 (q - 1) = insert 0 (Finset.Icc 1 (q - 1)) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc0, Finset.sum_insert (by simp)]
    simp only [g, Nat.sub_zero, Nat.cast_zero, zero_add, zero_sub, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, jacobiSym_neg_of_modEq_four hq4]
    push_cast; ring
  have hbot : ∑ c ∈ Finset.Icc 0 (r - 1), g c =
      ∑ n ∈ Finset.Icc (q - r) (q - 1),
        (P₁ n + 4 * (q : ℝ) * ((q : ℝ) - r - n)) * (jacobiSym n q : ℝ) :=
    Finset.sum_nbij (fun c ↦ q + c - r) (fun _ hc ↦ by rw [Finset.mem_Icc] at hc ⊢; omega)
      (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hn
        exact ⟨n + r - q, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩)
      (fun c hc ↦ by
        rw [Finset.mem_Icc] at hc
        have hmod : ((c : ℤ) - r) % (q : ℤ) = ((q + c - r : ℕ) : ℤ) % (q : ℤ) := by
          rw [Nat.cast_sub (by omega : r ≤ q + c), Nat.cast_add]
          exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
        simp only [g, P₁, jacobiSym.mod_left' hmod, Nat.cast_sub (by omega : c ≤ q),
          Nat.cast_sub (by omega : r ≤ q + c), Nat.cast_add]; congr 1; ring)
  have htop : ∑ c ∈ Finset.Icc (r + 1) (q - 1), g c =
      ∑ n ∈ Finset.Icc 1 (q - 1 - r), P₁ n * (jacobiSym n q : ℝ) :=
    Finset.sum_nbij (fun c ↦ c - r) (fun _ hc ↦ by rw [Finset.mem_Icc] at hc ⊢; omega)
      (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun n hn ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hn
        exact ⟨n + r, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩)
      (fun c hc ↦ by
        rw [Finset.mem_Icc] at hc
        simp only [g, P₁, Nat.cast_sub (by omega : r ≤ c), Nat.cast_sub (by omega : c ≤ q)]
        congr 1; ring)
  have hP₁_sum : ∑ n ∈ Finset.Icc 1 (q - 1), P₁ n * (jacobiSym n q : ℝ) =
      4 * (r : ℝ) * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) := by
    have hexp : ∑ n ∈ Finset.Icc 1 (q - 1), P₁ n * (jacobiSym n q : ℝ) =
        2 * (∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) ^ 2 * (jacobiSym n q : ℝ)) +
          (4 * (r : ℝ) - 2 * q) * (∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) * (jacobiSym n q : ℝ)) +
          ((r : ℝ) ^ 2 + ((q : ℝ) - r) ^ 2) *
            ∑ n ∈ Finset.Icc 1 (q - 1), (jacobiSym n q : ℝ) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [P₁]; ring
    have h0 : ∑ n ∈ Finset.Icc 1 (q - 1), (jacobiSym n q : ℝ) = 0 := by
      exact_mod_cast sum_Icc_pred_jacobiSym_eq_zero hq4
    have hq_tail : ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) =
        ∑ n ∈ Finset.Icc 1 (q - 1), (n : ℝ) * (jacobiSym n q : ℝ) := by
      have hsq : Finset.Icc 1 q = insert q (Finset.Icc 1 (q - 1)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hq0 : jacobiSym q q = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, by simp; omega⟩
      rw [hsq, Finset.sum_insert (by simp; omega), hq0]; simp
    rw [hexp, sum_Icc_sq_mul_jacobiSym_eq hq4, h0, mul_zero, add_zero, hq_tail]; ring
  have htail_r :
      ∑ n ∈ Finset.Icc (q - r) (q - 1), (4 * (q : ℝ) * ((q : ℝ) - r - n)) * (jacobiSym n q : ℝ) =
        4 * (q : ℝ) * ∑ n ∈ Finset.Icc 1 r, ((r : ℝ) - n) * (jacobiSym n q : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun n ↦ q - n) (fun _ hn ↦ by rw [Finset.mem_Icc] at hn ⊢; omega)
      (fun _ h₁ _ h₂ h ↦ by rw [Finset.mem_coe, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨q - m, by rw [Finset.mem_coe, Finset.mem_Icc]; omega, by dsimp; omega⟩)
      (fun n hn ↦ by
        rw [Finset.mem_Icc] at hn
        rw [jacobiSym_sub_of_modEq_four hq4 (by omega : n ≤ q), Nat.cast_sub (by omega : n ≤ q)]
        push_cast; ring)
  have hsum_0 : ∑ c ∈ Finset.Icc 0 (q - 1), g c =
      4 * (r : ℝ) * ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) +
        4 * (q : ℝ) * ∑ n ∈ Finset.Icc 1 r, ((r : ℝ) - n) * (jacobiSym n q : ℝ) := by
    have hsplit_r : Finset.Icc 0 (q - 1) =
        Finset.Icc 0 (r - 1) ∪ insert r (Finset.Icc (r + 1) (q - 1)) := by
      ext c; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert]; omega
    have hdisj1 : Disjoint (Finset.Icc 0 (r - 1)) (insert r (Finset.Icc (r + 1) (q - 1))) := by
      rw [Finset.disjoint_left]; intro c h1 h2
      simp only [Finset.mem_Icc, Finset.mem_insert] at h1 h2; omega
    have hr_zero : g r = 0 := by simp [g, sub_self, jacobiSym.zero_left (by omega : 1 < q)]
    have hsplit_n :
        Finset.Icc 1 (q - 1) = Finset.Icc 1 (q - 1 - r) ∪ Finset.Icc (q - r) (q - 1) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj_n : Disjoint (Finset.Icc 1 (q - 1 - r)) (Finset.Icc (q - r) (q - 1)) := by
      rw [Finset.disjoint_left]; intro n h1 h2; rw [Finset.mem_Icc] at h1 h2; omega
    rw [hsplit_r, Finset.sum_union hdisj1, Finset.sum_insert (by simp), hr_zero, zero_add,
      hbot, htop]
    simp_rw [add_mul, Finset.sum_add_distrib]
    rw [htail_r, add_right_comm, add_comm (∑ n ∈ Finset.Icc (q - r) (q - 1), _),
      ← Finset.sum_union hdisj_n, ← hsplit_n, hP₁_sum]
  rw [hcomb]; linarith

/-- **Theorem 6**: exact quadratic character-sum evaluation of `f_q(a / q)` for squarefree
`q ≥ 3` with `q ≡ 3 [MOD 4]` and `a : ℤ`. -/
theorem conrey_theorem_six {q : ℕ} (hq3 : 3 ≤ q) (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (a : ℤ) :
    conreyFq q ((a : ℝ) / q) =
      (Real.pi ^ 2 / (2 * Real.sqrt q)) *
        ((jacobiSym a q : ℝ) -
          (1 / (q : ℝ) ^ 2) *
            ∑ c ∈ Finset.Icc 1 (q - 1),
              (c : ℝ) ^ 2 *
                ((jacobiSym ((c : ℤ) - a) q : ℝ) - (jacobiSym ((c : ℤ) + a) q : ℝ))) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  set r : ℕ := (a % (q : ℤ)).toNat
  have hr_mod : (r : ℤ) = a % (q : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by omega : (q : ℤ) ≠ 0))
  have hrq : r < q := by have hlt := Int.emod_lt_of_pos a (by omega : (0 : ℤ) < q); omega
  have ha_eq : a = (q : ℤ) * (a / (q : ℤ)) + (r : ℤ) := by
    rw [hr_mod]; exact (Int.mul_ediv_add_emod a q).symm
  have hfq_red : conreyFq q ((a : ℝ) / q) = conreyFq q ((r : ℝ) / q) := by
    have haR : (a : ℝ) = (q : ℝ) * ((a / (q : ℤ) : ℤ) : ℝ) + (r : ℝ) := by exact_mod_cast ha_eq
    rw [show ((a : ℝ) / q) = ((r : ℝ) / q) + ((a / (q : ℤ) : ℤ) : ℝ) by
      rw [haR]; field_simp [hq_pos.ne']; ring, conreyFq_add_int]
  have hja : jacobiSym a q = jacobiSym r q := by
    rw [jacobiSym.mod_left a q, jacobiSym.mod_left (r : ℤ) q, hr_mod, Int.emod_emod]
  have hjc (c : ℕ) :
      jacobiSym ((c : ℤ) - a) q = jacobiSym ((c : ℤ) - r) q ∧
        jacobiSym ((c : ℤ) + a) q = jacobiSym ((c : ℤ) + r) q := by
    refine ⟨jacobiSym.mod_left' ?_, jacobiSym.mod_left' ?_⟩
    · rw [ha_eq]; exact Int.modEq_iff_dvd.mpr ⟨a / (q : ℤ), by ring⟩
    · rw [ha_eq]; exact Int.modEq_iff_dvd.mpr ⟨-(a / (q : ℤ)), by ring⟩
  rw [hfq_red, hja, Finset.sum_congr rfl fun c _ ↦ by rw [(hjc c).1, (hjc c).2]]
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · rw [hr0]; simp [jacobiSym.zero_left (by omega : 1 < q)]
  · rw [sum_Icc_c_sq_sub_add_jacobiSym_eq hq4 hr1 hrq,
      conrey_theorem_four_modEq_four hqsf hq4 (by positivity : 0 ≤ (r : ℝ) / q),
      conreyLqOne_eq_sum hqsf hq4]
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hSq_r : conreySq q ((q : ℝ) * ((r : ℝ) / q)) =
        (1 / (r : ℝ)) * ∑ n ∈ Finset.Icc 1 r, ((r : ℝ) - n) * (jacobiSym n q : ℝ) := by
      rw [mul_div_cancel₀ _ hq_pos.ne', conreySq_apply, Nat.floor_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by field_simp [hr_pos.ne']
    have h32 : (q : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt q * (q : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']; norm_num
    rw [hSq_r, h32]; field_simp [hq_pos.ne', hsqrt_pos.ne', hr_pos.ne']; ring

/-! ### 3. Half-sum identity, `f_q(a / q)` repair, and Erratum -/

private lemma sum_Icc_even_odd_split {k : ℕ} (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 (2 * k), f n =
      ∑ m ∈ Finset.Icc 1 k, (f (2 * m) + f (2 * k + 1 - 2 * m)) := by
  have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (2 * k))
    (fun n ↦ n % 2 = 0) (f := f)).symm
  have hev : ∑ n ∈ (Finset.Icc 1 (2 * k)).filter (fun n ↦ n % 2 = 0), f n =
      ∑ m ∈ Finset.Icc 1 k, f (2 * m) :=
    Finset.sum_nbij (fun n ↦ n / 2)
      (fun _ hn ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega)
      (fun _ h₁ _ h₂ h ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨2 * m, by rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; omega,
          by dsimp; omega⟩)
      (fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [show 2 * (n / 2) = n by omega])
  have hodd : ∑ n ∈ (Finset.Icc 1 (2 * k)).filter (fun n ↦ n % 2 ≠ 0), f n =
      ∑ m ∈ Finset.Icc 1 k, f (2 * k + 1 - 2 * m) :=
    Finset.sum_nbij (fun n ↦ k - n / 2)
      (fun _ hn ↦ by rw [Finset.mem_filter, Finset.mem_Icc] at hn; rw [Finset.mem_Icc]; omega)
      (fun _ h₁ _ h₂ h ↦ by
        rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at h₁ h₂; dsimp at h; omega)
      (fun m hm ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hm
        exact ⟨2 * k + 1 - 2 * m,
          by rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]; omega, by dsimp; omega⟩)
      (fun n hn ↦ by
        rw [Finset.mem_filter, Finset.mem_Icc] at hn
        rw [show 2 * k + 1 - 2 * (k - n / 2) = n by omega])
  rw [hpart, hev, hodd, Finset.sum_add_distrib]

private lemma sum_Icc_two_relation {q : ℕ} (hq4 : q % 4 = 3) :
    2 * (1 - 2 * (jacobiSym 2 q : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ((q - 1) / 2), (m : ℝ) * (jacobiSym m q : ℝ) =
      (q : ℝ) * (1 - (jacobiSym 2 q : ℝ)) *
        ∑ m ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym m q : ℝ) := by
  set k : ℕ := (q - 1) / 2
  have hq_eq : q = 2 * k + 1 := by omega
  have hsq : Finset.Icc 1 q = insert q (Finset.Icc 1 (2 * k)) := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hq0 : jacobiSym q q = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, by simp; omega⟩
  have hsplit :
      ∑ n ∈ Finset.Icc 1 q, (n : ℝ) * (jacobiSym n q : ℝ) =
        4 * (jacobiSym 2 q : ℝ) * ∑ m ∈ Finset.Icc 1 k, (m : ℝ) * (jacobiSym m q : ℝ) -
          (q : ℝ) * (jacobiSym 2 q : ℝ) * ∑ m ∈ Finset.Icc 1 k, (jacobiSym m q : ℝ) := by
    rw [hsq, Finset.sum_insert (by simp; omega), hq0, Int.cast_zero, mul_zero, zero_add,
      sum_Icc_even_odd_split (fun n ↦ (n : ℝ) * (jacobiSym n q : ℝ))]
    have hterm (m : ℕ) (hm : m ∈ Finset.Icc 1 k) :
        ((2 * m : ℕ) : ℝ) * (jacobiSym (2 * m : ℕ) q : ℝ) +
          ((2 * k + 1 - 2 * m : ℕ) : ℝ) * (jacobiSym (2 * k + 1 - 2 * m : ℕ) q : ℝ) =
          4 * (jacobiSym 2 q : ℝ) * ((m : ℝ) * (jacobiSym m q : ℝ)) -
            (q : ℝ) * (jacobiSym 2 q : ℝ) * (jacobiSym m q : ℝ) := by
      rw [Finset.mem_Icc] at hm
      rw [← hq_eq, jacobiSym_sub_of_modEq_four hq4 (by omega), Nat.cast_sub (by omega)]
      simp only [Nat.cast_mul, jacobiSym.mul_left]; push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [sum_Icc_mul_jacobiSym_eq_half hq4] at hsplit; linarith

/-- Half-modulus character-sum relation for `q ≡ 3 [MOD 4]`:
`(2 - (2/q)) S_q(q / 2) = ∑_{n=1}^{(q-1)/2} (n/q)`. -/
theorem two_sub_jacobiSym_two_mul_conreySq_half {q : ℕ} (hq4 : q % 4 = 3) :
    (2 - (jacobiSym 2 q : ℝ)) * conreySq q ((q : ℝ) / 2) =
      ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfloor : ⌊(q : ℝ) / 2⌋₊ = (q - 1) / 2 := by
    obtain ⟨k, hk⟩ := hq_odd
    rw [hk, show ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring,
      show (2 * k + 1 - 1) / 2 = k by omega]
    exact Nat.floor_eq_iff (by positivity) |>.mpr ⟨by linarith, by linarith⟩
  have hSq_eq : conreySq q ((q : ℝ) / 2) =
      ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
        (2 / (q : ℝ)) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ) := by
    rw [conreySq_eq_sub_div, hfloor]; ring
  set c : ℝ := (jacobiSym 2 q : ℝ)
  set U : ℝ := ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ)
  set W : ℝ := ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ)
  have hrel : 2 * (1 - 2 * c) * W = (q : ℝ) * (1 - c) * U := sum_Icc_two_relation hq4
  have h12c : (1 - 2 * c) * conreySq q ((q : ℝ) / 2) = -c * U := by
    rw [hSq_eq]
    have hqW : (1 - 2 * c) * ((2 / (q : ℝ)) * W) = (1 - c) * U := by
      rw [show (1 - 2 * c) * ((2 / (q : ℝ)) * W) = (2 * (1 - 2 * c) * W) / (q : ℝ) by ring, hrel]
      field_simp [hq_pos.ne']
    linarith
  have hc_sq : c ^ 2 = 1 := by
    have h2 : jacobiSym 2 q = 1 ∨ jacobiSym 2 q = -1 := by
      rw [jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight,
        show q % 2 = 1 by omega, ite_eq_right (by omega : (1 : ℕ) ≠ 0)]
      split_ifs <;> [left; right] <;> rfl
    rcases h2 with h | h <;> simp [c, h]
  linear_combination -c * h12c + (U - 2 * conreySq q ((q : ℝ) / 2)) * hc_sq

private lemma jacobiSym_two_of_mod_eight_eq_seven {q : ℕ} (hq8 : q % 8 = 7) :
    jacobiSym 2 q = 1 := by
  rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
  simp [show q % 2 = 1 by omega, hq8]

/-- For `q ≡ 7 [MOD 8]`, the weighted half-sum `∑_{n=1}^{(q-1)/2} n (n/q)` vanishes. -/
theorem sum_Icc_mul_jacobiSym_eq_zero_of_modEq_eight {q : ℕ} (hq8 : q % 8 = 7) :
    ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℤ) * jacobiSym n q = 0 := by
  have hrel := sum_Icc_two_relation (by omega : q % 4 = 3)
  rw [jacobiSym_two_of_mod_eight_eq_seven hq8] at hrel
  have hW : ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (n : ℝ) * (jacobiSym n q : ℝ) = 0 := by
    norm_num at hrel; exact hrel
  exact Int.cast_injective (α := ℝ) (by simpa using hW)

/-- For `q ≡ 7 [MOD 8]`, `S_q(q / 2) = ∑_{n=1}^{(q-1)/2} (n/q)`. -/
theorem conreySq_half_eq_sum_of_modEq_eight {q : ℕ} (hq8 : q % 8 = 7) :
    conreySq q ((q : ℝ) / 2) = ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) := by
  have h := two_sub_jacobiSym_two_mul_conreySq_half (by omega : q % 4 = 3)
  rw [jacobiSym_two_of_mod_eight_eq_seven hq8] at h; linarith

/-- Repaired evaluation of `f_q(a / q)` for squarefree `q ≡ 3 [MOD 4]` and `a : ℕ`. -/
theorem conrey_fq_div_q_repaired {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (a : ℕ) :
    conreyFq q ((a : ℝ) / q) =
      (2 * Real.pi ^ 2 / (q : ℝ) ^ ((3 : ℝ) / 2)) *
        (((a : ℝ) / (2 - (jacobiSym 2 q : ℝ))) *
            ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
          ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ)) := by
  rcases Nat.eq_zero_or_pos a with rfl | ha_pos
  · simp
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
    have ha_posR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha_pos
    have h2_ne : 2 - (jacobiSym 2 q : ℝ) ≠ 0 := by
      rcases jacobiSym.trichotomy 2 q with h | h | h <;> rw [h] <;> norm_num
    have hSq_a : (a : ℝ) * conreySq q ((q : ℝ) * ((a : ℝ) / q)) =
        ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ) := by
      rw [mul_div_cancel₀ _ hq_pos.ne', conreySq_apply, Nat.floor_natCast, Finset.mul_sum]
      exact Finset.sum_congr rfl fun n _ ↦ by field_simp [ha_posR.ne']
    have h32 : (q : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt q * (q : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']; norm_num
    rw [conrey_theorem_four_modEq_four hqsf hq4 (by positivity : 0 ≤ (a : ℝ) / q),
      conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half hqsf hq4]
    calc (2 * Real.pi * ((a : ℝ) / q) * ((Real.pi / Real.sqrt q) * conreySq q ((q : ℝ) / 2)) -
            2 * Real.pi ^ 2 * ((a : ℝ) / q) / Real.sqrt q * conreySq q ((q : ℝ) * ((a : ℝ) / q)))
        = (2 * Real.pi ^ 2 / (q : ℝ) ^ ((3 : ℝ) / 2)) *
            ((a : ℝ) * conreySq q ((q : ℝ) / 2) -
              (a : ℝ) * conreySq q ((q : ℝ) * ((a : ℝ) / q))) := by
          rw [h32]; field_simp [hq_pos.ne', hsqrt_pos.ne']
      _ = _ := by
          rw [hSq_a, ← two_sub_jacobiSym_two_mul_conreySq_half hq4]; field_simp [h2_ne]

/-- Specialization of `conrey_fq_div_q_repaired` to `q ≡ 3 [MOD 8]`, where `(2/q) = -1`
yields `a / 3`. -/
theorem conrey_fq_div_q_mod_eight {q : ℕ} (hqsf : Squarefree q) (hq8 : q % 8 = 3)
    (a : ℕ) :
    conreyFq q ((a : ℝ) / q) =
      (2 * Real.pi ^ 2 / (q : ℝ) ^ ((3 : ℝ) / 2)) *
        (((a : ℝ) / 3) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
          ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ)) := by
  have h2q : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show q % 2 = 1 by omega, hq8]
  rw [conrey_fq_div_q_repaired hqsf (by omega) a, h2q]; norm_num

/-- Repaired character-sum comparison identity (L502–504) for squarefree `q ≡ 3 [MOD 4]` and
all `a : ℕ`, with `(2 - (2/q))⁻¹` in place of `1 / 3`. -/
theorem conrey_sum_comparison_repaired {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (a : ℕ) :
    ((a : ℝ) / (2 - (jacobiSym 2 q : ℝ))) *
        ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
      ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ) =
      ((q : ℝ) / 4) *
        ((jacobiSym (a : ℤ) q : ℝ) -
          (1 / (q : ℝ) ^ 2) *
            ∑ c ∈ Finset.Icc 1 (q - 1),
              (c : ℝ) ^ 2 *
                ((jacobiSym ((c : ℤ) - a) q : ℝ) - (jacobiSym ((c : ℤ) + a) q : ℝ))) := by
  have hq3 : 3 ≤ q := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have h1 := conrey_fq_div_q_repaired hqsf hq4 a
  have h2 := conrey_theorem_six hq3 hqsf hq4 (a : ℤ)
  have h32 : (q : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt q * (q : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hq_pos.ne']; norm_num
  push_cast at h2
  rw [h1, h32] at h2
  have hfac : (2 * Real.pi ^ 2 / (Real.sqrt q * (q : ℝ))) ≠ 0 := by positivity
  apply mul_left_cancel₀ hfac
  calc (2 * Real.pi ^ 2 / (Real.sqrt q * (q : ℝ))) *
        (((a : ℝ) / (2 - (jacobiSym 2 q : ℝ))) *
            ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
          ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ))
      = (Real.pi ^ 2 / (2 * Real.sqrt q)) *
          ((jacobiSym (a : ℤ) q : ℝ) -
            (1 / (q : ℝ) ^ 2) *
              ∑ c ∈ Finset.Icc 1 (q - 1),
                (c : ℝ) ^ 2 *
                  ((jacobiSym ((c : ℤ) - a) q : ℝ) - (jacobiSym ((c : ℤ) + a) q : ℝ))) := h2
    _ = (2 * Real.pi ^ 2 / (Real.sqrt q * (q : ℝ))) *
          (((q : ℝ) / 4) *
            ((jacobiSym (a : ℤ) q : ℝ) -
              (1 / (q : ℝ) ^ 2) *
                ∑ c ∈ Finset.Icc 1 (q - 1),
                  (c : ℝ) ^ 2 *
                    ((jacobiSym ((c : ℤ) - a) q : ℝ) -
                      (jacobiSym ((c : ℤ) + a) q : ℝ)))) := by
          field_simp [hq_pos.ne', hsqrt_pos.ne']; ring

/-- Specialization of `conrey_sum_comparison_repaired` to `q ≡ 3 [MOD 8]` (recovering the exact
`a / 3` identity from L502–504). -/
theorem conrey_sum_comparison_mod_eight {q : ℕ} (hqsf : Squarefree q) (hq8 : q % 8 = 3)
    (a : ℕ) :
    ((a : ℝ) / 3) * ∑ n ∈ Finset.Icc 1 ((q - 1) / 2), (jacobiSym n q : ℝ) -
      ∑ n ∈ Finset.Icc 1 a, ((a : ℝ) - n) * (jacobiSym n q : ℝ) =
      ((q : ℝ) / 4) *
        ((jacobiSym (a : ℤ) q : ℝ) -
          (1 / (q : ℝ) ^ 2) *
            ∑ c ∈ Finset.Icc 1 (q - 1),
              (c : ℝ) ^ 2 *
                ((jacobiSym ((c : ℤ) - a) q : ℝ) - (jacobiSym ((c : ℤ) + a) q : ℝ))) := by
  have h2q : jacobiSym 2 q = -1 := by
    rw [jacobiSym.at_two (Nat.odd_iff.mpr (by omega)), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [show q % 2 = 1 by omega, hq8]
  have h := conrey_sum_comparison_repaired hqsf (by omega) a
  rw [h2q, Int.cast_neg, Int.cast_one, show (2 : ℝ) - -1 = 3 by norm_num] at h
  exact h

/-- Counterexample at `q = 7, a = 1` refuting both the `a / 3` evaluation of `f_q(a / q)` and
the deduced identity for general `q ≡ 3 [MOD 4]`. -/
theorem erratum_l498_l505 :
    Squarefree 7 ∧ 7 % 4 = 3 ∧
      (2 * Real.pi ^ 2 / (7 : ℝ) ^ ((3 : ℝ) / 2)) *
          (((1 : ℝ) / 3) * ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (jacobiSym n 7 : ℝ) -
            ∑ n ∈ Finset.Icc (1 : ℕ) 1, ((1 : ℝ) - n) * (jacobiSym n 7 : ℝ)) ≠
        conreyFq 7 ((1 : ℝ) / 7) ∧
      ((1 : ℝ) / 3) * ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (jacobiSym n 7 : ℝ) -
          ∑ n ∈ Finset.Icc (1 : ℕ) 1, ((1 : ℝ) - n) * (jacobiSym n 7 : ℝ) ≠
        ((7 : ℝ) / 4) *
          ((jacobiSym (1 : ℤ) 7 : ℝ) -
            (1 / (7 : ℝ) ^ 2) *
              ∑ c ∈ Finset.Icc (1 : ℕ) (7 - 1),
                (c : ℝ) ^ 2 *
                  ((jacobiSym ((c : ℤ) - 1) 7 : ℝ) - (jacobiSym ((c : ℤ) + 1) 7 : ℝ))) := by
  have hsf7 : Squarefree 7 := (by decide : Nat.Prime 7).squarefree
  have h47 : 7 % 4 = 3 := by norm_num
  have hsum_u : ∑ n ∈ Finset.Icc (1 : ℕ) ((7 - 1) / 2), (jacobiSym n 7 : ℝ) = 1 := by
    rw [show (7 - 1) / 2 = 3 by norm_num, sum_Icc_eq_sum_range_succ]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]; norm_num
  have hf7 : conreyFq 7 ((1 : ℝ) / 7) = 2 * Real.pi ^ 2 / (7 : ℝ) ^ ((3 : ℝ) / 2) := by
    have hrep := conrey_fq_div_q_repaired hsf7 h47 1
    rw [Nat.cast_one, show jacobiSym 2 7 = 1 by norm_num, hsum_u] at hrep
    norm_num at hrep; exact hrep
  refine ⟨hsf7, h47, ?_, ?_⟩
  · rw [hf7, hsum_u]
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, sub_self, zero_mul, sub_zero]
    have hpos : 0 < 2 * Real.pi ^ 2 / (7 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    intro heq; linarith
  · intro heq
    have ht6 := conrey_theorem_six (by norm_num : 3 ≤ 7) hsf7 h47 1
    push_cast at ht6; rw [hf7] at ht6
    have h32 : (7 : ℝ) ^ ((3 : ℝ) / 2) = Real.sqrt 7 * 7 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one (by norm_num : (7 : ℝ) ≠ 0)]; norm_num
    rw [h32] at ht6; rw [hsum_u] at heq
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, sub_self, zero_mul,
      sub_zero] at heq
    field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 7)).ne'] at ht6 heq
    linarith

/-! ### 4. Proposition 1, Irrational Zero Counterexample, and Repaired Rationality -/

/-- For squarefree `q ≥ 7` with `q ≡ 7 [MOD 8]`, `f_q` vanishes identically on
`[(q - 1)/(2q), (q + 1)/(2q)]`. -/
theorem conreyFq_eq_zero_on_half_interval_of_modEq_eight {q : ℕ} (hqsf : Squarefree q)
    (hq7 : 7 ≤ q) (hq8 : q % 8 = 7) {x : ℝ}
    (hx : x ∈ Set.Icc (((q : ℝ) - 1) / (2 * q)) (((q : ℝ) + 1) / (2 * q))) :
    conreyFq q x = 0 := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hx0 : 0 ≤ x := (div_nonneg (by linarith) (by positivity)).trans hx.1
  rw [conrey_corollary_one_modEq_four hqsf (by omega) (by omega) hx0]
  set k : ℕ := (q - 1) / 2
  have hk_eq : (k : ℝ) = ((q : ℝ) - 1) / 2 := by
    have hqR : 2 * (k : ℝ) + 1 = (q : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 = q)
    linarith
  set y : ℝ := (q : ℝ) * x
  have hy_mem : (k : ℝ) ≤ y ∧ y ≤ (k : ℝ) + 1 := by
    have h1 : (((q : ℝ) - 1) / (2 * q)) * q = ((q : ℝ) - 1) / 2 := by field_simp [hq_pos.ne']
    have h2 : (((q : ℝ) + 1) / (2 * q)) * q = ((q : ℝ) + 1) / 2 := by field_simp [hq_pos.ne']
    exact ⟨by rw [hk_eq]; nlinarith [hx.1], by rw [hk_eq]; nlinarith [hx.2]⟩
  have hW : ∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (jacobiSym n q : ℝ) = 0 := by
    exact_mod_cast sum_Icc_mul_jacobiSym_eq_zero_of_modEq_eight hq8
  have hSq_y : conreySq q y = ∑ n ∈ Finset.Icc 1 k, (jacobiSym n q : ℝ) := by
    rcases hy_mem.2.eq_or_lt with hy_eq | hy_lt
    · rw [conreySq_eq_sub_div, hy_eq, ← Nat.cast_succ, Nat.floor_natCast,
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), hW, zero_add, Nat.cast_succ,
        mul_div_cancel_left₀ _ (by positivity)]
      ring
    · rw [conreySq_eq_sub_div, Nat.floor_eq_iff (by positivity) |>.mpr ⟨hy_mem.1, hy_lt⟩,
        hW, zero_div, sub_zero]
  rw [conreySq_half_eq_sum_of_modEq_eight hq8, hSq_y, sub_self, mul_zero]

/-- Counterexample refuting Proposition 1 as stated: `f_7(√2 / 3) = 0` while `√2 / 3` is
irrational. -/
theorem erratum_prop_one_irrational_zero :
    Nat.Prime 7 ∧ Squarefree 7 ∧ 7 % 4 = 3 ∧
      conreyFq 7 (Real.sqrt 2 / 3) = 0 ∧ Irrational (Real.sqrt 2 / 3) := by
  have hp7 : Nat.Prime 7 := by decide
  have hmem : Real.sqrt 2 / 3 ∈ Set.Icc (((7 : ℝ) - 1) / (2 * 7)) (((7 : ℝ) + 1) / (2 * 7)) := by
    have hlow : (9 : ℝ) / 7 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    have hhigh : Real.sqrt 2 ≤ (12 : ℝ) / 7 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    constructor <;> linarith
  have hirr : Irrational (Real.sqrt 2 / 3) := by
    simpa [div_eq_mul_inv] using
      (irrational_sqrt_two.mul_ratCast (show (1 / 3 : ℚ) ≠ 0 by norm_num))
  exact ⟨hp7, hp7.squarefree, by norm_num,
    conreyFq_eq_zero_on_half_interval_of_modEq_eight
      hp7.squarefree (by norm_num) (by norm_num) hmem, hirr⟩

/-- Repaired Proposition 1: if `f_q(x) = 0` (`q > 3` squarefree, `q ≡ 3 [MOD 4]`) and the
fractional part `r = x - ⌊x⌋` either vanishes or has nonvanishing weighted character sum
`∑_{n ≤ q r} n (n/q) ≠ 0`, then `x` is rational. -/
theorem conrey_prop_one_repaired {q : ℕ} (hq3 : 3 < q) (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    (x : ℝ) (hx : conreyFq q x = 0)
    (hnondeg : x - (⌊x⌋ : ℝ) = 0 ∨
      ∑ n ∈ Finset.Icc 1 ⌊(q : ℝ) * (x - (⌊x⌋ : ℝ))⌋₊, (n : ℤ) * jacobiSym n q ≠ 0) :
    ∃ k : ℚ, (k : ℝ) = x := by
  set r : ℝ := x - (⌊x⌋ : ℝ)
  have hr_def : r = x - (⌊x⌋ : ℝ) := rfl
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hfr_zero : conreyFq q r = 0 := by
    have h := conreyFq_add_int q r ⌊x⌋; rw [sub_add_cancel, hx] at h; exact h.symm
  rcases hnondeg with hr_eq0 | hsum_ne
  · exact ⟨(⌊x⌋ : ℚ), by simpa using (sub_eq_zero.mp hr_eq0).symm⟩
  · have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h0 ↦ hsum_ne (by simp [← h0])
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcor := conrey_corollary_one_modEq_four hqsf hq4 hq3 hr0
    rw [hfr_zero] at hcor
    have hSq_eq : conreySq q ((q : ℝ) * r) = conreySq q ((q : ℝ) / 2) := by
      rcases mul_eq_zero.mp hcor.symm with h0 | h0
      · exact False.elim ((by positivity : 0 < 2 * Real.pi ^ 2 * r / Real.sqrt q).ne' h0)
      · linarith
    have : NeZero q := ⟨by omega⟩
    rw [← conrey_classNumber_eq_conreySq_half hqsf hq4 hq3] at hSq_eq
    let h : ℤ := (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℤ)
    set A : ℤ := ∑ n ∈ Finset.Icc 1 ⌊(q : ℝ) * r⌋₊, (n : ℤ) * jacobiSym n q
    set B : ℤ := ∑ n ∈ Finset.Icc 1 ⌊(q : ℝ) * r⌋₊, jacobiSym n q
    have hSq_expand : conreySq q ((q : ℝ) * r) = (B : ℝ) - (A : ℝ) / ((q : ℝ) * r) := by
      rw [conreySq_eq_sub_div]; dsimp only [A, B]; push_cast; rfl
    rw [hSq_expand] at hSq_eq
    have hmul_eq : ((B - h : ℤ) : ℝ) * ((q : ℝ) * r) = (A : ℝ) := by
      have h0 : (B : ℝ) - (h : ℝ) = (A : ℝ) / ((q : ℝ) * r) := by
        dsimp only [h]; push_cast at hSq_eq ⊢; linarith
      push_cast; rw [h0, div_mul_cancel₀ _ (mul_pos hq_pos hr_pos).ne']
    have hBh_ne : ((B - h : ℤ) : ℝ) ≠ 0 := fun hz ↦ by
      rw [hz, zero_mul] at hmul_eq; exact (Int.cast_ne_zero.mpr hsum_ne) hmul_eq.symm
    have hr_rat : r = (A : ℝ) / ((q : ℝ) * ((B - h : ℤ) : ℝ)) := by
      field_simp [hq_pos.ne', hBh_ne]; linarith
    push_cast at hr_rat
    refine ⟨(A : ℚ) / ((q : ℚ) * ((B - h : ℤ) : ℚ)) + (⌊x⌋ : ℚ), ?_⟩
    push_cast; rw [← hr_rat, hr_def]; ring

/-! ### 5. Erratum on `f_{19}` examples and Zero Dichotomy -/

private lemma conreyFq_19_norm {x : ℝ} {k : ℕ} {u w val : ℝ} (hx_pos : 0 < x)
    (hfl : ⌊(19 : ℝ) * x⌋₊ = k) (hu : ∑ n ∈ Finset.Icc 1 k, (jacobiSym n 19 : ℝ) = u)
    (hw : ∑ n ∈ Finset.Icc 1 k, (n : ℝ) * (jacobiSym n 19 : ℝ) = w)
    (heq : (1 - u) * ((19 : ℝ) * x) + w = val * ((19 : ℝ) * x)) :
    (Real.sqrt 19 / (2 * Real.pi ^ 2 * x)) * conreyFq 19 x = val := by
  have hsf19 : Squarefree 19 := (by decide : Nat.Prime 19).squarefree
  have hsqrt_pos : 0 < Real.sqrt 19 := Real.sqrt_pos.mpr (by norm_num)
  have h9uw : (∑ n ∈ Finset.Icc (1 : ℕ) 9, (jacobiSym n 19 : ℝ) = 3) ∧
      (∑ n ∈ Finset.Icc (1 : ℕ) 9, (n : ℝ) * (jacobiSym n 19 : ℝ) = 19) := by
    simp_rw [sum_Icc_eq_sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hSq_half : conreySq 19 ((19 : ℕ) / 2 : ℝ) = 1 := by
    rw [conreySq_eq_sub_div, show ⌊((19 : ℕ) / 2 : ℝ)⌋₊ = 9 from
      (Nat.floor_eq_iff (by norm_num)).mpr ⟨by norm_num, by norm_num⟩, h9uw.1, h9uw.2]
    norm_num
  rw [conrey_corollary_one_modEq_four hsf19 (by norm_num) (by norm_num) hx_pos.le,
    hSq_half, conreySq_eq_sub_div, show ⌊((19 : ℕ) : ℝ) * x⌋₊ = k by simpa using hfl, hu, hw]
  calc (Real.sqrt 19 / (2 * Real.pi ^ 2 * x)) *
        (2 * Real.pi ^ 2 * x / Real.sqrt ↑(19 : ℕ) * (1 - (u - w / (↑(19 : ℕ) * x))))
      = ((1 - u) * ((19 : ℝ) * x) + w) / ((19 : ℝ) * x) := by
        norm_num; field_simp [hsqrt_pos.ne', Real.pi_ne_zero, hx_pos.ne']; ring
    _ = val := by rw [heq, mul_div_cancel_right₀ _ (by positivity)]

/-- Counterexamples refuting the stated values for `f_{19}(25/76)`, `f_{19}(29/190)`, and
`f_{19}(30/209)`, together with their exact normalized values `(√19 / (2π² x)) f_{19}(x)`. -/
theorem erratum_l528_f19 :
    conreyFq 19 (25 / 76) ≠ 19 / 25 ∧
      conreyFq 19 (29 / 190) ≠ 19 / 29 ∧
      conreyFq 19 (30 / 209) ≠ 19 / 30 ∧
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (25 / 76))) * conreyFq 19 (25 / 76) = 19 / 25 ∧
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (29 / 190))) * conreyFq 19 (29 / 190) = 19 / 29 ∧
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (30 / 209))) * conreyFq 19 (30 / 209) = 19 / 30 := by
  have h2uw : (∑ n ∈ Finset.Icc (1 : ℕ) 2, (jacobiSym n 19 : ℝ) = 0) ∧
      (∑ n ∈ Finset.Icc (1 : ℕ) 2, (n : ℝ) * (jacobiSym n 19 : ℝ) = -1) := by
    simp_rw [sum_Icc_eq_sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have h6uw : (∑ n ∈ Finset.Icc (1 : ℕ) 6, (jacobiSym n 19 : ℝ) = 2) ∧
      (∑ n ∈ Finset.Icc (1 : ℕ) 6, (n : ℝ) * (jacobiSym n 19 : ℝ) = 11) := by
    simp_rw [sum_Icc_eq_sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero]; norm_num
  have hnorm1 :
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (25 / 76))) * conreyFq 19 (25 / 76) = 19 / 25 :=
    conreyFq_19_norm (by norm_num) ((Nat.floor_eq_iff (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩) h6uw.1 h6uw.2 (by norm_num)
  have hnorm2 :
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (29 / 190))) * conreyFq 19 (29 / 190) = 19 / 29 :=
    conreyFq_19_norm (by norm_num) ((Nat.floor_eq_iff (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩) h2uw.1 h2uw.2 (by norm_num)
  have hnorm3 :
      (Real.sqrt 19 / (2 * Real.pi ^ 2 * (30 / 209))) * conreyFq 19 (30 / 209) = 19 / 30 :=
    conreyFq_19_norm (by norm_num) ((Nat.floor_eq_iff (by norm_num)).mpr
      ⟨by norm_num, by norm_num⟩) h2uw.1 h2uw.2 (by norm_num)
  have hsqrt_gt4 : 4 < Real.sqrt 19 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsqrt_lt5 : Real.sqrt 19 < 5 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  have hpi2_gt : (9.85 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_d2]
  have hpi2_lt : Real.pi ^ 2 < (9.93 : ℝ) := by nlinarith [Real.pi_lt_d2, Real.pi_pos]
  have hne {x val : ℝ} (hn : (Real.sqrt 19 / (2 * Real.pi ^ 2 * x)) * conreyFq 19 x = val)
      (hx : x ≠ 0) (hval : val ≠ 0) (hne_pi : Real.sqrt 19 ≠ 2 * Real.pi ^ 2 * x) :
      conreyFq 19 x ≠ val := fun heq ↦ by
    rw [heq] at hn; field_simp [Real.pi_ne_zero, hx, hval] at hn; exact hne_pi hn
  exact ⟨hne hnorm1 (by norm_num) (by norm_num) (by nlinarith),
    hne hnorm2 (by norm_num) (by norm_num) (by nlinarith),
    hne hnorm3 (by norm_num) (by norm_num) (by nlinarith), hnorm1, hnorm2, hnorm3⟩

/-- Zero dichotomy: if `x ≥ 0` and `f_q(x) = 0` (`q > 3` squarefree, `q ≡ 3 [MOD 4]`), then for
`y = q * x` either `∑_{n ≤ y} (n/q) = h(q)` and `∑_{n ≤ y} n (n/q) = 0`, or
`y = (∑_{n ≤ y} n (n/q)) / (∑_{n ≤ y} (n/q) - h(q))`. -/
theorem conrey_zero_dichotomy {q : ℕ} [NeZero q] (hq3 : 3 < q) (hqsf : Squarefree q)
    (hq4 : q % 4 = 3) {x : ℝ} (hx0 : 0 ≤ x) (hx : conreyFq q x = 0) :
    let y : ℝ := (q : ℝ) * x
    (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (jacobiSym n q : ℝ) =
        (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℤ) * jacobiSym n q = 0) ∨
      y = (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) * (jacobiSym n q : ℝ)) /
        (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (jacobiSym n q : ℝ) -
          (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℝ)) := by
  intro y
  rcases hx0.eq_or_lt with rfl | hx_pos
  · right; simp [y]
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hy_pos : 0 < y := mul_pos hq_pos hx_pos
    have hcor := conrey_corollary_one_modEq_four hqsf hq4 hq3 hx0
    rw [hx] at hcor
    have hSq_eq : conreySq q y = conreySq q ((q : ℝ) / 2) := by
      rcases mul_eq_zero.mp hcor.symm with h0 | h0
      · exact False.elim ((by positivity : 0 < 2 * Real.pi ^ 2 * x / Real.sqrt q).ne' h0)
      · dsimp [y]; linarith
    rw [← conrey_classNumber_eq_conreySq_half hqsf hq4 hq3, conreySq_eq_sub_div q y] at hSq_eq
    let h : ℝ := (NumberField.classNumber (QuadraticAlgebra ℚ ((-q : ℤ) : ℚ) 0) : ℝ)
    set B : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (jacobiSym n q : ℝ)
    set A : ℝ := ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (n : ℝ) * (jacobiSym n q : ℝ)
    have hmul_eq : (B - h) * y = A := by
      rw [show B - h = A / y by dsimp only [h]; linarith, div_mul_cancel₀ _ hy_pos.ne']
    by_cases hBh : B - h = 0
    · have hA0 : A = 0 := by rw [hBh, zero_mul] at hmul_eq; exact hmul_eq.symm
      left; exact ⟨by linarith, Int.cast_injective (α := ℝ) (by simpa [A] using hA0)⟩
    · right; exact eq_div_of_mul_eq hBh (by rw [mul_comm]; exact hmul_eq)

end Papers.arxiv_2404_19647

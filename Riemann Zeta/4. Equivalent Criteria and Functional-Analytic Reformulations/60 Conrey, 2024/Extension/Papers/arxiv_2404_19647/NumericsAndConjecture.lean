module

public import Papers.arxiv_2404_19647.Defs

import PaperLib.NumberTheory.ClassFieldHecke.BrauerSiegel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.Tactic.NormNum.LegendreSymbol
import Papers.arxiv_2404_19647.CharacterCriterion
import Papers.arxiv_2404_19647.CharacterFormula
import TauCeti.NumberTheory.LegendreSymbol.KroneckerSymbol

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
# Numerical Bounds for `q = 163`, Siegel's Range, and Conjecture 1 for `arXiv:2404.19647`

Formalization of the `q = 163` verification, Erratum #4 (non-constancy of `S_{163}(163 x)` on
`[a/163, (a+1)/163)`), Corollary 2 (`f(x) ≥ 0` on `[0.043, 0.25]`), Siegel's small-`x`
positivity range for `f_q(x)`, and the weighted-sum characterizations of `eqn:inequality` and
Conjecture 1 from Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"*
(`arXiv:2404.19647`, compiled lines 173–206, 220–222, and 340–358):

- `conreySq_163_half_eq_one`: `S_{163}(163 / 2) = 1`.
- `erratum_s163_not_const`: `S_{163}(1) = 0 ≠ 1 / 3 = S_{163}(3 / 2)`, refuting the claim on
  L179 that `S_{163}(163 x)` is constant on `[a / 163, (a + 1) / 163)`.
- `conreyFq_163_affine_on_Icc`, `conreyFq_163_ge_min_endpoints`: piecewise linearity of `f_{163}`
  on each closed interval `[a / 163, (a + 1) / 163]` and the endpoint-minimum lower bound.
- `conreyFq_163_nonneg_half`, `conreyFq_163_table`, `conreyFq_163_div_gt_one_div_twenty`:
  `f_{163}(x) ≥ 0` on `[0, 1 / 2]`, exact and rounded table values for `a = 1..10`, and
  `f_{163}(a / 163) > 1 / 20` for `7 ≤ a ≤ 41`.
- `conrey_corollary_two`: `f(x) ≥ 0` for all `x ∈ [0.043, 0.25]`.
- `conrey_siegel_small_x_pos`: unconditional small-`x` positivity `f_q(x) ≥ 0` for
  `0 ≤ x ≤ C q^(-(1/2 + ε))` via Siegel's lower bound on `L(1, χ_q)`.
- `eqn_inequality_iff_modEq_four`, `eqn_inequality_iff`, `conreyConj1_iff_conreySq`:
  equivalences between `f_q ≥ 0` and upper bounds on `S_q(N)`.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L173–201: `conreySq_163_half_eq_one`, `erratum_s163_not_const`, `conreyFq_163_affine_on_Icc`,
  `conreyFq_163_ge_min_endpoints`, `conreyFq_163_nonneg_half`, `conreyFq_163_table`,
  `conreyFq_163_div_gt_one_div_twenty`.
- L202–206: `conrey_corollary_two`.
- L340–346: `conrey_siegel_small_x_pos`.
- L220–222, L355–356: `eqn_inequality_iff_modEq_four`, `eqn_inequality_iff`,
  `conreyConj1_iff_conreySq`.

## Formalization notes

- L179 (`erratum_s163_not_const`): the paper writes that `S_{163}(163 x)` is constant for
  `x ∈ [a / 163, (a + 1) / 163)`. At `a = 1`, `S_{163}(1) = 0` while `S_{163}(3 / 2) = 1 / 3`.
  The downstream inequality `f_{163}(x) ≥ min (f_{163}(a / 163)) (f_{163}((a + 1) / 163))`
  remains true because `f_{163}(x)` itself is affine on `[a / 163, (a + 1) / 163]`.
-/

public section

namespace Papers.arxiv_2404_19647

open Real Set

/-! ### 1. Fast modular character evaluation for `q = 163` and `S_{163}(163 / 2) = 1` -/

private lemma prime_163 : Nat.Prime 163 := by norm_num

private lemma squarefree_163 : Squarefree 163 := prime_163.squarefree

private lemma zmod163_one_ne_neg_one : (1 : ZMod 163) ≠ (-1 : ZMod 163) := by decide

private def pow81Mod163 (b : ℕ) : ℕ :=
  let x1 := b % 163
  let x2 := (x1 * x1) % 163
  let x4 := (x2 * x2) % 163
  let x8 := (x4 * x4) % 163
  let x16 := (x8 * x8) % 163
  let x32 := (x16 * x16) % 163
  let x64 := (x32 * x32) % 163
  (((x1 * x16) % 163) * x64) % 163

private lemma pow81Mod163_zmod (b : ℕ) :
    (pow81Mod163 b : ZMod 163) = (b : ZMod 163) ^ 81 := by
  dsimp only [pow81Mod163]
  simp only [ZMod.natCast_mod, Nat.cast_mul]
  ring

private lemma pow81Mod163_lt (b : ℕ) : pow81Mod163 b < 163 :=
  Nat.mod_lt _ (by omega)

private def chi163Fast (n : ℕ) : ℤ :=
  if n % 163 = 0 then 0 else if pow81Mod163 n = 1 then 1 else -1

private lemma jacobiSym_163_eq_chi163Fast (n : ℕ) :
    jacobiSym (n : ℤ) 163 = chi163Fast n := by
  have : Fact (Nat.Prime 163) := ⟨prime_163⟩
  dsimp only [chi163Fast]
  by_cases h0 : n % 163 = 0
  · simp only [h0, ↓reduceIte]
    have hdvd : (163 : ℤ) ∣ (n : ℤ) := Int.dvd_of_emod_eq_zero (by exact_mod_cast h0)
    rw [← jacobiSym.legendreSym.to_jacobiSym 163 n, legendreSym.eq_zero_iff 163 n]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd n 163).mpr hdvd
  · simp only [h0, ↓reduceIte]
    have hndvd : ¬ (163 : ℤ) ∣ (n : ℤ) := fun hd ↦ h0 (by
      have := Int.emod_eq_zero_of_dvd hd
      exact_mod_cast this)
    have heq := legendreSym.eq_pow 163 (n : ℤ)
    rw [show (163 : ℕ) / 2 = 81 by decide] at heq
    have hpow : (pow81Mod163 n : ZMod 163) = ((n : ℤ) : ZMod 163) ^ 81 := by
      simpa using pow81Mod163_zmod n
    have hnz : jacobiSym (n : ℤ) 163 ≠ 0 := by
      rw [← jacobiSym.legendreSym.to_jacobiSym 163 n]
      intro hz
      exact hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd n 163).mp
        ((legendreSym.eq_zero_iff 163 n).mp hz))
    rcases jacobiSym.trichotomy (n : ℤ) 163 with h0' | h1 | hm1
    · exact (hnz h0').elim
    · have hl1 : legendreSym 163 (n : ℤ) = 1 := by
        rwa [jacobiSym.legendreSym.to_jacobiSym]
      rw [hl1, Int.cast_one] at heq
      have hpow1 : (pow81Mod163 n : ZMod 163) = (1 : ZMod 163) := hpow.trans heq.symm
      have hv := congrArg ZMod.val hpow1
      rw [ZMod.val_natCast_of_lt (pow81Mod163_lt n), ZMod.val_one] at hv
      simp only [hv, ↓reduceIte, h1]
    · have hlm1 : legendreSym 163 (n : ℤ) = -1 := by
        rwa [jacobiSym.legendreSym.to_jacobiSym]
      rw [hlm1, Int.cast_neg, Int.cast_one] at heq
      have hpowm1 : (pow81Mod163 n : ZMod 163) = (-1 : ZMod 163) := hpow.trans heq.symm
      have hne1 : pow81Mod163 n ≠ 1 := fun hval ↦ by
        rw [hval, Nat.cast_one] at hpowm1
        exact zmod163_one_ne_neg_one hpowm1
      simp only [hne1, ↓reduceIte, hm1]

private def chi163Vals : List ℤ :=
  [0, 1, -1, -1, 1, -1, 1, -1, -1, 1, 1, -1, -1, -1, 1, 1, 1,
   -1, -1, -1, -1, 1, 1, -1, 1, 1, 1, -1, -1, -1, -1, -1, -1, 1,
   1, 1, 1, -1, 1, 1, 1, 1, -1, 1, -1, -1, 1, 1, -1, 1, -1,
   1, -1, 1, 1, 1, 1, 1, 1, -1, 1, 1, 1, -1, 1, 1, -1, -1,
   -1, 1, -1, 1, -1, -1, 1, -1, -1, 1, -1, -1, -1, 1]

private lemma chi163Vals_0_16 :
    ∀ n ∈ Finset.Icc (0 : ℕ) 16, chi163Fast n = chi163Vals.getD n 0 := by decide
private lemma chi163Vals_17_33 :
    ∀ n ∈ Finset.Icc (17 : ℕ) 33, chi163Fast n = chi163Vals.getD n 0 := by decide
private lemma chi163Vals_34_50 :
    ∀ n ∈ Finset.Icc (34 : ℕ) 50, chi163Fast n = chi163Vals.getD n 0 := by decide
private lemma chi163Vals_51_67 :
    ∀ n ∈ Finset.Icc (51 : ℕ) 67, chi163Fast n = chi163Vals.getD n 0 := by decide
private lemma chi163Vals_68_81 :
    ∀ n ∈ Finset.Icc (68 : ℕ) 81, chi163Fast n = chi163Vals.getD n 0 := by decide

private lemma jacobiSym_163_eq_chi163Vals {n : ℕ} (hn : n ≤ 81) :
    jacobiSym (n : ℤ) 163 = chi163Vals.getD n 0 := by
  rw [jacobiSym_163_eq_chi163Fast]
  by_cases h1 : n ≤ 16
  · exact chi163Vals_0_16 n (Finset.mem_Icc.mpr ⟨by omega, h1⟩)
  · by_cases h2 : n ≤ 33
    · exact chi163Vals_17_33 n (Finset.mem_Icc.mpr ⟨by omega, h2⟩)
    · by_cases h3 : n ≤ 50
      · exact chi163Vals_34_50 n (Finset.mem_Icc.mpr ⟨by omega, h3⟩)
      · by_cases h4 : n ≤ 67
        · exact chi163Vals_51_67 n (Finset.mem_Icc.mpr ⟨by omega, h4⟩)
        · exact chi163Vals_68_81 n (Finset.mem_Icc.mpr ⟨by omega, hn⟩)

private def sum163Half : ℤ :=
  ∑ n ∈ Finset.Icc (1 : ℕ) 81, (163 - 2 * (n : ℤ)) * jacobiSym (n : ℤ) 163

private def sum163HalfChunk (a b : ℕ) : ℤ :=
  ∑ n ∈ Finset.Icc a b, (163 - 2 * (n : ℤ)) * chi163Vals.getD n 0

private lemma sum163HalfChunk_1_27 : sum163HalfChunk 1 27 = -179 := by decide
private lemma sum163HalfChunk_28_54 : sum163HalfChunk 28 54 = 147 := by decide
private lemma sum163HalfChunk_55_81 : sum163HalfChunk 55 81 = 195 := by decide

private lemma sum163Half_eq : sum163Half = 163 := by
  have heq : sum163Half =
      ∑ n ∈ Finset.Icc (1 : ℕ) 81, (163 - 2 * (n : ℤ)) * chi163Vals.getD n 0 :=
    Finset.sum_congr rfl fun n hn ↦ by
      rw [jacobiSym_163_eq_chi163Vals (Finset.mem_Icc.mp hn).2]
  have h12 : Finset.Icc (1 : ℕ) 81 = Finset.Icc 1 54 ∪ Finset.Icc 55 81 := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd12 : Disjoint (Finset.Icc (1 : ℕ) 54) (Finset.Icc 55 81) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  have h11 : Finset.Icc (1 : ℕ) 54 = Finset.Icc 1 27 ∪ Finset.Icc 28 54 := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hd11 : Disjoint (Finset.Icc (1 : ℕ) 27) (Finset.Icc 28 54) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦ by rw [Finset.mem_Icc] at h1 h2; omega
  rw [heq, h12, Finset.sum_union hd12, h11, Finset.sum_union hd11]
  change sum163HalfChunk 1 27 + sum163HalfChunk 28 54 + sum163HalfChunk 55 81 = 163
  rw [sum163HalfChunk_1_27, sum163HalfChunk_28_54, sum163HalfChunk_55_81]
  norm_num

/-- Exact evaluation `S_{163}(163 / 2) = 1`. -/
theorem conreySq_163_half_eq_one : conreySq 163 ((163 : ℝ) / 2) = 1 := by
  have hfl : ⌊(163 : ℝ) / 2⌋₊ = 81 :=
    Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
  rw [conreySq_apply, hfl]
  have hcast :
      ∑ n ∈ Finset.Icc (1 : ℕ) 81, (jacobiSym (n : ℤ) 163 : ℝ) * (1 - (n : ℝ) / ((163 : ℝ) / 2)) =
        (sum163Half : ℝ) / 163 := by
    rw [sum163Half, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring
  rw [hcast, sum163Half_eq]
  norm_num

/-! ### 2. Erratum on `S_{163}(163 x)` and piecewise affinity of `f_{163}` -/

/-- Counterexample showing `S_{163}(163 x)` is not constant on `[1 / 163, 2 / 163)`:
`S_{163}(1) = 0 ≠ 1 / 3 = S_{163}(3 / 2)`. -/
theorem erratum_s163_not_const :
    conreySq 163 ((163 : ℝ) * (1 / 163)) ≠ conreySq 163 ((163 : ℝ) * (3 / 326)) := by
  have h1 : conreySq 163 ((163 : ℝ) * (1 / 163)) = 0 := by
    rw [show (163 : ℝ) * (1 / 163) = 1 by norm_num, conreySq_apply,
      show ⌊(1 : ℝ)⌋₊ = 1 by norm_num, show Finset.Icc (1 : ℕ) 1 = {1} by decide]
    simp
  have h2 : conreySq 163 ((163 : ℝ) * (3 / 326)) = 1 / 3 := by
    have hfl : ⌊(3 / 2 : ℝ)⌋₊ = 1 :=
      Nat.floor_eq_iff (by norm_num) |>.mpr ⟨by norm_num, by norm_num⟩
    rw [show (163 : ℝ) * (3 / 326) = 3 / 2 by norm_num, conreySq_apply, hfl,
      show Finset.Icc (1 : ℕ) 1 = {1} by decide]
    simp only [Finset.sum_singleton, Nat.cast_one, jacobiSym.one_left]
    norm_num
  rw [h1, h2]
  norm_num

private lemma conreySq_163_mul_eq {a : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163)) (hx0 : 0 < x) :
    conreySq 163 ((163 : ℝ) * x) =
      ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ) -
        (∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ)) /
          ((163 : ℝ) * x) := by
  have h163x_pos : 0 < (163 : ℝ) * x := by positivity
  have ha_le : (a : ℝ) ≤ 163 * x := by linarith [hx.1]
  have hx_le : 163 * x ≤ ((a + 1 : ℕ) : ℝ) := by linarith [hx.2]
  have hsum_eq :
      ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ) * (1 - (n : ℝ) / (163 * x)) =
        ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ) -
          (∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ)) /
            ((163 : ℝ) * x) := by
    calc ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ) * (1 - (n : ℝ) / (163 * x))
        = ∑ n ∈ Finset.Icc (1 : ℕ) a,
            ((jacobiSym (n : ℤ) 163 : ℝ) -
              (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ) / (163 * x)) :=
          Finset.sum_congr rfl fun n _ ↦ by ring
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_div]
  rcases lt_or_eq_of_le hx_le with hlt | heq
  · have hfl : ⌊(163 : ℝ) * x⌋₊ = a :=
      Nat.floor_eq_iff (by positivity) |>.mpr ⟨ha_le, by simpa using hlt⟩
    rw [conreySq_apply, hfl, hsum_eq]
  · have hfl : ⌊(163 : ℝ) * x⌋₊ = a + 1 := by rw [heq, Nat.floor_natCast]
    rw [conreySq_apply, hfl, Finset.sum_Icc_succ_top (by omega : 1 ≤ a + 1), heq,
      div_self (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0), sub_self, mul_zero, add_zero, ← heq,
      hsum_eq]

/-- On every closed subinterval `[a / 163, (a + 1) / 163]`, `f_{163}` is affine in `x`. -/
theorem conreyFq_163_affine_on_Icc {a : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163)) :
    conreyFq 163 x =
      (2 * Real.pi ^ 2 / Real.sqrt 163) *
        ((1 - ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ)) * x +
          (∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ)) / 163) := by
  have hx0 : 0 ≤ x := (div_nonneg (Nat.cast_nonneg a) (by norm_num)).trans hx.1
  rcases hx0.eq_or_lt with rfl | hx_pos
  · have ha0 : a = 0 :=
      Nat.eq_zero_of_le_zero (by exact_mod_cast (by linarith [hx.1] : (a : ℝ) ≤ 0))
    subst ha0; simp
  · rw [conrey_corollary_one squarefree_163 (by decide) (by omega) hx0]
    simp only [Nat.cast_ofNat]
    rw [conreySq_163_half_eq_one, conreySq_163_mul_eq hx hx_pos]
    field_simp [hx_pos.ne']
    ring

/-- On `[a / 163, (a + 1) / 163]`, `f_{163}(x)` is at least the minimum of its endpoint
values. -/
theorem conreyFq_163_ge_min_endpoints {a : ℕ} {x : ℝ}
    (hx : x ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163)) :
    min (conreyFq 163 ((a : ℝ) / 163)) (conreyFq 163 (((a + 1 : ℕ) : ℝ) / 163)) ≤
      conreyFq 163 x := by
  have hux : (a : ℝ) / 163 ≤ x := hx.1
  have hxv : x ≤ ((a : ℝ) + 1) / 163 := by simpa [Nat.cast_succ] using hx.2
  set u : ℝ := (a : ℝ) / 163
  set v : ℝ := ((a + 1 : ℕ) : ℝ) / 163
  have huv : u ≤ v := by dsimp [u, v]; push_cast; linarith
  rw [conreyFq_163_affine_on_Icc hx, conreyFq_163_affine_on_Icc ⟨le_rfl, huv⟩,
    conreyFq_163_affine_on_Icc ⟨huv, le_rfl⟩]
  set c : ℝ := 2 * Real.pi ^ 2 / Real.sqrt 163
  set m : ℝ := 1 - ∑ n ∈ Finset.Icc (1 : ℕ) a, (jacobiSym (n : ℤ) 163 : ℝ)
  set b : ℝ := (∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ)) / 163
  set t : ℝ := 163 * x - (a : ℝ)
  have ht0 : 0 ≤ t := by dsimp [t]; dsimp [u] at hux; linarith
  have ht1 : t ≤ 1 := by dsimp [t]; linarith
  have hconv : (1 - t) * u + t * v = x := by dsimp [t, u, v]; push_cast; ring
  have haff : c * (m * x + b) = (1 - t) * (c * (m * u + b)) + t * (c * (m * v + b)) := by
    calc c * (m * x + b) = c * (m * ((1 - t) * u + t * v) + b) := by rw [hconv]
      _ = (1 - t) * (c * (m * u + b)) + t * (c * (m * v + b)) := by ring
  rw [haff]
  have h1t : 0 ≤ 1 - t := by linarith
  nlinarith [min_le_left (c * (m * u + b)) (c * (m * v + b)),
    min_le_right (c * (m * u + b)) (c * (m * v + b))]

/-! ### 3. Nonnegativity of `f_{163}` on `[0, 1 / 2]`, table, and Corollary 2 -/

private def num163 (a : ℕ) : ℤ :=
  (a : ℤ) * (1 - ∑ n ∈ Finset.Icc (1 : ℕ) a, jacobiSym (n : ℤ) 163) +
    ∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℤ) * jacobiSym (n : ℤ) 163

private def num163Fast (a : ℕ) : ℤ :=
  (a : ℤ) * (1 - ∑ n ∈ Finset.Icc (1 : ℕ) a, chi163Vals.getD n 0) +
    ∑ n ∈ Finset.Icc (1 : ℕ) a, (n : ℤ) * chi163Vals.getD n 0

private lemma num163_eq_num163Fast {a : ℕ} (ha : a ≤ 81) :
    num163 a = num163Fast a := by
  dsimp only [num163, num163Fast]
  congr 1
  · congr 1; congr 1
    exact Finset.sum_congr rfl fun n hn ↦
      jacobiSym_163_eq_chi163Vals ((Finset.mem_Icc.mp hn).2.trans ha)
  · exact Finset.sum_congr rfl fun n hn ↦ by
      rw [jacobiSym_163_eq_chi163Vals ((Finset.mem_Icc.mp hn).2.trans ha)]

private def scanNum163 : ℕ → ℤ → ℤ → List ℤ → List ℤ
  | _, _, _, [] => []
  | n, a, b, c :: cs =>
    let a' := a + c
    let b' := b + (n : ℤ) * c
    ((n : ℤ) * (1 - a') + b') :: scanNum163 (n + 1) a' b' cs

private def num163All : List ℤ :=
  0 :: scanNum163 1 0 0 (chi163Vals.drop 1)

private lemma scanNum163_eq_map (cs : List ℤ) :
    ∀ (n : ℕ), 1 ≤ n → cs = chi163Vals.drop n →
      scanNum163 n
        (∑ i ∈ Finset.Icc (1 : ℕ) (n - 1), chi163Vals.getD i 0)
        (∑ i ∈ Finset.Icc (1 : ℕ) (n - 1), (i : ℤ) * chi163Vals.getD i 0) cs =
      (List.range cs.length).map (fun j ↦ num163Fast (n + j)) := by
  induction cs with
  | nil => intro _ _ _; simp [scanNum163]
  | cons c cs' ih =>
    intro n hn hdrop
    have hn_lt : n < chi163Vals.length := by
      by_contra hge
      push Not at hge
      rw [List.drop_eq_nil_of_le hge] at hdrop
      cases hdrop
    rw [List.drop_eq_getElem_cons hn_lt] at hdrop
    injection hdrop with hc hcs'
    have hc_getD : c = chi163Vals.getD n 0 := by
      rw [hc, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn_lt]; rfl
    have hn_sub : n - 1 + 1 = n := by omega
    have hA : ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1), chi163Vals.getD i 0 + c =
        ∑ i ∈ Finset.Icc (1 : ℕ) n, chi163Vals.getD i 0 := by
      rw [hc_getD]
      conv_rhs => rw [← hn_sub]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hn_sub]
    have hB : ∑ i ∈ Finset.Icc (1 : ℕ) (n - 1), (i : ℤ) * chi163Vals.getD i 0 + (n : ℤ) * c =
        ∑ i ∈ Finset.Icc (1 : ℕ) n, (i : ℤ) * chi163Vals.getD i 0 := by
      rw [hc_getD]
      conv_rhs => rw [← hn_sub]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n - 1 + 1), hn_sub]
    have ih' := ih (n + 1) (by omega) hcs'
    rw [show n + 1 - 1 = n by omega] at ih'
    dsimp only [scanNum163]
    rw [hA, hB, ih']
    change num163Fast n :: (List.range cs'.length).map (fun j ↦ num163Fast (n + 1 + j)) =
      (List.range (cs'.length + 1)).map (fun j ↦ num163Fast (n + j))
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (num163Fast n :: ·) (List.map_congr_left fun j _ ↦ ?_)
    dsimp only [Function.comp_def]
    rw [show n + 1 + j = n + (j + 1) by omega]

private lemma num163All_getElem? {a : ℕ} (ha : a ≤ 81) :
    num163All[a]? = some (num163Fast a) := by
  have h1 := scanNum163_eq_map (chi163Vals.drop 1) 1 le_rfl rfl
  simp only [Nat.sub_self, Finset.Icc_eq_empty_of_lt (by omega : 1 > 0), Finset.sum_empty] at h1
  rw [show (chi163Vals.drop 1).length = 81 by decide] at h1
  rcases a with _ | k
  · simp [num163All, show (0 : ℤ) = num163Fast 0 by decide]
  · rw [num163All, List.getElem?_cons_succ, h1, List.getElem?_map,
      List.getElem?_range (by omega : k < 81), Option.map_some, add_comm 1 k]

private lemma num163All_nonneg :
    num163All.all (fun v ↦ decide (0 ≤ v)) = true := by decide

private lemma num163All_ge_eight :
    ((num163All.drop 7).take 35).all (fun v ↦ decide (8 ≤ v)) = true := by decide

private lemma num163Fast_table :
    [num163Fast 1, num163Fast 2, num163Fast 3, num163Fast 4, num163Fast 5,
     num163Fast 6, num163Fast 7, num163Fast 8, num163Fast 9, num163Fast 10] =
      [1, 1, 2, 4, 5, 7, 8, 10, 13, 15] := by decide

private lemma num163_nonneg_of_le_81 {a : ℕ} (ha : a ≤ 81) : 0 ≤ num163 a := by
  rw [num163_eq_num163Fast ha]
  have hall := List.all_eq_true.mp num163All_nonneg
  simpa using hall (num163Fast a) (List.mem_of_getElem? (num163All_getElem? ha))

private lemma num163_ge_eight_on_Icc {a : ℕ} (ha : a ∈ Finset.Icc (7 : ℕ) 41) :
    8 ≤ num163 a := by
  rw [Finset.mem_Icc] at ha
  rw [num163_eq_num163Fast (by omega)]
  have hall := List.all_eq_true.mp num163All_ge_eight
  have hget : ((num163All.drop 7).take 35)[a - 7]? = some (num163Fast a) := by
    rw [List.getElem?_take, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : a - 7 < 35) h,
      List.getElem?_drop, show 7 + (a - 7) = a by omega, num163All_getElem? (by omega)]
  simpa using hall (num163Fast a) (List.mem_of_getElem? hget)

private lemma conreyFq_163_div_eq (a : ℕ) :
    conreyFq 163 ((a : ℝ) / 163) =
      (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * (num163 a : ℝ) := by
  have hx : ((a : ℝ) / 163) ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163) :=
    ⟨le_rfl, by push_cast; linarith⟩
  rw [conreyFq_163_affine_on_Icc hx, num163]
  push_cast; ring

private lemma conreyFq_163_const_bounds :
    (0.009482 : ℝ) < 2 * Real.pi ^ 2 / (163 * Real.sqrt 163) ∧
      2 * Real.pi ^ 2 / (163 * Real.sqrt 163) < 0.009491 := by
  have hs_lo : (12.76 : ℝ) < Real.sqrt 163 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs_hi : Real.sqrt 163 < 12.77 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  constructor
  · have hstep : 2 * (3.1415 : ℝ) ^ 2 / (163 * 12.77) <
        2 * Real.pi ^ 2 / (163 * Real.sqrt 163) :=
      calc 2 * (3.1415 : ℝ) ^ 2 / (163 * 12.77)
          < 2 * Real.pi ^ 2 / (163 * 12.77) := by gcongr
        _ < 2 * Real.pi ^ 2 / (163 * Real.sqrt 163) := by gcongr
    linarith [show (0.009482 : ℝ) < 2 * (3.1415 : ℝ) ^ 2 / (163 * 12.77) by norm_num]
  · have hstep : 2 * Real.pi ^ 2 / (163 * Real.sqrt 163) <
        2 * (3.1416 : ℝ) ^ 2 / (163 * 12.76) :=
      calc 2 * Real.pi ^ 2 / (163 * Real.sqrt 163)
          < 2 * (3.1416 : ℝ) ^ 2 / (163 * Real.sqrt 163) := by gcongr
        _ < 2 * (3.1416 : ℝ) ^ 2 / (163 * 12.76) := by gcongr
    linarith [show 2 * (3.1416 : ℝ) ^ 2 / (163 * 12.76) < (0.009491 : ℝ) by norm_num]

/-- Nonnegativity of `f_{163}(x)` on `[0, 1 / 2]`. -/
theorem conreyFq_163_nonneg_half : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ conreyFq 163 x := by
  intro x hx
  have hdiv_nonneg : ∀ a : ℕ, a ≤ 81 → 0 ≤ conreyFq 163 ((a : ℝ) / 163) := fun a ha ↦ by
    rw [conreyFq_163_div_eq]
    exact mul_nonneg (by positivity) (by exact_mod_cast num163_nonneg_of_le_81 ha)
  by_cases hlt : x < 81 / 163
  · set a : ℕ := ⌊163 * x⌋₊
    have hx_nonneg : 0 ≤ 163 * x := by linarith [hx.1]
    have ha_lt : a < 81 := (Nat.floor_lt hx_nonneg).mpr (by norm_num; linarith)
    have hx_mem : x ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163) :=
      ⟨by have := Nat.floor_le hx_nonneg; linarith,
       by have := Nat.lt_floor_add_one (163 * x); push_cast; linarith⟩
    exact (le_min (hdiv_nonneg a (by omega)) (hdiv_nonneg (a + 1) (by omega))).trans
      (conreyFq_163_ge_min_endpoints hx_mem)
  · push Not at hlt
    have hx_mem : x ∈ Set.Icc ((81 : ℝ) / 163) (((81 + 1 : ℕ) : ℝ) / 163) :=
      ⟨hlt, by have := hx.2; push_cast; linarith⟩
    have hhalf_mem : ((1 : ℝ) / 2) ∈ Set.Icc ((81 : ℝ) / 163) (((81 + 1 : ℕ) : ℝ) / 163) :=
      ⟨by norm_num, by push_cast; norm_num⟩
    have h81_mem : ((81 : ℝ) / 163) ∈ Set.Icc ((81 : ℝ) / 163) (((81 + 1 : ℕ) : ℝ) / 163) :=
      ⟨le_rfl, by push_cast; norm_num⟩
    set c : ℝ := 2 * Real.pi ^ 2 / Real.sqrt 163
    set m : ℝ := 1 - ∑ n ∈ Finset.Icc (1 : ℕ) 81, (jacobiSym (n : ℤ) 163 : ℝ)
    set b : ℝ := (∑ n ∈ Finset.Icc (1 : ℕ) 81, (n : ℝ) * (jacobiSym (n : ℤ) 163 : ℝ)) / 163
    set t : ℝ := (x - 81 / 163) / (1 / 2 - 81 / 163)
    have hden_pos : (0 : ℝ) < 1 / 2 - 81 / 163 := by norm_num
    have ht1 : t ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hx.2])
    have hconv : (1 - t) * (81 / 163) + t * (1 / 2) = x := by
      dsimp [t]; field_simp [hden_pos.ne']; ring
    have haff : conreyFq 163 x =
        (1 - t) * conreyFq 163 (81 / 163) + t * conreyFq 163 (1 / 2) := by
      have hx_eq : conreyFq 163 x = c * (m * x + b) := by
        simpa [c, m, b] using conreyFq_163_affine_on_Icc hx_mem
      have h81_eq : conreyFq 163 (81 / 163) = c * (m * (81 / 163) + b) := by
        simpa [c, m, b] using conreyFq_163_affine_on_Icc h81_mem
      have hh_eq : conreyFq 163 (1 / 2) = c * (m * (1 / 2) + b) := by
        simpa [c, m, b] using conreyFq_163_affine_on_Icc hhalf_mem
      rw [hx_eq, h81_eq, hh_eq, ← hconv]; ring
    rw [haff, conreyFq_half 163, mul_zero, add_zero]
    exact mul_nonneg (by linarith) (by simpa using hdiv_nonneg 81 le_rfl)

/-- Exact values and rounded decimal intervals for `f_{163}(a / 163)` (`1 ≤ a ≤ 10`). -/
theorem conreyFq_163_table :
    (conreyFq 163 ((1 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 1 ∧
      |conreyFq 163 ((1 : ℝ) / 163) - 0.0095| < 0.00005) ∧
    (conreyFq 163 ((2 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 1 ∧
      |conreyFq 163 ((2 : ℝ) / 163) - 0.0095| < 0.00005) ∧
    (conreyFq 163 ((3 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 2 ∧
      |conreyFq 163 ((3 : ℝ) / 163) - 0.019| < 0.0005) ∧
    (conreyFq 163 ((4 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 4 ∧
      |conreyFq 163 ((4 : ℝ) / 163) - 0.038| < 0.0005) ∧
    (conreyFq 163 ((5 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 5 ∧
      |conreyFq 163 ((5 : ℝ) / 163) - 0.047| < 0.0005) ∧
    (conreyFq 163 ((6 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 7 ∧
      |conreyFq 163 ((6 : ℝ) / 163) - 0.066| < 0.0005) ∧
    (conreyFq 163 ((7 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 8 ∧
      |conreyFq 163 ((7 : ℝ) / 163) - 0.076| < 0.0005) ∧
    (conreyFq 163 ((8 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 10 ∧
      |conreyFq 163 ((8 : ℝ) / 163) - 0.095| < 0.0005) ∧
    (conreyFq 163 ((9 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 13 ∧
      |conreyFq 163 ((9 : ℝ) / 163) - 0.12| < 0.005) ∧
    (conreyFq 163 ((10 : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 15 ∧
      |conreyFq 163 ((10 : ℝ) / 163) - 0.14| < 0.005) := by
  have htbl := num163Fast_table
  simp only [List.cons.injEq, and_true] at htbl
  rcases htbl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  have hdiv : ∀ (a : ℕ), a ≤ 10 → ∀ z : ℤ, num163Fast a = z →
      conreyFq 163 ((a : ℝ) / 163) = (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * (z : ℝ) :=
    fun a ha z hz ↦ by rw [conreyFq_163_div_eq, num163_eq_num163Fast (by omega), hz]
  obtain ⟨hk_lo, hk_hi⟩ := conreyFq_163_const_bounds
  have hn1 : conreyFq 163 ((1 : ℝ) / 163) =
      (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 1 := by
    simpa only [Nat.cast_one, Int.cast_one] using hdiv 1 (by omega) 1 h1
  have hn2 : conreyFq 163 ((2 : ℝ) / 163) =
      (2 * Real.pi ^ 2 / (163 * Real.sqrt 163)) * 1 := by
    simpa only [Nat.cast_ofNat, Int.cast_one] using hdiv 2 (by omega) 1 h2
  have hn3 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 3 (by omega) 2 h3
  have hn4 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 4 (by omega) 4 h4
  have hn5 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 5 (by omega) 5 h5
  have hn6 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 6 (by omega) 7 h6
  have hn7 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 7 (by omega) 8 h7
  have hn8 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 8 (by omega) 10 h8
  have hn9 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 9 (by omega) 13 h9
  have hn10 := by simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hdiv 10 (by omega) 15 h10
  refine ⟨⟨hn1, ?_⟩, ⟨hn2, ?_⟩, ⟨hn3, ?_⟩, ⟨hn4, ?_⟩, ⟨hn5, ?_⟩,
      ⟨hn6, ?_⟩, ⟨hn7, ?_⟩, ⟨hn8, ?_⟩, ⟨hn9, ?_⟩, ⟨hn10, ?_⟩⟩ <;>
    rw [abs_lt] <;> constructor <;> linarith

/-- Uniform lower bound `1 / 20 < f_{163}(a / 163)` for `7 ≤ a ≤ 41`. -/
theorem conreyFq_163_div_gt_one_div_twenty :
    ∀ a ∈ Finset.Icc (7 : ℕ) 41, (1 : ℝ) / 20 < conreyFq 163 ((a : ℝ) / 163) := by
  intro a ha
  rw [conreyFq_163_div_eq]
  have hnum : (8 : ℝ) ≤ (num163 a : ℝ) := by exact_mod_cast num163_ge_eight_on_Icc ha
  have hk_lo := conreyFq_163_const_bounds.1
  nlinarith

/-- Unconditional positivity `f(x) ≥ 0` on the interval `[0.043, 0.25]`. -/
theorem conrey_corollary_two : ∀ x ∈ Set.Icc (0.043 : ℝ) (0.25 : ℝ), 0 ≤ conreyF x := by
  intro x hx
  rcases hx with ⟨hx1, hx2⟩
  norm_num at hx1 hx2
  set a : ℕ := ⌊163 * x⌋₊
  have ha7 : 7 ≤ a := Nat.le_floor (by norm_num; linarith)
  have ha_lt : a < 41 := (Nat.floor_lt (by linarith)).mpr (by norm_num; linarith)
  have ha_mem : a ∈ Finset.Icc (7 : ℕ) 41 := Finset.mem_Icc.mpr ⟨ha7, by omega⟩
  have ha1_mem : a + 1 ∈ Finset.Icc (7 : ℕ) 41 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hx_mem : x ∈ Set.Icc ((a : ℝ) / 163) (((a + 1 : ℕ) : ℝ) / 163) :=
    ⟨by have := Nat.floor_le (by linarith : 0 ≤ 163 * x); linarith,
     by have := Nat.lt_floor_add_one (163 * x); push_cast; linarith⟩
  have hmin : (1 : ℝ) / 20 <
      min (conreyFq 163 ((a : ℝ) / 163)) (conreyFq 163 (((a + 1 : ℕ) : ℝ) / 163)) :=
    lt_min (conreyFq_163_div_gt_one_div_twenty a ha_mem)
      (by simpa [Nat.cast_succ] using conreyFq_163_div_gt_one_div_twenty (a + 1) ha1_mem)
  have hfq : (1 : ℝ) / 20 < conreyFq 163 x := hmin.trans_le (conreyFq_163_ge_min_endpoints hx_mem)
  have hdiff := abs_conreyF_sub_conreyFq_lt (q := 163) (N := 40) (by norm_num)
    jacobiSym_163_eq_liouville_on_Icc x
  rw [abs_lt] at hdiff
  linarith

/-! ### 4. Siegel's small-`x` positivity range (`L340–346`) -/

private lemma abs_conreySq_le (q : ℕ) {y : ℝ} (hy : 0 ≤ y) : |conreySq q y| ≤ y := by
  by_cases hy1 : y < 1
  · rw [conreySq_eq_zero_of_lt_one hy1, abs_zero]; exact hy
  · push Not at hy1
    have hy_pos : 0 < y := zero_lt_one.trans_le hy1
    rw [conreySq_apply]
    calc |∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, (jacobiSym (n : ℤ) q : ℝ) * (1 - (n : ℝ) / y)|
        ≤ ∑ n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊,
            |(jacobiSym (n : ℤ) q : ℝ) * (1 - (n : ℝ) / y)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Icc (1 : ℕ) ⌊y⌋₊, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hn_le_y : (n : ℝ) ≤ y :=
            (by exact_mod_cast hn.2 : (n : ℝ) ≤ (⌊y⌋₊ : ℝ)).trans (Nat.floor_le hy)
          have hdiv_nonneg : 0 ≤ (n : ℝ) / y := div_nonneg (Nat.cast_nonneg n) hy_pos.le
          have hdiv_le : (n : ℝ) / y ≤ 1 := (div_le_one hy_pos).mpr hn_le_y
          have hjac : |(jacobiSym (n : ℤ) q : ℝ)| ≤ 1 := by
            rcases jacobiSym.trichotomy (n : ℤ) q with h | h | h <;> simp [h]
          rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hdiv_le)]
          nlinarith [abs_nonneg (jacobiSym (n : ℤ) q : ℝ), sub_nonneg.mpr hdiv_le]
      _ = (⌊y⌋₊ : ℝ) := by simp
      _ ≤ y := Nat.floor_le hy

/-- Unconditional small-`x` positivity for `f_q`: for every `ε > 0`, there exists `C > 0`
such that `f_q(x) ≥ 0` for all squarefree `q > 3` with `q ≡ 3 [MOD 4]` and all
`0 ≤ x ≤ C q^(-(1 / 2 + ε))`. -/
theorem conrey_siegel_small_x_pos :
    ∀ {ε : ℝ}, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (q : ℕ), 3 < q → Squarefree q → q % 4 = 3 →
        ∀ x ∈ Set.Icc (0 : ℝ) (C * (q : ℝ) ^ (-(1 / 2 + ε))), 0 ≤ conreyFq q x := by
  intro ε hε
  obtain ⟨C₀, hC₀, hSiegel⟩ :=
    TauCeti.Multiquadratic.exists_pos_mul_rpow_le_LFunction_one_fundamentalDiscriminantChar hε
  refine ⟨C₀ / Real.pi, div_pos hC₀ Real.pi_pos, fun q hq3 hqsf hq4 x hx ↦ ?_⟩
  have : NeZero q := ⟨by omega⟩
  have hx0 : 0 ≤ x := hx.1
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD : Int.IsFundamentalDiscr (-(q : ℤ)) := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    refine Or.inl ⟨by change (-(q : ℤ)) % 4 = (1 : ℤ) % 4; omega, ?_⟩
    exact Int.squarefree_natAbs.mp (by simpa [Int.natAbs_neg] using hqsf)
  have hD_abs : (-(q : ℤ)).natAbs = q := by omega
  have : NeZero (-(q : ℤ)).natAbs := ⟨by omega⟩
  have hLq_ge : C₀ * (q : ℝ) ^ (-ε) ≤ conreyLqOne q := by
    have haux : ∀ (m : ℕ) [NeZero m] (hm : m = q) (ψ : DirichletCharacter ℂ m),
        (∀ n : ℤ, ψ (n : ZMod m) = conreyChar q (n : ZMod q)) →
        C₀ * (m : ℝ) ^ (-ε) ≤ (ψ.LFunction 1).re →
        C₀ * (q : ℝ) ^ (-ε) ≤ conreyLqOne q := by
      rintro m _ rfl ψ hψ hbd
      have hEq : ψ = conreyChar m := MulChar.ext' fun a ↦ by
        obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a; exact hψ n
      rw [hEq, ← conreyLqOne_apply m] at hbd; exact hbd
    refine haux (-(q : ℤ)).natAbs hD_abs _ (fun n ↦ ?_) (hSiegel (-(q : ℤ)) hD (by omega))
    rw [TauCeti.Multiquadratic.fundamentalDiscriminantCharCast_apply,
      TauCeti.Multiquadratic.fundamentalDiscriminantChar_intCast, conreyChar_apply_int]
    have hm1 : (-(q : ℤ)) ≡ 1 [ZMOD 4] := by change (-(q : ℤ)) % 4 = (1 : ℤ) % 4; omega
    simpa [hD_abs] using TauCeti.kroneckerSym_eq_jacobiSym_natAbs hm1 n
  have hSq_le : conreySq q ((q : ℝ) * x) ≤ (q : ℝ) * x :=
    (le_abs_self _).trans (abs_conreySq_le q (mul_nonneg hq_pos.le hx0))
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  have hq_div_sqrt : (q : ℝ) / Real.sqrt q = Real.sqrt q := by
    field_simp [hsqrt_pos.ne']; exact (Real.sq_sqrt hq_pos.le).symm
  have hpi_x_le : Real.pi * Real.sqrt q * x ≤ C₀ * (q : ℝ) ^ (-ε) := by
    calc Real.pi * Real.sqrt q * x
        ≤ Real.pi * Real.sqrt q * ((C₀ / Real.pi) * (q : ℝ) ^ (-(1 / 2 + ε))) := by
          gcongr; exact hx.2
      _ = C₀ * ((q : ℝ) ^ ((1 : ℝ) / 2) * (q : ℝ) ^ (-(1 / 2 + ε))) := by
          rw [Real.sqrt_eq_rpow q]; field_simp [Real.pi_ne_zero]
      _ = C₀ * (q : ℝ) ^ (-ε) := by
          rw [← Real.rpow_add hq_pos]; congr 2; ring
  have hmain := conrey_theorem_four_modEq_four hqsf hq4 hx0
  have hterm : (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x) ≤
      2 * Real.pi * x * (Real.pi * Real.sqrt q * x) :=
    calc (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x)
        ≤ (2 * Real.pi ^ 2 * x / Real.sqrt q) * ((q : ℝ) * x) := by gcongr
      _ = 2 * Real.pi * x * (Real.pi * ((q : ℝ) / Real.sqrt q) * x) := by ring
      _ = 2 * Real.pi * x * (Real.pi * Real.sqrt q * x) := by rw [hq_div_sqrt]
  have hpos_rhs : 0 ≤ 2 * Real.pi * x * (conreyLqOne q - Real.pi * Real.sqrt q * x) :=
    mul_nonneg (by positivity) (by linarith)
  linarith

/-! ### 5. Equivalences for `eqn:inequality` (`L356`) and `conreyConj1` -/

/-- General equivalence on `[0, δ]` (`δ > 0`): `f_q(x) ≥ 0` on `[0, δ]` iff
`S_q(N) ≤ (√q / π) L_q(1)` on `(0, q δ]` for any squarefree `q ≡ 3 [MOD 4]`. -/
theorem conreyFq_nonneg_Icc_iff_conreySq_le {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3)
    {δ : ℝ} (_hδ : 0 < δ) :
    (∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) ↔
      ∀ N ∈ Set.Ioc (0 : ℝ) ((q : ℝ) * δ),
        conreySq q N ≤ (Real.sqrt q / Real.pi) * conreyLqOne q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq_pos
  constructor
  · intro hfq N hN
    have hx_mem : N / (q : ℝ) ∈ Set.Icc (0 : ℝ) δ :=
      ⟨div_nonneg hN.1.le hq_pos.le, (div_le_iff₀ hq_pos).mpr (by linarith [hN.2])⟩
    have hx_pos : 0 < N / (q : ℝ) := div_pos hN.1 hq_pos
    have h0 := hfq (N / (q : ℝ)) hx_mem
    rw [conrey_theorem_four_modEq_four hqsf hq4 hx_mem.1,
      show (q : ℝ) * (N / (q : ℝ)) = N by field_simp [hq_pos.ne']] at h0
    have hfac : 0 < 2 * Real.pi ^ 2 * (N / (q : ℝ)) / Real.sqrt q := by positivity
    have heq : 2 * Real.pi * (N / (q : ℝ)) * conreyLqOne q -
          (2 * Real.pi ^ 2 * (N / (q : ℝ)) / Real.sqrt q) * conreySq q N =
        (2 * Real.pi ^ 2 * (N / (q : ℝ)) / Real.sqrt q) *
          ((Real.sqrt q / Real.pi) * conreyLqOne q - conreySq q N) := by
      field_simp [hsqrt_pos.ne', Real.pi_ne_zero]
    rw [heq] at h0
    linarith [nonneg_of_mul_nonneg_right h0 hfac]
  · intro hSq x hx
    rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp
    · have hbd := hSq ((q : ℝ) * x)
        ⟨mul_pos hq_pos hx_pos, mul_le_mul_of_nonneg_left hx.2 hq_pos.le⟩
      rw [conrey_theorem_four_modEq_four hqsf hq4 hx.1]
      have heq : 2 * Real.pi * x * conreyLqOne q -
            (2 * Real.pi ^ 2 * x / Real.sqrt q) * conreySq q ((q : ℝ) * x) =
          (2 * Real.pi ^ 2 * x / Real.sqrt q) *
            ((Real.sqrt q / Real.pi) * conreyLqOne q - conreySq q ((q : ℝ) * x)) := by
        field_simp [hsqrt_pos.ne', Real.pi_ne_zero]
      rw [heq]
      exact mul_nonneg (by positivity) (by linarith)

/-- Weighted-sum equivalence on `[0, 1 / 4]` when `q ≡ 3 [MOD 4]` is squarefree:
`f_q(x) ≥ 0` on `[0, 1 / 4]` iff `S_q(N) ≤ (√q / π) L_q(1)` on `(0, q / 4]`. -/
theorem eqn_inequality_iff_modEq_four {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ conreyFq q x) ↔
      ∀ N ∈ Set.Ioc (0 : ℝ) ((q : ℝ) / 4),
        conreySq q N ≤ (Real.sqrt q / Real.pi) * conreyLqOne q := by
  simpa [div_eq_mul_inv] using
    conreyFq_nonneg_Icc_iff_conreySq_le hqsf hq4 (by norm_num : (0 : ℝ) < 1 / 4)

/-- Weighted-sum equivalence on `[0, 1 / 4]` when `q ≡ 3 [MOD 8]` is squarefree:
`f_q(x) ≥ 0` on `[0, 1 / 4]` iff `S_q(N) ≤ (√q / π) L_q(1)` on `(0, q / 4]`. -/
theorem eqn_inequality_iff {q : ℕ} (hqsf : Squarefree q) (hq8 : q % 8 = 3) :
    (∀ x ∈ Set.Icc (0 : ℝ) (1 / 4), 0 ≤ conreyFq q x) ↔
      ∀ N ∈ Set.Ioc (0 : ℝ) ((q : ℝ) / 4),
        conreySq q N ≤ (Real.sqrt q / Real.pi) * conreyLqOne q :=
  eqn_inequality_iff_modEq_four hqsf (by omega)

private lemma sqrt_div_pi_mul_conreyLqOne_eq {q : ℕ} (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    (Real.sqrt q / Real.pi) * conreyLqOne q = conreySq q ((q : ℝ) / 2) := by
  have hsqrt_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
  rw [conreyLqOne_eq_pi_div_sqrt_mul_conreySq_half hqsf hq4]
  field_simp [hsqrt_pos.ne', Real.pi_ne_zero]

/-- Conjecture 1 reformulated as `S_q(N) ≤ S_q(q / 2)` for `0 < N ≤ q / 2`. -/
theorem conreyConj1_iff_conreySq :
    conreyConj1 ↔
      ∀ q : ℕ, Squarefree q → q % 8 = 3 →
        ∀ N ∈ Set.Ioc (0 : ℝ) ((q : ℝ) / 2),
          conreySq q N ≤ conreySq q ((q : ℝ) / 2) := by
  rw [conreyConj1_def]
  refine ⟨fun h q hqsf hq8 N hN ↦ ?_, fun h q hqsf hq8 ↦ ?_⟩
  · have hq4 : q % 4 = 3 := by omega
    have heq := (conreyFq_nonneg_Icc_iff_conreySq_le hqsf hq4 (by norm_num : (0 : ℝ) < 1 / 2)).mp
      (h q hqsf hq8) N (by simpa [div_eq_mul_inv] using hN)
    rwa [sqrt_div_pi_mul_conreyLqOne_eq hqsf hq4] at heq
  · have hq4 : q % 4 = 3 := by omega
    refine (conreyFq_nonneg_Icc_iff_conreySq_le hqsf hq4 (by norm_num : (0 : ℝ) < 1 / 2)).mpr
      fun N hN ↦ ?_
    rw [sqrt_div_pi_mul_conreyLqOne_eq hqsf hq4]
    exact h q hqsf hq8 N (by simpa [div_eq_mul_inv] using hN)

end Papers.arxiv_2404_19647

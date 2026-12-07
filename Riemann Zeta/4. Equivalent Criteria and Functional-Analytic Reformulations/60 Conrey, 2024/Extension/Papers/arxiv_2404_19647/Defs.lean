module

public import Mathlib.NumberTheory.ArithmeticFunction.Liouville
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.NumberTheory.FundamentalDiscriminant
import Mathlib.NumberTheory.ZetaValues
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
# Definitions and Basic Properties for `arXiv:2404.19647`

Core Fourier sine series, character, and combinatorial definitions for Brian Conrey's paper
*"Character Sums and the Riemann Hypothesis"* (`arXiv:2404.19647`, compiled lines 1–598):

- `conreyF`, `conreyFTerm`: the Liouville Fourier sine series
  $f(x) = \sum_{n=1}^\infty \lambda(n) \sin(2\pi n x) / n^2$, continuity, oddness, 1-periodicity,
  truncation test (`eqn:test`), and small-$x$ growth bound $|f(x)| \le 12 x (1 + |\log x|)$.
- `conreyFq`, `conreyFqTerm`: the character Fourier sine series
  $f_q(x) = \sum_{n=1}^\infty (n/q) \sin(2\pi n x) / n^2$, continuity, oddness, 1-periodicity,
  truncation bounds, and uniform approximation $|f(x) - f_q(x)| < 2/N$ when $(n/q) = \lambda(n)$
  for $1 \le n \le N$.
- `conreyChar`, `conreyLqOne`, `conreySq`, `conreyConj1`, `conreyTestA`: the Jacobi character
  $\chi_q$ (primitive and odd for squarefree $q \equiv 3 \bmod 4$, with Gauss sum $i\sqrt{q}$
  and root number $1$), $L_q(1)$, the weighted character sum $S_q(x)$, Conjecture 1, and
  $\mathrm{test}_a(p, q)$.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L44–69: `conreyFTerm`, `conreyF`, `conreyF_pos_of_partialSum_ge` (`eqn:test`).
- L117, L137, L154: `conreyFqTerm`, `conreyFq`, `conreyChar`, `conreyLqOne`, `conreySq`.
- L220–222, L483: `conreyConj1`, `conreyTestA`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Complex Filter MeasureTheory Real Set
open scoped LSeries.notation Topology

/-! ### 1. Elementary harmonic and tail-series bounds -/

private lemma summable_one_div_sq :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  simpa only [one_div, inv_pow] using (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two

private lemma sum_Icc_one_div_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
  induction N with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hN with hk | hk
    · have hk0 : k = 0 := by omega
      subst hk0
      simp
    · have hk1 : 1 ≤ k := by omega
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hih := ih hk1
      have hdiv : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log k := by
        have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
        have hle := Real.log_le_sub_one_of_pos (div_pos hk_pos (by positivity : 0 < (k : ℝ) + 1))
        have hneg : -Real.log ((k : ℝ) / ((k : ℝ) + 1)) = Real.log (((k : ℝ) + 1) / k) := by
          rw [← Real.log_inv, inv_div]
        have hlog : Real.log ((k : ℝ) + 1) - Real.log k = Real.log (((k : ℝ) + 1) / k) :=
          (Real.log_div (by positivity) hk_pos.ne').symm
        rw [Nat.cast_succ, hlog, ← hneg]
        have hbd : 1 - (k : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) := by
          field_simp; ring
        linarith
      linarith

private lemma tail_inv_sq_sum_lt (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) < 1 / (N : ℝ) := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ))
      (1 / (N : ℝ)) := by
    have h0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
    have hlim : Tendsto (fun M : ℕ ↦ 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 (1 / (N : ℝ))) :=
      by simpa using tendsto_const_nhds.sub h0
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) (1 / (N : ℝ))).mpr ?_
    · have ha : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
      have hb : ((n + N : ℕ) : ℝ) ≤ ((n + N + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.le_succ (n + N)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hb)
    · refine hlim.congr fun M ↦ ?_
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + (N : ℝ))) M
      calc 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)
          = 1 / (((0 : ℕ) : ℝ) + (N : ℝ)) - 1 / ((M : ℝ) + (N : ℝ)) := by simp
        _ = ∑ i ∈ Finset.range M,
              (1 / ((i : ℝ) + (N : ℝ)) - 1 / (((i + 1 : ℕ) : ℝ) + (N : ℝ))) := hsub.symm
        _ = ∑ i ∈ Finset.range M,
              (1 / ((i + N : ℕ) : ℝ) - 1 / ((i + N + 1 : ℕ) : ℝ)) :=
            Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) := fun n ↦ by
    have ha : (0 : ℝ) < (n + N : ℕ) := Nat.cast_pos.mpr (by omega)
    have hb : (0 : ℝ) < (n + N + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    rw [show (n + (N + 1) : ℕ) = n + N + 1 by omega,
      div_sub_div _ _ ha.ne' hb.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hlt0 : (1 : ℝ) / ((0 + (N + 1) : ℕ) : ℝ) ^ 2 <
      1 / ((0 + N : ℕ) : ℝ) - 1 / ((0 + N + 1 : ℕ) : ℝ) := by
    have ha : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hb : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    simp only [zero_add, Nat.cast_add, Nat.cast_one]
    rw [div_sub_div _ _ ha.ne' hb.ne', div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrest :
      (∑' n : ℕ, (1 : ℝ) / (((n + 1) + (N + 1) : ℕ) : ℝ) ^ 2) ≤
      ∑' n : ℕ, (1 / (((n + 1) + N : ℕ) : ℝ) - 1 / (((n + 1) + N + 1 : ℕ) : ℝ)) :=
    Summable.tsum_le_tsum (fun n ↦ hle (n + 1))
      ((summable_nat_add_iff 1).mpr hsum) ((summable_nat_add_iff 1).mpr htele.summable)
  rw [hsum.tsum_eq_zero_add]
  have ht0 := htele.summable.tsum_eq_zero_add
  rw [htele.tsum_eq] at ht0
  linarith

private lemma tsum_inv_sq_eq :
    (∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2) = Real.pi ^ 2 / 6 :=
  hasSum_zeta_two.tsum_eq

/-! ### 2. The Liouville Fourier sine series `conreyF` -/

/-- The `n`-th term `λ(n) sin(2π n x) / n²` of Conrey's Liouville sine series (`0` at `n = 0`). -/
noncomputable def conreyFTerm (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (liouville n : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2

theorem conreyFTerm_def (x : ℝ) (n : ℕ) :
    conreyFTerm x n =
      if n = 0 then 0 else (liouville n : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
  rfl

@[simp]
theorem conreyFTerm_zero (x : ℝ) : conreyFTerm x 0 = 0 := by
  simp [conreyFTerm]

@[simp]
theorem conreyFTerm_apply {x : ℝ} {n : ℕ} (hn : n ≠ 0) :
    conreyFTerm x n = (liouville n : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
  rw [conreyFTerm, ite_eq_right (fun h ↦ (hn h).elim)]

theorem abs_conreyFTerm_le (x : ℝ) (n : ℕ) :
    |conreyFTerm x n| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFTerm_apply hn, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
    have hlam : |(liouville n : ℝ)| ≤ 1 := by
      rw [liouville_apply hn]; push_cast; simp
    calc |(liouville n : ℝ)| * |Real.sin (2 * Real.pi * n * x)| / (n : ℝ) ^ 2
        ≤ 1 * 1 / (n : ℝ) ^ 2 := by gcongr; exact Real.abs_sin_le_one _
      _ = 1 / (n : ℝ) ^ 2 := by ring

theorem summable_conreyFTerm (x : ℝ) : Summable (conreyFTerm x) :=
  Summable.of_norm_bounded summable_one_div_sq fun n ↦ by
    simpa only [Real.norm_eq_abs] using abs_conreyFTerm_le x n

/-- Conrey's Liouville Fourier sine series
$f(x) = \sum_{n=1}^\infty \lambda(n) \sin(2\pi n x) / n^2$. -/
noncomputable def conreyF (x : ℝ) : ℝ :=
  ∑' n : ℕ, conreyFTerm x n

theorem conreyF_def : conreyF = fun x ↦ ∑' n : ℕ, conreyFTerm x n := by rfl

theorem conreyF_apply (x : ℝ) : conreyF x = ∑' n : ℕ, conreyFTerm x n := by rfl

theorem hasSum_conreyF (x : ℝ) : HasSum (conreyFTerm x) (conreyF x) :=
  (summable_conreyFTerm x).hasSum

theorem continuous_conreyF : Continuous conreyF := by
  refine continuous_tsum ?_ summable_one_div_sq fun n x ↦ ?_
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [conreyFTerm_zero]; exact continuous_const
    · have hfn : (fun x : ℝ ↦ conreyFTerm x n) =
          fun x ↦ (liouville n : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
        ext x; exact conreyFTerm_apply hn
      rw [hfn]; fun_prop
  · simpa only [Real.norm_eq_abs] using abs_conreyFTerm_le x n

@[simp]
theorem conreyF_zero : conreyF 0 = 0 := by
  have h : ∀ n : ℕ, conreyFTerm 0 n = 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [conreyF_apply, tsum_congr h, tsum_zero]

@[simp]
theorem conreyF_neg (x : ℝ) : conreyF (-x) = -conreyF x := by
  rw [conreyF_apply, conreyF_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFTerm_apply hn, conreyFTerm_apply hn, mul_neg, Real.sin_neg]
    ring

@[simp]
theorem conreyF_add_one (x : ℝ) : conreyF (x + 1) = conreyF x := by
  rw [conreyF_apply, conreyF_apply]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFTerm_apply hn, conreyFTerm_apply hn, mul_add, mul_one,
      show 2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (n : ℝ) =
        2 * Real.pi * (n : ℝ) * x + (n : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

theorem conreyF_add_int (x : ℝ) (k : ℤ) : conreyF (x + k) = conreyF x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, conreyF_add_one, ih]
  | pred i ih =>
    have h := conreyF_add_one (x + (-i - 1 : ℤ))
    rw [show x + ((-i - 1 : ℤ) : ℝ) + 1 = x + (-i : ℤ) by push_cast; ring] at h
    rw [← ih, ← h]

theorem conreyF_half : conreyF (1 / 2) = 0 := by
  have h : ∀ n : ℕ, conreyFTerm (1 / 2) n = 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [conreyFTerm_apply hn,
        show 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi by ring,
        Real.sin_nat_mul_pi]
      simp
  rw [conreyF_apply, tsum_congr h, tsum_zero]

theorem abs_conreyF_le (x : ℝ) : |conreyF x| ≤ Real.pi ^ 2 / 6 := by
  calc |conreyF x| = ‖∑' n : ℕ, conreyFTerm x n‖ := by rw [conreyF_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖conreyFTerm x n‖ := norm_tsum_le_tsum_norm (summable_conreyFTerm x).norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_conreyFTerm x).norm
          summable_one_div_sq
        simpa only [Real.norm_eq_abs] using abs_conreyFTerm_le x n
    _ = Real.pi ^ 2 / 6 := tsum_inv_sq_eq

/-- Strict tail bound `|∑_{n > N} λ(n) sin(2π n x) / n²| < 1 / N` for `N ≥ 1`. -/
theorem abs_conreyF_sub_partialSum_lt (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n| < 1 / (N : ℝ) := by
  have hsplit := (summable_conreyFTerm x).sum_add_tsum_nat_add (N + 1)
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hsum_eq : ∑ n ∈ Finset.range (N + 1), conreyFTerm x n =
      ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N), zero_add,
      Finset.sum_insert (by simp), conreyFTerm_zero, zero_add, hIco]
  rw [← conreyF_apply, hsum_eq] at hsplit
  have hdiff : conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n =
      ∑' k : ℕ, conreyFTerm x (k + (N + 1)) := by linarith
  rw [hdiff]
  have hmaj : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  have hterm_shift : Summable (fun k : ℕ ↦ conreyFTerm x (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_conreyFTerm x)
  calc |∑' k : ℕ, conreyFTerm x (k + (N + 1))|
      = ‖∑' k : ℕ, conreyFTerm x (k + (N + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖conreyFTerm x (k + (N + 1))‖ := norm_tsum_le_tsum_norm hterm_shift.norm
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_shift.norm hmaj
        simpa only [Real.norm_eq_abs] using abs_conreyFTerm_le x (k + (N + 1))
    _ < 1 / (N : ℝ) := tail_inv_sq_sum_lt N hN

/-- Truncation positivity test (`eqn:test`): if `1 ≤ N` and
`∑_{n=1}^N λ(n) sin(2π n x) / n² ≥ 1 / N`, then `f(x) > 0`. -/
theorem conreyF_pos_of_partialSum_ge {x : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hge : 1 / (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n) :
    0 < conreyF x := by
  have htail := abs_conreyF_sub_partialSum_lt x hN
  rw [abs_lt] at htail
  linarith

/-- Near `x = 0`, `|f(x)| ≤ (2π + 2) * x * (1 - log x)` for all `0 < x ≤ 1 / 2`. -/
theorem abs_conreyF_le_mul_one_sub_log {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1 / 2) :
    |conreyF x| ≤ (2 * Real.pi + 2) * x * (1 - Real.log x) := by
  set N : ℕ := ⌊x⁻¹⌋₊
  have hxinv_ge2 : (2 : ℝ) ≤ x⁻¹ := by
    rw [show (2 : ℝ) = (1 / 2 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ hx0 hx1
  have hN2 : 2 ≤ N := Nat.le_floor hxinv_ge2
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ x⁻¹ := Nat.floor_le (by positivity)
  have hx_lt_N1 : x⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one x⁻¹
  have hhead : |∑ n ∈ Finset.Icc 1 N, conreyFTerm x n| ≤
      2 * Real.pi * x * (1 - Real.log x) := by
    calc |∑ n ∈ Finset.Icc 1 N, conreyFTerm x n|
        ≤ ∑ n ∈ Finset.Icc 1 N, |conreyFTerm x n| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 2 * Real.pi * x * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mem_Icc] at hn
          have hn0 : n ≠ 0 := by omega
          rw [conreyFTerm_apply hn0, abs_div, abs_mul,
            abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
          have hlam : |(liouville n : ℝ)| ≤ 1 := by
            rw [liouville_apply hn0]; push_cast; simp
          have hsin : |Real.sin (2 * Real.pi * n * x)| ≤ 2 * Real.pi * n * x :=
            (Real.abs_sin_le_abs).trans_eq (abs_of_pos (by positivity))
          have hle1 : |(liouville n : ℝ)| * |Real.sin (2 * Real.pi * n * x)| / (n : ℝ) ^ 2 ≤
              1 * (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by gcongr
          refine hle1.trans_eq ?_
          have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
          field_simp [hnR]
      _ = 2 * Real.pi * x * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * Real.pi * x * (1 + Real.log N) := by
          gcongr
          exact sum_Icc_one_div_le_one_add_log N hN1
      _ ≤ 2 * Real.pi * x * (1 - Real.log x) := by
          gcongr
          rw [sub_eq_add_neg, ← Real.log_inv]
          gcongr
  have htail_lt := abs_conreyF_sub_partialSum_lt x hN1
  have hinvN_le : 1 / (N : ℝ) ≤ 2 * x := by
    have h2N : x⁻¹ ≤ 2 * (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    calc 1 / (N : ℝ) = (N : ℝ)⁻¹ := one_div _
      _ ≤ (x⁻¹ / 2)⁻¹ := inv_anti₀ (by positivity) (by linarith)
      _ = 2 * x := by rw [inv_div, div_eq_mul_inv, inv_inv, mul_comm]
  have hlog_ge : 1 ≤ 1 - Real.log x := by
    have : Real.log x < 0 := Real.log_neg hx0 (by linarith)
    linarith
  have h2x_le : 2 * x ≤ 2 * x * (1 - Real.log x) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog_ge (by positivity : 0 ≤ 2 * x)
  have htri := abs_add_le (conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n)
    (∑ n ∈ Finset.Icc 1 N, conreyFTerm x n)
  rw [sub_add_cancel] at htri
  calc |conreyF x| ≤ |conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n| +
        |∑ n ∈ Finset.Icc 1 N, conreyFTerm x n| := htri
    _ ≤ 2 * x + 2 * Real.pi * x * (1 - Real.log x) := by linarith
    _ ≤ 2 * x * (1 - Real.log x) + 2 * Real.pi * x * (1 - Real.log x) := by linarith
    _ = (2 * Real.pi + 2) * x * (1 - Real.log x) := by ring

/-- Global small-`x` bound on `(0, ∞)`: `|f(x)| ≤ 12 * x * (1 + |log x|)`. -/
theorem abs_conreyF_le_mul_one_add_abs_log {x : ℝ} (hx0 : 0 < x) :
    |conreyF x| ≤ 12 * x * (1 + |Real.log x|) := by
  rcases le_or_gt x (1 / 2) with hx1 | hx1
  · have h := abs_conreyF_le_mul_one_sub_log hx0 hx1
    have hlog : Real.log x < 0 := Real.log_neg hx0 (by linarith)
    have hpi : 2 * Real.pi + 2 ≤ 12 := by linarith [Real.pi_lt_four]
    have hsub : 1 - Real.log x = 1 + |Real.log x| := by rw [abs_of_neg hlog]; ring
    rw [hsub] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpi hx0.le)
      (by positivity))
  · calc |conreyF x| ≤ Real.pi ^ 2 / 6 := abs_conreyF_le x
      _ ≤ 12 * (1 / 2) * 1 := by
          have hpi : Real.pi < 4 := Real.pi_lt_four
          nlinarith [Real.pi_pos]
      _ ≤ 12 * x * (1 + |Real.log x|) := by
          gcongr
          linarith [abs_nonneg (Real.log x)]

/-! ### 3. The character Fourier sine series `conreyFq` -/

/-- The `n`-th term `(n/q) sin(2π n x) / n²` of Conrey's character sine series (`0` at `n = 0`). -/
noncomputable def conreyFqTerm (q : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else (jacobiSym n q : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2

theorem conreyFqTerm_def (q : ℕ) (x : ℝ) (n : ℕ) :
    conreyFqTerm q x n =
      if n = 0 then 0 else (jacobiSym n q : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 :=
  by rfl

@[simp]
theorem conreyFqTerm_zero (q : ℕ) (x : ℝ) : conreyFqTerm q x 0 = 0 := by
  simp [conreyFqTerm]

@[simp]
theorem conreyFqTerm_apply {q : ℕ} {x : ℝ} {n : ℕ} (hn : n ≠ 0) :
    conreyFqTerm q x n = (jacobiSym n q : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
  rw [conreyFqTerm, ite_eq_right (fun h ↦ (hn h).elim)]

theorem abs_conreyFqTerm_le (q : ℕ) (x : ℝ) (n : ℕ) :
    |conreyFqTerm q x n| ≤ (1 : ℝ) / (n : ℝ) ^ 2 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFqTerm_apply hn, abs_div, abs_mul, abs_of_pos (by positivity : 0 < (n : ℝ) ^ 2)]
    have hjac : |(jacobiSym n q : ℝ)| ≤ 1 := by
      rcases jacobiSym.trichotomy n q with h | h | h <;> simp [h]
    calc |(jacobiSym n q : ℝ)| * |Real.sin (2 * Real.pi * n * x)| / (n : ℝ) ^ 2
        ≤ 1 * 1 / (n : ℝ) ^ 2 := by gcongr; exact Real.abs_sin_le_one _
      _ = 1 / (n : ℝ) ^ 2 := by ring

theorem summable_conreyFqTerm (q : ℕ) (x : ℝ) : Summable (conreyFqTerm q x) :=
  Summable.of_norm_bounded summable_one_div_sq fun n ↦ by
    simpa only [Real.norm_eq_abs] using abs_conreyFqTerm_le q x n

/-- Conrey's character Fourier sine series
$f_q(x) = \sum_{n=1}^\infty \left(\frac{n}{q}\right) \frac{\sin(2\pi n x)}{n^2}$. -/
noncomputable def conreyFq (q : ℕ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, conreyFqTerm q x n

theorem conreyFq_def (q : ℕ) : conreyFq q = fun x ↦ ∑' n : ℕ, conreyFqTerm q x n := by rfl

theorem conreyFq_apply (q : ℕ) (x : ℝ) : conreyFq q x = ∑' n : ℕ, conreyFqTerm q x n := by rfl

theorem hasSum_conreyFq (q : ℕ) (x : ℝ) : HasSum (conreyFqTerm q x) (conreyFq q x) :=
  (summable_conreyFqTerm q x).hasSum

theorem conreyFqTerm_prime_eq {q : ℕ} [Fact q.Prime] (x : ℝ) {n : ℕ} (hn : n ≠ 0) :
    conreyFqTerm q x n =
      (legendreSym q n : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
  rw [conreyFqTerm_apply hn, jacobiSym.legendreSym.to_jacobiSym q n]

theorem continuous_conreyFq (q : ℕ) : Continuous (conreyFq q) := by
  refine continuous_tsum ?_ summable_one_div_sq fun n x ↦ ?_
  · intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [conreyFqTerm_zero]; exact continuous_const
    · have hfn : (fun x : ℝ ↦ conreyFqTerm q x n) =
          fun x ↦ (jacobiSym n q : ℝ) * Real.sin (2 * Real.pi * n * x) / (n : ℝ) ^ 2 := by
        ext x; exact conreyFqTerm_apply hn
      rw [hfn]; fun_prop
  · simpa only [Real.norm_eq_abs] using abs_conreyFqTerm_le q x n

@[simp]
theorem conreyFq_zero (q : ℕ) : conreyFq q 0 = 0 := by
  have h : ∀ n : ℕ, conreyFqTerm q 0 n = 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn]
  rw [conreyFq_apply, tsum_congr h, tsum_zero]

@[simp]
theorem conreyFq_neg (q : ℕ) (x : ℝ) : conreyFq q (-x) = -conreyFq q x := by
  rw [conreyFq_apply, conreyFq_apply, ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFqTerm_apply hn, conreyFqTerm_apply hn, mul_neg, Real.sin_neg]
    ring

@[simp]
theorem conreyFq_add_one (q : ℕ) (x : ℝ) : conreyFq q (x + 1) = conreyFq q x := by
  rw [conreyFq_apply, conreyFq_apply]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFqTerm_apply hn, conreyFqTerm_apply hn, mul_add, mul_one,
      show 2 * Real.pi * (n : ℝ) * x + 2 * Real.pi * (n : ℝ) =
        2 * Real.pi * (n : ℝ) * x + (n : ℕ) * (2 * Real.pi) by ring,
      Real.sin_add_nat_mul_two_pi]

theorem conreyFq_add_int (q : ℕ) (x : ℝ) (k : ℤ) : conreyFq q (x + k) = conreyFq q x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih =>
    rw [Int.cast_add, Int.cast_one, ← add_assoc, conreyFq_add_one, ih]
  | pred i ih =>
    have h := conreyFq_add_one q (x + (-i - 1 : ℤ))
    rw [show x + ((-i - 1 : ℤ) : ℝ) + 1 = x + (-i : ℤ) by push_cast; ring] at h
    rw [← ih, ← h]

theorem conreyFq_half (q : ℕ) : conreyFq q (1 / 2) = 0 := by
  have h : ∀ n : ℕ, conreyFqTerm q (1 / 2) n = 0 := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [conreyFqTerm_apply hn,
        show 2 * Real.pi * (n : ℝ) * (1 / 2) = (n : ℝ) * Real.pi by ring,
        Real.sin_nat_mul_pi]
      simp
  rw [conreyFq_apply, tsum_congr h, tsum_zero]

theorem abs_conreyFq_le (q : ℕ) (x : ℝ) : |conreyFq q x| ≤ Real.pi ^ 2 / 6 := by
  calc |conreyFq q x| = ‖∑' n : ℕ, conreyFqTerm q x n‖ := by rw [conreyFq_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖conreyFqTerm q x n‖ := norm_tsum_le_tsum_norm (summable_conreyFqTerm q x).norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / (n : ℝ) ^ 2 := by
        refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_conreyFqTerm q x).norm
          summable_one_div_sq
        simpa only [Real.norm_eq_abs] using abs_conreyFqTerm_le q x n
    _ = Real.pi ^ 2 / 6 := tsum_inv_sq_eq

theorem abs_conreyFq_sub_partialSum_lt (q : ℕ) (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    |conreyFq q x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n| < 1 / (N : ℝ) := by
  have hsplit := (summable_conreyFqTerm q x).sum_add_tsum_nat_add (N + 1)
  have hIco : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc]
    omega
  have hsum_eq : ∑ n ∈ Finset.range (N + 1), conreyFqTerm q x n =
      ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n := by
    rw [Finset.range_eq_Ico, ← Finset.insert_Ico_add_one_left_eq_Ico (Nat.succ_pos N), zero_add,
      Finset.sum_insert (by simp), conreyFqTerm_zero, zero_add, hIco]
  rw [← conreyFq_apply, hsum_eq] at hsplit
  have hdiff : conreyFq q x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n =
      ∑' k : ℕ, conreyFqTerm q x (k + (N + 1)) := by linarith
  rw [hdiff]
  have hmaj : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_sq
  have hterm_shift : Summable (fun k : ℕ ↦ conreyFqTerm q x (k + (N + 1))) :=
    (summable_nat_add_iff (N + 1)).mpr (summable_conreyFqTerm q x)
  calc |∑' k : ℕ, conreyFqTerm q x (k + (N + 1))|
      = ‖∑' k : ℕ, conreyFqTerm q x (k + (N + 1))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖conreyFqTerm q x (k + (N + 1))‖ := norm_tsum_le_tsum_norm hterm_shift.norm
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine Summable.tsum_le_tsum (fun k ↦ ?_) hterm_shift.norm hmaj
        simpa only [Real.norm_eq_abs] using abs_conreyFqTerm_le q x (k + (N + 1))
    _ < 1 / (N : ℝ) := tail_inv_sq_sum_lt N hN

/-- Truncation negativity test for `f_q`: if `1 ≤ N` and
`∑_{n=1}^N (n/q) sin(2π n x) / n² ≤ -(1 / N)`, then `f_q(x) < 0`. -/
theorem conreyFq_neg_of_partialSum_le {q : ℕ} {x : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hle : ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n ≤ -(1 / (N : ℝ))) :
    conreyFq q x < 0 := by
  have htail := abs_conreyFq_sub_partialSum_lt q x hN
  rw [abs_lt] at htail
  linarith

/-- Uniform approximation `|f(x) - f_q(x)| < 2 / N` whenever `(n/q) = λ(n)` for `1 ≤ n ≤ N`. -/
theorem abs_conreyF_sub_conreyFq_lt {q N : ℕ} (hN : 1 ≤ N)
    (hmatch : ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n) (x : ℝ) :
    |conreyF x - conreyFq q x| < 2 / (N : ℝ) := by
  have hsum_eq :
      ∑ n ∈ Finset.Icc 1 N, conreyFTerm x n = ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn0 : n ≠ 0 := by rw [Finset.mem_Icc] at hn; omega
    rw [conreyFTerm_apply hn0, conreyFqTerm_apply hn0, hmatch n hn]
  have h1 := abs_conreyF_sub_partialSum_lt x hN
  have h2 := abs_conreyFq_sub_partialSum_lt q x hN
  rw [hsum_eq] at h1
  have htri : |conreyF x - conreyFq q x| ≤
      |conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n| +
      |conreyFq q x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n| := by
    simpa only [sub_sub_sub_cancel_right] using
      abs_sub (conreyF x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n)
        (conreyFq q x - ∑ n ∈ Finset.Icc 1 N, conreyFqTerm q x n)
  have hadd : (1 : ℝ) / (N : ℝ) + 1 / (N : ℝ) = 2 / (N : ℝ) := by ring
  linarith

/-! ### 4. Character sum infrastructure: `conreyChar`, `conreyLqOne`, `conreySq`, `conreyConj1`,
`conreyTestA` -/

/-- The Jacobi symbol mod `q` (`q ≠ 0`) packaged as a complex Dirichlet character. -/
noncomputable def conreyChar (q : ℕ) [NeZero q] : DirichletCharacter ℂ q where
  toFun x := (jacobiSym x.val q : ℂ)
  map_one' := by
    by_cases hq1 : q = 1
    · subst hq1; simp
    · have : Fact (1 < q) := ⟨Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨NeZero.ne q, hq1⟩⟩
      rw [ZMod.val_one, Nat.cast_one, jacobiSym.one_left, Int.cast_one]
  map_mul' x y := by
    rw [ZMod.val_mul]
    have hmod : (((x.val * y.val) % q : ℕ) : ℤ) % (q : ℤ) =
        ((x.val * y.val : ℕ) : ℤ) % (q : ℤ) := by
      rw [Int.natCast_emod, Int.emod_emod]
    rw [jacobiSym.mod_left' hmod, Nat.cast_mul, jacobiSym.mul_left, Int.cast_mul]
  map_nonunit' x hx := by
    have hq1 : q ≠ 1 := by
      intro h1
      subst h1
      exact hx (Subsingleton.elim x 1 ▸ isUnit_one)
    have hnc : ¬ x.val.Coprime q := fun hc ↦ by
      have hu : IsUnit (x.val : ZMod q) := (ZMod.isUnit_iff_coprime x.val q).mpr hc
      rw [ZMod.natCast_zmod_val] at hu
      exact hx hu
    have hgcd : (x.val : ℤ).gcd q ≠ 1 := by
      simp only [Int.gcd, Int.natAbs_natCast]
      exact hnc
    have h0 : jacobiSym x.val q = 0 :=
      (jacobiSym.eq_zero_iff_not_coprime (a := (x.val : ℤ)) (b := q)).mpr hgcd
    rw [h0, Int.cast_zero]

@[simp]
theorem conreyChar_apply_nat (q : ℕ) [NeZero q] (n : ℕ) :
    conreyChar q (n : ZMod q) = (jacobiSym n q : ℂ) := by
  change (jacobiSym (n : ZMod q).val q : ℂ) = (jacobiSym n q : ℂ)
  rw [ZMod.val_natCast]
  have hmod : ((n % q : ℕ) : ℤ) % (q : ℤ) = (n : ℤ) % (q : ℤ) := by
    rw [Int.natCast_emod, Int.emod_emod]
  rw [jacobiSym.mod_left' hmod]

@[simp]
theorem conreyChar_apply_int (q : ℕ) [NeZero q] (n : ℤ) :
    conreyChar q (n : ZMod q) = (jacobiSym n q : ℂ) := by
  change (jacobiSym (n : ZMod q).val q : ℂ) = (jacobiSym n q : ℂ)
  rw [ZMod.val_intCast, jacobiSym.mod_left' (Int.emod_emod n q)]

theorem conreyChar_isQuadratic (q : ℕ) [NeZero q] : (conreyChar q).IsQuadratic := by
  intro x
  change (jacobiSym x.val q : ℂ) = 0 ∨ (jacobiSym x.val q : ℂ) = 1 ∨
    (jacobiSym x.val q : ℂ) = -1
  rcases jacobiSym.trichotomy x.val q with hv | hv | hv
  · left; rw [hv, Int.cast_zero]
  · right; left; rw [hv, Int.cast_one]
  · right; right; rw [hv]; norm_num

theorem conreyChar_isPrimitive_and_gaussSum {q : ℕ} [NeZero q]
    (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    (conreyChar q).IsPrimitive ∧ (conreyChar q).Odd ∧
      gaussSum (conreyChar q) ZMod.stdAddChar = I * (q : ℂ) ^ (1 / 2 : ℂ) ∧
      (conreyChar q).rootNumber = 1 := by
  classical
  have hD : (-q : ℤ).IsFundamentalDiscr := by
    rw [Int.isFundamentalDiscr_iff_squarefree]
    refine Or.inl ⟨by change (-q : ℤ) % 4 = (1 : ℤ) % 4; omega, ?_⟩
    exact Int.squarefree_natAbs.mp (by simpa [Int.natAbs_neg] using hqsf)
  have hmod : (-q : ℤ) ≡ 0 [ZMOD 4] ∨ (-q : ℤ) ≡ 1 [ZMOD 4] :=
    Or.inr (by change (-q : ℤ) % 4 = (1 : ℤ) % 4; omega)
  have hD0 : (-q : ℤ) ≠ 0 := by omega
  have habs : (-q : ℤ).natAbs = q := by omega
  have haux : ∀ (m : ℕ) [NeZero m] (hmq : m = q) (ψ : DirichletCharacter ℂ m),
      (∀ n : ℤ, conreyChar q (n : ZMod q) = ψ (n : ZMod m)) →
      ψ.IsPrimitive → ψ.Odd →
      gaussSum ψ ZMod.stdAddChar = I * (m : ℂ) ^ (1 / 2 : ℂ) → ψ.rootNumber = 1 →
      (conreyChar q).IsPrimitive ∧ (conreyChar q).Odd ∧
        gaussSum (conreyChar q) ZMod.stdAddChar = I * (q : ℂ) ^ (1 / 2 : ℂ) ∧
        (conreyChar q).rootNumber = 1 := by
    rintro m _ rfl ψ hψ hprim hodd hgs hrt
    have hEq : conreyChar m = ψ := MulChar.ext' fun x ↦ by
      obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
      exact hψ n
    rw [hEq]
    exact ⟨hprim, hodd, hgs, hrt⟩
  let ψ := TauCeti.kroneckerChar ℂ (-q : ℤ) hmod hD0
  have : NeZero (-q : ℤ).natAbs := ⟨Int.natAbs_ne_zero.mpr hD0⟩
  refine haux (-q : ℤ).natAbs habs ψ (fun n ↦ ?_) ?_ ?_ ?_ ?_
  · rw [conreyChar_apply_int, TauCeti.kroneckerChar_intCast]
    have hm1 : (-q : ℤ) ≡ 1 [ZMOD 4] := by change (-q : ℤ) % 4 = (1 : ℤ) % 4; omega
    simpa [habs] using (TauCeti.kroneckerSym_eq_jacobiSym_natAbs hm1 n).symm
  · exact DirichletCharacter.isPrimitive_kroneckerChar_of_neZero_two hD
  · rw [DirichletCharacter.Odd, TauCeti.kroneckerChar_neg_one,
      Int.sign_eq_neg_one_of_neg (by omega)]
    norm_num
  · have hgs := DirichletCharacter.gaussSum_eq_I_pow_mul_sqrt_of_isQuadratic_of_isPrimitive
      (DirichletCharacter.isPrimitive_kroneckerChar_of_neZero_two hD)
      (TauCeti.kroneckerChar_isQuadratic (R := ℂ) hmod hD0)
    have hnot : ¬ ψ.Even := by
      intro hev
      have hneg := hev
      rw [DirichletCharacter.Even, TauCeti.kroneckerChar_neg_one,
        Int.sign_eq_neg_one_of_neg (by omega)] at hneg
      norm_num at hneg
    simpa [ψ, hnot] using hgs
  · exact DirichletCharacter.rootNumber_kroneckerChar_eq_one hD

theorem conreyChar_isPrimitive {q : ℕ} [NeZero q] (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    (conreyChar q).IsPrimitive :=
  (conreyChar_isPrimitive_and_gaussSum hqsf hq4).1

theorem conreyChar_odd {q : ℕ} [NeZero q] (hq4 : q % 4 = 3) : (conreyChar q).Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod q) = ((-1 : ℤ) : ZMod q) by simp,
    conreyChar_apply_int]
  have hq_odd : Odd q := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_three_mod_four hq4]
  norm_num

theorem conreyChar_ne_one {q : ℕ} [NeZero q] (hq4 : q % 4 = 3) : conreyChar q ≠ 1 := by
  intro h1
  have hodd := conreyChar_odd hq4
  rw [DirichletCharacter.Odd, h1, MulChar.one_apply isUnit_neg_one] at hodd
  norm_num at hodd

theorem gaussSum_conreyChar {q : ℕ} [NeZero q] (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    gaussSum (conreyChar q) ZMod.stdAddChar = I * (q : ℂ) ^ (1 / 2 : ℂ) :=
  (conreyChar_isPrimitive_and_gaussSum hqsf hq4).2.2.1

theorem rootNumber_conreyChar {q : ℕ} [NeZero q] (hqsf : Squarefree q) (hq4 : q % 4 = 3) :
    (conreyChar q).rootNumber = 1 :=
  (conreyChar_isPrimitive_and_gaussSum hqsf hq4).2.2.2

/-- Conrey's $L_q(1) = \sum_{n=1}^\infty (n/q) / n$ as the real part of `(conreyChar q).LFunction 1`
(equal to `(conreyChar q).LFunction 1` whenever `q ≥ 1`). -/
noncomputable def conreyLqOne (q : ℕ) : ℝ :=
  if h : q = 0 then 0 else ((@DirichletCharacter.LFunction q ⟨h⟩ (@conreyChar q ⟨h⟩) 1).re)

theorem conreyLqOne_def (q : ℕ) :
    conreyLqOne q =
      if h : q = 0 then 0 else
        ((@DirichletCharacter.LFunction q ⟨h⟩ (@conreyChar q ⟨h⟩) 1).re) := by
  rfl

@[simp]
theorem conreyLqOne_apply (q : ℕ) [NeZero q] :
    conreyLqOne q = ((conreyChar q).LFunction 1).re := by
  rw [conreyLqOne, dite_eq_right (fun h ↦ ((NeZero.ne q) h).elim)]

/-- Conrey's weighted character sum $S_q(x) = \sum_{n \le x} (n/q) (1 - n / x)$. -/
noncomputable def conreySq (q : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (jacobiSym n q : ℝ) * (1 - (n : ℝ) / x)

theorem conreySq_def :
    conreySq = fun q x ↦ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (jacobiSym n q : ℝ) * (1 - (n : ℝ) / x) := by rfl

@[simp]
theorem conreySq_apply (q : ℕ) (x : ℝ) :
    conreySq q x = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (jacobiSym n q : ℝ) * (1 - (n : ℝ) / x) := by rfl

theorem conreySq_eq_zero_of_lt_one {q : ℕ} {x : ℝ} (hx : x < 1) : conreySq q x = 0 := by
  have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx
  rw [conreySq_apply, hfl]
  simp

/-- Conrey's Conjecture 1: for every squarefree `q ≡ 3 [MOD 8]` and `0 ≤ x ≤ 1/2`, `f_q(x) ≥ 0`. -/
def conreyConj1 : Prop :=
  ∀ q : ℕ, Squarefree q → q % 8 = 3 → ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ conreyFq q x

theorem conreyConj1_def :
    conreyConj1 ↔
      ∀ q : ℕ, Squarefree q → q % 8 = 3 → ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ conreyFq q x := by
  rfl

/-- Conrey's rational congruence sum `test_a(p, q)` (`eqn:RH`, L483). -/
def conreyTestA (a p q : ℕ) : ℤ :=
  -(jacobiSym p q) *
    (∑ b ∈ (Finset.Icc 1 (p * q)).filter (fun b : ℕ ↦ (b : ℤ) ≡ (a : ℤ) * q [ZMOD p]),
        (b : ℤ) ^ 2 * jacobiSym b q -
      ∑ b ∈ (Finset.Icc 1 (p * q)).filter (fun b : ℕ ↦ (b : ℤ) ≡ -((a : ℤ) * q) [ZMOD p]),
        (b : ℤ) ^ 2 * jacobiSym b q)

theorem conreyTestA_def (a p q : ℕ) :
    conreyTestA a p q =
      -(jacobiSym p q) *
        (∑ b ∈ (Finset.Icc 1 (p * q)).filter (fun b : ℕ ↦ (b : ℤ) ≡ (a : ℤ) * q [ZMOD p]),
            (b : ℤ) ^ 2 * jacobiSym b q -
          ∑ b ∈ (Finset.Icc 1 (p * q)).filter (fun b : ℕ ↦ (b : ℤ) ≡ -((a : ℤ) * q) [ZMOD p]),
            (b : ℤ) ^ 2 * jacobiSym b q) := by
  rfl

end Papers.arxiv_2404_19647

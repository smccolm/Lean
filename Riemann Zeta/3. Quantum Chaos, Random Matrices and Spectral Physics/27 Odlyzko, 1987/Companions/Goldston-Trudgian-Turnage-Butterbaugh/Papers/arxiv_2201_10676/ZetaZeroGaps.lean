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

public import PaperLib.NumberTheory.ColossallyAbundant.ZetaZeroOrdinates
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Normalized Consecutive Zeta-Zero Gaps and Trivial Bounds (`arXiv:2201.10676`)

This module formalizes the Section 1 normalized consecutive zero-gap sequence
`(t_{n+1} - t_n) / (2 π / log t_n)`, its limit inferior `μ` and limit superior `λ` in `EReal`,
and the unconditional trivial bounds `0 ≤ μ ≤ 1 ≤ λ` from Goldston, Trudgian, and
Turnage-Butterbaugh, *On the Montgomery–Odlyzko method regarding gaps between zeros of the
zeta-function* (`arXiv:2201.10676`), over the canonical PaperLib enumeration
`Complex.zetaZeroPosOrd` and its Riemann–von Mangoldt asymptotic
`Complex.tendsto_zetaZeroPosOrd_div`.

## Main declarations

* `Papers.«arxiv-2201.10676».zetaZeroNormalizedGap`,
  `Papers.«arxiv-2201.10676».zetaZeroNormalizedGap_def`,
  `Papers.«arxiv-2201.10676».zetaZeroNormalizedGap_nonneg_eventually`:
  the normalized consecutive ordinate gap `(t_{n+1} - t_n) / (2 π / log t_n)` (0-indexed) and its
  eventual nonnegativity.
* `Papers.«arxiv-2201.10676».zetaZeroGapLiminf`,
  `Papers.«arxiv-2201.10676».zetaZeroGapLiminf_def`,
  `Papers.«arxiv-2201.10676».zetaZeroGapLimsup`,
  `Papers.«arxiv-2201.10676».zetaZeroGapLimsup_def`,
  `Papers.«arxiv-2201.10676».zetaZeroGapLiminf_nonneg`:
  the `EReal`-valued limit inferior `μ` and limit superior `λ` of normalized consecutive zero gaps,
  together with `0 ≤ μ`.
* `Papers.«arxiv-2201.10676».zetaZeroGapLiminf_le_one`,
  `Papers.«arxiv-2201.10676».one_le_zetaZeroGapLimsup`,
  `Papers.«arxiv-2201.10676».zetaZeroGapLiminf_le_one_le_zetaZeroGapLimsup`:
  the unconditional Section 1 trivial bounds `μ ≤ 1 ≤ λ`.

## Source correspondence

* `main.tex`:
  - Section 1 (lines 69–74, `μ ≤ 1 ≤ λ`): `zetaZeroNormalizedGap`, `zetaZeroNormalizedGap_def`,
    `zetaZeroNormalizedGap_nonneg_eventually`, `zetaZeroGapLiminf`, `zetaZeroGapLiminf_def`,
    `zetaZeroGapLimsup`, `zetaZeroGapLimsup_def`, `zetaZeroGapLiminf_nonneg`,
    `zetaZeroGapLiminf_le_one`, `one_le_zetaZeroGapLimsup`,
    `zetaZeroGapLiminf_le_one_le_zetaZeroGapLimsup` (matching the 1-indexed `\gamma_n` of the
    paper up to index shift, which leaves `liminf` and `limsup` invariant; conjectured values
    `μ = 0, λ = ∞` and cited literature records `[Pre]`, `[BM18]` at line 74 are unproved
    background remarks).

## Formalization notes

None.
-/

@[expose] public section

open Filter Real
open scoped BigOperators Topology

namespace Papers.arxiv_2201_10676

/-! ### 1. Normalized Consecutive Zero Gaps, `μ`, and `λ` -/

/-- The `n`-th normalized consecutive zero gap `(t_{n+1} - t_n) / (2 π / log t_n)` for the
canonical 0-indexed nondecreasing enumeration `Complex.zetaZeroPosOrd` of positive ordinates of
nontrivial zeros of `riemannZeta`. -/
noncomputable def zetaZeroNormalizedGap (n : ℕ) : ℝ :=
  (Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n) /
    (2 * Real.pi / Real.log (Complex.zetaZeroPosOrd n))

/-- Definitional formula for `zetaZeroNormalizedGap`. -/
theorem zetaZeroNormalizedGap_def (n : ℕ) :
    zetaZeroNormalizedGap n =
      (Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n) /
        (2 * Real.pi / Real.log (Complex.zetaZeroPosOrd n)) :=
  rfl

/-- For all sufficiently large `n`, `zetaZeroNormalizedGap n` is nonnegative. -/
theorem zetaZeroNormalizedGap_nonneg_eventually :
    ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ zetaZeroNormalizedGap n := by
  filter_upwards [Complex.tendsto_zetaZeroPosOrd_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
    with n hn
  rw [zetaZeroNormalizedGap_def]
  have hnum : 0 ≤ Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n :=
    sub_nonneg.mpr (Complex.zetaZeroPosOrd_mono (Nat.le_succ n))
  have hden : 0 < 2 * Real.pi / Real.log (Complex.zetaZeroPosOrd n) :=
    div_pos (mul_pos two_pos Real.pi_pos) (Real.log_pos hn)
  exact div_nonneg hnum hden.le

/-- Limit inferior `μ = liminf_{n → ∞} (t_{n+1} - t_n) / (2 π / log t_n)` in `EReal`. -/
noncomputable def zetaZeroGapLiminf : EReal :=
  Filter.liminf (fun n : ℕ ↦ (zetaZeroNormalizedGap n : EReal)) Filter.atTop

/-- Definitional formula for `zetaZeroGapLiminf`. -/
theorem zetaZeroGapLiminf_def :
    zetaZeroGapLiminf =
      Filter.liminf (fun n : ℕ ↦ (zetaZeroNormalizedGap n : EReal)) Filter.atTop :=
  rfl

/-- Limit superior `λ = limsup_{n → ∞} (t_{n+1} - t_n) / (2 π / log t_n)` in `EReal`. -/
noncomputable def zetaZeroGapLimsup : EReal :=
  Filter.limsup (fun n : ℕ ↦ (zetaZeroNormalizedGap n : EReal)) Filter.atTop

/-- Definitional formula for `zetaZeroGapLimsup`. -/
theorem zetaZeroGapLimsup_def :
    zetaZeroGapLimsup =
      Filter.limsup (fun n : ℕ ↦ (zetaZeroNormalizedGap n : EReal)) Filter.atTop :=
  rfl

/-- The normalized zero-gap limit inferior is nonnegative: `0 ≤ μ`. -/
theorem zetaZeroGapLiminf_nonneg : 0 ≤ zetaZeroGapLiminf := by
  rw [zetaZeroGapLiminf_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [zetaZeroNormalizedGap_nonneg_eventually] with n hn
  exact EReal.coe_nonneg.mpr hn

/-! ### 2. Logarithmic and Asymptotic Helpers -/

private lemma tendsto_natAddOne : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds

private lemma tendsto_log_natAddOne :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natAddOne

private lemma tendsto_log_zetaZeroPosOrd_div_log :
    Tendsto (fun n : ℕ ↦ Real.log (Complex.zetaZeroPosOrd n) / Real.log ((n : ℝ) + 1))
      atTop (𝓝 1) := by
  have hlog_err :
      Tendsto (fun n : ℕ ↦
        Real.log (Complex.zetaZeroPosOrd n /
          (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))))
        atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp Complex.tendsto_zetaZeroPosOrd_div
    rw [Real.log_one] at h
    exact h
  have hlogn_inv : Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_log_natAddOne
  have h1 :
      Tendsto (fun n : ℕ ↦
        Real.log (Complex.zetaZeroPosOrd n /
          (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))) /
          Real.log ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlog_err.mul hlogn_inv
  have h2 : Tendsto (fun n : ℕ ↦ Real.log (2 * Real.pi) / Real.log ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hlogn_inv.const_mul (Real.log (2 * Real.pi))
  have h3 : Tendsto (fun n : ℕ ↦ Real.log (Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
    exact h.comp tendsto_log_natAddOne
  refine (by simpa using (((tendsto_const_nhds.add h2).sub h3).add h1) :
    Tendsto (fun n : ℕ ↦ 1 + Real.log (2 * Real.pi) / Real.log ((n : ℝ) + 1) -
      Real.log (Real.log ((n : ℝ) + 1)) / Real.log ((n : ℝ) + 1) +
      Real.log (Complex.zetaZeroPosOrd n /
        (2 * Real.pi * ((n : ℝ) + 1) / Real.log ((n : ℝ) + 1))) /
        Real.log ((n : ℝ) + 1)) atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have ht : 0 < Complex.zetaZeroPosOrd n := Complex.zetaZeroPosOrd_pos n
  have hn1 : 0 < (n : ℝ) + 1 := by positivity
  have hlogn : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  rw [Real.log_div ht.ne' (by positivity), Real.log_div (by positivity) hlogn.ne',
    Real.log_mul (by positivity) hn1.ne']
  field_simp [hlogn.ne']
  ring

private lemma tendsto_log_div_log_zetaZeroPosOrd :
    Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n))
      atTop (𝓝 1) := by
  simpa [inv_div] using tendsto_log_zetaZeroPosOrd_div_log.inv₀ one_ne_zero

private lemma sum_Ico_sub (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ n ∈ Finset.Ico N M, (f (n + 1) - f n) = f M - f N := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]
    ring

private lemma zetaZeroPosOrd_gap_eq {n : ℕ} (ht : 1 < Complex.zetaZeroPosOrd n) (hn : 1 ≤ n) :
    Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n =
      zetaZeroNormalizedGap n *
        (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) *
        (2 * Real.pi / Real.log ((n : ℝ) + 1)) := by
  have hlogt : 0 < Real.log (Complex.zetaZeroPosOrd n) := Real.log_pos ht
  have hlogn : 0 < Real.log ((n : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
  rw [zetaZeroNormalizedGap_def]
  field_simp [hlogt.ne', hlogn.ne', Real.pi_pos.ne']

private lemma tendsto_natCast_sub_div_add_one (N : ℕ) :
    Tendsto (fun M : ℕ ↦ ((M : ℝ) - (N : ℝ)) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun M : ℕ ↦ ((N : ℝ) + 1) * ((M : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natAddOne).const_mul ((N : ℝ) + 1)
  refine (by simpa using tendsto_const_nhds.sub h0 :
    Tendsto (fun M : ℕ ↦ 1 - ((N : ℝ) + 1) * ((M : ℝ) + 1)⁻¹) atTop (𝓝 1)).congr' ?_
  filter_upwards with M
  field_simp [(by positivity : (M : ℝ) + 1 ≠ 0)]
  ring

private lemma tendsto_natCast_div_add_one :
    Tendsto (fun M : ℕ ↦ (M : ℝ) / ((M : ℝ) + 1)) atTop (𝓝 1) := by
  simpa using tendsto_natCast_sub_div_add_one 0

private lemma tendsto_id_div_log_pow (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x / Real.log x ^ k) atTop atTop := by
  have h0 : Tendsto (fun x : ℝ ↦ Real.log x ^ k / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 k one_ne_zero
  have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ k / x := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (pow_pos (Real.log_pos hx) k) (by linarith)
  exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 hpos)).congr
    fun x ↦ inv_div _ _

private lemma tendsto_log_natCast_div_log_add_one :
    Tendsto (fun M : ℕ ↦ Real.log (M : ℝ) / Real.log ((M : ℝ) + 1)) atTop (𝓝 1) := by
  have hdiff : Tendsto (fun x : ℝ ↦ Real.log (x + 1) - Real.log x) atTop (𝓝 0) :=
    Real.tendsto_log_comp_add_sub_log 1
  have hdiv : Tendsto (fun M : ℕ ↦
      (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) / Real.log ((M : ℝ) + 1)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      (hdiff.comp tendsto_natCast_atTop_atTop).mul
        (tendsto_inv_atTop_zero.comp tendsto_log_natAddOne)
  refine (by simpa using tendsto_const_nhds.sub hdiv :
    Tendsto (fun M : ℕ ↦ 1 - (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) / Real.log ((M : ℝ) + 1))
      atTop (𝓝 1)).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hlogM1 : Real.log ((M : ℝ) + 1) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))).ne'
  field_simp [hlogM1]
  ring

private lemma tendsto_log_natAddOne_div_log_floor :
    Tendsto
      (fun M : ℕ ↦
        Real.log ((M : ℝ) + 1) /
          Real.log ((Nat.floor ((M : ℝ) / Real.log (M : ℝ) ^ 2) : ℕ) : ℝ))
      atTop (𝓝 1) := by
  let K : ℕ → ℕ := fun M ↦ Nat.floor ((M : ℝ) / Real.log (M : ℝ) ^ 2)
  have hK_atTop : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.log (M : ℝ) ^ 2) atTop atTop :=
    (tendsto_id_div_log_pow 2).comp tendsto_natCast_atTop_atTop
  have hlo :
      Tendsto
        (fun M : ℕ ↦
          Real.log ((1 / 2 : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 2)) / Real.log ((M : ℝ) + 1))
        atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun M : ℕ ↦ Real.log (1 / 2 : ℝ) / Real.log ((M : ℝ) + 1))
        atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_atTop_zero.comp tendsto_log_natAddOne).const_mul (Real.log (1 / 2 : ℝ))
    have hloglog : Tendsto (fun M : ℕ ↦ Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ))
        atTop (𝓝 0) := by
      have h : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop (1 : ℝ) 0 1 one_ne_zero
      exact h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    have hsub := (hlog1.add tendsto_log_natCast_div_log_add_one).sub
      ((hloglog.mul tendsto_log_natCast_div_log_add_one).const_mul 2)
    refine (by simpa using hsub :
      Tendsto (fun M : ℕ ↦
        Real.log (1 / 2 : ℝ) / Real.log ((M : ℝ) + 1) +
          Real.log (M : ℝ) / Real.log ((M : ℝ) + 1) -
          2 * (Real.log (Real.log (M : ℝ)) / Real.log (M : ℝ) *
            (Real.log (M : ℝ) / Real.log ((M : ℝ) + 1)))) atTop (𝓝 1)).congr' ?_
    filter_upwards [eventually_ge_atTop 3] with M hM
    have hMpos : 0 < (M : ℝ) := by positivity
    have hlogM : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlogM1 : Real.log ((M : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))).ne'
    rw [Real.log_mul (by norm_num) (div_pos hMpos (sq_pos_of_pos hlogM)).ne',
      Real.log_div hMpos.ne' (sq_pos_of_pos hlogM).ne', Real.log_pow]
    push_cast
    field_simp [hlogM.ne', hlogM1]
    ring
  have hlogK_ratio :
      Tendsto (fun M : ℕ ↦ Real.log (K M : ℝ) / Real.log ((M : ℝ) + 1)) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
    · filter_upwards [hK_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
        eventually_ge_atTop 3] with M hKM hM
      have hlogM1 : 0 < Real.log ((M : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))
      have hhalf_pos : 0 < (1 / 2 : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 2) := by linarith
      have hhalf_le : (1 / 2 : ℝ) * ((M : ℝ) / Real.log (M : ℝ) ^ 2) ≤ (K M : ℝ) := by
        have hlt := Nat.sub_one_lt_floor ((M : ℝ) / Real.log (M : ℝ) ^ 2)
        change (M : ℝ) / Real.log (M : ℝ) ^ 2 - 1 < (K M : ℝ) at hlt
        linarith
      exact div_le_div_of_nonneg_right (Real.log_le_log hhalf_pos hhalf_le) hlogM1.le
    · filter_upwards [hK_atTop.eventually (eventually_ge_atTop (4 : ℝ)),
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
          (eventually_ge_atTop (1 : ℝ)),
        eventually_ge_atTop 3] with M hKM hlogM_ge hM
      have hlogM1 : 0 < Real.log ((M : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))
      have hK_ge2 : 2 ≤ K M := Nat.le_floor (by linarith)
      have hK_pos : 0 < (K M : ℝ) := by exact_mod_cast (by omega : 0 < K M)
      have hlogM_ge' : 1 ≤ Real.log (M : ℝ) := hlogM_ge
      have hsq_ge1 : 1 ≤ Real.log (M : ℝ) ^ 2 := by nlinarith
      have hK_le : (K M : ℝ) ≤ (M : ℝ) + 1 := by
        have hfl := Nat.floor_le (show 0 ≤ (M : ℝ) / Real.log (M : ℝ) ^ 2 by linarith)
        change (K M : ℝ) ≤ (M : ℝ) / Real.log (M : ℝ) ^ 2 at hfl
        have hdiv_le : (M : ℝ) / Real.log (M : ℝ) ^ 2 ≤ (M : ℝ) :=
          div_le_self (by positivity) hsq_ge1
        linarith
      exact (div_le_one hlogM1).mpr (Real.log_le_log hK_pos hK_le)
  simpa [inv_div] using hlogK_ratio.inv₀ one_ne_zero

private lemma exists_real_gt_one_lt_of_one_lt {x : EReal} (hx : 1 < x) :
    ∃ r : ℝ, 1 < r ∧ (r : EReal) < x := by
  induction x using EReal.rec with
  | bot => simp at hx
  | coe y =>
    have hy : (1 : ℝ) < y := EReal.coe_lt_coe_iff.mp hx
    refine ⟨(1 + y) / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩
  | top => exact ⟨2, by norm_num, EReal.coe_lt_top 2⟩

private lemma exists_real_Ioo_gt_of_lt_one {x : EReal} (hx : x < 1) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ x < (r : EReal) := by
  induction x using EReal.rec with
  | bot => exact ⟨1 / 2, by norm_num, by norm_num, EReal.bot_lt_coe (1 / 2)⟩
  | coe y =>
    have hy : y < (1 : ℝ) := EReal.coe_lt_coe_iff.mp hx
    refine ⟨(1 + max y 0) / 2, by linarith [le_max_right y 0],
      by linarith [max_lt hy zero_lt_one], EReal.coe_lt_coe_iff.mpr ?_⟩
    linarith [le_max_left y 0]
  | top => simp at hx

private lemma sum_Ico_inv_log_add_one_le {N M : ℕ} (hN2 : 2 ≤ N) (hNM : N ≤ M)
    (hlogM_ge : 1 ≤ Real.log (M : ℝ))
    (hKM_ge : max (N : ℝ) 2 ≤ (M : ℝ) / Real.log (M : ℝ) ^ 2) :
    ∑ n ∈ Finset.Ico N M, 1 / Real.log ((n : ℝ) + 1) ≤
      ((M : ℝ) / Real.log (M : ℝ) ^ 2) / Real.log 2 +
        (M : ℝ) / Real.log ((Nat.floor ((M : ℝ) / Real.log (M : ℝ) ^ 2) : ℕ) : ℝ) := by
  let K : ℕ := Nat.floor ((M : ℝ) / Real.log (M : ℝ) ^ 2)
  have hM2 : 2 ≤ M := hN2.trans hNM
  have hNK : N ≤ K := Nat.le_floor ((le_max_left (N : ℝ) 2).trans hKM_ge)
  have hK2 : 2 ≤ K := Nat.le_floor ((le_max_right (N : ℝ) 2).trans hKM_ge)
  have hKM : K ≤ M := Nat.floor_le_of_le (by
    have hsq : 1 ≤ Real.log (M : ℝ) ^ 2 := by nlinarith
    exact div_le_self (by positivity) hsq)
  have hlogK : 0 < Real.log (K : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < K))
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum1 :
      ∑ n ∈ Finset.Ico N K, 1 / Real.log ((n : ℝ) + 1) ≤
        ((M : ℝ) / Real.log (M : ℝ) ^ 2) / Real.log 2 := by
    have hle_const : ∀ n ∈ Finset.Ico N K, 1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log 2 := by
      intro n hn
      have hn2 : 2 ≤ n := hN2.trans (Finset.mem_Ico.mp hn).1
      have hle2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ n + 1)
      exact div_le_div_of_nonneg_left zero_le_one hlog2 (Real.log_le_log zero_lt_two hle2)
    calc ∑ n ∈ Finset.Ico N K, 1 / Real.log ((n : ℝ) + 1)
        ≤ ∑ _ ∈ Finset.Ico N K, 1 / Real.log 2 := Finset.sum_le_sum hle_const
      _ = ((K - N : ℕ) : ℝ) / Real.log 2 := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (K : ℝ) / Real.log 2 := by
          gcongr; exact_mod_cast Nat.sub_le K N
      _ ≤ ((M : ℝ) / Real.log (M : ℝ) ^ 2) / Real.log 2 := by
          gcongr
          exact Nat.floor_le (div_nonneg (by positivity) (sq_nonneg _))
  have hsum2 :
      ∑ n ∈ Finset.Ico K M, 1 / Real.log ((n : ℝ) + 1) ≤ (M : ℝ) / Real.log (K : ℝ) := by
    have hle_const : ∀ n ∈ Finset.Ico K M,
        1 / Real.log ((n : ℝ) + 1) ≤ 1 / Real.log (K : ℝ) := by
      intro n hn
      have hKn : K ≤ n := (Finset.mem_Ico.mp hn).1
      have hKpos : 0 < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
      have hKle : (K : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (by omega : K ≤ n + 1)
      exact div_le_div_of_nonneg_left zero_le_one hlogK (Real.log_le_log hKpos hKle)
    calc ∑ n ∈ Finset.Ico K M, 1 / Real.log ((n : ℝ) + 1)
        ≤ ∑ _ ∈ Finset.Ico K M, 1 / Real.log (K : ℝ) := Finset.sum_le_sum hle_const
      _ = ((M - K : ℕ) : ℝ) / Real.log (K : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
      _ ≤ (M : ℝ) / Real.log (K : ℝ) := by
          gcongr; exact_mod_cast Nat.sub_le M K
  rw [← Finset.sum_Ico_consecutive (fun n ↦ 1 / Real.log ((n : ℝ) + 1)) hNK hKM]
  exact add_le_add hsum1 hsum2

/-! ### 3. Main Trivial Bounds: `μ ≤ 1 ≤ λ` -/

/-- Unconditional upper bound on the normalized zero-gap limit inferior: `μ ≤ 1`. -/
theorem zetaZeroGapLiminf_le_one : zetaZeroGapLiminf ≤ 1 := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr1, hr⟩ := exists_real_gt_one_lt_of_one_lt hlt
  have hgap_ev : ∀ᶠ n : ℕ in atTop, r < zetaZeroNormalizedGap n := by
    have hev := Filter.eventually_lt_of_lt_liminf (by simpa [zetaZeroGapLiminf_def] using hr)
    exact hev.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  let q : ℝ := (1 + r) / 2
  have hq1 : 1 < q := by dsimp only [q]; linarith
  have hqr : q < r := by dsimp only [q]; linarith
  have hq_pos : 0 < q := by linarith
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      q / r ≤ Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n) :=
    tendsto_log_div_log_zetaZeroPosOrd.eventually (eventually_ge_nhds (by
      rw [div_lt_one (by linarith : 0 < r)]; exact hqr))
  have hstep_ev : ∀ᶠ n : ℕ in atTop,
      q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) ≤
        Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n := by
    filter_upwards [hgap_ev, hlog_ev, eventually_ge_atTop 2,
      Complex.tendsto_zetaZeroPosOrd_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
      with n hgn hln hn2 htn
    have hlogn : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    rw [zetaZeroPosOrd_gap_eq htn (by omega)]
    have h1 : q ≤ r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) := by
      calc q = r * (q / r) := by field_simp [(by linarith : r ≠ 0)]
        _ ≤ r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) :=
            mul_le_mul_of_nonneg_left hln (by linarith)
    have h2 : r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) ≤
        zetaZeroNormalizedGap n *
          (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) :=
      mul_le_mul_of_nonneg_right hgn.le (div_nonneg hlogn.le (Real.log_pos htn).le)
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (div_nonneg (by positivity) hlogn.le)
  rw [eventually_atTop] at hstep_ev
  obtain ⟨N₀, hN₀⟩ := hstep_ev
  let N : ℕ := max N₀ 2
  have hbound : ∀ᶠ M : ℕ in atTop,
      q * (((M : ℝ) - (N : ℝ)) / ((M : ℝ) + 1)) ≤
        Complex.zetaZeroPosOrd M / (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) := by
    filter_upwards [eventually_ge_atTop N] with M hNM
    have hM2 : 2 ≤ M := (le_max_right N₀ 2).trans hNM
    have hlogM : 0 < Real.log ((M : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))
    have hsum_step :
        ∑ n ∈ Finset.Ico N M, q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) ≤
          Complex.zetaZeroPosOrd M - Complex.zetaZeroPosOrd N := by
      rw [← sum_Ico_sub Complex.zetaZeroPosOrd hNM]
      exact Finset.sum_le_sum fun n hn ↦
        hN₀ n ((le_max_left N₀ 2).trans (Finset.mem_Ico.mp hn).1)
    have hsum_low :
        q * (2 * Real.pi * (((M : ℝ) - (N : ℝ)) / Real.log ((M : ℝ) + 1))) ≤
          ∑ n ∈ Finset.Ico N M, q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) := by
      have hle_const : ∀ n ∈ Finset.Ico N M,
          q * (2 * Real.pi / Real.log ((M : ℝ) + 1)) ≤
            q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) := by
        intro n hn
        have hn_mem := Finset.mem_Ico.mp hn
        have hn2 : 2 ≤ n := (le_max_right N₀ 2).trans hn_mem.1
        have hlogn : 0 < Real.log ((n : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
        have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log ((M : ℝ) + 1) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_mem.2.le 1)
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_left (by positivity) hlogn hlog_le) hq_pos.le
      calc q * (2 * Real.pi * (((M : ℝ) - (N : ℝ)) / Real.log ((M : ℝ) + 1)))
          = ((M - N : ℕ) : ℝ) * (q * (2 * Real.pi / Real.log ((M : ℝ) + 1))) := by
            rw [Nat.cast_sub hNM]; ring
        _ = ∑ _ ∈ Finset.Ico N M, q * (2 * Real.pi / Real.log ((M : ℝ) + 1)) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ n ∈ Finset.Ico N M, q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) :=
            Finset.sum_le_sum hle_const
    have htM : q * (2 * Real.pi * (((M : ℝ) - (N : ℝ)) / Real.log ((M : ℝ) + 1))) ≤
        Complex.zetaZeroPosOrd M := by
      linarith [hsum_low, hsum_step, Complex.zetaZeroPosOrd_pos N]
    have hden : 0 < 2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1) := by positivity
    have heq : q * (((M : ℝ) - (N : ℝ)) / ((M : ℝ) + 1)) =
        (q * (2 * Real.pi * (((M : ℝ) - (N : ℝ)) / Real.log ((M : ℝ) + 1)))) /
          (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) := by
      field_simp [hlogM.ne', Real.pi_pos.ne', (by positivity : (M : ℝ) + 1 ≠ 0)]
    rw [heq]
    exact div_le_div_of_nonneg_right htM hden.le
  have hlhs : Tendsto (fun M : ℕ ↦ q * (((M : ℝ) - (N : ℝ)) / ((M : ℝ) + 1))) atTop (𝓝 q) := by
    simpa using (tendsto_natCast_sub_div_add_one N).const_mul q
  have hq_le : q ≤ 1 := le_of_tendsto_of_tendsto hlhs Complex.tendsto_zetaZeroPosOrd_div hbound
  linarith

/-- Unconditional lower bound on the normalized zero-gap limit superior: `1 ≤ λ`. -/
theorem one_le_zetaZeroGapLimsup : 1 ≤ zetaZeroGapLimsup := by
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r, hr0, hr1, hr⟩ := exists_real_Ioo_gt_of_lt_one hlt
  have hgap_ev : ∀ᶠ n : ℕ in atTop, zetaZeroNormalizedGap n < r := by
    have hev := Filter.eventually_lt_of_limsup_lt (by simpa [zetaZeroGapLimsup_def] using hr)
    exact hev.mono fun n hn ↦ EReal.coe_lt_coe_iff.mp hn
  let q : ℝ := (1 + r) / 2
  have hrq : r < q := by dsimp only [q]; linarith
  have hq1 : q < 1 := by dsimp only [q]; linarith
  have hlog_ev : ∀ᶠ n : ℕ in atTop,
      Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n) ≤ q / r :=
    tendsto_log_div_log_zetaZeroPosOrd.eventually (eventually_le_nhds (by
      rw [one_lt_div hr0]; exact hrq))
  have hstep_ev : ∀ᶠ n : ℕ in atTop,
      Complex.zetaZeroPosOrd (n + 1) - Complex.zetaZeroPosOrd n ≤
        q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) := by
    filter_upwards [hgap_ev, hlog_ev, eventually_ge_atTop 2,
      Complex.tendsto_zetaZeroPosOrd_atTop.eventually (eventually_gt_atTop (1 : ℝ))]
      with n hgn hln hn2 htn
    have hlogn : 0 < Real.log ((n : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    rw [zetaZeroPosOrd_gap_eq htn (by omega)]
    have h1 : zetaZeroNormalizedGap n *
          (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) ≤
        r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) :=
      mul_le_mul_of_nonneg_right hgn.le (div_nonneg hlogn.le (Real.log_pos htn).le)
    have h2 : r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n)) ≤ q := by
      calc r * (Real.log ((n : ℝ) + 1) / Real.log (Complex.zetaZeroPosOrd n))
          ≤ r * (q / r) := mul_le_mul_of_nonneg_left hln hr0.le
        _ = q := by field_simp [hr0.ne']
    exact mul_le_mul_of_nonneg_right (h1.trans h2) (div_nonneg (by positivity) hlogn.le)
  rw [eventually_atTop] at hstep_ev
  obtain ⟨N₀, hN₀⟩ := hstep_ev
  let N : ℕ := max N₀ 2
  let K : ℕ → ℕ := fun M ↦ Nat.floor ((M : ℝ) / Real.log (M : ℝ) ^ 2)
  have hK_atTop : Tendsto (fun M : ℕ ↦ (M : ℝ) / Real.log (M : ℝ) ^ 2) atTop atTop :=
    (tendsto_id_div_log_pow 2).comp tendsto_natCast_atTop_atTop
  have hbound : ∀ᶠ M : ℕ in atTop,
      Complex.zetaZeroPosOrd M / (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) ≤
        Complex.zetaZeroPosOrd N / (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) +
          q * ((1 / Real.log 2) * ((M : ℝ) / ((M : ℝ) + 1)) *
            (Real.log ((M : ℝ) + 1) / Real.log (M : ℝ)) * (Real.log (M : ℝ))⁻¹ +
            ((M : ℝ) / ((M : ℝ) + 1)) * (Real.log ((M : ℝ) + 1) / Real.log (K M : ℝ))) := by
    filter_upwards [hK_atTop.eventually (eventually_ge_atTop (max (N : ℝ) 2)),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop N] with M hKM_ge hlogM_ge hNM
    have hM2 : 2 ≤ M := (le_max_right N₀ 2).trans hNM
    have hlogM : 0 < Real.log (M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M))
    have hlogM1 : 0 < Real.log ((M : ℝ) + 1) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < M + 1))
    have hK2 : 2 ≤ K M := Nat.le_floor ((le_max_right (N : ℝ) 2).trans hKM_ge)
    have hlogK : 0 < Real.log (K M : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < K M))
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hsum_step :
        Complex.zetaZeroPosOrd M - Complex.zetaZeroPosOrd N ≤
          q * (2 * Real.pi) * ∑ n ∈ Finset.Ico N M, 1 / Real.log ((n : ℝ) + 1) := by
      rw [← sum_Ico_sub Complex.zetaZeroPosOrd hNM, Finset.mul_sum]
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hle := hN₀ n ((le_max_left N₀ 2).trans (Finset.mem_Ico.mp hn).1)
      linarith [show q * (2 * Real.pi / Real.log ((n : ℝ) + 1)) =
        q * (2 * Real.pi) * (1 / Real.log ((n : ℝ) + 1)) by ring]
    have hsum_tot := sum_Ico_inv_log_add_one_le (le_max_right N₀ 2) hNM hlogM_ge hKM_ge
    have hq_nonneg : 0 ≤ q := by linarith
    have htM : Complex.zetaZeroPosOrd M ≤ Complex.zetaZeroPosOrd N +
        q * (2 * Real.pi) *
          (((M : ℝ) / Real.log (M : ℝ) ^ 2) / Real.log 2 + (M : ℝ) / Real.log (K M : ℝ)) := by
      have hmul := mul_le_mul_of_nonneg_left hsum_tot
        (mul_nonneg hq_nonneg (by positivity : 0 ≤ 2 * Real.pi))
      linarith
    have hden : 0 < 2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1) := by positivity
    have hdiv := div_le_div_of_nonneg_right htM hden.le
    refine hdiv.trans_eq ?_
    field_simp [hlogM.ne', hlogM1.ne', hlogK.ne', hlog2.ne', Real.pi_pos.ne',
      (by positivity : (M : ℝ) + 1 ≠ 0)]
  have hterm0 : Tendsto
      (fun M : ℕ ↦
        Complex.zetaZeroPosOrd N / (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)))
      atTop (𝓝 0) := by
    have hden_atTop :
        Tendsto (fun M : ℕ ↦ 2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1))
          atTop atTop := by
      have h1 : Tendsto (fun M : ℕ ↦ ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) atTop atTop :=
        ((tendsto_id_div_log_pow 1).comp tendsto_natAddOne).congr fun M ↦ by simp [pow_one]
      exact (h1.const_mul_atTop (by positivity : 0 < 2 * Real.pi)).congr fun M ↦ by ring
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero.comp hden_atTop).const_mul (Complex.zetaZeroPosOrd N)
  have hterm1 : Tendsto (fun M : ℕ ↦
      (1 / Real.log 2) * ((M : ℝ) / ((M : ℝ) + 1)) *
        (Real.log ((M : ℝ) + 1) / Real.log (M : ℝ)) * (Real.log (M : ℝ))⁻¹) atTop (𝓝 0) := by
    have hlogM1_div_M :
        Tendsto (fun M : ℕ ↦ Real.log ((M : ℝ) + 1) / Real.log (M : ℝ)) atTop (𝓝 1) := by
      simpa [inv_div] using tendsto_log_natCast_div_log_add_one.inv₀ one_ne_zero
    have hlogM_inv : Tendsto (fun M : ℕ ↦ (Real.log (M : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    simpa using
      (((tendsto_const_nhds.mul tendsto_natCast_div_add_one).mul hlogM1_div_M).mul hlogM_inv)
  have hterm2 : Tendsto (fun M : ℕ ↦
      ((M : ℝ) / ((M : ℝ) + 1)) * (Real.log ((M : ℝ) + 1) / Real.log (K M : ℝ)))
      atTop (𝓝 1) := by
    simpa using tendsto_natCast_div_add_one.mul tendsto_log_natAddOne_div_log_floor
  have hrhs : Tendsto (fun M : ℕ ↦
      Complex.zetaZeroPosOrd N / (2 * Real.pi * ((M : ℝ) + 1) / Real.log ((M : ℝ) + 1)) +
        q * ((1 / Real.log 2) * ((M : ℝ) / ((M : ℝ) + 1)) *
          (Real.log ((M : ℝ) + 1) / Real.log (M : ℝ)) * (Real.log (M : ℝ))⁻¹ +
          ((M : ℝ) / ((M : ℝ) + 1)) * (Real.log ((M : ℝ) + 1) / Real.log (K M : ℝ))))
      atTop (𝓝 q) := by
    simpa using hterm0.add ((hterm1.add hterm2).const_mul q)
  have h1_le : 1 ≤ q := le_of_tendsto_of_tendsto Complex.tendsto_zetaZeroPosOrd_div hrhs hbound
  linarith

/-- Combined trivial bounds on the normalized consecutive zero-gap limits: `μ ≤ 1 ≤ λ`. -/
theorem zetaZeroGapLiminf_le_one_le_zetaZeroGapLimsup :
    zetaZeroGapLiminf ≤ 1 ∧ 1 ≤ zetaZeroGapLimsup :=
  ⟨zetaZeroGapLiminf_le_one, one_le_zetaZeroGapLimsup⟩

end Papers.arxiv_2201_10676

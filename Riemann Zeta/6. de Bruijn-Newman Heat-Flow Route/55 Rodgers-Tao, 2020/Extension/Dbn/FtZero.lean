/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Dbn.Ft
public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order

/-!
# `F_κ` has a zero (milestone B7, main part)

If `F_κ` had no zeros, then, being entire of order at most `2`, it would satisfy `F_κ = e^P` with
`deg P ≤ 2`, by the Hadamard factorization (PNT+). On the real axis, `1 ≤ F_κ(σ) ≤ F_κ(0)` for
`σ ≥ 0`; hence `Re P(σ) = log F_κ(σ)` is a real polynomial of degree at most `2` that is bounded
on `[0, ∞)`, and therefore constant. But `F_κ(1) < F_κ(0)`.
-/

@[expose] public section

open Complex Complex.Hadamard Set Filter Topology Polynomial

noncomputable section

namespace DBN

/-! ### Zero-free entire functions -/

/-- A zero-free entire function has no zero indices in its divisor. -/
lemma isEmpty_divisorZeroIndex₀ {f : ℂ → ℂ} (hf : Differentiable ℂ f) (h : ∀ z, f z ≠ 0) :
    IsEmpty (divisorZeroIndex₀ f univ) := by
  have hM : MeromorphicOn f univ := fun w _ ↦ (hf.analyticAt w).meromorphicAt
  have hD : ∀ z, MeromorphicOn.divisor f univ z = 0 := by
    intro z
    rw [MeromorphicOn.divisor_apply hM (mem_univ z), (hf.analyticAt z).meromorphicOrderAt_eq,
      (analyticOrderAt_eq_zero (f := f) (z₀ := z)).mpr (Or.inr (h z))]
    simp
  exact ⟨fun p ↦ divisorZeroIndex₀_val_mem_divisor_support p (hD _)⟩

/-! ### Growth: `F_κ` has order at most `2` -/

/-- `‖F_κ(s)‖ ≤ e^{(2 − Re s)²/κ} Σ (n+1)^{−2}`. -/
lemma norm_Ft_le {κ : ℝ} (hκ : 0 < κ) (s : ℂ) :
    ‖Ft κ s‖ ≤ Real.exp ((-s.re + 2) ^ 2 / κ) * ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) := by
  rw [Ft_eq_tsum]
  refine tsum_of_norm_bounded (summable_rpow_neg_two.hasSum.mul_left _) (fun n ↦ ?_)
  rw [norm_fT]
  exact cF_mul_rpow_le hκ (-s.re) n

lemma entireOfOrderAtMost_two_Ft {κ : ℝ} (hκ : 0 < κ) : EntireOfOrderAtMost 2 (Ft κ) := by
  refine EntireOfOrderAtMost.of_norm_le_exp (differentiable_Ft' hκ) ?_
  set S := ∑' n : ℕ, ((n : ℝ) + 1) ^ (-2 : ℝ) with hS
  have hS0 : 0 < S := summable_rpow_neg_two.tsum_pos
    (fun n ↦ Real.rpow_nonneg (by linarith [one_le_succ n]) _) 0 (by norm_num)
  refine ⟨4 / κ + S, by positivity, fun z ↦ ?_⟩
  rw [Real.rpow_two]
  have hN := norm_nonneg z
  have hre : (-z.re + 2) ^ 2 ≤ 4 * (1 + ‖z‖) ^ 2 := by
    obtain ⟨h3, h4⟩ := abs_le.mp (Complex.abs_re_le_norm z)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * ‖z‖ + z.re)
      (by linarith : (0 : ℝ) ≤ 4 + 2 * ‖z‖ - z.re)]
  have h1 : 1 ≤ (1 + ‖z‖) ^ 2 := by nlinarith
  calc ‖Ft κ z‖ ≤ Real.exp ((-z.re + 2) ^ 2 / κ) * S := norm_Ft_le hκ z
    _ ≤ Real.exp (4 / κ * (1 + ‖z‖) ^ 2) * Real.exp (S * (1 + ‖z‖) ^ 2) := by
        refine mul_le_mul (Real.exp_le_exp.mpr ?_) ?_ hS0.le (Real.exp_pos _).le
        · rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right hre hκ.le
        · calc S ≤ S * (1 + ‖z‖) ^ 2 := le_mul_of_one_le_right hS0.le h1
            _ ≤ Real.exp (S * (1 + ‖z‖) ^ 2) := by
                linarith [Real.add_one_le_exp (S * (1 + ‖z‖) ^ 2)]
    _ = Real.exp ((4 / κ + S) * (1 + ‖z‖) ^ 2) := by rw [← Real.exp_add]; ring_nf

/-! ### The real axis -/

/-- `F_κ` on the real axis: `Σ c_n (n+1)^{−σ}`. -/
def FR (κ σ : ℝ) : ℝ := ∑' n : ℕ, cF κ n * ((n : ℝ) + 1) ^ (-σ)

lemma Ft_ofReal (κ σ : ℝ) : Ft κ σ = (FR κ σ : ℂ) := by
  rw [Ft_eq_tsum, FR, Complex.ofReal_tsum]
  congr! 1
  funext n
  rw [fT, Complex.ofReal_mul, Complex.ofReal_cpow (by linarith [one_le_succ n]) (-σ)]
  push_cast
  ring_nf

lemma cF_zero (κ : ℝ) : cF κ 0 = 1 := by simp [cF]

lemma one_le_FR {κ : ℝ} (hκ : 0 < κ) (σ : ℝ) : 1 ≤ FR κ σ := by
  rw [FR]
  have h := (summable_cF_mul_rpow hκ (-σ)).le_tsum 0
    (fun n _ ↦ mul_nonneg (cF_pos κ n).le (Real.rpow_nonneg (by linarith [one_le_succ n]) _))
  simpa [cF_zero] using h

lemma FR_le {κ : ℝ} (hκ : 0 < κ) {σ : ℝ} (hσ : 0 ≤ σ) : FR κ σ ≤ FR κ 0 := by
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (summable_cF_mul_rpow hκ (-σ))
    (summable_cF_mul_rpow hκ (-0))
  apply mul_le_mul_of_nonneg_left _ (cF_pos κ n).le
  exact Real.rpow_le_rpow_of_exponent_le (one_le_succ n) (by linarith)

lemma FR_one_lt {κ : ℝ} (hκ : 0 < κ) : FR κ 1 < FR κ 0 := by
  refine Summable.tsum_lt_tsum (i := 1) (fun n ↦ ?_) ?_ (summable_cF_mul_rpow hκ (-1))
    (summable_cF_mul_rpow hκ (-0))
  · apply mul_le_mul_of_nonneg_left _ (cF_pos κ n).le
    exact Real.rpow_le_rpow_of_exponent_le (one_le_succ n) (by norm_num)
  · apply mul_lt_mul_of_pos_left _ (cF_pos κ 1)
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)

/-! ### Bounded real polynomials -/

lemma eq_zero_of_abs_mul_le {k M : ℝ} (h : ∀ N : ℝ, 1 ≤ N → |k| * N ≤ M) : k = 0 := by
  by_contra hk
  have hkpos : 0 < |k| := abs_pos.mpr hk
  have hk0 : |k| ≠ 0 := hkpos.ne'
  have hM : 0 ≤ M := le_trans (by positivity) (h 1 le_rfl)
  have hMk : 0 ≤ M / |k| := by positivity
  have h1 := h (M / |k| + 1) (by linarith)
  have e : |k| * (M / |k| + 1) = M + |k| := by field_simp
  linarith

/-- A real polynomial of degree at most `2` that is bounded on `[0, ∞)` is constant. -/
lemma quad_const {a b c B : ℝ} (h : ∀ x : ℝ, 0 ≤ x → |a + b * x + c * x ^ 2| ≤ B) :
    b = 0 ∧ c = 0 := by
  have hq : ∀ x : ℝ, 0 ≤ x → -B ≤ a + b * x + c * x ^ 2 ∧ a + b * x + c * x ^ 2 ≤ B :=
    fun x hx ↦ abs_le.mp (h x hx)
  -- `2 c N² = q(2N) − 2 q(N) + q(0)`.
  have hc : c = 0 := by
    refine eq_zero_of_abs_mul_le (M := 2 * B) (fun N hN ↦ ?_)
    obtain ⟨h0l, h0u⟩ := hq 0 le_rfl
    obtain ⟨h1l, h1u⟩ := hq N (by linarith)
    obtain ⟨h2l, h2u⟩ := hq (2 * N) (by linarith)
    have hu : c * N ^ 2 ≤ 2 * B := by linarith
    have hl : -(2 * B) ≤ c * N ^ 2 := by linarith
    have habs : |c| * N ^ 2 ≤ 2 * B := by
      have := abs_le.mpr ⟨hl, hu⟩
      rwa [abs_mul, abs_of_nonneg (sq_nonneg N)] at this
    have : |c| * N ≤ |c| * N ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) (abs_nonneg c)
    linarith
  subst hc
  -- `b N = q(N) − q(0)`.
  refine ⟨eq_zero_of_abs_mul_le (M := 2 * B) (fun N hN ↦ ?_), rfl⟩
  obtain ⟨h0l, h0u⟩ := hq 0 le_rfl
  obtain ⟨h1l, h1u⟩ := hq N (by linarith)
  have hu : b * N ≤ 2 * B := by linarith
  have hl : -(2 * B) ≤ b * N := by linarith
  have := abs_le.mpr ⟨hl, hu⟩
  rwa [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)] at this

/-! ### The zero -/

/-- **B7**: `F_κ` has a zero. -/
theorem exists_Ft_eq_zero' {κ : ℝ} (hκ : 0 < κ) : ∃ s : ℂ, Ft κ s = 0 := by
  by_contra hcon
  push Not at hcon
  have hd := differentiable_Ft' hκ
  have hnot : ∃ z, Ft κ z ≠ 0 := ⟨0, Ft_zero_ne_zero hκ⟩
  have hfl : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  obtain ⟨P, hdeg, hfac⟩ :=
    hadamard_factorization_of_order (by norm_num) hnot (entireOfOrderAtMost_two_Ft hκ)
  rw [hfl] at hdeg hfac
  have hord : analyticOrderNatAt (Ft κ) 0 = 0 := by
    have : analyticOrderAt (Ft κ) 0 = 0 :=
      (analyticOrderAt_eq_zero (f := Ft κ) (z₀ := 0)).mpr (Or.inr (hcon 0))
    simp [analyticOrderNatAt, this]
  have hE := isEmpty_divisorZeroIndex₀ hd hcon
  have hprod : ∀ z, divisorCanonicalProduct 2 (Ft κ) univ z = 1 := fun z ↦ tprod_empty
  have hexp : ∀ z, Ft κ z = cexp (P.eval z) := by
    intro z
    rw [hfac z, hord, pow_zero, mul_one, hprod, mul_one]
  -- `P(z) = c₀ + c₁ z + c₂ z²`.
  have hnat : P.natDegree < 3 := Nat.lt_succ_of_le (natDegree_le_of_degree_le hdeg)
  have hP : ∀ z, P.eval z = P.coeff 0 + P.coeff 1 * z + P.coeff 2 * z ^ 2 := by
    intro z
    rw [eval_eq_sum_range' hnat]
    simp [Finset.sum_range_succ]
  -- `Re P(σ) = log F_κ(σ)` on the real axis.
  have hre : ∀ σ : ℝ,
      Real.exp ((P.coeff 0).re + (P.coeff 1).re * σ + (P.coeff 2).re * σ ^ 2) = FR κ σ := by
    intro σ
    have h1 := congrArg norm (hexp σ)
    rw [Ft_ofReal, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zero_lt_one.trans_le (one_le_FR hκ σ)), Complex.norm_exp, hP] at h1
    rw [h1]
    congr! 1
    simp [Complex.add_re, Complex.mul_re, pow_two]
  have hbd : ∀ x : ℝ, 0 ≤ x →
      |(P.coeff 0).re + (P.coeff 1).re * x + (P.coeff 2).re * x ^ 2| ≤ Real.log (FR κ 0) := by
    intro x hx
    have hq := hre x
    have h1 : 1 ≤ FR κ x := one_le_FR hκ x
    have h2 : FR κ x ≤ FR κ 0 := FR_le hκ hx
    have hlog0 : 0 ≤ Real.log (FR κ 0) := Real.log_nonneg (one_le_FR hκ 0)
    rw [abs_le]
    constructor
    · have : Real.exp 0 ≤ Real.exp
          ((P.coeff 0).re + (P.coeff 1).re * x + (P.coeff 2).re * x ^ 2) := by
        rw [Real.exp_zero, hq]
        exact h1
      linarith [Real.exp_le_exp.mp this]
    · rw [← Real.exp_le_exp, hq, Real.exp_log (zero_lt_one.trans_le (one_le_FR hκ 0))]
      exact h2
  obtain ⟨hb, hc⟩ := quad_const hbd
  have e1 := hre 1
  have e0 := hre 0
  rw [hb, hc] at e1 e0
  simp only [zero_mul, add_zero, mul_one] at e1 e0
  linarith [FR_one_lt hκ]

end DBN

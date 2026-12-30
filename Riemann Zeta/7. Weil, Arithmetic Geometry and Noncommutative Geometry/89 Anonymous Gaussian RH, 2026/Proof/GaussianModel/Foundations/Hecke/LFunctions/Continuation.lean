-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.FunctionalEquation
import GaussianModel.Foundations.Hecke.LFunctions.ExponentialGrowth

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter Topology HeckeCharacters₂
open scoped ComplexOrder

variable {K : Type} [Field K] [NumberField K] {ψ φ : Hecke K} {s s' : ℂ} {m : ℕ} {τ : ℝ} {ξ E : ℂ → ℂ}

theorem IsPower.value (h : ψ.IsPower s) (n : ℕ) :
    ψ.χ (.span {((n * ψ.𝔪.absNorm + 1 : ℕ) : 𝓞 K)}) = exp (Module.finrank ℚ K * s * Real.log (n * ψ.𝔪.absNorm + 1)) := by
  rw [h _ (mt Ideal.span_singleton_eq_bot.1 (Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)))
    (coprime_of_sub (by simpa using ψ.𝔪.mul_mem_left n ψ.𝔪.absNorm_mem)), Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    ← ofReal_natCast, ofReal_cpow_eq (by positivity), Nat.cast_pow, Real.log_pow]
  push_cast; ring_nf

theorem IsPower.re (h : ψ.IsPower s) : s.re = 0 := by
  have n := ψ.ne_zero_iff.1 ((h.value 1).trans_ne (exp_ne_zero _))
  have := ψ.norm_eq _ n.1 n.2
  rw [h.value, norm_exp, Real.exp_eq_one_iff, re_mul_ofReal] at this
  simpa [Module.finrank_pos.ne'] using (mul_eq_zero.1 this).resolve_right (Real.log_pos (by simpa using ψ.absNorm_pos)).ne'

theorem IsPower.unique (h : ψ.IsPower s) (k : ψ.IsPower s') : s = s' := by
  by_contra ne
  have pos : (0 : ℝ) < ψ.𝔪.absNorm := mod_cast ψ.absNorm_pos
  have d := (((hasDerivAt_id' ((0 : ℝ) : ℂ)).const_mul (Module.finrank ℚ K * (s - s'))).cexp.comp_ofReal).eventually_ne (c := 1)
    (by simp [Module.finrank_pos.ne', sub_eq_zero, ne])
  have t := (Real.tendsto_log_comp_add_sub_log ψ.𝔪.absNorm).comp
    (tendsto_atTop_add_const_right _ 1 (tendsto_natCast_atTop_atTop.atTop_mul_const pos))
  obtain ⟨n, e⟩ := ((tendsto_nhdsWithin_iff.2 ⟨t, .of_forall fun n =>
    sub_ne_zero.2 (Real.log_lt_log (by positivity) (lt_add_of_pos_right _ pos)).ne'⟩).eventually d).exists
  have v (n) := (h.value n).symm.trans (k.value n)
  have w := v (n + 1)
  rw [Nat.cast_succ, add_one_mul, add_right_comm] at w
  simp only [Function.comp, ofReal_sub, mul_sub, sub_mul, exp_sub, v, w] at e
  simp at e

theorem one_induces (h : ψ.IsPower 0) : Induces 1 ψ := ⟨le_top, fun 𝔞 c => by
  obtain rfl | n := eq_or_ne 𝔞 ⊥
  exacts [by simp, by simp [one_χ n, h _ n c]]⟩

theorem one_series (h : 1 < s.re) : (1 : Hecke K).series s = dedekindZeta K s := by
  refine (((1 : Hecke K).summable_term h).hasSum.tsum_fiberwise Ideal.absNorm).tsum_eq.symm.trans (tsum_congr fun n => ?_)
  rw [tsum_congr (g := fun _ => ((n : ℂ) ^ s)⁻¹), tsum_const, LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h), nsmul_eq_mul]; rfl
  rintro ⟨𝔞, rfl⟩
  by_cases z : 𝔞 = ⊥ <;> simp [term_apply, one_χ, z, ne_zero_of_one_lt_re h]

theorem mild_term (ψ : Hecke K) (𝔞) : Mild (ψ.term · 𝔞) :=
  ((Mild.const (ψ.χ 𝔞)).mul (.exp (-Real.log 𝔞.absNorm))).congr fun s => by rw [term_eq]; ring_nf

theorem IsPower.pole (h : ψ.IsPower (s - 1)) : ∃ c ≠ 0, Tendsto (fun x : ℝ => x * ψ.series (s + x)) (𝓝[>] 0) (𝓝 c) := by
  have i := one_induces (ψ := ψ.twist (-s.im)) (by convert (ψ.twist_isPower _).2 h; apply Complex.ext; simpa using h.re.symm; simp)
  have z := (tendsto_sub_one_mul_dedekindZeta_nhdsGT K).comp (f := (1 + ·)) (x := 𝓝[>] 0) (by simp [Tendsto])
  have c := ((Mild.prod (ψ.twist (-s.im)).bad fun v => (Mild.const 1).sub (mild_term 1 v.asIdeal)).1.continuous.comp
    (f := fun x : ℝ => (1 + x : ℂ)) (by fun_prop)).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  refine ⟨_, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun v _ => sub_ne_zero.2 fun e => ?_)
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K)), (c.tendsto.mul z).congr' (eventually_nhdsWithin_of_forall fun x p => ?_)⟩
  · exact (norm_term_lt 1 (s := 1 + (0 : ℝ)) (by simp) v).ne ((congrArg _ e.symm).trans norm_one)
  have : s + x + (-s.im : ℝ) * I = 1 + x := by apply Complex.ext; simpa [sub_eq_zero] using h.re; simp
  dsimp only
  rw [← ψ.twist_series (-s.im), this, i.series_eq (by simpa), one_series (by simpa)]
  simp; ring

variable (ψ) in
/-- Conditions for continuation with fields `le`, `power`, `mild`, `eq`. See `Statement.Hecke.exists_E`. -/
structure IsPoleClearedLFunction (m : ℕ) (τ : ℝ) (E : ℂ → ℂ) : Prop where
  le : m ≤ 1
  power : m ≠ 0 → ψ.IsPower (τ * I)
  mild : Mild E
  eq {s : ℂ} : 1 < s.re → E s = (s - τ * I - 1) ^ m * ψ.series s

theorem mild_factor (ψ : Hecke K) : Mild fun s => (ψ.factor s)⁻¹ := by
  simp only [factor, gamma, gammaAt, mul_inv, ← Finset.prod_inv_distrib, ← exp_neg, ← neg_mul]
  exact (Mild.exp _).mul (.prod _ fun v => .prod _ fun i => mild_gammaℝ.translate _)

theorem IsXi.exists_E (h : ψ.IsXi m τ ξ) : ∃ E, ψ.IsPoleClearedLFunction m τ E ∧ ∀ s, (s - τ * I) ^ m * E s = ξ s / ψ.factor s := by
  have x : Mild ξ := .of_far h.entire fun b => by
    obtain ⟨C, k⟩ := h.growth b
    refine ⟨0, |C| * Real.exp (2 * ‖τ * I‖), 2, fun s m _ => (k s m).trans ?_⟩
    rw [mul_assoc, ← Real.exp_add, ← mul_add, two_mul, Real.exp_add, ← sq]; gcongr
    exacts [le_abs_self _, by linarith [norm_sub_le s (τ * I), Real.add_one_le_exp (‖τ * I‖ + ‖s‖)]]
  obtain ⟨g, mg, e⟩ : ∃ g, Mild g ∧ ∀ s, (s - τ * I) ^ m * g s = (ψ.factor s)⁻¹ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · exact ⟨_, ψ.mild_factor, by simp⟩
    obtain ⟨v, e⟩ := (h.power one_ne_zero).2
    have z : ψ.factor (τ * I) = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v)
      (Finset.prod_eq_zero (Finset.mem_range.2 v.mult_pos) (by simp [e, Gammaℝ_def])))
    exact ⟨_, ψ.mild_factor.dslope (τ * I), fun s => by rw [pow_one, ← smul_eq_mul, sub_smul_dslope, z]; simp⟩
  refine ⟨_, ⟨h.le, fun k => (h.power k).1, x.mul mg, fun {s} l => ?_⟩, fun s => by rw [mul_left_comm, e]; rfl⟩
  have := (mul_eq_one_iff_eq_inv₀ (ψ.factor_ne_zero (zero_lt_one.trans l))).2 (e s)
  rw [h.eq l, mul_pow]; linear_combination (s - τ * I - 1) ^ m * ψ.series s * this

theorem Induces.isPower (i : φ.Induces ψ) (h : φ.IsPower s) : ψ.IsPower s := fun 𝔞 n c => i.2 _ c ▸ h 𝔞 n (coprime_mono c i.1)

theorem IsPoleClearedLFunction.induces (h : φ.IsPoleClearedLFunction m τ E) (i : φ.Induces ψ) : ψ.IsPoleClearedLFunction m τ fun s => (∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)) * E s :=
  ⟨h.le, fun k => i.isPower (h.power k), (Mild.prod _ fun _ => (Mild.const 1).sub (mild_term _ _)).mul h.mild,
    fun l => by rw [h.eq l, i.series_eq l, mul_left_comm]⟩

theorem exists_E (ψ : Hecke K) : ∃ m τ E, ψ.IsPoleClearedLFunction m τ E :=
  have ⟨φ, p, le, _, _, e⟩ := ψ.exists_primitive
  have ⟨m, τ, _, h⟩ := φ.exists_xi p
  have ⟨_, h, _⟩ := h.exists_E
  ⟨m, τ, _, h.induces ⟨le, e⟩⟩

theorem IsPoleClearedLFunction.den_ne (h : ψ.IsPoleClearedLFunction m τ E) (n : ¬ψ.IsPower (s - 1)) : (s - τ * I - 1) ^ m ≠ 0 := fun z =>
  have ⟨a, b⟩ := pow_eq_zero_iff'.1 z
  n (by convert h.power b; linear_combination a)

theorem den_ne (l : s.re ≠ 1) : (s - τ * I - 1) ^ m ≠ 0 := pow_ne_zero _ fun e => l (by simpa [sub_eq_zero] using congrArg re e)

open Classical in
theorem IsPoleClearedLFunction.limit (h : ψ.IsPoleClearedLFunction m τ E) (l : s.re = 1) :
    Tendsto (fun x : ℝ => x * ψ.series (s + x)) (𝓝[>] 0) (𝓝 (if (s - τ * I - 1) ^ m = 0 then E s else 0)) := by
  have := h.mild.1.continuous
  split_ifs with z
  · obtain ⟨a, b⟩ := pow_eq_zero_iff'.1 z
    obtain rfl : m = 1 := by have := h.le; omega
    refine tendsto_nhdsWithin_congr (f := fun x : ℝ => E (s + x)) (fun x p => ?_)
      (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    rw [h.eq (by simpa [l])]; linear_combination ψ.series (s + x) * a
  have c : ContinuousAt (fun x : ℝ => x * E (s + x) / (s + x - τ * I - 1) ^ m) 0 := .div (by fun_prop) (by fun_prop) (by simpa using z)
  refine tendsto_nhdsWithin_congr (fun x p => ?_) (tendsto_nhdsWithin_of_tendsto_nhds (c.tendsto.trans_eq (by simp)))
  rw [div_eq_iff (Hecke.den_ne (by simpa [l] using p.ne')), h.eq (by simpa [l])]; ring

theorem IsPoleClearedLFunction.of_power (h : ψ.IsPoleClearedLFunction m τ E) (p : ψ.IsPower (s - 1)) : (s - τ * I - 1) ^ m = 0 ∧ E s ≠ 0 := by
  obtain ⟨c, n, t⟩ := p.pole
  exact ite_ne_right_iff.1 (tendsto_nhds_unique t (h.limit (by simpa [sub_eq_zero] using p.re)) ▸ n)

theorem IsPoleClearedLFunction.isPower_iff (h : ψ.IsPoleClearedLFunction m τ E) : ψ.IsPower s ↔ m = 1 ∧ s = τ * I := by
  refine ⟨fun p => ?_, fun k => k.2 ▸ h.power (by omega)⟩
  obtain ⟨a, b⟩ := pow_eq_zero_iff'.1 (h.of_power (s := s + 1) (by simpa)).1
  exact ⟨by have := h.le; omega, by linear_combination a⟩

theorem three_four_one (ψ : Hecke K) {σ : ℝ} (h : 1 < σ) : 1 ≤ ‖(1 : Hecke K).series σ ^ 3 * ψ.series σ ^ 4 * (ψ * ψ).series σ‖ := by
  have S (ψ : Hecke K) := hasSum_re (ψ.summable_logTerm (s := σ) h).hasSum
  simp only [series_eq _ (s := σ) h, norm_mul, norm_pow, norm_exp, ← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.one_le_exp (((((S 1).mul_left _).add ((S ψ).mul_left _)).add (S _)).nonneg fun n => ?_)
  have b := (sq_le_one_iff₀ (norm_nonneg _)).2 (map_pow ψ.χ n.1.asIdeal n.2 ▸ ψ.norm_le _)
  simp only [logTerm]
  rw [show (n.2 : ℕ) * (size n : ℂ) ^ (σ : ℂ) = ((n.2 : ℕ) * (size n : ℝ) ^ σ : ℝ) by
    rw [ofReal_mul, ofReal_cpow (by simp)]; simp]
  simp only [div_ofReal_re, ← mul_div_assoc, ← add_div, one_χ n.1.ne_bot, one_pow, mul_χ, mul_pow, mul_re, one_re] at b ⊢
  rw [Complex.sq_norm, normSq_apply] at b
  exact div_nonneg (by push_cast; nlinarith [sq_nonneg ((ψ.χ n.1.asIdeal ^ (n.2 : ℕ)).re + 1)]) (by positivity)

theorem pos_of_exp {F : ℂ → ℂ} {a : ℕ → ℂ} (d : Differentiable ℂ F) (pos : 0 ≤ a) (ab : LSeries.abscissaOfAbsConv a < (2 : ℝ))
    (e : F =ᶠ[𝓝 ((2 : ℝ) : ℂ)] fun s => exp (LSeries a s)) : 0 < F (-2) := by
  have an := LSeries_analyticOnNhd a (2 : ℝ) ab
  have alt := LSeries.iteratedDeriv_alternating pos ab
  have p : 0 < F (2 : ℝ) := by
    rw [e.eq_of_nhds, eq_re_of_ofReal_le (r := 0) (z := LSeries a _) (by simpa using alt 0), ← ofReal_exp]
    exact zero_lt_real.2 (Real.exp_pos _)
  have de : deriv F =ᶠ[𝓝 ((2 : ℝ) : ℂ)] F * deriv (LSeries a) := by
    filter_upwards [e.deriv, e, an.eventually_analyticAt] with s x y z
    rw [x, deriv_cexp z.differentiableAt, ← y]; rfl
  refine p.trans_le (d.apply_le_of_iteratedDeriv_alternating (fun n h => ?_) (by norm_num [Complex.le_def]))
  clear h
  induction n using Nat.case_strong_induction_on with
  | hz => simpa using p.le
  | hi n ih =>
    rw [iteratedDeriv_succ', de.iteratedDeriv_eq, iteratedDeriv_mul d.contDiff.contDiffAt an.deriv.contDiffAt, Finset.mul_sum]
    refine Finset.sum_nonneg fun i m => ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.1 m)
    refine (mul_nonneg (Nat.cast_nonneg ((i + k).choose i)) (mul_nonneg (ih i (by omega)) (alt (k + 1)))).trans_eq ?_
    rw [iteratedDeriv_succ', Nat.add_sub_cancel_left]; ring

theorem IsPoleClearedLFunction.at_one (h : ψ.IsPoleClearedLFunction m τ E) : E 1 ≠ 0 := fun z => by
  have np : ¬ψ.IsPower (1 - 1) := fun p => (h.of_power p).2 z
  have d := (((h.mild.1 1).fun_div (d := fun s => (s - τ * I - 1) ^ m) (by fun_prop) (h.den_ne np)).hasDerivAt)
  have t := ((by simpa using d : HasDerivAt _ _ (1 + ((0 : ℝ) : ℂ))).comp_const_add 1 _ (f := fun s => E s / (s - τ * I - 1) ^ m)
    (f' := deriv (fun s => E s / (s - τ * I - 1) ^ m) 1)).comp_ofReal.tendsto_slope_zero_right
  obtain ⟨m₂, τ₂, E₂, h₂⟩ := (ψ * ψ).exists_E
  obtain ⟨m₁, τ₁, ξ, x⟩ := (1 : Hecke K).exists_xi (primitive_of_top _ rfl)
  obtain ⟨E₁, h₁, e₁⟩ := x.exists_E
  have sq : (ψ * ψ).IsPower (1 - 1) := by
    by_contra n
    have := ge_of_tendsto ((((h₁.limit one_re).pow 3).mul (t.pow 4)).mul (h₂.limit one_re)).norm (b := 1)
      (eventually_nhdsWithin_of_forall fun x (p : 0 < x) => (ψ.three_four_one (σ := 1 + x) (by simpa)).trans_eq (congrArg _ ?_))
    · simp only [h₂.den_ne n, ite_false, mul_zero, norm_zero] at this; linarith
    have := ofReal_ne_zero.2 p.ne'
    simp only [zero_add, ofReal_zero, add_zero, z, zero_div, sub_zero, real_smul]
    rw [h.eq (by simpa), mul_div_cancel_left₀ _ (Hecke.den_ne (by simpa using p.ne'))]; push_cast; field_simp
  obtain rfl : m = 0 := by
    by_contra n
    have := sq.unique (s' := τ * I + τ * I) fun 𝔞 b c => by
      rw [mul_χ, h.power n 𝔞 b (by simpa using c), cpow_add _ _ (by simpa [Ideal.absNorm_eq_zero_iff])]
    exact np (by convert h.power n using 1; linear_combination this / 2)
  obtain ⟨rfl, t₁⟩ := h₁.isPower_iff.1 isPower_one
  have ab (ψ : Hecke K) {s : ℂ} (l : 1 < s.re) := ψ.abscissa_lt l
  refine (pos_of_exp (a := (1 : Hecke K).logCoeff + ψ.logCoeff) (h₁.mild.mul (h.mild.dslope 1)).1 (fun n => ?_)
    ((LSeries.abscissaOfAbsConv_add_le ..).trans_lt (max_lt (ab _ (s := (2 : ℝ)) one_lt_two) (ab _ (s := (2 : ℝ)) one_lt_two)))
    (eventually_of_mem ((isOpen_re 1).mem_nhds (by simp)) fun s l => ?_)).ne' (mul_eq_zero_of_left ?_ _)
  · simp only [Pi.add_apply, Pi.zero_apply, logCoeff, ← Finset.sum_add_distrib, ← add_div]
    refine Finset.sum_nonneg fun ⟨v, j⟩ _ => div_nonneg ?_ (Nat.cast_nonneg _)
    simp only [one_χ v.ne_bot, one_pow]
    by_cases c : IsCoprime v.asIdeal ψ.𝔪
    swap; rw [ψ.eq_zero _ c, zero_pow (PNat.ne_zero _)]; simp
    have := congrArg (· ^ (j : ℕ)) (sq _ v.ne_bot (by simpa))
    simp only [mul_χ, mul_pow, sub_self, cpow_zero, one_pow] at this
    obtain e | e := mul_self_eq_one_iff.1 this <;> rw [e] <;> norm_num
  · have := sub_smul_dslope E 1 s
    rw [z, h.eq l] at this
    dsimp only
    rw [LSeries_add (LSeriesSummable_of_abscissaOfAbsConv_lt_re (ab _ l)) (LSeriesSummable_of_abscissaOfAbsConv_lt_re (ab _ l)),
      exp_add, ← series_eq_exp _ l, ← series_eq_exp _ l, h₁.eq l, ← t₁]
    linear_combination (norm := (simp only [smul_eq_mul]; ring)) (1 : Hecke K).series s * this
  · have v : InfinitePlace K := Classical.arbitrary _
    have z : (1 : Hecke K).factor (-2) = 0 := mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ v)
      (Finset.prod_eq_zero (Finset.mem_range.2 v.mult_pos) (Gammaℝ_eq_zero_iff.2 ⟨1, by simp [shift, order]⟩)))
    simpa [z, ← t₁] using e₁ (-2)

theorem IsPoleClearedLFunction.twist (h : ψ.IsPoleClearedLFunction m τ E) (a : ℝ) : (ψ.twist a).IsPoleClearedLFunction m (τ + a) fun s => E (s - a * I) :=
  ⟨h.le, fun k => by simpa [add_mul] using (ψ.twist_isPower a).2 (h.power k), h.mild.translate (-(a * I)), fun {s} l => by
    rw [h.eq (by simpa), ← ψ.twist_series a, sub_add_cancel]; push_cast; ring⟩

theorem IsPoleClearedLFunction.ne_zero (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 ≤ s.re) : E s ≠ 0 := by
  obtain l | l := l.lt_or_eq
  · exact h.eq l ▸ mul_ne_zero (Hecke.den_ne l.ne') (ψ.series_ne_zero l)
  convert (h.twist (-s.im)).at_one
  apply Complex.ext <;> simp [← l]

theorem IsPoleClearedLFunction.isL (h : ψ.IsPoleClearedLFunction m τ E) : ψ.IsHeckeLFunction fun s => E s / (s - τ * I - 1) ^ m where
  hasSum s l := by rw [h.eq l, mul_div_cancel_left₀ _ (Hecke.den_ne l.ne')]; exact (ψ.summable_term l).hasSum
  meromorphic s _ := (h.mild.1.analyticAt s).meromorphicAt.fun_div (by fun_prop)
  analytic s n := (h.mild.1.analyticAt s).fun_div (by fun_prop) (h.den_ne n)

theorem continuation (ψ : Hecke K) : ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 ≤ s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0 :=
  have ⟨_, _, _, h⟩ := ψ.exists_E
  ⟨_, h.isL, fun _ l n => div_ne_zero (h.ne_zero l) (h.den_ne n)⟩

theorem IsPoleClearedLFunction.logDeriv_eq (h : ψ.IsPoleClearedLFunction m τ E) (l : 1 < s.re) : logDeriv E s = m / (s - τ * I - 1) - LSeries ψ.mangoldt s := by
  have d := (LSeries_hasDerivAt (ψ.abscissa_lt l)).cexp
  rw [(logDeriv_congr_nhds (eventually_of_mem ((isOpen_re 1).mem_nhds l) fun s l => by rw [h.eq l, ψ.series_eq_exp l] :
    E =ᶠ[𝓝 s] fun s => (s - τ * I - 1) ^ m * exp (LSeries ψ.logCoeff s))).eq_of_nhds,
    logDeriv_fun_mul s (f := fun s => (s - τ * I - 1) ^ m) (g := fun s => exp (LSeries ψ.logCoeff s))
      (Hecke.den_ne l.ne') (exp_ne_zero _) (by fun_prop) d.differentiableAt,
    logDeriv_fun_pow (by fun_prop), logDeriv_apply, logDeriv_apply, d.deriv, mul_div_cancel_left₀ _ (exp_ne_zero _)]
  simp [mangoldt, div_eq_mul_inv, ← sub_eq_add_neg]

end GaussianFoundations.Statement.Hecke

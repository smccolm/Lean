-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.HigherPrimePowers

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter

theorem Mild.phragmen {E Q : ℂ → ℂ} {a b : ℝ} (h : Mild E) (d : Differentiable ℂ Q) (lt : a < b)
    (one : ∀ s : ℂ, a ≤ s.re → 1 ≤ ‖Q s‖) (left : ∀ s : ℂ, s.re = a → ‖E s‖ ≤ ‖Q s‖)
    (right : ∀ s : ℂ, s.re = b → ‖E s‖ ≤ ‖Q s‖) {s : ℂ} (l : a ≤ s.re) (u : s.re ≤ b) : ‖E s‖ ≤ ‖Q s‖ := by
  have pos (s l) := one_pos.trans_le (one s l)
  have iff (s l) : ‖E s / Q s‖ ≤ 1 ↔ ‖E s‖ ≤ ‖Q s‖ := norm_div (E s) _ ▸ div_le_one (pos s l)
  obtain ⟨c, c₀, c₁⟩ := exists_between (div_pos Real.pi_pos (sub_pos.2 lt))
  obtain ⟨C, C₀, k⟩ := h.2 (|a| + |b|)
  refine (iff s l).1 (PhragmenLindelof.vertical_strip (f := fun s => E s / Q s)
    (DifferentiableOn.diffContOnCl (h.1.differentiableOn.div d.differentiableOn fun s m => norm_pos_iff.1 (pos s ?_)))
    ⟨c, c₁, C * (1 + (|a| + |b|) + c⁻¹), .of_norm_eventuallyLE (eventually_inf_principal.2 (.of_forall fun s m => ?_))⟩
    (fun s e => (iff s e.ge).2 (left s e)) (fun s e => (iff s (e ▸ lt.le)).2 (right s e)) l u)
  · rw [closure_preimage_re, closure_Ioo lt.ne] at m; exact m.1
  have r : |s.re| ≤ |a| + |b| := by grind
  refine ((norm_div ..).trans_le (div_le_self (norm_nonneg _) (one s m.1.le))).trans ((k s r).trans ?_)
  dsimp only; rw [mul_assoc, add_mul]; gcongr Real.exp (C * ?_)
  have : |s.im| ≤ c⁻¹ * Real.exp (c * |s.im|) := (le_inv_mul_iff₀ c₀).2 (by linarith [Real.add_one_le_exp (c * |s.im|)])
  linarith [norm_le_abs_re_add_abs_im s, le_mul_of_one_le_right (by positivity : 0 ≤ 1 + (|a| + |b|))
    (Real.one_le_exp (by positivity : 0 ≤ c * |s.im|))]

theorem inv_gammaℝ (z : ℂ) : ‖Gammaℝ z‖⁻¹ ≤ ‖z‖ * ‖Gammaℝ (z + 2)‖⁻¹ := by
  obtain rfl | n := eq_or_ne z 0
  · simp [Gammaℝ_def]
  have := norm_pos_iff.2 n
  refine (le_mul_of_one_le_left (by positivity) (by linarith [Real.pi_gt_three] : 1 ≤ 2 * Real.pi)).trans_eq ?_
  simp [Gammaℝ_add_two n, abs_of_pos Real.pi_pos]; field_simp

theorem norm_logDeriv_le {E : ℂ → ℂ} {c s : ℂ} {r δ M : ℝ} (d : Differentiable ℂ E) (pos : 0 < δ) (M₀ : 0 < M)
    (ne : ∀ z ∈ Metric.ball c r, E z ≠ 0) (le : ∀ z ∈ Metric.ball c r, ‖E z‖ ≤ Real.exp M * ‖E c‖) (near : dist s c ≤ r - δ) :
    ‖logDeriv E s‖ ≤ 8 * M * r / δ ^ 2 := by
  rw [dist_eq_norm] at near
  have r₀ : 0 < r := by linarith [norm_nonneg (s - c)]
  have mem {z} (h : z ∈ Metric.ball 0 r) : c + z ∈ Metric.ball c r := by simpa using h
  have := d.deriv
  obtain ⟨g, g₀, dg⟩ := (DifferentiableOn.isExactOn_ball (f := fun z => deriv E (c + z) / E (c + z))
    (.div (by fun_prop) (by fun_prop) fun z h => ne _ (mem h))).with_val_at 0 0
  have k (z) (h : z ∈ Metric.ball 0 r) := (dg z h).fun_neg.cexp.fun_mul ((d _).hasDerivAt.comp_const_add c z)
  have Dg : DifferentiableOn ℂ g (Metric.ball 0 r) := fun z h => (dg z h).differentiableAt.differentiableWithinAt
  have re : MapsTo g (Metric.ball 0 r) {z | z.re ≤ M} := fun z h => by
    have := Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball 0 r).isPreconnected
      (fun z h => (k z h).differentiableAt.differentiableWithinAt)
      (fun z h => by have := ne _ (mem h); rw [(k z h).deriv]; field_simp; simp) h (Metric.mem_ball_self r₀)
    rw [g₀, neg_zero, exp_zero, one_mul, add_zero, exp_neg, inv_mul_eq_iff_eq_mul₀ (exp_ne_zero _)] at this
    simpa [this, norm_exp, ne c (Metric.mem_ball_self r₀)] using le _ (mem h)
  have small {z} (h : z ∈ Metric.closedBall (s - c) (δ / 2)) : ‖z‖ ≤ r - δ / 2 := by linarith [norm_le_of_mem_closedBall h]
  have sub : Metric.closedBall (s - c) (δ / 2) ⊆ Metric.ball 0 r := fun z h => mem_ball_zero_iff.2 (by linarith [small h])
  have := norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * M * r / (δ / 2)) (half_pos pos) (Dg.diffContOnCl_ball sub) fun z h =>
    (borelCaratheodory_zero M₀ Dg re r₀ (sub h.le) g₀).trans (by gcongr <;> linarith [small h.le])
  rw [(dg _ (sub (Metric.mem_closedBall_self (half_pos pos).le))).deriv, add_sub_cancel] at this
  exact this.trans_eq (by ring)

theorem norm_LSeries_le_tsum_mul {a b : ℕ → ℂ} {d : ℝ} {s : ℂ} (sum : LSeriesSummable b (3 / 2)) (le : ∀ n, ‖a n‖ ≤ ‖b n‖ * d)
    (l : 3 / 2 ≤ s.re) : ‖LSeries a s‖ ≤ (∑' n, ‖LSeries.term b (3 / 2) n‖) * d :=
  tsum_of_norm_bounded (sum.norm.hasSum.mul_right d) fun n => (LSeries.norm_term_le_of_re_le_re a (s := 3 / 2) (by simpa) n).trans <| by
    simp only [LSeries.norm_term_eq]; split_ifs
    · simp
    · rw [div_mul_eq_mul_div]; gcongr; exact le n

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate Set HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] {ψ : Hecke K} {m : ℕ} {τ : ℝ} {ξ E : ℂ → ℂ} {s : ℂ}

theorem den_ne' (l : 1 < s.re) : (s - τ * I) * (s - τ * I - 1) ≠ 0 :=
  mul_ne_zero (ne_zero_of_one_lt_re (by simpa)) (ne_zero_of_re_pos (by simpa))

theorem sum_mult : ∑ v : InfinitePlace K, (v.mult : ℝ) = Module.finrank ℚ K := mod_cast InfinitePlace.sum_mult_eq

theorem finrank_le (ψ : Hecke K) (s) : Module.finrank ℚ K ≤ 2 * (ψ.logCond s - Real.log ψ.level) := by
  rw [logCond, add_sub_cancel_left, ← sum_mult, Finset.mul_sum]; gcongr with v
  have : Real.log 2 ≤ Real.log (2 + ‖s + ψ.shift v‖) := by gcongr; simp
  nlinarith [Real.log_two_gt_d9, v.one_le_mult]

theorem logCond_le {φ : Hecke K} (le : ψ.𝔪 ≤ φ.𝔪) (t : φ.t = ψ.t) (n : φ.n = ψ.n) (s) : φ.logCond s ≤ ψ.logCond s := by
  simp only [logCond, shift, order, t, n]; gcongr
  exacts [mod_cast φ.level_pos, Nat.mul_le_mul_left _ (Nat.le_of_dvd ψ.absNorm_pos (Ideal.absNorm_dvd_absNorm_of_le le))]

theorem series_near : ∃ C ≥ 0, ∀ {K : Type} [Field K] [NumberField K] (ψ : Hecke K) (s : ℂ), 3 / 2 ≤ s.re →
    ‖ψ.series s‖ ≤ Real.exp (C * Module.finrank ℚ K) ∧ 1 ≤ Real.exp (C * Module.finrank ℚ K) * ‖ψ.series s‖ := by
  refine ⟨∑' n, ‖LSeries.term 1 (3 / 2) n‖, by positivity, fun {K _ _} ψ s l => ?_⟩
  have := abs_le.1 ((abs_re_le_norm _).trans (norm_LSeries_le_tsum_mul (a := ψ.logCoeff) (d := Module.finrank ℚ K)
    (LSeriesSummable_one_iff.2 (by norm_num)) (fun n => by simpa using ψ.norm_logCoeff n) l))
  rw [ψ.series_eq_exp (by linarith), norm_exp, ← Real.exp_add, Real.exp_le_exp, Real.one_le_exp_iff]
  constructor <;> linarith [this.1, this.2]

/-- `∏ v, (s + ψ.shift v + 3) ^ v.mult`, as used in `Statement.Hecke.le_poly`, `Statement.Hecke.one_le_poly`. -/
def poly (ψ : Hecke K) (s : ℂ) : ℂ := ∏ v, (s + ψ.shift v + 3) ^ v.mult

theorem one_le_shift (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) : 1 ≤ ‖s + ψ.shift v + 3‖ :=
  le_trans (by simp; linarith [ψ.shift_re v]) (re_le_norm _)

theorem le_shift (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) {r : ℝ} (h : |r| ≤ 2) : ‖s + ψ.shift v + r‖ ≤ ‖s + ψ.shift v + 3‖ := by
  have := ψ.shift_re v
  simp only [norm_eq_sqrt_sq_add_sq]
  exact Real.sqrt_le_sqrt (add_le_add (sq_le_sq.2 (by simp; grind)) (by simp))

theorem le_poly (ψ : Hecke K) (l : -1 / 2 ≤ s.re) (v) : ‖s + ψ.shift v + 3‖ ≤ ‖ψ.poly s‖ := by
  classical
  simp only [poly, norm_prod, norm_pow]
  rw [Fintype.prod_eq_mul_prod_compl v]
  exact (le_self_pow₀ (ψ.one_le_shift l v) v.mult_ne_zero).trans (le_mul_of_one_le_right (by positivity)
    (Finset.prod_induction _ (1 ≤ ·) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl fun v _ => one_le_pow₀ (ψ.one_le_shift l v)))

theorem one_le_poly (ψ : Hecke K) (l : -1 / 2 ≤ s.re) : 1 ≤ ‖ψ.poly s‖ :=
  (ψ.one_le_shift l (Classical.arbitrary _)).trans (ψ.le_poly l _)

theorem IsXi.norm_symm (h : ψ.IsXi m τ ξ) (s) : ‖ξ s‖ = ‖ξ (1 - conj s)‖ := by
  obtain ⟨ε, e⟩ := h.symm
  have e (s) : ‖ξ s‖ = ‖ε‖ * ‖ξ (1 - conj s)‖ := by rw [e s]; simp
  have l : 1 < (2 : ℂ).re := by simp
  have n : 0 < ‖ξ 2‖ := norm_pos_iff.2 (h.eq l ▸ mul_ne_zero (pow_ne_zero _ (den_ne' l))
    (mul_ne_zero (ψ.factor_ne_zero (by simp)) (ψ.series_ne_zero l)))
  have := e 2
  rw [e (1 - _), map_sub, map_one, conj_conj, sub_sub_cancel, ← mul_assoc, right_eq_mul₀ n.ne'] at this
  rw [e s, show ‖ε‖ = 1 by nlinarith [norm_nonneg ε], one_mul]

theorem IsXi.norm_le (h : ψ.IsXi m τ ξ) (k : ψ.IsPoleClearedLFunction m τ E) (e : ∀ s, (s - τ * I) ^ m * E s = ξ s / ψ.factor s) {B : ℝ}
    (one : 1 ≤ B) (b : ∀ s : ℂ, 3 / 2 ≤ s.re → ‖ψ.series s‖ ≤ B) (l : -1 / 2 ≤ s.re) (u : s.re ≤ 4) :
    ‖E s‖ ≤ 2 * ψ.level * B * ‖ψ.poly s‖ ^ 3 := by
  have lv : (1 : ℝ) ≤ ψ.level := mod_cast ψ.level_pos
  have big : B ≤ 2 * ψ.level * B := by nlinarith
  have N (s) : ‖(2 * ψ.level * B : ℝ) * ψ.poly s ^ 3‖ = 2 * ψ.level * B * ‖ψ.poly s‖ ^ 3 := by
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg (by linarith)]
  have pole {s : ℂ} (l : -1 / 2 ≤ s.re) (r : ℝ) (a : |r| ≤ 2) {z} (hz : z = s - τ * I + r) : ‖z ^ m‖ ≤ ‖ψ.poly s‖ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simpa using ψ.one_le_poly l
    obtain ⟨v, f⟩ := (h.power one_ne_zero).2
    exact (congrArg _ (by linear_combination hz - f)).trans_le ((ψ.le_shift l v a).trans (ψ.le_poly l v))
  rw [← N]
  refine k.mild.phragmen (Q := fun s => (2 * ψ.level * B : ℝ) * ψ.poly s ^ 3) (by unfold poly; fun_prop) (by norm_num)
    (fun s l => ?_) (fun s l => ?_) (fun s u => ?_) l u <;> rw [N]
  · exact one_le_mul_of_one_le_of_one_le (one.trans big) (one_le_pow₀ (ψ.one_le_poly l))
  swap
  · have l : -1 / 2 ≤ s.re := by linarith
    rw [k.eq (by linarith), mul_comm]
    exact norm_mul_le_of_le ((b s (by linarith)).trans big)
      ((pole l (-1) (by simp) (by simp; ring)).trans (le_self_pow₀ (ψ.one_le_poly l) (by simp)))
  have f : ‖ψ.factor s‖⁻¹ ≤ ψ.level * ‖ψ.poly s‖ * ‖ψ.factor (s + 2)‖⁻¹ := by
    simp only [factor, gamma, gammaAt, poly, norm_mul, norm_prod, norm_pow, mul_inv, ← Finset.prod_inv_distrib]
    rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
    gcongr ?_ * ∏ v, ?_ with v
    · rw [mul_add, exp_add, div_mul_cancel₀ _ two_ne_zero, norm_mul, norm_exp_ofReal, Real.exp_log (by linarith)]
      exact le_of_eq (by field_simp)
    rw [Finset.pow_eq_prod_const, ← Finset.prod_mul_distrib]
    gcongr with i hi
    rw [add_right_comm s 2]
    refine (inv_gammaℝ _).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa [add_assoc] using ψ.le_shift l.ge v (r := i) (by simp; unfold InfinitePlace.mult at hi; grind)
  have half : 1 ≤ 2 * ‖(s - τ * I) ^ m‖ := by
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    · simp
    have := (abs_le.1 (abs_re_le_norm (s - τ * I))).1
    simp at this ⊢; linarith
  have l' : 3 / 2 ≤ (s + 2).re := by simp; linarith
  calc _ ≤ 2 * ‖(s - τ * I) ^ m * E s‖ := by rw [norm_mul, ← mul_assoc]; exact le_mul_of_one_le_left (norm_nonneg _) half
    _ ≤ 2 * (‖ξ (s + 2)‖ * (ψ.level * ‖ψ.poly s‖ * ‖ψ.factor (s + 2)‖⁻¹)) := by
      rw [e, norm_div, div_eq_mul_inv, h.norm_symm s, show 1 - conj s = s + 2 by apply Complex.ext <;> norm_num [l]]; gcongr
    _ = 2 * ψ.level * ‖ψ.poly s‖ * ‖(s + 2 - τ * I) ^ m * E (s + 2)‖ := by rw [e, norm_div]; ring
    _ ≤ 2 * ψ.level * ‖ψ.poly s‖ * (‖ψ.poly s‖ * (‖ψ.poly s‖ * B)) := by
      rw [k.eq (by linarith)]; gcongr
      exact norm_mul_le_of_le (pole l.ge 2 (by simp) (by simp; ring)) (norm_mul_le_of_le (pole l.ge 1 (by simp) (by simp; ring)) (b _ l'))
    _ = _ := by ring

theorem two_pow_bad (ψ : Hecke K) : 2 ^ ψ.bad.card ≤ ψ.level := by
  have : ∏ v ∈ ψ.bad, v.asIdeal ∣ ψ.𝔪 := Finset.prod_dvd_of_coprime
    (fun v _ w _ n => Ideal.isCoprime_of_isMaximal (mt IsDedekindDomain.HeightOneSpectrum.ext n)) (by simp [bad])
  refine (Finset.pow_card_le_prod _ _ _ fun v _ => HeightOneSpectrum.one_lt_absNorm v).trans ?_
  rw [← map_prod]
  exact Nat.le_of_dvd ψ.level_pos ((map_dvd Ideal.absNorm this).mul_left _)

theorem half_le_logCond (ψ : Hecke K) (s) : 1 ≤ 2 * ψ.logCond s := by
  have : (1 : ℝ) ≤ Module.finrank ℚ K := mod_cast Module.finrank_pos
  linarith [ψ.finrank_le s, Real.log_natCast_nonneg ψ.level]

theorem exists_growth : ∃ C > 0, ∀ {K : Type} [Field K] [NumberField K] (ψ : Hecke K), ∃ m τ E, ψ.IsPoleClearedLFunction m τ E ∧
    ∀ (s c : ℂ) (T : ℝ), s.re ∈ Ioc 0 4 → c.re = 2 → 3 + ‖s‖ ≤ T → ‖E s‖ ≤ Real.exp (C * ψ.logCond 0 * Real.log T) * ‖E c‖ := by
  obtain ⟨C, C₀, S⟩ := series_near
  refine ⟨4 * C + 13, by positivity, fun {K _ _} ψ => ?_⟩
  obtain ⟨φ, p, le, t, n, i⟩ := ψ.exists_primitive
  obtain ⟨m, τ, ξ, h⟩ := φ.exists_xi p
  obtain ⟨E, k, e⟩ := h.exists_E
  have k' := k.induces ⟨le, i⟩
  refine ⟨m, τ, _, k', fun s c T hs hc hT => ?_⟩
  have l : -1 / 2 ≤ s.re := by linarith [hs.1]
  have a : ‖∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)‖ ≤ ψ.level := by
    refine le_trans ?_ (Nat.cast_le.2 ψ.two_pow_bad)
    rw [norm_prod, Nat.cast_pow, ← Finset.prod_const]; gcongr with v
    exact (norm_sub_le_of_le norm_one.le (φ.norm_term_lt hs.1 v).le).trans (by norm_num)
  have b := h.norm_le k e (Real.one_le_exp (by positivity)) (fun s l => (S φ s l).1) l hs.2
  have T₁ : 1 ≤ Real.log T := (Real.le_log_iff_exp_le (by linarith [norm_nonneg s])).2 (by linarith [Real.exp_one_lt_three, norm_nonneg s])
  have P := one_pos.trans_le (φ.one_le_poly l)
  have Q : Real.log ‖φ.poly s‖ ≤ Module.finrank ℚ K * Real.log T + (φ.logCond 0 - Real.log φ.level) := by
    have pos (v) := one_pos.trans_le (φ.one_le_shift l v)
    simp only [poly, norm_prod, norm_pow]
    rw [Real.log_prod fun v _ => (pow_pos (pos v) _).ne', logCond, add_sub_cancel_left, ← sum_mult, Finset.sum_mul, ← Finset.sum_add_distrib]
    gcongr with v
    rw [Real.log_pow, ← mul_add, ← Real.log_mul (by linarith [norm_nonneg s]) (by positivity), zero_add]; gcongr
    exacts [pos v, (norm_add₃_le ..).trans (by simp; nlinarith [norm_nonneg s, norm_nonneg (φ.shift v)])]
  have lv (ψ : Hecke K) : (ψ.level : ℝ) = Real.exp (Real.log ψ.level) := (Real.exp_log (mod_cast ψ.level_pos)).symm
  refine (norm_mul_le_of_le a b).trans ((le_mul_of_one_le_right (by positivity) (S ψ c (by linarith)).2).trans ?_)
  rw [← mul_assoc _ _ ‖ψ.series c‖]
  gcongr ?_ * ?_
  · rw [lv ψ, lv φ, ← Real.exp_log two_pos, ← Real.exp_log P, ← Real.exp_nat_mul]
    simp only [← Real.exp_add, Real.exp_le_exp, Nat.cast_ofNat]
    have o := ψ.half_le_logCond 0
    have x := Real.log_natCast_nonneg ψ.level
    have y := ψ.finrank_le 0
    have d : Module.finrank ℚ K ≤ 2 * ψ.logCond 0 := by linarith
    have u := le_mul_of_one_le_right (by linarith : 0 ≤ ψ.logCond 0) T₁
    linarith [Real.log_two_lt_d9, logCond_le le t n 0, Real.log_natCast_nonneg φ.level, mul_le_mul_of_nonneg_left d C₀,
      mul_le_mul_of_nonneg_left u C₀, mul_le_mul_of_nonneg_right d (zero_le_one.trans T₁), (Module.finrank ℚ K).cast_nonneg (α := ℝ)]
  rw [k'.eq (by linarith), norm_mul, norm_pow]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_trans (by norm_num [hc]) (re_le_norm _)))

theorem logDeriv_le {δ : ℝ} (pos : 0 < δ) (le : δ ≤ 1 / 2) : ∃ C ≥ 0, ∀ {K : Type} [Field K] [NumberField K] {ψ : Hecke K}, ψ.RiemannHypothesisForCharacter →
    ∃ m τ E, ψ.IsPoleClearedLFunction m τ E ∧ ∀ s : ℂ, s.re ∈ Icc (1 / 2 + δ) 2 → ‖-logDeriv E s - m‖ ≤ C * ψ.logCond 0 * (1 + |s.im|) ^ δ := by
  obtain ⟨C, C₀, G⟩ := exists_growth
  refine ⟨12 / δ ^ 2 * C * (7 ^ δ / δ) + 2, by positivity, fun {K _ _ ψ} rh => ?_⟩
  obtain ⟨m, τ, E, h, G⟩ := G ψ
  refine ⟨m, τ, E, h, fun s hs => ?_⟩
  have o := ψ.half_le_logCond 0
  have p : 0 < ψ.logCond 0 := by linarith
  have ball {z} (k : z ∈ Metric.ball (2 + s.im * I) (3 / 2)) : |z.re - 2| < 3 / 2 ∧ ‖z‖ ≤ 4 + |s.im| := by
    rw [mem_ball_iff_norm] at k
    have : ‖2 + s.im * I‖ ≤ 2 + |s.im| := (norm_add_le ..).trans (by simp)
    exact ⟨by simpa using (abs_re_le_norm _).trans_lt k, by linarith [norm_sub_norm_le z (2 + s.im * I)]⟩
  have := norm_logDeriv_le (r := 3 / 2) (c := 2 + s.im * I) (s := s) h.mild.1 pos
    (mul_pos (mul_pos C₀ p) (Real.log_pos (x := 7 * (1 + |s.im|)) (by grind)))
    (fun z k => h.riemannHypothesis_iff_ne_zero.1 rh z (by grind)) (fun z k => G z _ _ (by grind) (by simp) (by grind)) <| by
      rw [dist_of_im_eq (by simp), Real.dist_eq]; simp; grind
  have a : ‖(m : ℂ)‖ ≤ 2 * ψ.logCond 0 * (1 + |s.im|) ^ δ :=
    le_trans (by simpa using h.le) (one_le_mul_of_one_le_of_one_le o (Real.one_le_rpow (by simp) pos.le))
  grw [norm_sub_le, norm_neg, this, a, Real.log_le_rpow_div (by positivity) pos, Real.mul_rpow (by simp) (by positivity)]
  exact le_of_eq (by ring)

end GaussianFoundations.Statement.Hecke

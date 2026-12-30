-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Unfolding

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate MeasureTheory HeckeCharacters₂
open Units.dirichletUnitTheorem (w₀)

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ}

/-- `exp (Real.log ψ.level / 2 * s) * ψ.gamma s`, as used in `Statement.Hecke.factor_ne_zero`, `Statement.Hecke.mild_factor`. -/
def factor (s : ℂ) : ℂ := exp (Real.log ψ.level / 2 * s) * ψ.gamma s

theorem gamma_ne_zero (h : 0 < s.re) : ψ.gamma s ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ => ψ.gammaAt_ne_zero v h

theorem factor_ne_zero (h : 0 < s.re) : ψ.factor s ≠ 0 := mul_ne_zero (exp_ne_zero _) (ψ.gamma_ne_zero h)

/-- Conditions for functional equation with fields including `le`, `power`, `entire`, `growth`. See `Statement.Hecke.exists_xi`. -/
structure IsXi (m : ℕ) (τ : ℝ) (ξ : ℂ → ℂ) : Prop where
  le : m ≤ 1
  power : m ≠ 0 → ψ.IsPower (τ * I) ∧ ∃ v, τ * I + ψ.shift v = 0
  entire : Differentiable ℂ ξ
  growth (b : ℝ) : ∃ C, ∀ s : ℂ, |s.re| ≤ b → ‖ξ s‖ ≤ C * (1 + ‖s - τ * I‖) ^ 2
  symm : ∃ ε, ∀ s, ξ s = ε * conj (ξ (1 - conj s))
  eq {s : ℂ} : 1 < s.re → ξ s = ((s - τ * I) * (s - τ * I - 1)) ^ m * (ψ.factor s * ψ.series s)

theorem exists_xi_zero (p : ψ.Primitive) (t : ψ.t w₀ = 0) : ∃ m ξ, ψ.IsXi m 0 ξ := by
  obtain ⟨W, c, pole, law⟩ := ψ.smooth_law p t
  generalize he : W * exp (Real.log ψ.level / 2) = ε
  obtain ⟨M, dM, bM, eq⟩ := riemann (f := fun y => ψ.smooth (y + -(Real.log ψ.level / 2))) (ε := ε) (c := c)
    (fun σ h => ((ψ.decays_kernel (zero_lt_one.trans h)).tsum (ψ.summable_abs h)).add _) fun y => by
      rw [law, ← he, ← neg_add, Real.exp_neg, ofReal_inv, div_inv_eq_mul, Real.exp_add]; push_cast; ring_nf
  have : Countable (Ideal (𝓞 K)) := Set.countable_univ_iff.1
    ((Set.countable_iUnion fun n => (ofNorm K n).countable_toSet).mono fun _ _ => by simp)
  let r : ℂ := 2 ^ Fintype.card (InfinitePlace K)
  let Λ (s) := M s + ε * conj (M (1 - conj s))
  have eq {s : ℂ} (h : 1 < s.re) : ψ.factor s * ψ.series s = r * (Λ s + ε * conj c / (s - 1) - c / s) := by
    have k := ψ.lap_kernel (zero_lt_one.trans h)
    have l : lap ψ.smooth s = _ := hasSum_lap (.of_integral_ne_zero (k.trans_ne (by simpa using ψ.gamma_ne_zero (zero_lt_one.trans h))))
      (ψ.summable_exp h)
    rw [← eq s h, lap_add, l, k, factor, series]
    simp only [← term_eq, r]; push_cast; field_simp
  have one : ε * conj ε = 1 := by
    by_contra n
    have z (y) : c + ψ.smooth y = 0 := by
      have := law y
      rw [law (-y - _), show -(-y - Real.log ψ.level) - Real.log ψ.level = y by ring, map_mul, conj_conj, ← mul_assoc] at this
      refine (mul_left_eq_self₀.1 this.symm).resolve_left fun e => n (.trans ?_ e)
      simp only [← he, map_mul, map_div₀, conj_ofReal, ← exp_conj, map_ofNat]
      rw [div_mul_div_comm, mul_mul_mul_comm, div_eq_mul_inv (W * _), ofReal_exp, ofReal_exp, ← exp_add, ← exp_add, ← exp_neg]
      push_cast; ring_nf
    have k := ψ.lap_kernel (s := 2) (by simp)
    have k0 : lap ψ.kernel 2 ≠ 0 := k.trans_ne (by simpa using ψ.gamma_ne_zero (s := 2) (by simp))
    have l : lap ψ.smooth 2 = _ := hasSum_lap (.of_integral_ne_zero k0) (ψ.summable_exp (by simp))
    simp only [← term_eq] at l
    have a := lap_add (f := ψ.smooth) (s := 2) 1
    rw [show (fun y => ψ.smooth (y + 1)) = ψ.smooth from funext fun y => add_left_cancel ((z _).trans (z _).symm),
      right_eq_mul₀ (l ▸ mul_ne_zero (ψ.series_ne_zero (by simp)) k0)] at a
    simpa [norm_exp] using congrArg (‖·‖) a
  have dΛ : Differentiable ℂ Λ := dM.add (Differentiable.const_mul (fun s => by
    simpa [Function.comp_def] using ((dM.comp (differentiable_id.const_sub 1)) (conj s)).conj_conj) _)
  have bΛ (b) : ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ b → ‖Λ s‖ ≤ C := by
    obtain ⟨C, k⟩ := bM (1 + b)
    refine ⟨|C + ‖ε‖ * C|, abs_nonneg _, fun s h => (norm_add_le_of_le (k _ ?_) (norm_mul_le_of_le le_rfl
      ((norm_conj _).trans_le (k _ ?_)))).trans (le_abs_self _)⟩
    exacts [by linarith [le_abs_self s.re], by simp; linarith [neg_le_abs s.re]]
  have sym (s) : ε * conj (Λ (1 - conj s)) = Λ s := by simp [Λ]; linear_combination M s * one
  have cr : conj r = r := by simp [r, map_ofNat]
  by_cases z : c = 0
  · refine ⟨0, fun s => r * Λ s, zero_le_one, by simp, by fun_prop, fun b => ?_, ⟨ε, fun s => ?_⟩, fun h => by simp [eq h, z]⟩
    · obtain ⟨C, _, k⟩ := bΛ b
      exact ⟨‖r‖ * C, fun s h => (norm_mul_le_of_le le_rfl (k s h)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp)))⟩
    · rw [← sym, map_mul, cr]; ring
  refine ⟨1, fun s => r * (s * (s - 1) * Λ s + ε * conj c * s - c * (s - 1)), le_rfl,
    fun _ => ⟨by simpa using (pole z).1, w₀, by simp [shift, t, (pole z).2]⟩, by fun_prop, fun b => ?_, ⟨ε, fun s => ?_⟩, fun {s} h => ?_⟩
  · obtain ⟨C, _, k⟩ := bΛ b
    refine ⟨‖r‖ * (C + ‖ε * conj c‖ + ‖c‖), fun s h => ?_⟩
    have a : ‖s‖ ≤ 1 + ‖s‖ := by simp
    have b : ‖s - 1‖ ≤ 1 + ‖s‖ := by simpa [add_comm] using norm_sub_le s 1
    have q : 1 + ‖s‖ ≤ (1 + ‖s‖) ^ 2 := le_self_pow₀ (by simp) two_ne_zero
    refine (norm_mul_le_of_le le_rfl (norm_sub_le_of_le (norm_add_le_of_le (norm_mul_le_of_le (norm_mul_le_of_le a b) (k s h))
      (norm_mul_le_of_le le_rfl (a.trans q))) (norm_mul_le_of_le le_rfl (b.trans q)))).trans_eq ?_
    simp only [ofReal_zero, zero_mul, sub_zero]; ring
  · simp [cr]; linear_combination -r * s * (s - 1) * sym s + r * c * (s - 1) * one
  · have a : s ≠ 0 := ne_zero_of_one_lt_re h
    have b : s - 1 ≠ 0 := ne_zero_of_re_pos (by simpa)
    simp only [eq h, ofReal_zero, zero_mul, sub_zero]; field_simp

theorem exists_xi (p : ψ.Primitive) : ∃ m τ ξ, ψ.IsXi m τ ξ := by
  obtain ⟨τ, t⟩ : ∃ τ, (ψ.twist τ).t w₀ = 0 := ⟨-(ψ.t w₀ / (w₀ (K := K)).mult), by simp⟩
  obtain ⟨m, ξ, le, pow, d, g, ⟨ε, sym⟩, eq⟩ := exists_xi_zero _ (p.twist τ) t
  let r := exp (Real.log ψ.level / 2 * (τ * I))
  have r0 : r ≠ 0 := exp_ne_zero _
  refine ⟨m, -τ, fun s => r⁻¹ * ξ (s + τ * I), le, fun h => ⟨(ψ.twist_isPower τ).1 (by simpa using (pow h).1),
    by simpa [twist_shift, neg_add_eq_sub] using (pow h).2⟩, by fun_prop, fun b => ?_, ⟨ε * conj r / r, fun s => ?_⟩, fun {s} h => ?_⟩
  · obtain ⟨C, k⟩ := g b
    exact ⟨‖r⁻¹‖ * C, fun s h => (norm_mul_le_of_le le_rfl (k _ (by simpa))).trans_eq (by simp [mul_assoc])⟩
  · have : conj r ≠ 0 := by simpa
    rw [sym, show 1 - conj (s + τ * I) = 1 - conj s + τ * I by simp; ring, map_mul, map_inv₀]; field_simp
  · have : (ψ.twist τ).gamma (s + τ * I) = ψ.gamma s := by simp only [gamma, gammaAt, twist_shift]; congr! 3; ring
    rw [eq (by simpa), twist_series, factor, this, mul_add, exp_add, level, twist_𝔪, ← level, inv_mul_eq_iff_eq_mul₀ r0, factor]
    simp only [r, ofReal_zero, ofReal_neg]; ring

end GaussianFoundations.Statement.Hecke

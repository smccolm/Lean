import GaussianModel.Foundations.Flag.Opposite
import GaussianModel.Foundations.LinearAlgebra.Rank

noncomputable section
namespace GaussianFoundations.Theta.Marks
open GaussianFoundations.Flag MeasureTheory
variable {L : Lin} [Ranked L] (y z : Flag (L.Sub Unit)) (V : L.Sub Unit) (t : ℝ)

theorem meanOn_le_step : y.meanOn V ≤ y.meanOn (y t) + t * (rk V - rk (y t)) := by
  have h V := (y.integrates_meanOn V).sub ((const t).integrates_meanOn V)
  have := (h V).le (h (y t)) fun s => by
    by_cases l : s ≤ t
    · simpa [const_apply, l, y.step_le l] using rk_mono (inf_le_right : y s ⊓ V ≤ _)
    · simpa [const_apply, l, y.step_le (le_of_not_ge l)] using rk_mono (inf_le_left : y s ⊓ V ≤ _)
  simp only [meanOn_const] at this; linarith

theorem meanOn_le_add {B δ : ℝ} (h : ‖y‖ ^ 2 ≤ B) (p : 0 < δ) (V W) : y.meanOn V ≤ y.meanOn W + δ + B / δ * dist V W := by
  have a := (abs_le.1 (y.abs_meanOn_sub_le V W)).2
  have b : (√(dist V W) * ‖y‖) ^ 2 ≤ δ * (B / δ * dist V W) := by
    rw [mul_pow, Real.sq_sqrt dist_nonneg, ← mul_assoc, mul_div_cancel₀ _ p.ne', mul_comm]; gcongr
  have : √(dist V W) * ‖y‖ ≤ δ + B / δ * dist V W :=
    le_of_mul_le_mul_left (by nlinarith [sq_nonneg (√(dist V W) * ‖y‖ - δ / 2)]) p
  linarith

variable {y z V}

theorem meanOn_eq_zero (m : y.mean = 0) (h : ∀ t, rk (y t ⊓ V) = rk (y t) * rk V) : y.meanOn V = 0 := by
  simpa [m] using (y.integrates_covOn V).unique .zero (by simp [h])

theorem inv_le_dist {R : ℝ} (p : 0 < R) (iy : Integrable (· ^ 4) y.law) (iz : Integrable (· ^ 4) z.law)
    (hy : ∫ x, x ^ 4 ∂y.law ≤ R ^ 2 / 16) (hz : ∫ x, x ^ 4 ∂z.law ≤ R ^ 2 / 16) (d : d2 y z ^ 2 = 2) : R⁻¹ ≤ dist y z := by
  rw [← joint_fst y z] at iy; rw [← joint_snd y z] at iz
  have a : Integrable (fun p => p.1 ^ 4) (joint y z) := iy.comp_measurable measurable_fst
  have b : Integrable (fun p => p.2 ^ 4) (joint y z) := iz.comp_measurable measurable_snd
  have c := ((memLp_sub y z).integrable one_le_two).abs.const_mul (R ^ 3)
  have e := (a.fun_add b).const_mul 8
  have := integral_mono ((memLp_sub y z).integrable_sq.const_mul (R ^ 2)) (c.fun_add e) fun (u, v) => by
    have h : (|u - v| ^ 2) ^ 2 ≤ 8 * (u ^ 4 + v ^ 4) := by
      have := pow_le_pow_left₀ (sq_nonneg _) (show (u - v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) by nlinarith [sq_nonneg (u + v)]) 2
      rw [sq_abs]; nlinarith [sq_nonneg (u ^ 2 - v ^ 2)]
    dsimp only; rw [← sq_abs (u - v)]
    have n := abs_nonneg (u - v)
    generalize |u - v| = w at *
    have : 0 ≤ w * (w - R) ^ 2 * (w + R) + w ^ 3 * R := by positivity
    linarith
  rw [integral_add c e] at this
  simp only [integral_const_mul] at this
  rw [integral_add a b, ← d2_sq_eq_integral, ← dist_def, d, integral_fst y z (· ^ 4), integral_snd y z (· ^ 4)] at this
  rw [inv_le_iff_one_le_mul₀ p]; exact le_of_mul_le_mul_left (by linarith) (pow_pos p 2)

theorem integrates_tails {R : ℝ} (p : 0 < R) (n : ‖y‖ ^ 2 = 1) :
    ∃ v ≤ 2 / R, Integrates (fun t => exc (y t) (const R t) + exc (const (-R) t) (y t)) v := by
  have h (c) {f : ℝ × ℝ → ℝ} (l : ∀ x, R * f (x, c) ≤ x ^ 2) (m : Measurable f) : ∫ p, max (f p) 0 ∂joint y (const c) ≤ 1 / R := by
    rw [y.integral_joint_const c fun p => max (f p) 0, ← n, norm_sq, ← integral_div]
    exact integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (y.integrable_sq.div_const R)
      (.of_forall fun x => max_le ((le_div_iff₀' p).2 (l x)) (by positivity))
  refine ⟨_, (add_le_add (h R (fun x => ?_) ?_) (h (-R) (fun x => ?_) ?_)).trans (by ring_nf; rfl), (integrates_excess₂ ..).add (integrates_excess_swap ..)⟩
  exacts [by dsimp; nlinarith [sq_nonneg (x - R)], by fun_prop, by dsimp; nlinarith [sq_nonneg (x + R)], by fun_prop]

variable (L) in
theorem exists_level {a : ℝ} (p : 0 < a) : ∃ c > 0, ∀ y z : Flag (L.Sub Unit), ‖y‖ ^ 2 = 1 → ‖z‖ ^ 2 = 1 → a ≤ dist y z →
    ∀ g v, Integrates g v → (∀ t, 0 ≤ g t) → v ≤ c → ∃ t, c ≤ dist (y t) (z t) ∧ g t ≤ 1 := by
  obtain ⟨R, q, rfl⟩ : ∃ R > (0 : ℝ), a = 4 * (2 / R) := ⟨8 / a, by positivity, by field_simp; norm_num⟩
  obtain ⟨c, pos, e⟩ : ∃ c > 0, c * (2 * R + 1) = 2 / R := ⟨2 / R / (2 * R + 1), by positivity, by field_simp⟩
  refine ⟨c, pos, fun y z ny nz d g v i n l => ?_⟩
  by_contra! h
  obtain ⟨⟨u, hu, iu⟩, w, hw, iw⟩ := And.intro (integrates_tails q ny) (integrates_tails q nz)
  have := (integrates_dist y z).le (((iu.add iw).add i).add ((integrates_rk_sub (const R : Flag (L.Sub Unit)) (const (-R))).mul c)) fun t => by
    have := n t; have := dist_eq_rk (y t) (z t); have := rk_sup_add_inf (y t) (z t)
    have := rk_le_one (y t ⊔ z t); have := rk_nonneg (y t ⊓ z t)
    have : dist (y t) (z t) ≤ g t + c := (le_total c _).elim (fun l => by linarith [h t l]) fun l => by linarith
    simp only [const_apply]; split_ifs <;> simp [exc] <;> linarith
  simp at this; linarith

end GaussianFoundations.Theta.Marks

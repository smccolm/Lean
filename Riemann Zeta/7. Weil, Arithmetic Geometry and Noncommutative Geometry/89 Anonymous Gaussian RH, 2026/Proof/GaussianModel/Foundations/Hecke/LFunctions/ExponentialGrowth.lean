-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations.HeckeCharacters₂
open Complex Set Filter Topology

variable {f g : ℂ → ℂ}

theorem bounded_of_far {g : ℂ → ℝ} {a b T C : ℝ} (c : ContinuousOn g (re ⁻¹' Icc a b))
    (h : ∀ s : ℂ, s.re ∈ Icc a b → T ≤ |s.im| → g s ≤ C) : ∃ C, ∀ s : ℂ, s.re ∈ Icc a b → g s ≤ C := by
  obtain ⟨D, k⟩ := (isCompact_Icc.reProdIm (isCompact_Icc (a := -T) (b := T))).bddAbove_image (c.mono inter_subset_left)
  exact ⟨max C D, fun s m => le_max_iff.2 ((le_total T |s.im|).imp (h s m) fun l => k ⟨s, ⟨m, abs_le.1 l⟩, rfl⟩)⟩

theorem entire_dslope (h : Differentiable ℂ f) (z) : Differentiable ℂ (dslope f z) :=
  differentiableOn_univ.1 ((differentiableOn_dslope univ_mem).2 h.differentiableOn)

/-- Conditions for exponential growth with fields `entire`, `bound`. See `HeckeCharacters₂.Mild.id`. -/
structure Mild (f : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ f
  bound (b : ℝ) : ∃ C ≥ 0, ∀ s : ℂ, |s.re| ≤ b → ‖f s‖ ≤ Real.exp (C * (1 + ‖s‖))

namespace Mild

theorem of_far (d : Differentiable ℂ f)
    (h : ∀ b, ∃ T B C, ∀ s : ℂ, |s.re| ≤ b → T ≤ |s.im| → ‖f s‖ ≤ B * Real.exp (C * ‖s‖)) : Mild f := by
  refine ⟨d, fun b => ?_⟩
  obtain ⟨T, B, C, k⟩ := h b
  obtain ⟨B, k⟩ := bounded_of_far (g := fun s => ‖f s‖ / Real.exp (C * ‖s‖))
    (d.continuous.norm.div (by fun_prop) (by simp)).continuousOn fun s m l =>
      (div_le_iff₀ (Real.exp_pos _)).2 (k s (abs_le.2 m) l)
  refine ⟨|B| + |C|, by positivity, fun s m => ?_⟩
  have := (k s (abs_le.1 m)).trans (by linarith [Real.add_one_le_exp B] : B ≤ Real.exp B)
  rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add] at this
  exact this.trans (Real.exp_le_exp.2 (by nlinarith [le_abs_self B, le_abs_self C, abs_nonneg B, abs_nonneg C, norm_nonneg s]))

theorem const (c : ℂ) : Mild fun _ => c := of_far (by fun_prop) fun _ => ⟨0, ‖c‖, 0, by simp⟩

theorem id : Mild fun s => s := of_far (by fun_prop) fun _ => ⟨0, 1, 1, fun s _ _ => by simp; linarith [Real.add_one_le_exp ‖s‖]⟩

theorem exp (c : ℂ) : Mild fun s => exp (c * s) :=
  of_far (by fun_prop) fun _ => ⟨0, 1, ‖c‖, fun s _ _ => by simpa using norm_exp_le_exp_norm (c * s)⟩

theorem mul (h : Mild f) (k : Mild g) : Mild fun s => f s * g s := ⟨h.1.mul k.1, fun b =>
  have ⟨C, c, x⟩ := h.2 b; have ⟨D, d, y⟩ := k.2 b
  ⟨C + D, add_nonneg c d, fun s m => (norm_mul_le_of_le (x s m) (y s m)).trans_eq (by rw [add_mul, Real.exp_add])⟩⟩

theorem add (h : Mild f) (k : Mild g) : Mild fun s => f s + g s := of_far (h.1.add k.1) fun b => by
  obtain ⟨⟨C, c, x⟩, D, d, y⟩ := And.intro (h.2 b) (k.2 b)
  refine ⟨0, 2 * Real.exp (C + D), C + D, fun s m _ => (norm_add_le_of_le (x s m) (y s m)).trans ?_⟩
  rw [mul_assoc, ← Real.exp_add, ← mul_one_add, two_mul]; gcongr <;> linarith

theorem sub (h : Mild f) (k : Mild g) : Mild fun s => f s - g s := by simpa [sub_eq_add_neg] using h.add ((const (-1)).mul k)

theorem prod {ι : Type*} (t : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Mild (f i)) : Mild fun s => ∏ i ∈ t, f i s := by
  rw [← Finset.prod_fn]; exact t.prod_induction f Mild (fun _ _ => mul) (const 1) fun i _ => h i

theorem congr (h : Mild f) (e : ∀ s, f s = g s) : Mild g := funext e ▸ h

theorem near (h : Mild f) (b r : ℝ) : ∃ B C, ∀ s z : ℂ, |s.re| ≤ b → dist z s ≤ r → ‖f z‖ ≤ B * Real.exp (C * ‖s‖) := by
  obtain ⟨C, c, k⟩ := h.2 (b + r)
  refine ⟨Real.exp (C * (1 + r)), C, fun s z m d => (k z ?_).trans ?_⟩
  · have := (abs_re_le_norm _).trans (dist_eq_norm z s ▸ d); rw [sub_re] at this; grind
  · rw [← Real.exp_add, ← mul_add]; gcongr Real.exp (C * ?_); linarith [norm_le_of_mem_closedBall d]

theorem translate (h : Mild f) (c : ℂ) : Mild fun s => f (s + c) := of_far (h.1.comp (by fun_prop)) fun b =>
  have ⟨B, C, k⟩ := h.near b ‖c‖; ⟨0, B, C, fun s m _ => k s _ m (by simp)⟩

theorem deriv (h : Mild f) : Mild (deriv f) := of_far h.1.deriv fun b =>
  have ⟨B, C, k⟩ := h.near b 1
  ⟨0, B, C, fun s m _ =>
    (norm_deriv_le_of_forall_mem_sphere_norm_le one_pos h.1.diffContOnCl fun z e => k s z m (le_of_eq e)).trans_eq (div_one _)⟩

theorem dslope (h : Mild f) (z : ℂ) : Mild (dslope f z) := of_far (entire_dslope h.1 z) fun b => by
  obtain ⟨B, C, k⟩ := (h.sub (const (f z))).near b 0
  refine ⟨‖z‖ + 1, B, C, fun s m l => .trans ?_ (k s s m (by simp))⟩
  rw [← sub_smul_dslope, norm_smul]
  exact le_mul_of_one_le_left (norm_nonneg _) (by linarith [abs_im_le_norm s, norm_sub_norm_le s z])

theorem factor (h : Mild f) {w : ℂ} (ne : f w ≠ 0) (z : ℂ) : ∃ (n : ℕ) (g : _), Mild g ∧ g z ≠ 0 ∧ f = fun s => (s - z) ^ n * g s := by
  by_contra! H
  have key (n : ℕ) : ∃ g, Mild g ∧ f = fun s => (s - z) ^ n * g s := by
    induction n with
    | zero => exact ⟨f, h, by simp⟩
    | succ n ih =>
      obtain ⟨g, k, e⟩ := ih
      refine ⟨_, k.dslope z, e.trans (funext fun s => ?_)⟩
      rw [pow_succ, mul_assoc, ← smul_eq_mul (s - z), sub_smul_dslope, not_not.1 (H n g k · e), sub_zero]
  have : analyticOrderAt f z = ⊤ := ENat.eq_top_iff_forall_ge.2 fun n => (natCast_le_analyticOrderAt (h.1.analyticAt z)).2 <|
    (key n).imp fun g k => ⟨k.1.1.analyticAt z, .of_forall (congrFun k.2)⟩
  exact ne (congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => h.1.analyticAt z) analyticOnNhd_const
    (analyticOrderAt_eq_top.1 this)) w)

end Mild

theorem norm_gamma_le {s : ℂ} (h : 0 < s.re) : ‖Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Gamma_eq_integral h, Real.Gamma_eq_integral h]
  exact (MeasureTheory.norm_integral_le_integral_norm _).trans_eq
    (MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x p => by simp [norm_cpow_eq_rpow_re_of_pos p, norm_exp])

theorem mild_gamma : Mild fun s => (Gamma s)⁻¹ := .of_far differentiable_one_div_Gamma fun b => by
  obtain ⟨N, hN⟩ := exists_nat_ge b
  obtain ⟨B, k⟩ := (isCompact_Icc (a := 1) (b := 1 + N + b)).bddAbove_image
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono fun x h => zero_lt_one.trans_le h.1)
  refine ⟨1, B * Real.exp (Real.pi * N) / Real.pi, Real.pi, fun s m l => ?_⟩
  have ne (z : ℂ) (h : |z.im| = |s.im|) : Gamma z ≠ 0 := Gamma_ne_zero fun n e => by simp [e] at h; linarith
  have down (n : ℕ) : ‖(Gamma s)⁻¹‖ ≤ ‖(Gamma (s - n))⁻¹‖ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (s - _), norm_mul, show s - (n + 1 : ℕ) + 1 = s - n by push_cast; ring]
      exact ih.trans (le_mul_of_one_le_left (norm_nonneg _) (.trans (by simpa) (abs_im_le_norm _)))
  have e : (Gamma (s - N))⁻¹ = Gamma (1 - (s - N)) * sin (Real.pi * (s - N)) / Real.pi := by
    rw [mul_div_assoc, ← inv_div, ← Gamma_mul_Gamma_one_sub, mul_inv_rev, mul_inv_cancel_left₀ (ne _ (by simp))]
  have sn (z : ℂ) : ‖sin z‖ ≤ Real.exp ‖z‖ := by
    have := norm_sub_le_of_le (norm_exp_le_exp_norm (-z * I)) (norm_exp_le_exp_norm (z * I))
    simp [sin] at this ⊢; linarith
  refine (down N).trans ?_
  rw [e, norm_div, norm_real, Real.norm_of_nonneg Real.pi_pos.le, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  refine norm_mul_le_of_le ((norm_gamma_le (by simp; grind)).trans (k ⟨_, by simp; grind, rfl⟩)) ((sn _).trans ?_)
  exact Real.exp_le_exp.2 (norm_mul_le_of_le (by simp [abs_of_pos Real.pi_pos]) (by simpa [add_comm] using norm_sub_le s N))

theorem mild_gammaℝ : Mild fun s => (Gammaℝ s)⁻¹ := by
  have : Mild fun s => (Gamma (s / 2))⁻¹ := ⟨mild_gamma.1.comp (by fun_prop), fun b =>
    have ⟨C, c, k⟩ := mild_gamma.2 b; ⟨C, c, fun s m => (k _ (by simp; grind)).trans (by gcongr; simp)⟩⟩
  refine ((Mild.exp (log Real.pi / 2)).mul this).congr fun s => ?_
  rw [Gammaℝ_def, mul_inv, cpow_def_of_ne_zero (by simp), ← exp_neg]; ring_nf

end GaussianFoundations.HeckeCharacters₂

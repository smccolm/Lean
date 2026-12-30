import GaussianModel.Foundations.Hecke.LFunctions.VerticalIntegrals

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Set MeasureTheory
open scoped Real

variable {c : ℕ → ℂ} {G : ℂ → ℂ} {m : ℂ} {σ δ M X : ℝ}

theorem hasSum_riesz (z : c 0 = 0) (sum : LSeriesSummable c 2) (le : σ ≤ 2) (T : Thin (fun s => G s / (s * (s + 1))) σ 2)
    (e : ∀ s : ℂ, s.re = 2 → LSeries c s = m * s / (s - 1) + G s) (h : 1 ≤ X) :
    HasSum (fun n => c n * (max (X - n) 0 : ℝ))
      (m * (X ^ 2 - 1) / 2 + X * vert (fun s => G s / (s * (s + 1))) σ (Real.log X)) := by
  have a : (0 : ℂ).re < 2 := by simp
  have b : (-1 : ℂ).re < 2 := by norm_num
  have d : (1 : ℂ).re < 2 := by simp
  have pos : 0 < X := by linarith
  have x : (X : ℂ) ≠ 0 := mod_cast pos.ne'
  convert (hasSum_vert (σ := 2) (f := fun s => ((s - 0) * (s - -1))⁻¹) z sum ((thin_poles a b).integrable ⟨le_rfl, le_rfl⟩) (Real.log X)).mul_left (X : ℂ) using 1
  · ext n
    obtain rfl | p := n.eq_zero_or_pos
    · simp [z]
    have p : (0 : ℝ) < n := mod_cast p
    have v := vert_poles a b (Real.log X - Real.log n)
    rw [zero_sub, neg_neg, one_mul] at v
    rw [v]
    obtain l | l := le_total X n
    · rw [max_eq_right (sub_nonpos.2 l), max_eq_right (sub_nonpos.2 (Real.log_le_log pos l))]; simp
    · rw [max_eq_left (sub_nonneg.2 l), max_eq_left (sub_nonneg.2 (Real.log_le_log p l)), neg_one_mul, exp_neg, ← ofReal_exp,
        Real.exp_sub, Real.exp_log p, Real.exp_log pos]
      simp; field_simp
  have v := vert_poles d b (Real.log X)
  rw [max_eq_left (Real.log_nonneg h), one_mul, neg_one_mul, exp_neg, ← ofReal_exp, Real.exp_log pos] at v
  rw [vert_congr (σ := 2) (g := fun s => m * ((s - 1) * (s - -1))⁻¹ + G s / (s * (s + 1))) fun s k => ?_,
    vert_add (f := fun s => m * ((s - 1) * (s - -1))⁻¹) (((thin_poles d b).integrable ⟨le_rfl, le_rfl⟩).const_mul _)
      (T.integrable ⟨le, le_rfl⟩), vert_mul, T.shift le]
  · linear_combination -m * X / 2 * v + m / 2 * mul_inv_cancel₀ x
  have : s ≠ 0 := ne_zero_of_re_pos (by simp [k])
  have : s - 1 ≠ 0 := ne_zero_of_re_pos (by simp [k])
  rw [e s k, sub_zero, sub_neg_eq_add]; field_simp

theorem norm_exp_sub_le {z : ℂ} {θ : ℝ} (h : z.re ≤ 0) (p : 0 ≤ θ) (l : θ ≤ 1) : ‖1 - exp z‖ ≤ 2 * ‖z‖ ^ θ := by
  rw [norm_sub_rev]
  obtain k | k := le_total ‖z‖ 1
  · exact (norm_exp_sub_one_le k).trans (by gcongr; exact Real.self_le_rpow_of_le_one (norm_nonneg _) k l)
  · exact (norm_sub_le_of_le ((norm_exp z).trans_le (Real.exp_le_one_iff.2 h)) norm_one.le).trans
      (by linarith [Real.one_le_rpow k p])

theorem perron (pos : 0 < δ) (le : δ ≤ 1 / 2) : ∃ C ≥ 0, ∀ {c : ℕ → ℂ} {G : ℂ → ℂ} {m : ℂ} {σ M : ℝ}, c 0 = 0 →
    LSeriesSummable c 2 → σ ∈ Icc (1 / 2) 2 → DifferentiableOn ℂ G (re ⁻¹' Icc σ 2) →
    (∀ s : ℂ, s.re ∈ Icc σ 2 → ‖G s‖ ≤ M * (1 + |s.im|) ^ δ) → (∀ s : ℂ, s.re = 2 → LSeries c s = m * s / (s - 1) + G s) →
    ∀ x : ℕ, 0 < x → ‖∑ n ∈ Finset.Icc 1 x, c n - m * (x + 1 / 2)‖ ≤ C * (M * (x + 1 : ℝ) ^ (σ + 2 * δ)) := by
  refine ⟨(∫ t : ℝ, 18 * 6 ^ (1 - 2 * δ) * (1 + ‖t‖) ^ (-(1 + δ))) / ‖(2 * π : ℂ)‖, by positivity,
    fun {c G m σ M} z sum hσ d b e x hx => ?_⟩
  have M0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (b 2 (by simpa using hσ.2))
  have ne {s : ℂ} (h : σ ≤ s.re) : s * (s + 1) ≠ 0 :=
    mul_ne_zero (ne_zero_of_re_pos (by linarith [hσ.1])) (ne_zero_of_re_pos (by simp; linarith [hσ.1]))
  have T : Thin (fun s => G s / (s * (s + 1))) σ 2 := .of_sq (d.div (by fun_prop) fun s k => ne k.1) 0 (-1) (C := M) fun s k => by
    rw [sub_zero, sub_neg_eq_add, div_mul_cancel₀ _ (ne k.1), Real.sqrt_eq_rpow]
    exact (b s k).trans (by gcongr; simp)
  have x1 : (1 : ℝ) ≤ x := mod_cast hx
  have S := (hasSum_riesz z sum hσ.2 T e (X := x + 1) (by simp)).sub (hasSum_riesz z sum hσ.2 T e x1)
  rw [((Finset.Icc 1 x).hasSum c).unique (hasSum_subtype_iff_indicator.2 (S.congr_fun fun n => ?_))]
  swap
  · obtain rfl | p := n.eq_zero_or_pos
    · simp [z]
    obtain l | l := le_or_gt n x
    · have : (n : ℝ) ≤ x := mod_cast l
      rw [indicator_of_mem (by simp; omega), max_eq_left (by linarith), max_eq_left (by linarith)]; push_cast; ring
    · have : (x + 1 : ℝ) ≤ n := mod_cast l
      rw [indicator_of_notMem (by simp; omega), max_eq_right (by linarith), max_eq_right (by linarith), sub_self]
  have i (X : ℝ) := (integrable_vert (f := fun s => G s / (s * (s + 1))) (T.integrable ⟨le_rfl, hσ.2⟩) (Real.log X)).const_mul (X : ℂ)
  rw [show ∀ A B : ℂ, m * (((x + 1 : ℝ) : ℂ) ^ 2 - 1) / 2 + A - (m * (((x : ℝ) : ℂ) ^ 2 - 1) / 2 + B) - m * (x + 1 / 2) = A - B by
    intros; push_cast; ring, vert, vert, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (i _) (i _), norm_div, div_mul_eq_mul_div, ← integral_mul_const]
  refine div_le_div_of_nonneg_right (norm_integral_le_of_norm_le (((integrable_one_add_norm (by simpa)).const_mul _).mul_const _)
    (.of_forall fun t => ?_)) (norm_nonneg _)
  obtain ⟨s, rfl, rfl, hs⟩ : ∃ s : ℂ, s.re = σ ∧ s.im = t ∧ σ + t * I = s := ⟨_, by simp, by simp, rfl⟩
  rw [hs, Real.norm_eq_abs]
  have u : 0 < 1 + |s.im| := by positivity
  have X : (0 : ℝ) < x + 1 := by positivity
  have g₀ : Real.log x ≤ Real.log (x + 1) := by gcongr; simp
  have g₁ : Real.log (x + 1) - Real.log x ≤ 2 / (x + 1) := by
    rw [← Real.log_div X.ne' (by positivity)]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [div_sub_one (by positivity), div_le_div_iff₀ (by positivity) X]; linarith
  have low {w : ℂ} (h : 1 / 2 ≤ w.re) : (1 + |w.im|) / 3 ≤ ‖w‖ := by linarith [re_le_norm w, abs_im_le_norm w]
  have low' : (1 + |s.im|) / 3 ≤ ‖s + 1‖ := by simpa using low (w := s + 1) (by simp; linarith [hσ.1])
  have up : ‖s + 1‖ ≤ 3 * (1 + |s.im|) := (norm_le_abs_re_add_abs_im _).trans (by simp; grind)
  calc _ = ‖exp ((s + 1) * Real.log (x + 1))‖ * ‖1 - exp (-((s + 1) * (Real.log (x + 1) - Real.log x : ℝ)))‖ *
        (‖G s‖ / (‖s‖ * ‖s + 1‖)) := by
        simp only [← norm_mul, ← norm_div]
        rw [mul_one_sub, ← exp_add, ofReal_sub, mul_sub, neg_sub, add_sub_cancel, add_one_mul, add_one_mul, exp_add, exp_add,
          ← ofReal_exp, ← ofReal_exp, Real.exp_log X, Real.exp_log (by positivity)]
        congr 1; ring
    _ ≤ (x + 1 : ℝ) ^ (s.re + 1) * (2 * (3 * (1 + |s.im|) * (2 / (x + 1))) ^ (1 - 2 * δ)) *
        (M * (1 + |s.im|) ^ δ / ((1 + |s.im|) / 3 * ((1 + |s.im|) / 3))) := by
        gcongr ?_ * ?_ * (?_ / (?_ * ?_))
        · rw [norm_exp, re_mul_ofReal, Real.rpow_def_of_pos X, mul_comm]; rfl
        · refine (norm_exp_sub_le (θ := 1 - 2 * δ) ?_ (by linarith) (by linarith)).trans ?_
          · rw [neg_re, re_mul_ofReal, neg_nonpos]; exact mul_nonneg (by simp; linarith [hσ.1]) (by linarith)
          rw [norm_neg, norm_mul, Complex.norm_of_nonneg (sub_nonneg.2 g₀)]
          gcongr 2 * (?_ * ?_) ^ _; linarith
        exacts [b s ⟨le_rfl, hσ.2⟩, low hσ.1]
    _ = _ := by
        generalize 1 + |s.im| = w at u; generalize (x + 1 : ℝ) = y at X
        rw [show 3 * w * (2 / y) = 6 * w / y by ring, Real.div_rpow (by positivity) X.le, Real.mul_rpow (by simp) u.le, Real.rpow_neg u.le]
        simp only [two_mul δ, Real.rpow_add u, Real.rpow_add X, Real.rpow_sub u, Real.rpow_sub X, Real.rpow_one]
        field_simp; ring

end GaussianFoundations.HeckeCharacters₂

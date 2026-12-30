import GaussianModel.Foundations.Slopes.FiniteProducts

noncomputable section
namespace GaussianFoundations.RiemannRochFamily
open Finset MeasureTheory Real
variable {τ β m : ℝ}

theorem exp_neg_mul_le_max {x : ℝ} (hx : 0 ≤ x) (hτ : 0 < τ) (hβ : 0 < β) :
    exp (-(β / τ) * x) ≤ 1 - β * (1 - β) + β / τ * (1 - β) * max (τ - x) 0 := by
  obtain ⟨θ, rfl⟩ : ∃ θ, β = θ * τ := ⟨β / τ, by field_simp⟩
  have hθ : 0 < θ := pos_of_mul_pos_left hβ hτ.le
  rw [mul_div_cancel_right₀ _ hτ.ne', ← sub_self τ, max_sub_sub_left]
  have y : 0 ≤ θ * min x τ := by positivity
  calc _ ≤ exp (-(θ * min x τ)) := exp_le_exp.2 (by nlinarith [min_le_left x τ])
    _ ≤ (θ * min x τ + 1)⁻¹ := by rw [exp_neg]; gcongr; exact add_one_le_exp _
    _ ≤ 1 - θ * min x τ + (θ * min x τ) ^ 2 := by rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith [pow_nonneg y 3]
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (min_le_right x τ) (mul_nonneg hθ.le y)]

theorem lower_tail {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : ℝ → ℝ} {k : ℕ} (hf : Continuous f) (hτ : 0 < τ) (hβ : 0 < β)
    (β1 : β ≤ 1) (pμ : ∀ᵐ x ∂μ, 0 ≤ f x) (pν : ∀ᵐ x ∂ν, 0 ≤ f x) (e : ∀ θ, ∫ x, exp (θ * f x) ∂ν = (∫ x, exp (θ * f x) ∂μ) ^ k)
    (h : ∫ x, max (τ - f x) 0 ∂μ ≤ (τ - m) * μ.real .univ) :
    ∫ x, max (k * (1 - β) * m - f x) 0 ∂ν ≤ τ / β * μ.real .univ ^ k := by
  have θ : 0 < β / τ := by positivity
  have iμ : Integrable (fun x => max (τ - f x) 0) μ := .of_bound (by fun_prop) τ <| pμ.mono fun x p => by
    rw [norm_of_nonneg (by simp)]; simp [p, hτ.le]
  have iν : Integrable (fun x => exp (-(β / τ) * f x)) ν := .of_bound (by fun_prop) 1 <| pν.mono fun x p => by simp; positivity
  have one : ∫ x, exp (-(β / τ) * f x) ∂μ ≤ μ.real .univ * exp (-(β / τ * (1 - β) * m)) := by
    refine (integral_mono_of_nonneg (.of_forall fun _ => (exp_pos _).le) ((integrable_const _).add (iμ.const_mul _))
      (pμ.mono fun x p => exp_neg_mul_le_max p hτ hβ)).trans ?_
    rw [integral_add' (integrable_const _) (iμ.const_mul _), integral_const, integral_const_mul, smul_eq_mul]
    have := sub_nonneg.2 β1
    grw [h, ← add_one_le_exp]
    apply le_of_eq; field_simp; ring
  calc _ ≤ ∫ x, τ / β * exp (k * (β / τ * (1 - β) * m)) * exp (-(β / τ) * f x) ∂ν := by
        refine integral_mono_of_nonneg (.of_forall fun _ => le_max_right ..) (iν.const_mul _) (.of_forall fun x => max_le ?_ (by positivity))
        beta_reduce
        grw [mul_assoc (τ / β), ← exp_add, ← add_one_le_exp]
        field_simp; linarith
    _ ≤ τ / β * exp (k * (β / τ * (1 - β) * m)) * (μ.real .univ * exp (-(β / τ * (1 - β) * m))) ^ k := by rw [integral_const_mul, e]; gcongr
    _ = _ := by rw [exp_nat_mul, mul_assoc, ← mul_pow, mul_left_comm, ← exp_add]; simp

variable {L : Lin} [World L] {Y : L.Sub Unit} {g : ℕ → Equiv.Perm Site}

theorem laplace_adds {X' X Y' Y Z' Z : L.Sub Unit} (p : Adds X' X Y' Y Z' Z) (θ : ℝ) :
    ∫ x, exp (θ * x) ∂slopes Z' Z = (∫ x, exp (θ * x) ∂slopes X' X) * ∫ x, exp (θ * x) ∂slopes Y' Y := by
  rw [p.slopes_eq, Measure.conv, integral_map (by fun_prop) (by fun_prop), ← integral_prod_mul]
  simp only [mul_add, exp_add]

theorem slopes_bot_top : slopes (⊥ : L.Sub Unit) ⊤ = .dirac 0 :=
  slopes_eq (isSubbundlePair_bot Bdl.top) (integrable_dirac (by simp)) fun w => by simp [h0_neutral Neutral.bot Neutral.top bot_le]

variable (b : Bdl Y) (i : Pairwise fun j k => Indep (perm (g j) Y) (perm (g k) Y)) (d : Finset ℕ) (hτ : 0 < τ) (hβ : 0 < β) (β1 : β ≤ 1)
include b i hτ hβ β1

theorem h1_power_le (h : ∀ X, Bdl X → Y ≤ X → m * (1 - rk Y) ≤ ht X + τ * (rk X - rk Y)) :
    h1 (d.sup fun j => perm (g j) Y) ⊤ (-(#d * (1 - β) * m)) ≤ τ / β * (1 - rk Y) ^ #d := by
  have bg j := (subbundle_perm_iff (g j)).2 b
  have q (d : Finset ℕ) : IsSubbundlePair (d.sup fun j => perm (g j) Y) ⊤ := isSubbundlePair_top (by in_class)
  have y := isSubbundlePair_top b
  have := lower_tail (m := m) (k := #d) continuous_id' hτ hβ β1 ((slopesGe_iff_ae y).1 (slopesGe_top _))
    ((slopesGe_iff_ae (q d)).1 (slopesGe_top _)) (fun θ => ?_) ?_
  · simpa [h1_eq_integral (q d), slopes_univ y, neg_add_eq_sub] using this
  · induction d using Finset.cons_induction with
    | empty => simp [slopes_bot_top]
    | cons k d n ih =>
      rw [sup_cons, laplace_adds (adds_quot_quot (bg k) (q d).1 (Indep.finsetSup fun j m => i (ne_of_mem_of_not_mem m n)).symm), ih,
        card_cons, pow_succ', ← slopes_perm (g k) y, Lax.map_top]
  · have := h1_le y (w := -τ) (C := (τ - m) * (1 - rk Y)) fun X x l _ => by simp; linarith [h X x l]
    simpa [h1_eq_integral y, slopes_univ y, neg_add_eq_sub] using this

theorem h0_power_le (h : ∀ X, Bdl X → X ≤ Y → m * rk Y ≤ ht X + τ * (rk Y - rk X)) :
    h0 ⊥ (d.inf fun j => perm (g j) Y) (#d * (1 - β) * m) ≤ τ / β * rk Y ^ #d := by
  have bg j := (subbundle_perm_iff (g j)).2 b
  have q (d : Finset ℕ) : IsSubbundlePair ⊥ (d.inf fun j => perm (g j) Y) := isSubbundlePair_bot (by in_class)
  have y := isSubbundlePair_bot b
  have := lower_tail (μ := slopes ⊥ Y) (ν := slopes ⊥ (d.inf fun j => perm (g j) Y)) (m := m) (k := #d) continuous_neg hτ hβ β1
    (by simpa using (slopesLe_iff_ae y).1 (slopesLe_bot _)) (by simpa using (slopesLe_iff_ae (q d)).1 (slopesLe_bot _)) (fun θ => ?_) ?_
  · simpa [h0_eq_integral (q d), slopes_univ y, add_comm] using this
  · simp only [← neg_mul_comm]
    induction d using Finset.cons_induction with
    | empty => simp [slopes_bot_top]
    | cons k d n ih =>
      rw [inf_cons, laplace_adds (adds_sub_sub (bg k) (q d).2 (Indep.finsetInf fun j m => i (ne_of_mem_of_not_mem m n)).symm), ih,
        card_cons, pow_succ', ← slopes_perm (g k) y, Lax.map_bot]
  · have := h0_le y (w := τ) (C := (τ - m) * rk Y) fun X x _ l => by simp; linarith [h X x l]
    simpa [h0_eq_integral y, slopes_univ y, add_comm] using this

end GaussianFoundations.RiemannRochFamily

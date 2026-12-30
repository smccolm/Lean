import GaussianModel.Foundations.MovingDivisors.Defs

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {α : Type} {C : Constants L} {A : α → L.Sub Unit} {J J' : L.Place → ℝ}

theorem Constants.Regular.integrable : C.Regular A J → Integrable J := fun ⟨_, _, h⟩ => h.integrable
theorem Constants.Regular.nonneg : C.Regular A J → 0 ≤ᵐ[volume] J := fun ⟨_, _, h⟩ => h.nonneg

variable [RegularDivisors L]

theorem Constants.Regular.exists_limit {β : Type*} [PseudoMetricSpace β] {x : ℕ → β} {J : ℕ → L.Place → ℝ} (r : ∀ n, C.Regular A (J n))
    (cauchy : CauchySeq x) (h : ∀ m n, dist (x m) (x n) = ∫ v, |J m v - J n v|) :
    ∃ J', C.Regular A J' ∧ Tendsto (fun n => ∫ v, |J n v - J' v|) atTop (𝓝 0) := by
  have e n (f : L.Place →₁[volume] ℝ) : dist ((r n).integrable.toL1 _) f = ∫ v, |J n v - f v| :=
    (L1.dist_eq_integral_dist ..).trans (integral_congr_ae ((r n).integrable.coeFn_toL1.mono fun v h => by simp only [h, Real.dist_eq]))
  have d m n : dist ((r m).integrable.toL1 _) ((r n).integrable.toL1 _) = dist (x m) (x n) := by
    rw [e, h]; exact integral_congr_ae ((r n).integrable.coeFn_toL1.mono fun v h => by simp only [h])
  obtain ⟨f, t⟩ := cauchySeq_tendsto_of_complete (u := fun n => (r n).integrable.toL1 _) (by simpa only [Metric.cauchySeq_iff, d] using cauchy)
  rw [tendsto_iff_dist_tendsto_zero] at t; simp only [e] at t
  refine ⟨f, C.regularLaws.closed (L1.integrable_coeFn f) fun ε p => ?_, t⟩
  obtain ⟨n, l⟩ := (t.eventually_lt_const p).exists
  exact ⟨J n, r n, by simpa only [abs_sub_comm] using l⟩

namespace Sections
variable (σ : Sections C A) (h : C.Regular A J) (h' : C.Regular A J')

@[simp] theorem van_zero (k) : σ.van k 0 = ⊤ := rk_eq_card.1 (by simp [σ.vanLaws.rk_eq C.regularLaws.zero])

include h h'

theorem van_anti (l : J ≤ᵐ[volume] J') (k) : σ.van k J' ≤ σ.van k J := by
  rw [← inf_eq_right, ← σ.vanLaws.sup h h']; exact σ.vanLaws.congr (l.mono fun _ => max_eq_right) k

theorem dist_van_le (k) : dist (σ.van k J) (σ.van k J') ≤ ∫ v, |J v - J' v| := by
  refine (add_le_add (σ.vanLaws.exc_le h h' k) (σ.vanLaws.exc_le h' h k)).trans_eq ?_
  rw [← integral_add (by exact (h'.integrable.sub h.integrable).pos_part) (by exact (h.integrable.sub h'.integrable).pos_part)]
  congr 1; ext; grind

theorem eventually_dist_van : ∀ᶠ k in atTop, dist (σ.van k J) (σ.van k J') = ∫ v, |J v - J' v| := by
  have e {J} (h : C.Regular A J) : ∀ᶠ k in atTop, rk (σ.van k J) = k - ∫ v, J v :=
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (∫ v, J v)).mono fun k l => by simpa [σ.vanLaws.rk_eq h]
  have i := h.integrable.sup h'.integrable
  have : ∫ v, |J v - J' v| = ∫ v, (J ⊔ J' - J + (J ⊔ J' - J')) v := by congr 1; ext; simp; grind
  filter_upwards [e h, e h', e (C.regularLaws.sup h h')] with k a b s
  rw [this, integral_add' (i.sub h.integrable) (i.sub h'.integrable), integral_sub' i h.integrable, integral_sub' i h'.integrable]
  rw [σ.vanLaws.sup h h', rk_inf_eq_dist] at s; linarith

theorem ae_eq_of_van (e : ∀ k, σ.van k J = σ.van k J') : J =ᵐ[volume] J' := by
  have z : ∫ v, |J v - J' v| = 0 := by simpa [e, eq_comm] using (σ.eventually_dist_van h h').exists
  exact ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) (h.integrable.sub h'.integrable).abs).1 z).mono (by simp [sub_eq_zero])

omit h in
theorem tendsto_van {J : ℕ → L.Place → ℝ} (r : ∀ n, C.Regular A (J n)) (t : Tendsto (fun n => ∫ v, |J n v - J' v|) atTop (𝓝 0)) (k) :
    Tendsto (fun n => σ.van k (J n)) atTop (𝓝 (σ.van k J')) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => σ.dist_van_le (r n) h' k) t)

end Sections
end GaussianFoundations

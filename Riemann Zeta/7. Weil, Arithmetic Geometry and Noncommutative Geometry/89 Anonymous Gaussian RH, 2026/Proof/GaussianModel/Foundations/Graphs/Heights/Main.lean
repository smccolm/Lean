import GaussianModel.Foundations.Graphs.Heights.KernelHeight

noncomputable section
namespace GaussianFoundations.Heights
open MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c]

theorem isKernel_graph {φ : Z → ℝ} {z z' : Z} {t : ℝ} (p : IsProfile φ)
    (h : ∀ y : c.Point, y.Fine → CutsOut (fun m => y.meet (low z m) (low z' m)) t (y.graph φ)) :
    IsKernel c (fun m => c.tr (low z m) c.B) (fun m => c.tr (low z' m) c.B) t (c.K · φ) (∫ σ, φ σ) := by
  refine ⟨fun k => Curve.Div.alg_K (c.graph φ) k, c.fine.mono fun y F => ⟨_, F.apply_K p, ?_, h y F⟩⟩
  rw [← F.preserving.map_eq, integral_map F.preserving.aemeasurable (F.preserving.map_eq ▸ p.integrable.1),
    integral_withDensity_eq_integral_toReal_smul y.measurable_unit.ennreal_ofReal (by simp)]
  simp [Curve.Point.graph, y.unit_nonneg]

instance [RegularDivisors L] : GraphHeights c where
  out {t h w k} z l l' p w0 hk := by
    have P := c.S.isProfile_bump l
    have E u := c.expr_tr u c.expr_B
    have H (z : Z) m (p : m > 0) : ht (c.tr (low z m) c.B) ≤ c.S.C₀ * Z.exp z / m := by rw [mul_div_assoc, ← exp_low z p]; exact c.ht_B _
    have C z := mul_pos c.S.C₀_pos (Z.exp_pos z)
    have P' := (P.pullback z).smul p.le
    refine ((isKernel_graph ((P.shift z).smul p.le) fun _ F => F.cutsOut_shift l p z).ht_le (isKernel_graph P' fun _ F => F.cutsOut_pullback l p z)
      (l'.le.trans c.S.γ_le_one) (integral_nonneg P'.nonneg) (fun _ => c.isBundle_of_expr (E _)) (fun _ => c.isBundle_of_expr (E _))
      (fun _ => c.alg_of_expr (E _)) (fun _ => c.alg_of_expr (E _)) (C _) (C _) (H _) (H _) w0 hk).imp_right fun e => e.trans_eq ?_
    simp only [Pi.smul_apply, Flow.pullback, smul_eq_mul, integral_const_mul, integral_mul_left_eq_self, Z.exp_mul, Z.exp_real, Real.exp_log p]
    ring

end GaussianFoundations.Heights

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.OrderScale
import GaussianModel.Foundations.Graphs.SubspaceDrift

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs.Core c]

omit [RegularDivisors L] in
theorem drift_code_le (lip : c.Lipschitz) : ∃ C, ∀ h > 0, c.drift (c.A 1) (c.A 1) h ≤ C * h := by
  have a := c.alg_code
  obtain ⟨y, ⟨J, J0, mJ, iJ, pos, pure, C, hC⟩, n, e⟩ := (Frequently.and_eventually lip (c.normal.and (c.eventually_drift (a 1) (a 1)))).exists
  let E (k : ℕ) := {v | 0 < y.unit v ∧ y.unit v ≤ (k + 1) * J v}
  have mE k : MeasurableSet (E k) := by have := y.measurable_unit; unfold E; measurability
  obtain ⟨k, hk⟩ : ∃ k, 0 < ∫ v, (E k).indicator J v := by
    by_contra! h
    have z k := (integral_eq_zero_iff_of_nonneg (indicator_nonneg fun v _ => J0 v) (iJ.indicator (mE k))).1
      ((h k).antisymm (integral_nonneg (indicator_nonneg fun v _ => J0 v)))
    refine pos.ne' (integral_eq_zero_of_ae ?_)
    filter_upwards [ae_all_iff.2 z, pure, n.ae_unit_pos] with v z p u
    by_contra j
    obtain ⟨k, hk⟩ := exists_nat_ge (y.unit v / J v)
    exact j ((indicator_of_mem (s := E k) ⟨u ((p j).imp fun _ h => ⟨trivial, h⟩), (div_le_iff₀ ((J0 v).lt_of_ne' j)).1 (by linarith)⟩ J).symm.trans (z k))
  refine ⟨8 * C * (k + 1) / ∫ v, (E k).indicator J v, fun h hh => ?_⟩
  have r0 : 0 < (k + 1) * h := by positivity
  obtain ⟨s, hs⟩ := hC (2 * ((k + 1) * h)) (by positivity)
  have J1 v : 0 ≤ 2 * ((k + 1) * h) * J v := mul_nonneg (by positivity) (J0 v)
  let F v := excessUpToDepth (c.A 1) (y (c.A (s v))) v (2 * ((k + 1) * h) * J v)
  have hs : ∫ v, F v ≤ _ := le_of_eq_of_le (by simp only [F, excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ (J1 _), y.rk_code]) hs
  have iF : Integrable F := (iJ.const_mul (2 * ((k + 1) * h))).mono'
    (s.measurable_bind (fun z v => excessUpToDepth (c.A 1) (y (c.A z)) v (2 * ((k + 1) * h) * J v)) fun _ => by fun_prop).aestronglyMeasurable
    (.of_forall fun v => (Real.norm_of_nonneg (excessUpToDepth_nonneg ..)).trans_le ((excessUpToDepth_le_mul _ _ v (J1 v)).trans
      (mul_le_of_le_one_right (J1 v) ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_one _))))))
  have low v : (k + 1) * h * c.drift (c.A 1) (c.A 1) h / 2 * (E k).indicator J v ≤ F v := by
    by_cases m : v ∈ E k
    swap; simp [m, F]
    have j := mul_nonneg r0.le (J0 v)
    have h1 := le_lenTo_sub (sheaf (c.A 1) ⊔ sheaf (y (c.A (s v)))) v j (b := 2 * ((k + 1) * h) * J v) (by linarith)
    have h2 := excessUpToDepth_nonneg (c.A 1) (y (c.A (s v))) v ((k + 1) * h * J v)
    have h3 : c.drift (c.A 1) (c.A 1) h / 2 ≤ excessAtDepth (c.A 1) (y (c.A (s v))) v ((k + 1) * h * J v) := by
      refine le_trans ?_ (monotone_excAt _ _ v (a := y.unit v * h) (by nlinarith [m.2]))
      have := e v m.1 1 (s v) h
      simp only [tr_code, one_mul, Flow.exp_one] at this
      rw [this]; generalize (y.offset v * (s v)⁻¹)⁻¹ = τ
      linarith [c.drift_le (a 1) (a 1) (a 1) (a τ) h, excess_self₃ (c.A 1), excess_swap₂ (c.A 1) (c.A τ), c.rk_code τ,
        c.drift_zero (a 1) (a τ), c.monotone_drift (a 1) (a τ) hh.le]
    rw [excAt_eq (c.bdl 1) (y.isBundle_point_apply _)] at h3
    simp only [F, indicator_of_mem m, excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ (J1 _), excTo_eq (c.bdl 1) (y.isBundle_point_apply _) _ j] at h2 ⊢
    linarith [mul_le_mul_of_nonneg_left h3 j]
  have := (integral_mono ((iJ.indicator (mE k)).const_mul _) iF low).trans hs
  rw [integral_const_mul] at this
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  exact le_of_mul_le_mul_left (by linarith) r0

namespace Isolated
variable (I : Isolated c)

omit [RegularDivisors L] in
theorem drift_le_mul (lip : c.Lipschitz) : ∃ C, ∀ h > 0, c.drift I.B I.B h ≤ C * h := by
  obtain ⟨C, hC⟩ := drift_code_le lip
  obtain ⟨U, hU⟩ := I.excAt_le
  obtain ⟨y, v, ⟨l, e⟩, p, k⟩ := c.exists_drift I.alg I.alg (hU.and (c.eventually_drift (c.alg_code 1) (c.alg_code 1)))
  refine ⟨∑ u ∈ U, C / Z.exp u, fun h hh => ?_⟩
  rw [k, Finset.sum_mul]; refine (l ..).trans (Finset.sum_le_sum fun u _ => ?_)
  rw [mul_comm_div]; refine le_of_eq_of_le ?_ (hC _ (div_pos hh (Z.exp_pos u)))
  simpa only [tr_code, one_mul, mul_inv_cancel, inv_one, mul_div_cancel₀ _ (Z.exp_pos u).ne'] using e v p u (u * y.offset v) (h / Z.exp u)

/-- `1 - rk I.B - c.drift I.B (c.tr σ⁻¹ I.B) h`, as used in `Graphs.Isolated.s_zero`, `Graphs.Isolated.tail_eq_s`. -/
def s (σ : Z) (h : ℝ) : ℝ := 1 - rk I.B - c.drift I.B (c.tr σ⁻¹ I.B) h

omit [RegularDivisors L] in
theorem tail_eq_s : ∀ᶠ y in c.generic, ∀ v, 0 < y.unit v → ∀ z z' h,
    tail (I.meet y z z') v (y.unit v * (Z.exp z * h)) = I.s (z * y.offset v * z'⁻¹) h := by
  filter_upwards [c.eventually_dom I.alg, c.eventually_drift I.alg I.alg] with y d e v p z z' h
  rw [tail_meet, e v p, y.emb.rk_eq (y.dom_tr _ d), rk_tr, s]

omit [RegularDivisors L] in
theorem s_zero (σ : Z) : I.s σ 0 = 1 - rk I.B - exc I.B (c.tr σ⁻¹ I.B) := by rw [s, c.drift_zero I.alg (c.alg_tr _ I.alg)]

/-- Construction for code modulus used in `Graphs.Isolated.graphs`. -/
def agreement : Agreement Z where
  s := I.s
  γ := 1 - rk I.B
  t₁ := I.t₁
  C₀ := I.C₀
  t₁_pos := I.t₁_pos
  t₁_lt := I.t₁_lt
  γ_le_one := by simp
  C₀_pos := I.C₀_pos
  s_nonneg σ h := by simpa [s] using (c.drift_le_rk I.alg (c.alg_tr σ⁻¹ I.alg) h).2
  s_le σ h := sub_le_self _ (c.drift_nonneg I.alg (c.alg_tr _ I.alg) h)
  antitone_s σ _ _ l := sub_le_sub_left (c.monotone_drift I.alg (c.alg_tr _ I.alg) l) _
  exists_lt_s {σ t h} l :=
    (eventually_mem_nhdsWithin.and ((((c.continuousWithinAt_drift I.alg (c.alg_tr σ⁻¹ I.alg) h).mono Ioi_subset_Ici_self).tendsto.const_sub _).eventually_const_lt l)).exists
  s_eq_iff {σ} := by
    rw [s_zero, sub_eq_self, excess_eq_zero₂]
    exact ⟨fun l => inv_eq_one.1 (I.faithful (eq_of_le_of_rk_le l (by simp)).symm), by simp +contextual⟩
  dist_le_one {σ} l := not_lt.1 fun d => by
    obtain ⟨y, n, e, pure⟩ := (c.normal.and (I.tail_eq_s.and I.pure)).exists
    have k : Continuous (I.s · 0) := by
      simp only [s_zero]; exact continuous_const.sub (continuous_excess₃ continuous_const ((c.continuous_tr I.B).comp continuous_inv))
    have o : IsOpen {σ | I.t₁ < I.s σ 0 ∧ 1 < dist σ 1} := (isOpen_lt continuous_const k).and (isOpen_lt continuous_const (by fun_prop))
    obtain ⟨v, p, l, d⟩ := (n.frequently o.measurableSet (o.measure_ne_zero _ ⟨σ, l, d⟩)).exists
    obtain ⟨s, q, d'⟩ := pure v 1 1 (l.trans_le (le_of_eq_of_le (by simpa [meet] using (e v p 1 1 0).symm) (tail_le_share _ v 0)))
    exact d.not_gt (by simpa [q.offset_eq] using d')
  s_near ε hε := by
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr I.B) ε hε
    refine ⟨δ, hδ, fun σ σ' d a => ?_⟩
    unfold s
    linarith [c.drift_le I.alg (c.alg_tr σ'⁻¹ I.alg) I.alg (c.alg_tr σ⁻¹ I.alg) a, excess_self₃ I.B, excess_le_dist₂ (c.tr σ⁻¹ I.B) (c.tr σ'⁻¹ I.B),
      h ((dist_inv_inv σ σ').trans_lt d)]
  lintegral_le := by
    obtain ⟨y, n, e, d⟩ := (c.normal.and (I.tail_eq_s.and (c.eventually_dom I.alg))).exists
    have m : Measurable fun p : Z × ℝ => I.s p.1 p.2 :=
      (((c.measurable_drift I.alg I.alg).comp (measurable_fst.inv.prodMk measurable_snd)).const_sub (1 - rk I.B) :)
    have h := ENNReal.ofReal_le_ofReal (I.height_meet y 1 1)
    rw [← lintegral_tail, Z.exp_one, mul_one] at h
    rw [← n.lintegral_eq (m.sub_const I.t₁).ennreal_ofReal.lintegral_prod_right']
    refine le_trans (lintegral_mono fun v => ?_) h
    obtain z | p := (y.unit_nonneg v).eq_or_lt
    · simp [← z]
    conv_rhs => rw [← Real.smul_map_volume_mul_left p.ne', Measure.restrict_smul, lintegral_smul_measure,
      setLIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop), preimage_const_mul_Ioi₀ _ p, zero_div, abs_of_pos p, smul_eq_mul]
    gcongr with a
    exacts [by simpa using (e v p 1 1 a).ge, I.corank_meet_le₂ d 1 1]

/-- Construction for code modulus in terms of `Lin`, `World`. -/
@[reducible] def graphs : Graphs c :=
  letI : Data c := ⟨I.B, I.agreement⟩
  { fine := by
      filter_upwards [c.normal, c.eventually_dom I.alg, I.tail_eq_s, I.pure, c.eventually_graph] with y n d e p g
      exact ⟨n, d, e _, fun m z z' => not_lt.1 fun l => m ((p _ z z' l).imp fun _ h => ⟨trivial, h.1⟩), I.corank_meet_le₂ d,
        fun h => c.C.regularLaws.congr (Div.regular _ y) (g _ h).2, fun h => (g _ h).1.dom,
        fun h k => ((g _ h).1.apply_K k).trans (c.σ.vanLaws.congr (g _ h).2 k)⟩
    excessAt_eq_drift := c.eventually_drift
    expr_B := I.expr
    off_B := I.off
    rk_B := (sub_sub_cancel ..).symm
    ht_B := I.ht_le
    s_eq _ _ := rfl
    drift_le_mul := I.drift_le_mul }

end Isolated
end GaussianFoundations.Graphs

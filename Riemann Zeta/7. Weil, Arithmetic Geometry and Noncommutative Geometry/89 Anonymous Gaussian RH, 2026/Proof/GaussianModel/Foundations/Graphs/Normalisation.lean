import GaussianModel.Foundations.Graphs.OrderScale
import GaussianModel.Foundations.Graphs.Defs

noncomputable section
namespace GaussianFoundations.Graphs.Isolated
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} (I : Isolated c)

theorem spread_smul {y : c.Point} {τ : Z} {g : ℝ} (g0 : 0 ≤ g) (h : ∀ᵐ v, I.scale (τ • y) v = g * I.scale y v) :
    I.spread (τ • y) = ENNReal.ofReal g • (I.spread y).map (· * τ⁻¹) := by
  ext S m
  rw [Measure.smul_apply, Measure.map_apply (by fun_prop) m, I.spread_apply _ m, I.spread_apply _ (measurable_mul_const _ m), Point.Ω_smul,
    image_mul_right, smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
  exact lintegral_congr_ae (ae_restrict_of_ae (h.mono fun v e => by simp only [e, ENNReal.ofReal_mul g0]))

theorem spread_ne_zero {m} (h : ∀ᶠ y in c.generic, I.spread y = m) : m ≠ 0 := by
  rintro rfl
  obtain ⟨y, n, d, e⟩ := (c.frequently_pure.and_eventually ((c.eventually_dom I.alg).and h)).exists
  rw [spread, Measure.map_eq_zero_iff (by fun_prop), withDensity_eq_zero_iff (I.measurable_scale d).ennreal_ofReal.aemeasurable] at e
  refine n (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [e, I.ae_sound y] with v e s m using ((I.scale_pos d).2 (s m)).not_ge (by simpa using e)

theorem le_exp {F : Z → ℝ} {C g : ℝ} {z τ : Z} (p : 0 < F z) (b : ∀ z, F z ≤ C * Z.exp z⁻¹) (h : ∀ z, F z = g * F (z * τ)) : g ≤ Z.exp τ := by
  have x := Z.exp_pos τ
  have (n : ℕ) : ∀ z, (g / Z.exp τ) ^ n * (F z * Z.exp z) ≤ C := by
    induction n with
    | zero => intro z; simpa [le_mul_inv_iff₀ (Z.exp_pos z)] using b z
    | succ n ih => intro z; convert ih (z * τ⁻¹) using 1; rw [h (z * τ⁻¹), pow_succ]; simp; ring
  refine not_lt.1 fun l => ?_
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (C / (F z * Z.exp z)) ((one_lt_div x).2 l)
  exact (this n z).not_gt ((div_lt_iff₀ (mul_pos p (Z.exp_pos z))).1 hn)

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem exists_scale_smul : ∀ᶠ y in c.generic, ∀ τ : Z, ∃ g ≥ 0, ∀ᵐ v, I.scale (τ • y) v = g * I.scale y v := by
  filter_upwards [c.eventually_dom I.alg, I.tail_scale] with y d e τ
  obtain ⟨g, g0, h⟩ : ∃ g ≥ 0, ∀ v ∈ I.sound y, quantile (I.meet y (τ * (y.offset v)⁻¹) τ) I.level v = g * I.scale y v := by
    obtain n | ⟨w, hw⟩ := (I.sound y).eq_empty_or_nonempty
    · exact ⟨0, by simp [n]⟩
    have p := (I.scale_pos d).2 hw
    refine ⟨quantile (I.meet y (τ * (y.offset w)⁻¹) τ) I.level w / I.scale y w, div_nonneg (by simp) p.le, fun v hv => ?_⟩
    refine (quantile_of_ratio (F' := I.meet y (τ * (y.offset w)⁻¹) τ) (v' := w) (div_pos ((I.scale_pos d).2 hv) p) (fun b => ?_) _).trans (by ring)
    rw [mul_comm_div, e v hv w hw, mul_div_cancel₀ _ p.ne']
  refine ⟨g, g0, ?_⟩
  have o : (τ • y).Ω univ = y.Ω univ := by simp [(mul_right_surjective τ).range_eq]
  filter_upwards [I.ae_sound y, I.ae_sound (τ • y)] with v s s'
  by_cases m : v ∈ y.Ω univ
  · simp [I.scale_eq (s' (o ▸ m)), meet_smul, Point.offset_smul m, h v (s m)]
  · rw [scale, scale, indicator_of_notMem fun h => m (o ▸ h.1), indicator_of_notMem fun h => m h.1, mul_zero]

theorem scale_smul : ∀ᶠ y in c.generic, ∀ τ : Z, ∀ᵐ v, I.scale (τ • y) v = Z.exp τ * I.scale y v := by
  obtain ⟨m, hm⟩ := I.exists_spread
  filter_upwards [c.eventually_dom I.alg, I.exists_scale_smul, hm, c.eventually_smul hm] with y d h e e' τ
  choose g g0 h using h
  obtain ⟨δ, hδ, C, b⟩ := I.spread_ball_le d
  rw [e] at b
  let F z := m.real (Metric.ball z δ)
  have k τ z : F z = g τ * F (z * τ) := by
    have := I.spread_smul (g0 τ) (h τ)
    rw [e', e] at this
    conv_lhs => unfold F; rw [this]
    simp [F, map_measureReal_apply (measurable_mul_const _) measurableSet_ball, g0 τ]
  obtain ⟨z, p⟩ := Measure.nonempty_support (I.spread_ne_zero hm)
  have p : 0 < F z := ENNReal.toReal_pos ((Measure.mem_support_iff_forall z).1 p _ (Metric.ball_mem_nhds z hδ)).ne' (ne_top_of_le_ne_top (by simp) (b z))
  have l τ := le_exp (C := |C|) p (fun z => by
    have := Z.exp_pos z⁻¹
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) ((b z).trans (by gcongr; apply le_abs_self))) (k τ)
  have one : g τ * g τ⁻¹ = 1 := mul_right_cancel₀ p.ne' (by simpa [← k, mul_assoc] using congrArg (g τ * ·) (k τ⁻¹ (z * τ)).symm)
  have := mul_le_mul_of_nonneg_left (l τ⁻¹) (g0 τ)
  rw [one, Z.exp_inv, le_mul_inv_iff₀ (Z.exp_pos τ), one_mul] at this
  exact (l τ).antisymm this ▸ h τ

theorem exists_preserving : ∃ k > 0, ∀ᶠ y in c.generic,
    MeasurePreserving y.offset (volume.withDensity fun v => .ofReal (I.scale y v * (k * Z.exp (y.offset v)))) volume := by
  obtain ⟨m, hm⟩ := I.exists_spread
  obtain ⟨y, d, h, e, e'⟩ := ((c.eventually_dom I.alg).and (I.scale_smul.and (hm.and (c.eventually_smul hm)))).exists
  obtain ⟨δ, hδ, C, b⟩ := I.spread_ball_le d
  have : IsLocallyFiniteMeasure m := ⟨fun z => ⟨_, Metric.ball_mem_nhds z hδ, (e ▸ b z).trans_lt (by simp)⟩⟩
  let μ := m.withDensity fun σ => .ofReal (Z.exp σ)
  have int {f : Z → ℝ≥0∞} (h : Measurable f) : ∫⁻ σ, f σ ∂μ = ∫⁻ σ, .ofReal (Z.exp σ) * f σ ∂m :=
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) h
  have : IsLocallyFiniteMeasure μ := .withDensity_ofReal Z.continuous_exp
  have : μ.IsMulRightInvariant := ⟨fun τ => Measure.ext_of_lintegral _ fun f hf => by
    have := I.spread_smul (Z.exp_pos _).le (h τ⁻¹)
    rw [e', e, inv_inv] at this
    rw [lintegral_map hf (by fun_prop), int (by fun_prop), int hf]
    conv_rhs => rw [this, lintegral_smul_measure, lintegral_map (by fun_prop) (by fun_prop), smul_eq_mul, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_congr fun σ => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Z.exp_pos _).le, mul_comm (Z.exp τ⁻¹), ← Z.exp_mul, mul_inv_cancel_right]⟩
  obtain ⟨r, hr⟩ : ∃ r : NNReal, μ = r • volume := ⟨μ.inv.haarScalarFactor volume, by
    ext S; simpa using congrArg (· S⁻¹) (Measure.isMulLeftInvariant_eq_smul μ.inv volume)⟩
  have r0 : r ≠ 0 := by
    rintro rfl
    have := ae_neBot.2 (I.spread_ne_zero hm)
    rw [zero_smul, withDensity_eq_zero_iff (by fun_prop)] at hr
    obtain ⟨σ, h⟩ := hr.exists
    exact (Z.exp_pos σ).not_ge (by simpa using h)
  refine ⟨(r⁻¹ : NNReal), by positivity, ?_⟩
  filter_upwards [c.eventually_dom I.alg, hm] with y d e
  refine ⟨y.measurable_offset, Measure.ext_of_lintegral _ fun f hf => ?_⟩
  have := I.measurable_scale d
  rw [← (inv_smul_eq_iff₀ r0).2 hr, lintegral_smul_measure, int hf, ← e, spread, lintegral_map hf (by fun_prop), lintegral_map (by fun_prop) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop), lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ENNReal.smul_def, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine lintegral_congr fun v => ?_
  simp only [Pi.mul_apply, ENNReal.ofReal_mul (I.scale_nonneg y v), ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]; ring

include I in
theorem normalised : Nonempty (Normalised c) := by
  classical
  obtain ⟨k, k0, pres⟩ := I.exists_preserving
  let _ : Units c := ⟨fun y => if y.Dom I.B then fun v => I.scale y v * (k * Z.exp (y.offset v)) else 0⟩
  have yes {y : c.Point} (d : y.Dom I.B) : y.unit = fun v => I.scale y v * (k * Z.exp (y.offset v)) := ite_eq_left d
  have no {y : c.Point} (d : ¬y.Dom I.B) : y.unit = 0 := ite_eq_right d
  have kp σ := mul_pos k0 (Z.exp_pos σ)
  have pos {y : c.Point} {v} : 0 < y.unit v ↔ y.Dom I.B ∧ v ∈ I.sound y := by
    by_cases d : y.Dom I.B
    · simp [yes d, d, mul_pos_iff_of_pos_right (kp _), I.scale_pos d]
    · simp [no d, d]
  refine ⟨{ unit_nonneg y v := ?_, measurable_unit y := ?_, pure_of_unit h := Point.pure_offset (pos.1 h).2.1, normal := ?_ }⟩
  · by_cases d : y.Dom I.B
    exacts [yes d ▸ mul_nonneg (I.scale_nonneg y v) (kp _).le, by simp [no d]]
  · by_cases d : y.Dom I.B
    exacts [yes d ▸ (I.measurable_scale d).mul (by fun_prop), no d ▸ measurable_const]
  filter_upwards [c.eventually_dom I.alg, pres, I.scale_smul, I.tailOf_scale] with y d pres s e
  refine ⟨(I.ae_sound y).mono fun v h m => pos.2 ⟨d, h m⟩, by rwa [yes d], fun u => (s u).mono fun v h => ?_, fun {v v' u} p p' o ι κ _ _ f X a b => ?_⟩
  · simp only [yes d, yes (y := u • y) d, h]
    by_cases m : v ∈ I.sound y
    · have := Z.exp_pos u; rw [Point.offset_smul m.1, Z.exp_mul, Z.exp_inv]; field_simp
    · simp [scale, m]
  · simp only [yes d, mul_assoc]
    rw [e v (pos.1 p).2 v' (pos.1 p').2 o f a, o, Z.exp_mul]; ring_nf

end GaussianFoundations.Graphs.Isolated

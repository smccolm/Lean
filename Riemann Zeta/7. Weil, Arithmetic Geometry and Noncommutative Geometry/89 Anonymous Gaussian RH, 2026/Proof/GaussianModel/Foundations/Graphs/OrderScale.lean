-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.SingleSheet
import GaussianModel.Foundations.Graphs.IsolatedCode

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι] {c : Curve L Z} {v v' : L.Place} {t : ℝ}

theorem quantile_of_ratio {F F' : L.Sheaf ι} {r : ℝ} (p : 0 < r) (h : ∀ b, tail F v (r * b) = tail F' v' b) (t) :
    quantile F t v = r * quantile F' t v' := by
  rw [quantile, quantile, ← smul_eq_mul, ← Real.sInf_smul_of_nonneg p.le]; congr 1; ext a
  simp [mem_smul_set_iff_inv_smul_mem₀ p.ne', ← h, p, p.ne']

namespace Isolated
variable (I : Isolated c) {y : c.Point}

theorem alg : c.Alg I.B := c.alg_of_expr I.expr
theorem isBundle_translate (z) : Bdl (c.tr z I.B) := c.isBundle_of_expr (c.expr_tr z I.expr)

/-- `sheaf (c.tr z I.B) ⊔ sheaf (y (c.tr z' I.B))`, as used in `Graphs.Isolated.meet_smul`, `Graphs.Isolated.tail_meet`. -/
def meet (y : c.Point) (z z' : Z) : L.Sheaf Unit := sheaf (c.tr z I.B) ⊔ sheaf (y (c.tr z' I.B))

theorem meet_smul (u z z' : Z) : I.meet (u • y) z z' = I.meet y z (z' * u) := by simp [meet]

theorem tail_meet (y : c.Point) (z z' v a) : tail (I.meet y z z') v a = 1 - rk (y (c.tr z' I.B)) - excessAtDepth (c.tr z I.B) (y (c.tr z' I.B)) v a := by
  rw [excAt_eq (I.isBundle_translate z) (y.isBundle_point_apply _)]; simp [meet]

theorem twin_meet (y z z' u) : Twin (c.trExpr u) (I.meet y z z') (I.meet y (z * u) z') := by
  simpa [meet, c.tr_const (y.const _)] using
    (twin_sheaf (c.expr_tr z I.expr)).sup (c.isShift u) (twin_sheaf (Constants.expr_const (y.const (c.tr z' I.B))))

theorem moving_meet (z z') : c.Moving fun y => I.meet y z z' :=
  (MovingIn.const (Constants.sheaves_sheaf (c.reg_of_alg (c.alg_tr z I.alg)))).sup (.value (c.alg_tr z' I.alg))

theorem corank_meet_le₂ (d : y.Dom I.B) (z z') : sheafCorank (I.meet y z z') ≤ I.t₁ := I.cork_le z (y.const _) (by simp [d])

theorem height_meet (y z z') : height (I.meet y z z') - hid (I.meet y z z') ≤ I.C₀ * Z.exp z := by
  have := height_sup_le (sheaf (c.tr z I.B)) (sheaf (y (c.tr z' I.B)))
  rw [height_neutral (y.neutral _), height_sheaf (I.isBundle_translate z), ← meet] at this
  linarith [I.ht_le z, hiddenDegree_nonneg (I.meet y z z')]

theorem movingDiv_quantile [MovingDivisors c] (l : I.t₁ < t) (z z') : c.MovingDiv fun y => quantile (I.meet y z z') t :=
  MovingIn.quantile (I.moving_meet z z') ((c.eventually_dom I.alg).mono fun _ d => (I.corank_meet_le₂ d z z').trans_lt l)

theorem tail_near {ε} (hε : 0 < ε) : ∃ δ > 0, ∀ z w, dist z w < δ → ∀ y z' v a, tail (I.meet y z z') v a < tail (I.meet y w z') v a + ε := by
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuous_iff.1 (c.uniformContinuous_tr I.B) ε hε
  refine ⟨δ, hδ, fun z w d y z' v a => ?_⟩
  rw [tail_meet, tail_meet]
  linarith [Graphs.excessAtDepth_le (c.tr w I.B) (y (c.tr z' I.B)) (c.tr z I.B) (y (c.tr z' I.B)) v a, excess_self₃ (y (c.tr z' I.B)),
    excess_le_dist₂ (c.tr w I.B) (c.tr z I.B), h (dist_comm z w ▸ d)]

theorem exists_sound (y : c.Point) : ∃ E ∈ ae (volume : Measure L.Place), MeasurableSet E ∧ ∀ v ∈ E, y.Dom I.B → ∀ z,
    excessAtDepth (c.tr z I.B) (y I.B) v 0 = exc (val v (c.tr z I.B)) (val v (y I.B)) ∧ ∀ t > I.t₁, ∃ n : ℕ, tail (I.meet y z 1) v n < t := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  apply Eventually.exists_measurable_mem
  filter_upwards [ae_all_iff.2 fun n => ae_excAt_zero (c.tr (s n) I.B) (y I.B), ae_all_iff.2 fun n => ae_tendsto_tail (I.meet y (s n) 1)] with v h h' d z
  have k := c.continuous_tr I.B
  refine ⟨ds.induction_on z (isClosed_eq (continuous_excAt k continuous_const v 0) (continuous_excess₃ ((val v).continuous.comp k) continuous_const)) h, fun t l => ?_⟩
  obtain ⟨δ, hδ, e⟩ := I.tail_near (half_pos (sub_pos.2 l))
  obtain ⟨m, hm⟩ := ds.exists_dist_lt z hδ
  obtain ⟨n, hn⟩ := (((h' m).comp tendsto_natCast_atTop_atTop).eventually_lt_const (u := (t + I.t₁) / 2) (by linarith [I.corank_meet_le₂ d (s m) 1])).exists
  exact ⟨n, by dsimp only [Function.comp] at hn; linarith [e _ _ hm y 1 v n]⟩

/-- `y.Ω univ ∩ (I.exists_sound y).choose`, as used in `Graphs.Isolated.ae_sound`, `Graphs.Isolated.measurableSet_sound`. -/
def sound (y : c.Point) : Set L.Place := y.Ω univ ∩ (I.exists_sound y).choose

theorem measurableSet_sound (y) : MeasurableSet (I.sound y) := (y.measurableSet_Ω .univ).inter (I.exists_sound y).choose_spec.2.1
theorem ae_sound (y) : ∀ᵐ v, v ∈ y.Ω univ → v ∈ I.sound y := mem_of_superset (I.exists_sound y).choose_spec.1 fun _ h m => ⟨m, h⟩

/-- `(I.t₁ + (1 - rk I.B)) / 2`, as used in `Graphs.Isolated.lt_level`, `Graphs.Isolated.crosses`. -/
def level : ℝ := (I.t₁ + (1 - rk I.B)) / 2

theorem lt_level : I.t₁ < I.level := left_lt_add_div_two.2 I.t₁_lt

/-- Construction for order scale used in `Graphs.Isolated.scale_eq`, `Graphs.Isolated.scale_pos`. -/
def scale (y : c.Point) : L.Place → ℝ := (I.sound y).indicator fun v => quantile (I.meet y (y.offset v)⁻¹ 1) I.level v

theorem scale_nonneg (y v) : 0 ≤ I.scale y v := indicator_nonneg (by simp) v
theorem scale_eq (s : v ∈ I.sound y) : I.scale y v = quantile (I.meet y (y.offset v)⁻¹ 1) I.level v := indicator_of_mem s _

/-- Construction for order scale used in `Graphs.Isolated.spread_apply`, `Graphs.Isolated.exists_spread`. -/
def spread (y : c.Point) : Measure Z := (volume.withDensity fun v => .ofReal (I.scale y v)).map y.offset

theorem spread_apply (y : c.Point) {S} (m : MeasurableSet S) : I.spread y S = ∫⁻ v in y.Ω S, .ofReal (I.scale y v) := by
  rw [spread, Measure.map_apply y.measurable_offset m, withDensity_apply _ (y.measurable_offset m), y.Ω_eq, ← Measure.restrict_restrict (y.measurableSet_Ω .univ)]
  exact (setLIntegral_eq_of_support_subset fun v h => (mem_of_indicator_ne_zero (s := I.sound y) fun (e : I.scale y v = 0) => by simp [e] at h).1).symm

section
variable (d : y.Dom I.B)
include d

theorem exists_tail_lt (s : v ∈ I.sound y) (l : I.t₁ < t) (z) : ∃ n : ℕ, tail (I.meet y z 1) v n < t :=
  ((I.exists_sound y).choose_spec.2.2 v s.2 d z).2 t l

theorem lt_quantile_iff (s : v ∈ I.sound y) (l : I.t₁ < t) {z a} (ha : 0 ≤ a) : a < quantile (I.meet y z 1) t v ↔ t < tail (I.meet y z 1) v a :=
  let ⟨_, h⟩ := I.exists_tail_lt d s l z; Places.lt_quantile_iff ⟨_, h.le⟩ ha

theorem tail_quantile (s : v ∈ I.sound y) (l : I.t₁ < t) (z) : tail (I.meet y z 1) v (quantile (I.meet y z 1) t v) ≤ t :=
  not_lt.1 fun h => lt_irrefl _ ((I.lt_quantile_iff d s l (by simp)).2 h)

theorem crosses (s : v ∈ I.sound y) : Crosses (I.meet y (y.offset v)⁻¹ 1) I.level v := by
  refine ⟨?_, I.exists_tail_lt d s I.lt_level _⟩
  rw [tail_meet, Curve.tr_one, ((I.exists_sound y).choose_spec.2.2 v s.2 d _).1, (Point.pure_offset s.1).val_tr _ d]
  simpa [d, level] using add_div_two_lt_right.2 I.t₁_lt

theorem scale_pos : 0 < I.scale y v ↔ v ∈ I.sound y :=
  ⟨fun h => mem_of_indicator_ne_zero h.ne', fun s => I.scale_eq s ▸ (I.lt_quantile_iff d s I.lt_level le_rfl).2 (I.crosses d s).1⟩

omit d in
theorem continuous_tail (y z' v a) : Continuous fun z => tail (I.meet y z z') v a := by simp only [tail_meet]; fun_prop

theorem measurable_scale : Measurable (I.scale y) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ha | ha := lt_or_ge a 0
  · exact (eq_univ_of_forall fun v => ha.trans_le (I.scale_nonneg y v) : I.scale y ⁻¹' Ioi a = univ) ▸ .univ
  have m := (measurable_uncurry_of_continuous_of_measurable (fun v => I.continuous_tail y 1 v a) fun _ => by fun_prop).comp
    (y.measurable_offset.inv.prodMk measurable_id)
  convert (I.measurableSet_sound y).inter (m (measurableSet_Ioi (a := I.level))) using 1
  ext v
  by_cases s : v ∈ I.sound y
  · simp [s, I.scale_eq s, I.lt_quantile_iff d s I.lt_level ha]
  · simp [s, scale, ha]

theorem spread_ball_le : ∃ δ > 0, ∃ C, ∀ z, I.spread y (Metric.ball z δ) ≤ .ofReal (C * Z.exp z⁻¹) := by
  obtain ⟨t, l, l'⟩ := exists_between I.lt_level
  obtain ⟨δ, hδ, e⟩ := I.tail_near (sub_pos.2 l')
  refine ⟨δ, hδ, I.C₀ / (t - I.t₁), fun z => ?_⟩
  have k := I.corank_meet_le₂ d z⁻¹ 1
  rw [I.spread_apply y measurableSet_ball]
  calc _ ≤ ∫⁻ v, .ofReal (quantile (I.meet y z⁻¹ 1) t v) := by
        refine le_trans (setLIntegral_mono_ae' (y.measurableSet_Ω measurableSet_ball) ?_) (setLIntegral_le_lintegral ..)
        filter_upwards [I.ae_sound y] with v s m
        have s := s (y.Ω_mono (subset_univ _) m)
        rw [I.scale_eq s]
        exact ENNReal.ofReal_le_ofReal (quantile_le (by simp) ((e _ z⁻¹ (by rw [dist_inv_inv]; exact Point.offset_mem m) ..).le.trans
          (by linarith [I.tail_quantile d s l z⁻¹])))
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (integrable_quantile (k.trans_lt l)) (.of_forall (by simp)), div_mul_eq_mul_div]
      exact ENNReal.ofReal_le_ofReal ((integral_quantile_le (k.trans_lt l)).trans
        (div_le_div₀ (mul_pos I.C₀_pos (Z.exp_pos _)).le (I.height_meet ..) (sub_pos.2 l) (by linarith)))

end

variable [RegularDivisors L] [MovingDivisors c] [PurePlaces c]

theorem tailOf_scale : ∀ᶠ y in c.generic, ∀ v ∈ I.sound y, ∀ v' ∈ I.sound y, ∀ {u}, y.offset v = u * y.offset v' →
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {X : L.Sub ι}, c.Alg X → ∀ b,
      tailOf f X v (I.scale y v * b) = tailOf f (c.tr u X) v' (I.scale y v' * b) := by
  filter_upwards [c.one_ratio, c.eventually_dom I.alg] with y h d v s v' s' u e ι κ _ _ f X a b
  obtain ⟨r, p, k, h⟩ := h (e ▸ Point.pure_offset s.1) (Point.pure_offset s'.1)
    (by simpa [e] using I.twin_meet y (y.offset v)⁻¹ 1 u) (I.crosses d s) (I.crosses d s')
  rw [← h f a, I.scale_eq s, I.scale_eq s', quantile_of_ratio p k, mul_assoc]

theorem tail_scale : ∀ᶠ y in c.generic, ∀ v ∈ I.sound y, ∀ v' ∈ I.sound y, ∀ z z' b,
    tail (I.meet y (z * (y.offset v)⁻¹) z') v (I.scale y v * b) = tail (I.meet y (z * (y.offset v')⁻¹) z') v' (I.scale y v' * b) := by
  filter_upwards [I.tailOf_scale] with y h v s v' s' z z' b
  obtain ⟨_, _, X, f, x, e, e'⟩ := I.twin_meet y (z * (y.offset v)⁻¹) z' (y.offset v * (y.offset v')⁻¹)
  rw [mul_assoc, inv_mul_cancel_left] at e'
  rw [← e, ← e', ← tailOf_eq f (c.isBundle_of_expr x), ← tailOf_eq f ((c.isShift _).isBundleCondition x)]
  exact h v s v' s' (by simp) f (c.alg_of_expr x) b

theorem exists_spread : ∃ m, ∀ᶠ y in c.generic, I.spread y = m := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  have ex (n) (t : {t : ℚ // I.t₁ < t}) : ∃ ν : Set Z → ℝ≥0∞, ∀ᶠ y in c.generic, ∀ S, MeasurableSet S →
      ∫⁻ v in y.Ω S, .ofReal (quantile (I.meet y (s n)⁻¹ 1) t.1 v) = ν S := by
    let D : c.Div := .of fun y => quantile (I.meet y (s n)⁻¹ 1) t.1
    refine ⟨fun S => .ofReal (D.part S).mass, ?_⟩
    filter_upwards [D.mass_part, Div.coe_of (I.movingDiv_quantile t.2 (s n)⁻¹ 1)] with y h e S m
    rw [h S m, ofReal_integral_eq_lintegral_ofReal (D.integrable y).restrict (.of_forall (D.nonneg y))]
    exact lintegral_congr_ae (e.symm.fun_comp ENNReal.ofReal).restrict
  choose ν hν using ex
  have all := (c.eventually_dom I.alg).and (I.tail_scale.and (eventually_countable_forall.2 fun n => eventually_countable_forall.2 (hν n)))
  obtain ⟨G, hG, all⟩ := all.exists_mem
  suffices le : ∀ y ∈ G, ∀ y' ∈ G, I.spread y ≤ I.spread y' from
    let ⟨y, h⟩ := Filter.nonempty_of_mem hG; ⟨_, mem_of_superset hG fun y' h' => (le _ h' y h).antisymm (le y h _ h')⟩
  intro y h y' h'
  obtain ⟨d, e, q⟩ := all y h
  obtain ⟨d', -, q'⟩ := all y' h'
  refine Measure.le_iff.2 fun S m => ENNReal.le_of_forall_lt_one_mul_le fun ρ hρ => ?_
  lift ρ to NNReal using hρ.ne_top
  obtain ⟨t', l', low⟩ : ∃ t' > I.level, ∀ v ∈ I.sound y, tail (I.meet y (y.offset v)⁻¹ 1) v (I.scale y v * ρ) = t' := by
    obtain n | ⟨w, hw⟩ := (I.sound y).eq_empty_or_nonempty
    · exact ⟨I.level + 1, by simp [n]⟩
    refine ⟨_, (I.lt_quantile_iff d hw I.lt_level (mul_nonneg (I.scale_nonneg y w) ρ.2)).1 ?_, fun v hv => by simpa using e v hv w hw 1 1 ρ⟩
    rw [← I.scale_eq hw]; exact mul_lt_of_lt_one_right ((I.scale_pos d).2 hw) (by exact_mod_cast hρ)
  obtain ⟨t, l1, l2⟩ := exists_rat_btwn l'
  have l := I.lt_level.trans l1
  obtain ⟨δ, hδ, near⟩ := I.tail_near (lt_min (sub_pos.2 l1) (sub_pos.2 l2))
  have small n S (m : MeasurableSet S) (b : S ⊆ Metric.ball (s n) δ) : ρ * I.spread y S ≤ I.spread y' S := by
    rw [I.spread_apply _ m, I.spread_apply _ m, ← lintegral_const_mul' _ _ (by simp)]
    refine le_trans (setLIntegral_mono_ae' (y.measurableSet_Ω m) ?_) (((q n ⟨t, l⟩ S m).trans (q' n ⟨t, l⟩ S m).symm).trans_le
      (setLIntegral_mono_ae' (y'.measurableSet_Ω m) ?_))
    · filter_upwards [I.ae_sound y] with v k m
      have k := k (y.Ω_mono (subset_univ _) m)
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul ρ.coe_nonneg, mul_comm]
      refine ENNReal.ofReal_le_ofReal ((I.lt_quantile_iff d k l (mul_nonneg (I.scale_nonneg ..) ρ.coe_nonneg)).2 ?_).le
      linarith [near (y.offset v)⁻¹ (s n)⁻¹ (by rw [dist_inv_inv]; exact b (Point.offset_mem m)) y 1 v (I.scale y v * ρ), low v k,
        min_le_right (t - I.level) (t' - t)]
    · filter_upwards [I.ae_sound y'] with v k m
      have k := k (y'.Ω_mono (subset_univ _) m)
      refine ENNReal.ofReal_le_ofReal (quantile_le (I.scale_nonneg ..) ?_)
      have := I.tail_quantile d' k I.lt_level (y'.offset v)⁻¹
      rw [← I.scale_eq k] at this
      linarith [near (s n)⁻¹ (y'.offset v)⁻¹ (by rw [dist_inv_inv, dist_comm]; exact b (Point.offset_mem m)) y' 1 v (I.scale y' v),
        min_le_left (t - I.level) (t' - t)]
  let U n := S ∩ Metric.ball (s n) δ
  have mU := MeasurableSet.disjointed fun n => show MeasurableSet (U n) from m.inter measurableSet_ball
  have : S = ⋃ n, disjointed U n := by
    rw [iUnion_disjointed, ← inter_iUnion]; exact (inter_eq_left.2 fun z _ => mem_iUnion.2 (ds.exists_dist_lt z hδ)).symm
  rw [this, measure_iUnion (disjoint_disjointed U) mU, measure_iUnion (disjoint_disjointed U) mU, ← ENNReal.tsum_mul_left]
  exact ENNReal.tsum_le_tsum fun n => small n _ (mU n) ((disjointed_subset U n).trans inter_subset_right)

end Isolated
end GaussianFoundations.Graphs

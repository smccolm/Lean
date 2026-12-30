-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.DivisorKernels

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} [Finite ι] (c : Curve L Z) [MovingDivisors c]
  [Graphs.Core c] {φ : Z → ℝ} {X Y X' Y' : L.Sub ι} {a b : ℝ}

omit [RegularDivisors L] in
theorem exists_excMod (hX : c.Alg X) (hY : c.Alg Y) (p : IsProfile φ) : ∃ r, ∀ᶠ y : c.Point in c.generic, excMod (y.graph φ) X (y Y) = r := by
  obtain ⟨B, e, l⟩ := Class.closure_iff_seq.1 hX
  choose r hr using fun n => ((MovingIn.const (Constants.sheaves_sheaf (c.reg_of_alg (c.alg_of_expr (e n))))).sup (MovingIn.value hY)).exists_lenMod (c.graph φ)
  refine ⟨limUnder atTop fun n => r n - rk Y * ∫ σ, φ σ, ?_⟩
  filter_upwards [eventually_countable_forall.2 hr, c.normal, c.coe_graph p, c.eventually_dom hY] with y hr n g d
  have i := n.integrable_graph p.integrable
  refine ((((continuous_excMod i (y.ae_graph_nonneg p) continuous_id (continuous_const (y := y Y))).tendsto X).comp l).congr fun m => ?_).limUnder_eq.symm
  simp [excMod_eq i (y.ae_graph_nonneg p) (c.isBundle_of_expr (e m)) (y.isBundle_point_apply Y), ← lenMod_congr g, hr, n.integral_graph p.integrable.1, d]

omit [RegularDivisors L] in
theorem exists_excTo (hX : c.Alg X) (hY : c.Alg Y) : ∃ G : Z × ℝ → ℝ, ∀ᶠ y : c.Point in c.generic,
    ∀ v u a, excessUpToDepth (c.tr u X) (y Y) v (y.unit v * (Z.exp u * a)) = y.unit v * (Z.exp u * G (u * y.offset v, a)) := by
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  let φ (i : ℕ × ℚ × ℚ) := (Metric.ball (s i.1) i.2.1).indicator fun _ => max (i.2.2 : ℝ) 0
  choose r hr using fun i => c.exists_excMod hX hY (φ := φ i) (.const measurableSet_ball Metric.isBounded_ball (le_max_right ..))
  let P (G : Z × ℝ → ℝ) := Continuous G ∧ ∀ i, ∫ σ in Metric.ball (s i.1) (i.2.1 : ℚ), G (σ, (i.2.2 : ℚ)) = r i
  have le {G G'} (h : P G) (h' : P G') : G ≤ G' := fun x => by
    refine (ds.prodMap Rat.denseRange_cast).induction_on x (isClosed_le h.1 h'.1) fun ⟨n, a⟩ => not_lt.1 fun l => ?_
    have k {G} (h : P G) : Continuous fun σ => G (σ, a) := h.1.comp (by fun_prop)
    obtain ⟨δ, hδ, e⟩ := Metric.eventually_nhds_iff_ball.1 ((k h').continuousAt.eventually_lt (k h).continuousAt l)
    obtain ⟨q, q0, q1⟩ := exists_rat_btwn hδ
    have i {G} (h : P G) : IntegrableOn (fun σ => G (σ, a)) (Metric.ball (s n) q) :=
      ((k h).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
    have lt : ∀ᵐ σ ∂volume.restrict (Metric.ball (s n) q), G' (σ, a) < G (σ, a) :=
      ae_restrict_of_forall_mem measurableSet_ball fun σ m => e σ (Metric.ball_subset_ball q1.le m)
    have := ae_restrict_neBot.2 (Metric.measure_ball_pos volume (s n) q0).ne'
    obtain ⟨σ, l, e⟩ := (lt.and ((integral_eq_iff_of_ae_le (i h') (i h) (lt.mono fun _ => le_of_lt)).1 ((h'.2 (n, q, a)).trans (h.2 _).symm))).exists
    exact l.ne e
  refine ⟨Classical.epsilon P, ?_⟩
  filter_upwards [eventually_countable_forall.2 hr, c.normal] with y hr n
  obtain ⟨G, k, z, e⟩ := n.exists_local hX (c.alg_of_const (y.const Y))
  simp only [c.tr_const (y.const Y)] at e
  suffices h : P G by have h' := Classical.epsilon_spec ⟨G, h⟩; rwa [(le h' h).antisymm (le h h')]
  refine ⟨k, fun i => ?_⟩
  rw [← hr, ← integral_indicator measurableSet_ball, ← n.integral_graph ((Continuous.aestronglyMeasurable (by fun_prop)).indicator measurableSet_ball)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have := e v 1 (φ i (y.offset v))
  simp only [tr_one, Flow.exp_one, one_mul] at this
  simp only [Point.graph, this]; congr 1
  by_cases m : y.offset v ∈ Metric.ball (s i.1) i.2.1
  · simp only [φ, indicator_of_mem m]
    obtain l | l := le_total (i.2.2 : ℝ) 0
    · rw [z _ _ l, z _ _ (max_le l le_rfl)]
    · rw [max_eq_left l]
  · simp only [φ, indicator_of_notMem m, z _ _ le_rfl]

omit [RegularDivisors L] in
theorem exists_excAt (hX : c.Alg X) (hY : c.Alg Y) : ∃ H : Z → ℝ → ℝ, ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = H (z * y.offset v * z'⁻¹) a := by
  obtain ⟨G, e⟩ := c.exists_excTo hX hY
  refine ⟨fun σ a => derivWithin (fun b => G (σ, b)) (Ici (max a 0)) (max a 0), ?_⟩
  filter_upwards [c.eventually_smul e, c.normal] with y e n v p z z' a
  obtain ⟨w, q, u⟩ := n.exists_place (n.unit_smul z')
  obtain ⟨x, hx⟩ : ∃ x, z * y.offset v = x * y.offset w := ⟨_ * (y.offset w)⁻¹, (inv_mul_cancel_right ..).symm⟩
  have t := n.excAt_tr p q hx hX (c.alg_of_const (y.const (c.tr z' Y))) a
  simp only [c.tr_const (y.const _)] at t
  have e := e z' w x
  simp only [u, Point.smul_apply, Point.offset_smul (S := univ) ⟨_, trivial, Point.pure_of_unit q⟩, ← mul_assoc] at e
  have k := mul_pos q (Z.exp_pos x)
  have d := ((hasDerivWithinAt_excessUpToDepth (c.tr x X) (y (c.tr z' Y)) w (mul_nonneg k.le (le_max_right a 0))).comp (s := Ici (max a 0)) (max a 0)
    (hasDerivAt_const_mul _).hasDerivWithinAt fun b m => mul_le_mul_of_nonneg_left m k.le).div_const (y.unit w * Z.exp x)
  simp only [Function.comp, e, mul_div_cancel_left₀ _ k.ne', mul_div_cancel_right₀ _ k.ne'] at d
  rw [t, hx, d.derivWithin (uniqueDiffWithinAt_Ici _), ← mul_assoc]
  obtain l | l := le_total a 0
  · simp [l, excessAtDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos k.le l)]
  · simp [l]

omit [RegularDivisors L] [MovingDivisors c] in
theorem drift_eq {d} (h : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d) :
    c.drift X Y a = d := by
  obtain ⟨y, n, e, e'⟩ := (c.normal.and (h.and (Classical.epsilon_spec (p := fun d => ∀ᶠ y : c.Point in c.generic,
    ∀ v, 0 < y.unit v → excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) = d) ⟨d, h⟩))).exists
  obtain ⟨v, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  exact (e' v p).symm.trans (e v p)

variable (hX : c.Alg X) (hY : c.Alg Y)
include hX hY

omit [RegularDivisors L] in
theorem eventually_drift : ∀ᶠ y : c.Point in c.generic, ∀ v, 0 < y.unit v → ∀ z z' a,
    excessAtDepth (c.tr z X) (y (c.tr z' Y)) v (y.unit v * (Z.exp z * a)) = c.drift X (c.tr (z * y.offset v * z'⁻¹)⁻¹ Y) a := by
  obtain ⟨H, e⟩ := c.exists_excAt hX hY
  have (σ : Z) (a) : c.drift X (c.tr σ⁻¹ Y) a = H σ a := c.drift_eq (e.mono fun y e v p => by simpa using e v p 1 (σ⁻¹ * y.offset v) a)
  simpa only [this] using e

omit [RegularDivisors L] in
theorem exists_drift {p : c.Point → Prop} (h : ∀ᶠ y in c.generic, p y) : ∃ (y : c.Point) (v : L.Place), p y ∧ 0 < y.unit v ∧
    c.drift X Y = fun a => excessAtDepth X (y (c.tr (y.offset v) Y)) v (y.unit v * a) := by
  obtain ⟨y, n, h, e⟩ := (c.normal.and (h.and (c.eventually_drift hX hY))).exists
  obtain ⟨v, p, -⟩ := n.exists_place (.of_forall fun _ => trivial)
  exact ⟨y, v, h, p, funext fun a => by simpa using (e v p 1 (y.offset v) a).symm⟩

omit [RegularDivisors L] in
theorem monotone_drift : Monotone (c.drift X Y) := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  exact e ▸ (monotone_excAt ..).comp (monotone_mul_left_of_nonneg p.le)

omit [RegularDivisors L] in
theorem drift_nonneg (a) : 0 ≤ c.drift X Y a := by obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal; simp [e]

omit [RegularDivisors L] in
theorem drift_le_rk (a) : c.drift X Y a ≤ rk X ∧ c.drift X Y a ≤ Nat.card ι - rk Y := by
  obtain ⟨y, v, d, p, e⟩ := c.exists_drift hX hY (c.eventually_dom hY)
  rw [e]; refine ⟨(excessAt_le_excess ..).trans (excess_le_rk₂ ..), (excessAt_le_excess ..).trans ?_⟩
  simpa [exc, d] using rk_le_card (X ⊔ y (c.tr (y.offset v) Y))

omit [RegularDivisors L] in
theorem drift_of_nonpos (l : a ≤ 0) : c.drift X Y a = c.drift X Y 0 := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  simp [e, excessAtDepth_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos p.le l)]

omit [RegularDivisors L] in
theorem continuousWithinAt_drift (a) : ContinuousWithinAt (c.drift X Y) (Ici a) a := by
  obtain ⟨y, v, -, p, e⟩ := c.exists_drift hX hY c.normal
  exact e ▸ (continuousWithinAt_excessAtDepth ..).comp (by fun_prop) fun b m => mul_le_mul_of_nonneg_left m p.le

omit [RegularDivisors L] in
theorem drift_zero : c.drift X Y 0 = exc X Y := by
  obtain ⟨y, n, d, d', e⟩ := (c.normal.and ((c.eventually_dom hX).and ((c.eventually_dom hY).and (c.eventually_drift hX hY)))).exists
  obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
  obtain ⟨v, p, h⟩ := n.exists_place (ae_all_iff.2 fun n => ae_excAt_zero X (y (c.tr (s n) Y)))
  have k := y.continuous_tr d'
  have := ds.induction_on (p := fun z => excessAtDepth X (y (c.tr z Y)) v 0 = exc (val v X) (val v (y (c.tr z Y)))) (y.offset v)
    (isClosed_eq (continuous_excAt continuous_const k v 0) (continuous_excess₃ continuous_const ((val v).continuous.comp k))) h
  have e := e v p 1 (y.offset v) 0
  simp only [tr_one, mul_zero, one_mul, mul_inv_cancel, inv_one] at e
  rw [← e, this, (Point.pure_of_unit p).val_eq d, exc, ← val_sup v (y.neutral _) (y.neutral _), Spec.rk_eq, Spec.rk_eq, ← exc,
    y.emb.exc_apply_apply (y.dom_tr _ d) (y.dom_tr _ d'), PartialRankEmbedding.exc_apply_apply _ hX hY]

omit [RegularDivisors L] in
theorem drift_tr (u a) : c.drift (c.tr u X) (c.tr u Y) (Z.exp u * a) = c.drift X Y a :=
  c.drift_eq ((c.eventually_drift hX hY).mono fun y e v p => by simpa only [mul_inv_cancel, inv_one, tr_one, tr_tr] using e v p u (u * y.offset v) a)

omit [RegularDivisors L] in
theorem drift_le (hX' : c.Alg X') (hY' : c.Alg Y') (a) : c.drift X Y a ≤ c.drift X' Y' a + (exc X X' + exc Y' Y) := by
  obtain ⟨y, v, ⟨d, d', e'⟩, p, e⟩ := c.exists_drift hX hY ((c.eventually_dom hY).and ((c.eventually_dom hY').and (c.eventually_drift hX' hY')))
  have e' := e' v p 1 (y.offset v) a
  simp only [tr_one, Flow.exp_one, one_mul, mul_inv_cancel, inv_one] at e'
  rw [e, ← e', ← (c.tr (y.offset v)).exc_apply_apply hY' hY, ← y.emb.exc_apply_apply (y.dom_tr _ d') (y.dom_tr _ d)]; apply excessAtDepth_le

omit [RegularDivisors L] in
theorem measurable_drift : Measurable fun p : Z × ℝ => c.drift X (c.tr p.1 Y) p.2 := by
  have k a : Continuous fun σ => c.drift X (c.tr σ Y) a := by
    have l : LipschitzOnWith 1 (fun Y => c.drift X Y a) {Y | c.Alg Y} := .of_le_add fun Y h Y' h' => by
      linarith [c.drift_le hX h hX h' a, excess_self₃ X, excess_le_dist₂ Y' Y, dist_comm Y Y']
    exact (l.continuousOn.comp_continuous (c.continuous_tr Y) fun σ => c.alg_tr σ hY :)
  exact (measurable_uncurry_of_continuous_of_measurable k fun σ => (c.monotone_drift hX (c.alg_tr σ hY)).measurable :)

omit [RegularDivisors L] in
theorem excMod_graph : ∀ᶠ y : c.Point in c.generic, ∀ φ, IsProfile φ → ∀ u u', excMod (y.graph φ) (c.tr u X) (y (c.tr u' Y)) =
    ∫ σ, Z.exp u * ∫ a in Ioc 0 (φ σ / Z.exp u), c.drift X (c.tr (u * σ * u'⁻¹)⁻¹ Y) a := by
  have m := c.measurable_drift hX hY
  have m : Measurable fun p : Z × ℝ => ∫ a in Ioc 0 p.2, c.drift X (c.tr p.1 Y) a := by
    have s : MeasurableSet {p : (Z × ℝ) × ℝ | 0 < p.2 ∧ p.2 ≤ p.1.2} := by measurability
    have := ((m.comp (measurable_fst.fst.prodMk measurable_snd)).indicator s).stronglyMeasurable.integral_prod_right' (ν := volume)
    simpa only [← integral_indicator measurableSet_Ioc, indicator_apply, mem_Ioc, mem_ofPred, Function.comp] using this.measurable
  filter_upwards [c.normal, c.eventually_drift hX hY] with y n e φ p u u'
  have := p.integrable.aemeasurable
  refine .trans (integral_congr_ae (.of_forall fun v => ?_)) (n.integral_graph
    ((m.comp_aemeasurable (f := fun σ => ((u * σ * u'⁻¹)⁻¹, φ σ / Z.exp u)) (by fun_prop)).aestronglyMeasurable.const_mul _))
  obtain z | q := (y.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← z]
  have := excessUpToDepth_mul (c.tr u X) (y (c.tr u' Y)) v (mul_pos q (Z.exp_pos u)) (φ (y.offset v) / Z.exp u)
  simp only [mul_assoc (y.unit v), e v q, mul_div_cancel₀ _ (Z.exp_pos u).ne'] at this
  exact this

omit [RegularDivisors L] in
theorem excMod_graph_le (p : IsProfile φ) {ε} (h : ∀ σ, 0 < φ σ → c.drift X (c.tr σ⁻¹ Y) (φ σ) ≤ ε) :
    ∀ᶠ y : c.Point in c.generic, excMod (y.graph φ) X (y Y) ≤ ε * ∫ σ, φ σ := by
  filter_upwards [c.normal, c.eventually_drift hX hY] with y n e
  have i := n.integrable_graph p.integrable
  rw [← n.integral_graph p.integrable.1, mul_comm, ← integral_mul_const]
  refine integral_mono (integrable_excessUpToDepth _ _ i) (i.mul_const _) fun v => (excessUpToDepth_le_mul _ _ v (y.graph_nonneg p v)).trans ?_
  obtain z | q := (y.graph_nonneg p v).eq_or_lt
  · simp [← z]
  refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (h _ (pos_of_mul_pos_right q (y.unit_nonneg v)))) q.le
  simpa [Point.graph] using e v (pos_of_mul_pos_left q (p.nonneg _)) 1 1 (φ (y.offset v))

theorem eventually_exc_sections_le_excMod (b : Bdl X) (o : On c.σ.sitesᶜ X) (o' : On c.σ.sitesᶜ Y) (p : IsProfile φ) (k) : ∀ᶠ y : c.Point in c.generic,
    exc (c.σ.Γ k (sheaf X)) ((c.K k φ).left ι ⊔ Y.right (Fin k)) ≤ excMod (y.graph φ) X (y Y) := by
  filter_upwards [c.normal, c.eventually_dom hY, c.eventually_dom (c.alg_of_const (c.σ.const_Γ k (sheaf X))), (c.graph φ).good, c.coe_graph p]
    with y n d d' g e
  have := c.σ.vanLaws.layer (c.σ.dom_sheaf (c.reg_of_alg hX) o) (y.const Y) (y.on o') c.C.regularLaws.zero ((c.graph φ).regular y)
    (.of_forall ((c.graph φ).nonneg y)) k
  have z : c.σ.van k 0 = ⊤ := eq_of_le_of_rk_le le_top (by simp)
  have dK := g.dom k
  rw [← excMod_congr e, excMod_eq (Div.integrable ..) (.of_forall (Div.nonneg _ y)) b (y.isBundle_point_apply _), K, ← y.emb.exc_apply_apply d' (by in_class)]
  rw [z, show (⊤ : L.Sub (Fin k)).left ι = ⊤ by simp, inf_top_eq] at this
  simpa (disch := in_class) [g.apply_K, y.map_const (c.σ.const_Γ ..)] using this

theorem exc_sections_le_of_drift_le (b : Bdl X) (o : On c.σ.sitesᶜ X) (o' : On c.σ.sitesᶜ Y) (p : IsProfile φ) {ε}
    (h : ∀ σ, 0 < φ σ → c.drift X (c.tr σ⁻¹ Y) (φ σ) ≤ ε) (k) :
    exc (c.σ.Γ k (sheaf X)) ((c.K k φ).left ι ⊔ Y.right (Fin k)) ≤ ε * ∫ σ, φ σ :=
  let ⟨_, h, h'⟩ := ((c.eventually_exc_sections_le_excMod hX hY b o o' p k).and (c.excMod_graph_le hX hY p h)).exists; h.trans h'

omit hY

omit [RegularDivisors L] in
theorem exists_drift_le {ε} (hε : 0 < ε) : ∃ δ > 0, ∀ σ, dist σ 1 < δ → ∀ a ≤ δ, c.drift X (c.tr σ X) a ≤ ε := by
  have t := ((c.continuousWithinAt_drift hX hX 0).mono Ioi_subset_Ici_self).tendsto
  rw [c.drift_zero hX hX, excess_self₃] at t
  obtain ⟨b, e, hb⟩ := ((t.eventually_lt_const (half_pos hε)).and self_mem_nhdsWithin).exists
  obtain ⟨δ, hδ, e'⟩ := Metric.continuous_iff.1 (c.continuous_tr X) 1 _ (half_pos hε)
  refine ⟨min b δ, lt_min hb hδ, fun σ d a l => ?_⟩
  have := e' σ (lt_min_iff.1 d).2
  rw [tr_one, dist_comm] at this
  linarith [c.drift_le hX (c.alg_tr σ hX) hX hX a, excess_self₃ X, excess_le_dist₂ X (c.tr σ X), c.monotone_drift hX hX (le_min_iff.1 l).1]

omit hX in
theorem high_translates (e : c.Expr X) (o : On c.σ.sitesᶜ X) {τ η : ℝ} (hτ : 0 < τ) (hη : 0 < η) : ∃ r, ∃ δ > 0, ∀ u, r ≤ Z.pos u →
    ∀ Θ, MeasurableSet Θ → Θ ⊆ Metric.ball (1 : Z) δ → ∀ k,
      exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (Θ.indicator fun _ => τ)).left ι ⊔ (c.tr u X).right (Fin k)) ≤ η * volume.real Θ := by
  have hX := c.alg_of_expr e
  obtain ⟨δ, hδ, h⟩ := c.exists_drift_le hX (div_pos hη hτ)
  refine ⟨Real.log (τ / δ), δ, hδ, fun u l Θ m s k => ?_⟩
  refine (c.exc_sections_le_of_drift_le (c.alg_tr u hX) (c.alg_tr u hX) (c.isBundle_of_expr (c.expr_tr u e)) (c.on_tr u o) (c.on_tr u o)
    (.const m (Metric.isBounded_ball.subset s) hτ.le) (ε := η / τ) (fun σ p => ?_) k).trans_eq (by rw [integral_indicator_const _ m, smul_eq_mul]; field_simp)
  have m := mem_of_indicator_ne_zero p.ne'
  have := c.drift_tr hX (c.alg_tr (u * σ⁻¹ * u⁻¹) hX) u (τ / Z.exp u)
  rw [tr_tr, inv_mul_cancel_right, mul_div_cancel₀ _ (Z.exp_pos u).ne'] at this
  rw [indicator_of_mem m, tr_tr, this]
  refine h _ ?_ _ ((div_le_comm₀ (Z.exp_pos u) hδ).2 ((Real.log_le_iff_le_exp (by positivity)).1 l))
  rw [← mul_inv_cancel u, dist_mul_right, ← dist_mul_left u⁻¹, ← dist_inv_inv]; simpa using s m

omit [RegularDivisors L] in
theorem modulus_mem (σ : Z) (h : 0 < a) : c.modulus X σ a ∈ Icc (dist (c.tr σ X) X / 2) (c.drift X (c.tr σ⁻¹ X) a) := by
  have m := c.monotone_drift hX (c.alg_tr σ⁻¹ hX)
  have e : dist (c.tr σ X) X / 2 = c.drift X (c.tr σ⁻¹ X) 0 := by
    rw [c.drift_zero hX (c.alg_tr _ hX), ← (c.tr σ⁻¹).dist_eq (c.alg_tr σ hX) hX, dist_eq_two_mul_excess]; simp
  rw [e, modulus, mem_Icc, le_div_iff₀' h, div_le_iff₀' h]
  exact ⟨le_trans (by simp [h.le]) (setIntegral_mono_on (integrable_const _) m.intervalIntegrable.1 measurableSet_Ioc fun _ l => m l.1.le),
    (setIntegral_mono_on m.intervalIntegrable.1 (integrable_const _) measurableSet_Ioc fun _ l => m l.2).trans (by simp [h.le])⟩

omit [RegularDivisors L] in
theorem modulus_nonneg (σ : Z) (h : 0 ≤ a) : 0 ≤ c.modulus X σ a := div_nonneg (integral_nonneg (c.drift_nonneg hX (c.alg_tr _ hX))) h

omit [RegularDivisors L] in
theorem tendsto_modulus (σ : Z) : Tendsto (c.modulus X σ) (𝓝[>] 0) (𝓝 (dist (c.tr σ X) X / 2)) := by
  have t := ((c.continuousWithinAt_drift hX (c.alg_tr σ⁻¹ hX) 0).mono Ioi_subset_Ici_self).tendsto
  rw [show c.drift X (c.tr σ⁻¹ X) 0 = dist (c.tr σ X) X / 2 by
    rw [c.drift_zero hX (c.alg_tr _ hX), ← (c.tr σ⁻¹).dist_eq (c.alg_tr σ hX) hX, dist_eq_two_mul_excess]; simp] at t
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t (eventually_nhdsWithin_of_forall fun _ h => (c.modulus_mem hX σ h).1)
    (eventually_nhdsWithin_of_forall fun _ h => (c.modulus_mem hX σ h).2)

omit [RegularDivisors L] in
theorem convexOn_modulus (σ : Z) : ConvexOn ℝ (Ici 0) fun h => h * c.modulus X σ h := by
  have m := c.monotone_drift hX (c.alg_tr σ⁻¹ hX)
  refine ConvexOn.congr (f := fun h => ∫ a in 0..h, c.drift X (c.tr σ⁻¹ X) a) (convexOn_of_slope_mono_adjacent (convex_Ici 0) fun {x y z} _ _ l l' => ?_) fun h l => ?_
  · simp only [intervalIntegral.integral_interval_sub_left m.intervalIntegrable m.intervalIntegrable]
    refine le_trans (b := c.drift X (c.tr σ⁻¹ X) y) ((div_le_iff₀' (sub_pos.2 l)).2 ?_) ((le_div_iff₀' (sub_pos.2 l')).2 ?_)
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l.le m.intervalIntegrable intervalIntegrable_const fun _ h => m h.2
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l'.le intervalIntegrable_const m.intervalIntegrable fun _ h => m h.1
  · obtain rfl | n := eq_or_ne h 0
    · simp
    · simp only [modulus, mul_div_cancel₀ _ n, intervalIntegral.integral_of_le l]

omit [RegularDivisors L] in
theorem monotoneOn_modulus (σ : Z) : MonotoneOn (c.modulus X σ) (Ioi 0) := fun a (ha : 0 < a) b (hb : 0 < b) l => by
  simpa [ha.ne', hb.ne'] using (c.convexOn_modulus hX σ).secant_mono (a := 0) self_mem_Ici ha.le hb.le ha.ne' hb.ne' l

omit [RegularDivisors L] in
theorem modulus_mul_le (σ u : Z) (h : 0 < a) : c.modulus X (σ * u) a ≤ c.modulus X σ a + dist (c.tr u X) X / 2 := by
  have i σ : Integrable (c.drift X (c.tr σ X)) (volume.restrict (Ioc 0 a)) := (c.monotone_drift hX (c.alg_tr σ hX)).intervalIntegrable.1
  have e : dist (c.tr u X) X / 2 = exc X X + exc (c.tr σ⁻¹ X) (c.tr (σ * u)⁻¹ X) := by
    rw [← (c.tr (σ * u)⁻¹).dist_eq (c.alg_tr u hX) hX, dist_eq_two_mul_excess]; simp
  rw [modulus, modulus, div_add' _ _ _ h.ne', e]; gcongr
  refine (integral_mono (i _) ((i σ⁻¹).add (integrable_const _)) (c.drift_le hX (c.alg_tr _ hX) hX (c.alg_tr _ hX))).trans ?_
  rw [integral_add' (i _) (integrable_const _)]; simp [h.le, mul_comm]

end GaussianFoundations.Curve

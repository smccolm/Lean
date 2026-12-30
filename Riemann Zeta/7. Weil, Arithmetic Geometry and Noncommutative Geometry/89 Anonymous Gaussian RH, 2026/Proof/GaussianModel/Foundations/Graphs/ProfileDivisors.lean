-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.OrderScale
import GaussianModel.Foundations.Graphs.DivisorKernels

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Curve Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [PurePlaces c] [Normalised c]
  {φ ψ : Z → ℝ}

variable (c) in
/-- Conditions for profile divisors with fields `measurable`, `out`. See `Graphs.Realised.sup`. -/
structure Realised (φ : Z → ℝ) : Prop where
  measurable : Measurable φ
  out : ∃ D : c.Div, ∀ᶠ y in c.generic, D y =ᵐ[volume] y.graph φ

namespace Realised

omit [RegularDivisors L] [PurePlaces c] in
theorem sup : Realised c φ → Realised c ψ → Realised c (φ ⊔ ψ) := fun ⟨m, D, h⟩ ⟨m', D', h'⟩ => ⟨m.sup m', D ⊔ D', by
  filter_upwards [h, h', D.coe_sup D'] with y e e' k using y.graph_sup ▸ k.trans (e.sup e')⟩

omit [RegularDivisors L] [PurePlaces c] in
theorem shift (u : Z) : Realised c φ → Realised c (Z.shift u φ) := fun ⟨m, D, h⟩ => ⟨m.comp (measurable_mul_const _), D.tr u, by
  filter_upwards [c.eventually_smul h, c.normal] with y e n
  rw [Div.coe_tr]; exact (e u).trans (n.graph_shift u φ)⟩

omit [RegularDivisors L] [MovingDivisors c] [PurePlaces c] in
theorem graph_indicator (y : c.Point) (S : Set Z) (φ : Z → ℝ) : y.graph (S.indicator φ) = (y.Ω S).indicator (y.graph φ) := by
  ext v; rw [y.Ω_eq]
  by_cases m : v ∈ y.Ω univ
  · by_cases s : y.offset v ∈ S <;> simp [Point.graph, m, s]
  · simp [Point.graph, m, y.unit_eq_zero m]

omit [RegularDivisors L] in
theorem indicator {S : Set Z} (s : MeasurableSet S) : Realised c φ → Realised c (S.indicator φ) := fun ⟨m, D, h⟩ => ⟨m.indicator s, D.part S, by
  filter_upwards [h, D.coe_part s] with y e k using graph_indicator y S φ ▸ k.trans e.indicator⟩

omit [PurePlaces c] in
omit [RegularDivisors L] in
theorem of_tendsto {f : ℕ → Z → ℝ} (r : ∀ n, Realised c (f n)) (m : Measurable φ) (i : Integrable φ) (b : ∀ n σ, |f n σ| ≤ φ σ)
    (l : ∀ σ, Tendsto (f · σ) atTop (𝓝 (φ σ))) : Realised c φ := by
  choose D h using fun n => (r n).out
  let J (y : c.Point) (D : c.Div) := (D.integrable y).toL1 _
  have d (D D' : c.Div) : ∀ᶠ y in c.generic, dist (J y D) (J y D') = dist D D' := (D.dist_eq D').mono fun y e => by
    rw [e, dist_eq_norm, ← Integrable.toL1_sub, L1.norm_of_fun_eq_integral_norm]; rfl
  have t : ∀ᶠ y in c.generic, ∃ i : Integrable (y.graph φ), Tendsto (fun n => J y (D n)) atTop (𝓝 (i.toL1 _)) := by
    filter_upwards [c.normal, eventually_countable_forall.2 h] with y n e
    refine ⟨n.integrable_graph i, tendsto_iff_edist_tendsto_0.2 ?_⟩
    simp only [J, Integrable.edist_toL1_toL1]; simp only [edist_dist, dist_eq_norm]
    refine tendsto_lintegral_norm_of_dominated_convergence (fun k => ((D k).integrable y).1) (n.integrable_graph i).2
      (fun k => (e k).mono fun v e => ?_) ((ae_all_iff.2 e).mono fun v e => ((l _).const_mul _).congr fun k => (e k).symm)
    rw [e, Point.graph, norm_mul, Real.norm_of_nonneg (y.unit_nonneg v)]; exact mul_le_mul_of_nonneg_left (b ..) (y.unit_nonneg v)
  obtain ⟨E, lim⟩ := cauchySeq_tendsto_of_complete (u := D) <| by
    obtain ⟨y, ⟨_, t⟩, e⟩ := (t.and (eventually_countable_forall.2 fun m => eventually_countable_forall.2 fun n => d (D m) (D n))).exists
    simpa only [Metric.cauchySeq_iff, e] using t.cauchySeq
  refine ⟨m, E, ?_⟩
  filter_upwards [t, eventually_countable_forall.2 fun n => d (D n) E] with y ⟨_, t⟩ e
  refine (Integrable.toL1_eq_toL1_iff ..).1 (tendsto_nhds_unique (a := J y E) ?_ t)
  rw [tendsto_iff_dist_tendsto_zero] at lim ⊢; simpa only [e] using lim

omit [RegularDivisors L] in
theorem eventually (D : c.Div) (h : ∀ᶠ y in c.generic, ∃ φ, Measurable φ ∧ D y =ᵐ[volume] y.graph φ) :
    ∃ φ, Measurable φ ∧ ∀ᶠ y in c.generic, ∀ ψ, Measurable ψ → D y =ᵐ[volume] y.graph ψ → ψ =ᵐ[volume] φ := by
  have k : ∀ᶠ y in c.generic, ∀ ψ, Measurable ψ → D y =ᵐ[volume] y.graph ψ → Integrable ψ ∧ ∀ S, MeasurableSet S → ∫ σ in S, ψ σ = (D.part S).mass := by
    filter_upwards [c.normal, D.mass_part] with y n p ψ m e
    refine ⟨?_, fun S s => ?_⟩
    · rw [← n.preserving.integrable_comp m.aestronglyMeasurable, integrable_withDensity_iff_integrable_smul' y.measurable_unit.ennreal_ofReal (by simp)]
      exact (D.integrable y).congr (e.mono fun v e => by simp [e, Point.graph, y.unit_nonneg])
    · rw [p S s, ← integral_indicator s, ← n.integral_graph (m.indicator s).aestronglyMeasurable, graph_indicator,
        integral_indicator (y.measurableSet_Ω s), integral_congr_ae e.restrict]
  obtain ⟨y, ⟨φ, m, e⟩, p⟩ := (h.and k).exists
  exact ⟨φ, m, k.mono fun _ p' ψ m' e' => Integrable.ae_eq_of_forall_setIntegral_eq _ _ (p' ψ m' e').1 (p φ m e).1 fun S s _ =>
    ((p' ψ m' e').2 S s).trans ((p φ m e).2 S s).symm⟩

end Realised

namespace Isolated
variable (I : Isolated c)

omit [RegularDivisors L] [MovingDivisors c] [PurePlaces c] in
theorem exists_profile : ∀ᶠ y in c.generic, ∃ q, Measurable q ∧ (∀ᶠ σ in 𝓝 1, 0 < q σ) ∧
    ∀ z, quantile (I.meet y z 1) I.level =ᵐ[volume] y.graph (Z.pullback z q) := by
  filter_upwards [c.normal, c.eventually_dom I.alg, I.pure] with y n d pure
  obtain ⟨w, p, s⟩ := n.exists_place (I.ae_sound y)
  have s := s ⟨_, trivial, Point.pure_of_unit p⟩
  let Q σ := quantile (I.meet y (σ * (y.offset w)⁻¹) 1) I.level w
  have lsc : LowerSemicontinuous Q := fun σ a l => by
    obtain ha | ha := lt_or_ge a 0
    · exact .of_forall fun _ => ha.trans_le (quantile_nonneg ..)
    · exact ((((I.continuous_tail y 1 w a).comp (continuous_mul_const (y.offset w)⁻¹)).tendsto σ).eventually_const_lt
        ((I.lt_quantile_iff d s I.lt_level ha).1 l)).mono fun _ => (I.lt_quantile_iff d s I.lt_level ha).2
  have k σ := mul_pos p (Z.exp_pos σ)
  refine ⟨fun σ => Q σ / (y.unit w * Z.exp (σ * (y.offset w)⁻¹)), lsc.measurable.div (by fun_prop),
    (lsc 1 0 (by simpa [Q, I.scale_eq s] using (I.scale_pos d).2 s)).mono fun σ h => div_pos h (k _), fun z => n.ae_unit_pos.mono fun v u => ?_⟩
  by_cases m : v ∈ y.Ω univ
  · obtain ⟨_, _, X, f, x, e, e'⟩ := I.twin_meet y z 1 (y.offset v * (y.offset w)⁻¹)
    have := Z.exp_pos z; have := Z.exp_pos (y.offset v * (y.offset w)⁻¹)
    rw [quantile_of_ratio (F' := I.meet y (z * (y.offset v * (y.offset w)⁻¹)) 1) (v' := w) (div_pos (u m) (k (y.offset v * (y.offset w)⁻¹))) fun b => ?_]
    · simp only [Point.graph, Flow.pullback, Q, mul_assoc z, Z.exp_mul z]; field_simp
    rw [← e, ← e', ← tailOf_eq f (c.isBundle_of_expr x), ← tailOf_eq f ((c.isShift _).isBundleCondition x), mul_comm_div,
      ← n.tailOf_tr (u m) p (inv_mul_cancel_right ..).symm f (c.alg_of_expr x), ← mul_assoc, mul_div_cancel₀ _ (k _).ne']; rfl
  · rw [Point.graph, y.unit_eq_zero m, zero_mul]
    refine (quantile_le le_rfl ((tail_le_share ..).trans (not_lt.1 fun l => m ?_))).antisymm (by simp)
    exact (pure v z 1 (I.lt_level.trans l)).imp fun _ h => ⟨trivial, h.1⟩

include I

omit [RegularDivisors L] in
theorem exists_realised : ∃ q, (∀ᶠ σ in 𝓝 1, 0 < q σ) ∧ ∀ z, Realised c (Z.pullback z q) := by
  have N z := Div.coe_of (I.movingDiv_quantile I.lt_level z 1)
  have one (q : Z → ℝ) : Z.pullback 1 q = q := by ext; simp [Flow.pullback]
  obtain ⟨φ, -, h⟩ := Realised.eventually _ (((N 1).and I.exists_profile).mono fun y ⟨e, q, m, _, k⟩ => ⟨q, m, e.trans (one q ▸ k 1)⟩)
  obtain ⟨y, e, ⟨q, m, p, k⟩, u⟩ := ((N 1).and (I.exists_profile.and h)).exists
  refine ⟨q, p, fun z => ⟨(m.comp (measurable_const_mul z)).const_mul _, .of fun y => quantile (I.meet y z 1) I.level, ?_⟩⟩
  filter_upwards [N 1, N z, I.exists_profile, h, c.normal] with y' e' ez ⟨q', m', _, k'⟩ u' n
  have := (u' q' m' (e'.trans (one q' ▸ k' 1))).trans (u q m (e.trans (one q ▸ k 1))).symm
  refine (ez.trans (k' z)).trans ((n.ae_offset ((measurePreserving_mul_left volume z).quasiMeasurePreserving.ae this)).mono fun v h => ?_)
  obtain o | o := (y'.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← o]
  · simp [Point.graph, Flow.pullback, h o]

omit [RegularDivisors L] in
theorem realised (m : Measurable φ) (i : Integrable φ) (n : ∀ σ, 0 ≤ φ σ) : Realised c φ := by
  obtain ⟨q, pos, r⟩ := I.exists_realised
  obtain ⟨p, r, dense⟩ : ∃ p : ℕ → Z → ℝ, (∀ k, Realised c (p k)) ∧ ∀ σ a b, 0 < a → a < b → ∃ k, p k σ ∈ Ioo a b := by
    obtain ⟨s, ds⟩ := TopologicalSpace.exists_dense_seq Z
    obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℕ)
    refine ⟨fun k => Z.shift (s (e k).2 * Z.real (e k).1) (Z.pullback (Z.real (e k).1) q), fun k => (r _).shift _, fun σ a b ha l => ?_⟩
    obtain ⟨j, (h : 0 < q (σ * (s j)⁻¹))⟩ := ds.mem_nhds (Continuous.tendsto' (f := (σ * ·⁻¹)) (by fun_prop) σ 1 (by simp) pos)
    obtain ⟨x, h1, h2⟩ := exists_rat_btwn (Real.log_lt_log (div_pos ha h) (div_lt_div_of_pos_right l h))
    obtain ⟨k, hk⟩ := he (x, j)
    rw [Real.log_lt_iff_lt_exp (div_pos ha h), div_lt_iff₀ h] at h1
    rw [Real.lt_log_iff_exp_lt (div_pos (ha.trans l) h), lt_div_iff₀ h] at h2
    refine ⟨k, ?_⟩
    simp only [hk, Flow.shift, Flow.pullback, ← Z.real_comm _ (s j)]
    rw [Z.real_comm]; simpa [mul_assoc] using ⟨h1, h2⟩
  let g k := {σ | p k σ ∈ Icc 0 (φ σ)}.indicator (p k)
  have b k σ : g k σ ∈ Icc 0 (φ σ) := by
    classical
    simp only [g, indicator_apply]; split_ifs with h
    exacts [h, ⟨le_rfl, n σ⟩]
  have rg k : Realised c (g k) := (r k).indicator ((measurableSet_le measurable_const (r k).1).inter (measurableSet_le (r k).1 m))
  have lo k σ : 0 ≤ partialSups g k σ := (b k σ).1.trans (le_partialSups g k σ)
  have up k : partialSups g k ≤ φ := partialSups_le _ _ _ fun j _ σ => (b j σ).2
  refine .of_tendsto (f := partialSups g) (fun k => ?_) m i (fun k σ => (abs_of_nonneg (lo k σ)).trans_le (up k σ))
    fun σ => tendsto_order.2 ⟨fun a l => ?_, fun a l => .of_forall fun k => (up k σ).trans_lt l⟩
  · exact Finset.sup'_induction Finset.nonempty_Iic _ (fun _ h _ => h.sup) fun j _ => rg j
  obtain ha | ha := lt_or_ge a 0
  · exact .of_forall fun k => ha.trans_le (lo k σ)
  obtain ⟨a', l, l'⟩ := exists_between l
  obtain ⟨k, h⟩ := dense σ a' _ (ha.trans_lt l) l'
  have : g k σ = p k σ := indicator_of_mem (by exact ⟨by linarith [h.1], h.2.le⟩) _
  exact eventually_atTop.2 ⟨k, fun j hj => (this ▸ l.trans h.1).trans_le (le_partialSups_of_le g hj σ)⟩

omit [RegularDivisors L] in
theorem movingDiv_graph (h : IsProfile φ) : c.MovingDiv fun y => y.graph φ := by
  obtain ⟨ψ, m, p, e⟩ := h.integrable.aemeasurable.exists_measurable_nonneg (.of_forall h.nonneg)
  obtain ⟨D, k⟩ := (I.realised m (h.integrable.congr e) p).out
  refine D.moving.congr ?_
  filter_upwards [k, c.normal] with y k n
  refine .trans ((n.ae_offset e).mono fun v h => ?_) k.symm
  obtain o | o := (y.unit_nonneg v).eq_or_lt
  · simp [Point.graph, ← o]
  · simp [Point.graph, h o]

end Isolated
end GaussianFoundations.Graphs

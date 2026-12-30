-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Basic
import GaussianModel.Foundations.MovingDivisors.Kernel

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set TopologicalSpace
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] {S : Set Z}

theorem _root_.GaussianFoundations.tendsto_integral_abs_sub {α : Type*} [MeasureSpace α] {f : ℕ → α → ℝ} {g b : α → ℝ} (i : ∀ n, Integrable (f n))
    (j : Integrable g) (k : Integrable b) (l : ∀ n, ∀ᵐ v, |f n v - g v| ≤ b v) (t : ∀ᵐ v, ∀ᶠ n in atTop, f n v = g v) :
    Tendsto (fun n => ∫ v, |f n v - g v|) atTop (𝓝 0) := by
  simpa using tendsto_integral_of_dominated_convergence (F := fun n v => |f n v - g v|) (f := fun _ => 0) b (fun n => ((i n).sub j).abs.1) k
    (by simpa using l) (t.mono fun v h => tendsto_nhds_of_eventually_eq (h.mono fun n h => by simp [h]))

theorem _root_.GaussianFoundations.eventually_le_nat_mul {b : ℝ} (p : 0 < b) (a : ℝ) : ∀ᶠ n : ℕ in atTop, a ≤ n * b :=
  (tendsto_natCast_atTop_atTop.atTop_mul_const p).eventually_ge_atTop a

namespace Div

/-- Conditions for parts with fields `measurable`, `moving`. See `Curve.Div.cuts`. -/
structure Cuts (D : c.Div) (E : c.Point → Set L.Place) : Prop where
  measurable (y) : MeasurableSet (E y)
  moving : c.MovingDivIn c.Alg fun y => (E y).indicator (D y)

namespace Cuts
variable {D : c.Div} {E E' : c.Point → Set L.Place} {U : ℕ → c.Point → Set L.Place}

theorem union (h : D.Cuts E) (h' : D.Cuts E') : D.Cuts fun y => E y ∪ E' y :=
  ⟨fun y => (h.1 y).union (h'.1 y), (h.2.sup h'.2).congr (.of_forall fun y => .of_forall fun v => by
    by_cases v ∈ E y <;> by_cases v ∈ E' y <;> simp [*])⟩

theorem inter (h : D.Cuts E) (h' : D.Cuts E') : D.Cuts fun y => E y ∩ E' y :=
  ⟨fun y => (h.1 y).inter (h'.1 y), (h.2.inf h'.2).congr (.of_forall fun y => .of_forall fun v => by
    by_cases v ∈ E y <;> by_cases v ∈ E' y <;> simp [*])⟩

theorem of_limit {J : ℕ → c.Point → L.Place → ℝ} (m : ∀ y, MeasurableSet (E y)) (h : ∀ n, c.MovingDivIn c.Alg (J n))
    (l : ∀ n y v, J n y v ∈ Icc 0 (D y v)) (t : ∀ᶠ y in c.generic, ∀ᵐ v, ∀ᶠ n in atTop, J n y v = (E y).indicator (D y) v) : D.Cuts E := by
  refine ⟨m, .of_tendsto h ?_⟩
  filter_upwards [t, eventually_countable_forall.2 fun n => (h n).regular] with y t r
  have i := (D.integrable y).indicator (m y)
  replace t := tendsto_integral_abs_sub (fun n => (r n).integrable) i (D.integrable y)
    (fun n => .of_forall fun v => by have := l n y v; by_cases h : v ∈ E y <;> simp [h] <;> grind) t
  refine ⟨c.C.regularLaws.closed i fun ε p => ?_, t⟩
  obtain ⟨n, l⟩ := (t.eventually_lt_const p).exists
  exact ⟨_, r n, by simpa only [abs_sub_comm] using l⟩

private theorem of_sets (m : ∀ y, MeasurableSet (E y)) (h : ∀ n, D.Cuts (U n)) (t : ∀ y v, ∀ᶠ n in atTop, v ∈ U n y ↔ v ∈ E y) : D.Cuts E :=
  of_limit m (fun n => (h n).2) (fun n y v => by by_cases h : v ∈ U n y <;> simp [h])
    (.of_forall fun y => .of_forall fun v => (t y v).mono fun n h => indicator_eq_indicator h rfl)

theorem biInter (h : ∀ n, D.Cuts (U n)) (n) : D.Cuts fun y => ⋂ i ≤ n, U i y := by
  induction n with
  | zero => simpa using h 0
  | succ n ih => simpa only [biInter_le_succ] using ih.inter (h (n + 1))

theorem iInter (h : ∀ n, D.Cuts (U n)) : D.Cuts fun y => ⋂ n, U n y :=
  of_sets (fun y => .iInter fun n => (h n).1 y) (biInter h) fun y v => by
    by_cases! a : ∀ n, v ∈ U n y
    · simp [a]
    · obtain ⟨k, a⟩ := a; exact (eventually_ge_atTop k).mono fun n l => by simp only [mem_iInter]; grind

theorem iUnion (h : ∀ n, D.Cuts (U n)) : D.Cuts fun y => ⋃ n, U n y := by
  refine of_sets (U := fun n y => ⋃ i ≤ n, U i y) (fun y => .iUnion fun n => (h n).1 y) (fun n => ?_) fun y v => ?_
  · induction n with
    | zero => simpa using h 0
    | succ n ih => simpa only [biUnion_le_succ] using ih.union (h (n + 1))
  by_cases! a : ∀ n, v ∉ U n y
  · simp [a]
  · obtain ⟨k, a⟩ := a; exact (eventually_ge_atTop k).mono fun n l => by simp only [mem_iUnion]; grind

end Cuts

variable (D : c.Div)

theorem cuts_near {r} (l : r < c.gap) (z z') : D.Cuts fun y => {v | dist (val v (c.A z)) (val v (y (c.A z'))) < r} := by
  refine .of_limit (J := fun n y => D y ⊓ (n • c.N r z z') y) (fun y => (isOpen_lt (continuous_dist_val _ _) continuous_const).measurableSet)
    (fun n => D.moving.inf (moving _)) (by simp) ?_
  filter_upwards [c.N_pos l z z', eventually_countable_forall.2 fun n => coe_nsmul n (c.N r z z')] with y pos e
  filter_upwards [pos, ae_all_iff.2 e] with v pos e
  simp only [Pi.inf_apply, e, indicator_apply, mem_ofPred, ← pos]
  obtain h | h := ((c.N r z z').nonneg y v).eq_or_lt
  · simp [← h]
  · exact (eventually_le_nat_mul h (D y v)).mono fun n l => by simpa [h]

theorem cuts_compact (h : IsCompact S) : D.Cuts (·.Ω S) := by
  obtain rfl | n := S.eq_empty_or_nonempty
  · exact ⟨by simp, (MovingDivIn.const c.C.regularLaws.zero).congr (by simp [Pi.zero_def])⟩
  have := n.to_subtype
  obtain ⟨r, -, pos, t⟩ := exists_seq_strictAnti_tendsto' c.gap_pos
  obtain ⟨z, dz⟩ := exists_dense_seq Z
  obtain ⟨s, ds⟩ := exists_dense_seq S
  convert Cuts.iInter fun n => .iUnion fun j => .biInter (fun i => D.cuts_near (pos n).2 (z i) (z i * s j)) n with y
  ext v; simp only [mem_iInter, mem_iUnion, mem_ofPred]
  have k i : Continuous fun s => dist (val v (c.A (z i))) (val v (y (c.A (z i * s)))) :=
    continuous_dist_val₂ continuous_const continuous_const (y.continuous_code.comp (by fun_prop))
  refine ⟨fun ⟨a, m, p⟩ n => ?_, fun a => ?_⟩
  · simpa using ds.exists_mem_open ((finite_Iic n).isOpen_biInter fun i _ =>
      isOpen_lt ((k i).comp continuous_subtype_val) (continuous_const (y := r n))) ⟨⟨a, m⟩, by simp [p.dist_code, (pos n).1]⟩
  choose j a using a
  obtain ⟨x, m, φ, mono, l⟩ := h.tendsto_subseq fun n => (s (j n)).2
  refine ⟨x, m, isClosed_property dz (isClosed_eq ((val v).continuous.comp c.continuous)
    ((val v).continuous.comp (y.continuous_code.comp (by fun_prop)))) fun i => dist_le_zero.1 ?_⟩
  exact le_of_tendsto_of_tendsto (((k i).tendsto x).comp l) (t.comp mono.tendsto_atTop)
    ((mono.tendsto_atTop.eventually_ge_atTop i).mono fun n l => (a _ i l).le)

theorem cuts (h : MeasurableSet S) : D.Cuts (·.Ω S) := by
  have union {S : ℕ → Set Z} (h : ∀ n, D.Cuts (·.Ω (S n))) : D.Cuts (·.Ω (⋃ n, S n)) := by simpa only [Point.Ω_iUnion] using Cuts.iUnion h
  have closed {S : Set Z} (h : IsClosed S) : D.Cuts (·.Ω S) :=
    Metric.iUnion_inter_closedBall_nat S 1 ▸ union fun n => D.cuts_compact ((isCompact_closedBall _ _).inter_left h)
  suffices D.Cuts (·.Ω S) ∧ D.Cuts (·.Ω Sᶜ) from this.1
  induction S, h using MeasurableSet.induction_on_open with
  | isOpen U o =>
    obtain ⟨F, k, -, e, -⟩ := o.exists_iUnion_isClosed
    exact ⟨e ▸ union fun n => closed (k n), closed o.isClosed_compl⟩
  | compl S _ h => simpa using h.symm
  | iUnion S _ _ h =>
    refine ⟨union fun n => (h n).1, ?_⟩
    convert Cuts.iInter fun n => (h n).2 with y
    rw [y.Ω_eq, compl_iUnion, preimage_iInter, inter_iInter]; simp only [← Point.Ω_eq]

theorem part_eq (h : MeasurableSet S) : ∀ᶠ y in c.generic, D.part S y =ᵐ[volume] (y.Ω S).indicator (D y) := (D.cuts h).2.coe_of

theorem part_le (h : MeasurableSet S) : D.part S ≤ D :=
  le_iff.2 ((D.part_eq h).mono fun y e => e.trans_le (.of_forall (indicator_le_self' fun v _ => D.nonneg y v)))

theorem pureOn_part (h : MeasurableSet S) : (D.part S).PureOn S := by
  filter_upwards [D.part_eq h, coe_zero] with y a b
  filter_upwards [a, b] with v a b n; simp [a, b, n]

theorem eventually_mass_part : ∀ᶠ y in c.generic, ∀ S, MeasurableSet S → (D.part S).mass = ∫ v in y.Ω S, D y v := by
  have one {S} (h : MeasurableSet S) : ∀ᶠ y in c.generic, (D.part S).mass = ∫ v in y.Ω S, D y v := by
    filter_upwards [D.part_eq h, (D.part S).mass_eq] with y a b
    rw [← b, integral_congr_ae a, integral_indicator (y.measurableSet_Ω h)]
  let μ (y : c.Point) := ((volume.withDensity fun v => .ofReal (D y v)).restrict (y.Ω univ)).map y.offset
  have e y {S} (h : MeasurableSet S) : μ y S = .ofReal (∫ v in y.Ω S, D y v) := by
    rw [Measure.map_apply y.measurable_offset h, Measure.restrict_apply (y.measurable_offset h), inter_comm, ← y.Ω_eq,
      withDensity_apply _ (y.measurableSet_Ω h), ofReal_integral_eq_lintegral_ofReal (D.integrable y).integrableOn (.of_forall (D.nonneg y))]
  let 𝓑 := generateSetAlgebra (MeasurableSpace.countableGeneratingSet Z)
  have gen : _ = MeasurableSpace.generateFrom 𝓑 :=
    (generateFrom_generateSetAlgebra_eq.trans MeasurableSpace.generateFrom_countableGeneratingSet).symm
  have m S (h : S ∈ 𝓑) : MeasurableSet S := gen.ge _ (.basic S h)
  have alg : IsSetAlgebra 𝓑 := isSetAlgebra_generateSetAlgebra
  have all := (eventually_countable_ball (countable_generateSetAlgebra MeasurableSpace.countable_countableGeneratingSet)).2 fun S h => one (m S h)
  filter_upwards [all] with y a S h
  obtain ⟨x, b, k⟩ := (all.and (one h)).exists
  have : IsFiniteMeasure (μ x) := ⟨by simp [e]⟩
  have same S (h : S ∈ 𝓑) : μ x S = μ y S := by rw [e _ (m S h), e _ (m S h), ← a S h, ← b S h]
  have := congr($(ext_of_generate_finite 𝓑 gen (fun _ h _ h' _ => alg.inter_mem h h') same (same _ alg.univ_mem)) S)
  rwa [e _ h, e _ h, ENNReal.ofReal_eq_ofReal_iff (integral_nonneg (D.nonneg x)) (integral_nonneg (D.nonneg y)), ← k] at this

end Div

theorem exists_pureOn {U : Set Z} {z} (h : U ∈ 𝓝 z) : ∃ (D : c.Div) (S : Set Z), 0 < D.mass ∧ IsCompact S ∧ S ⊆ U ∧ D.PureOn S := by
  obtain ⟨ρ, p, sub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h
  obtain ⟨τ, n⟩ : ∃ τ, (c.N (c.gap / 2) 1 τ).part (Metric.closedBall τ ρ) ≠ 0 := by
    by_contra! zero
    obtain ⟨τ, d⟩ := exists_dense_seq Z
    apply c.frequently_pure
    filter_upwards [Div.coe_zero, eventually_countable_forall.2 fun n => c.N_pos (half_lt_self c.gap_pos) 1 (τ n),
      eventually_countable_forall.2 fun n => (c.N (c.gap / 2) 1 (τ n)).part_eq (measurableSet_closedBall (x := τ n) (ε := ρ))] with y a b e
    rw [not_not, measure_eq_zero_iff_ae_notMem]
    filter_upwards [a, ae_all_iff.2 b, ae_all_iff.2 e] with v a b e ⟨s, _, pure⟩
    obtain ⟨n, l, l'⟩ := d.mem_nhds (inter_mem (Metric.closedBall_mem_nhds s p) (c.continuous.tendsto s (Metric.ball_mem_nhds _ (half_pos c.gap_pos))))
    specialize e n
    rw [zero, a, indicator_of_mem (pure.mem_Ω.2 (Metric.mem_closedBall_comm.1 l))] at e
    exact ((b n).2 (by simpa [pure.dist_code, dist_comm] using l')).ne e
  refine ⟨_, _, ?_, isCompact_closedBall z ρ, sub,
    (((c.N (c.gap / 2) 1 τ).pureOn_part (measurableSet_closedBall (x := τ) (ε := ρ))).tr (τ⁻¹ * z)).trans (by simp [Div.EqOff.rfl]) |>.mono ?_⟩
  · rw [Div.mass_tr]; exact dist_pos.2 n
  · rintro _ ⟨s, m, rfl⟩; rwa [Metric.mem_closedBall, ← dist_mul_right _ _ (τ⁻¹ * z), mul_inv_cancel_left] at m

end GaussianFoundations.Curve

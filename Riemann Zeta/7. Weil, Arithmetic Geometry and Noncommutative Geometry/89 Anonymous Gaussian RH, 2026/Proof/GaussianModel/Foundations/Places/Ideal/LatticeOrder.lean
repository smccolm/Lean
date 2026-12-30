-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Ideal.IdealsToPlaces
import GaussianModel.Foundations.Places.Length

noncomputable section
namespace GaussianFoundations.Places
open Filter Topology Set MeasureTheory AddSubgroup ProbabilityTheory
open scoped ENNReal
variable {Λ : Type} [Limits Λ] {p : Prop} {ν ν' : Spot Λ → Measure ℝ≥0∞} {Ψ : Λ → ℝ}

/-- `(ν v).real (Ioi (.ofReal a))`, as used in `Places.Random.measurable_tails`, `Places.Random.density`. -/
def tails (ν : Spot Λ → Measure ℝ≥0∞) (v : Spot Λ) (a : ℝ) : ℝ := (ν v).real (Ioi (.ofReal a))

/-- Construction for lattice order used in `Places.mem_grid`, `Places.top_mem_grid`. -/
def grid (u : ℝ) : AddSubmonoid ℝ≥0∞ where
  carrier := {e | e.toReal ∈ zmultiples u}
  zero_mem' := by simp
  add_mem' {a b} h k := by
    by_cases x : a = ∞; simp [x]
    by_cases y : b = ∞; simp [y]
    simpa [ENNReal.toReal_add x y] using add_mem (s := zmultiples u) h k

theorem mem_grid {u a} : a ∈ grid u ↔ a.toReal ∈ zmultiples u := .rfl
@[simp] theorem top_mem_grid (u) : ∞ ∈ grid u := by simp [mem_grid]

theorem sub_mem_grid {u a b} (h : a ∈ grid u) (k : b ∈ grid u) : a - b ∈ grid u := by
  obtain l | l := le_or_gt a b; simp [tsub_eq_zero_of_le l]
  by_cases x : a = ∞; simp [x, l.ne_top]
  simpa [mem_grid, ENNReal.toReal_sub_of_le l.le x] using sub_mem (H := zmultiples u) h k

/-- Conditions for lattice order with fields `prob`, `measurable`, `continuous`, `steps`. See `Places.random`. -/
structure Random (p : Prop) (ν : Spot Λ → Measure ℝ≥0∞) : Prop where
  prob (v) : IsProbabilityMeasure (ν v)
  measurable : Measurable ν
  continuous : p → Continuous (Y := ProbabilityMeasure ℝ≥0∞) fun v => ⟨ν v, prob v⟩
  steps : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v u, (∀ J ∈ C, ord J v ∈ grid u) → ∀ᵐ e ∂ν v, e ∈ grid u

theorem isClosed_grid (u : ℝ) : IsClosed (grid u : Set ℝ≥0∞) := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun e h =>
  ENNReal.continuousAt_toReal (fun k => h (by simp [k])) ((isClosed_of_discreteTopology (U := zmultiples u)).compl_mem_nhds h)

theorem measurable_of_weak {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] [HasOuterApproxClosed α]
    {μ : Spot Λ → ProbabilityMeasure α} (c : Continuous μ) : Measurable fun v => (μ v).toMeasure :=
  .measure_of_isPiSystem_of_isProbabilityMeasure (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed fun _ k =>
    (upperSemicontinuous_iff_limsup_le.2 fun v => ProbabilityMeasure.limsup_measure_closed_le_of_tendsto (c.tendsto v) k).measurable

namespace Random

theorem of_continuous {μ : Spot Λ → ProbabilityMeasure ℝ≥0∞} (c : Continuous μ)
    (s : ∃ C : Set (IdealMonoid₂ Λ), C.Countable ∧ ∀ v u, (∀ J ∈ C, ord J v ∈ grid u) → ∀ᵐ e ∂(μ v).toMeasure, e ∈ grid u) : Random p fun v => μ v :=
  ⟨inferInstance, measurable_of_weak c, fun _ => c, s⟩

theorem map₂ (h : Random p ν) (k : Random p ν') {f : ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞} (m : Measurable f) (c : p → Continuous f)
    (g : ∀ u, ∀ a ∈ grid u, ∀ b ∈ grid u, f (a, b) ∈ grid u) : Random p fun v => ((ν v).prod (ν' v)).map f := by
  have := h.prob
  have := k.prob
  obtain ⟨⟨C, n, s⟩, C', n', s'⟩ := h.steps, k.steps
  refine ⟨fun v => ⟨by simp [Measure.map_apply m]⟩, (Measure.measurable_map f m).comp ?_, fun q => ?_, _, n.union n', fun v u z => ?_⟩
  · exact ProbabilityMeasure.measurable_fun_prod.comp ((h.measurable.subtype_mk (h := h.prob)).prodMk (k.measurable.subtype_mk (h := k.prob)))
  · exact (ProbabilityMeasure.continuous_map (c q)).comp (ProbabilityMeasure.continuous_prod.comp ((h.continuous q).prodMk (k.continuous q)))
  · refine (ae_map_iff m.aemeasurable (isClosed_grid u).measurableSet).2 ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (s v u fun J h => z J (.inl h)),
      Measure.quasiMeasurePreserving_snd.ae (s' v u fun J h => z J (.inr h))] with e a b using g u _ a _ b

theorem pi {m : ℕ} {ν : Fin m → Spot Λ → Measure ℝ≥0∞} (h : ∀ i, Random True (ν i)) {f : (Fin m → ℝ≥0∞) → ℝ≥0∞} (c : Continuous f)
    (g : ∀ u e, (∀ i, e i ∈ grid u) → f e ∈ grid u) : Random True fun v => (Measure.pi (ν · v)).map f := by
  have := fun i => (h i).prob
  choose C n s using fun i => (h i).steps
  refine of_continuous ((ProbabilityMeasure.continuous_map c).comp (ProbabilityMeasure.continuous_pi.comp
    (continuous_pi fun i => (h i).continuous trivial))) ⟨_, countable_iUnion n, fun v u z => ?_⟩
  refine (ae_map_iff c.aemeasurable (isClosed_grid u).measurableSet).2 ((ae_all_iff.2 fun i => ?_).mono (g u))
  exact Measure.tendsto_eval_ae_ae (μ := (ν · v)) (i := i) (s i v u fun J h => z J (mem_iUnion_of_mem i h))

theorem continuous_integral (h : Random True ν) {g : ℝ≥0∞ → ℝ} (c : Continuous g) : Continuous fun v => ∫ e, g e ∂ν v :=
  ProbabilityMeasure.continuous_iff_forall_continuous_integral.1 (h.continuous trivial) (.mkOfCompact ⟨g, c⟩)

theorem lintegral (h : Random p ν) {α : Type*} [MeasurableSpace α] {v : α → Spot Λ} (hv : Measurable v) {g : α → ℝ≥0∞ → ℝ≥0∞}
    (m : Measurable fun x : α × ℝ≥0∞ => g x.1 x.2) : Measurable fun x => ∫⁻ e, g x e ∂ν (v x) :=
  let κ : Kernel α ℝ≥0∞ := ⟨_, h.measurable.comp hv⟩
  have : IsMarkovKernel κ := ⟨fun _ => h.prob _⟩
  m.lintegral_kernel_prod_right' (κ := κ)

theorem measurable_tails (h : Random p ν) : Measurable fun x : Spot Λ × ℝ => tails ν x.1 x.2 := by
  have := h.lintegral measurable_fst (g := fun x : Spot Λ × ℝ => (Ioi (ENNReal.ofReal x.2)).indicator 1)
    (Measurable.ite (measurableSet_lt (by fun_prop) measurable_snd) measurable_const measurable_const)
  simpa [tails, Measure.real] using this.ennreal_toReal

theorem density (h : Random p ν) (n : ∀ x, 0 ≤ Ψ x) (e : ∀ x (b : Below x x), .ofReal (Ψ x) = ∫⁻ v, ∫⁻ e, min e (ord (.mk b) v) ∂ν v) :
    Density p Ψ (tails ν) := by
  have := h.prob
  have k v a : prim (tails ν) v a = (∫⁻ e, min e (.ofReal a) ∂ν v).toReal := by
    rw [lintegral_min_eq, ENNReal.toReal_ofReal (by positivity)]; rfl
  refine ⟨h.measurable_tails, ⟨1, fun v a => by simp [tails, abs_of_nonneg]⟩, fun v => continuousWithinAt_real_Ioi _, fun q a => ?_,
    h.steps.imp fun C s => ⟨s.1, fun v u q z n a m => measureReal_congr ?_⟩, fun {x} b => ?_⟩
  · refine (continuous_integral { h with continuous := fun _ => h.continuous q } (ENNReal.continuous_truncateToReal (t := .ofReal a) (by simp))).congr fun v => ?_
    rw [k, ← integral_toReal (by fun_prop) (by simp)]; simp [ENNReal.truncateToReal, min_comm]
  · filter_upwards [s.2 v u z] with e ⟨j, (he : j • u = e.toReal)⟩
    refine propext ⟨(ENNReal.ofReal_le_ofReal m.1).trans_lt, fun (l : _ < e) => (?_ : _ < e)⟩
    by_cases x : e = ∞; simp [x]
    rw [ENNReal.ofReal_lt_iff_lt_toReal (le_trans (b := n * u) (by positivity) (by simp [m.1])) x, ← he, zsmul_eq_mul] at l ⊢
    have l := lt_of_mul_lt_mul_right l q.le
    have : (n : ℝ) + 1 ≤ j := mod_cast Int.add_one_le_of_lt (mod_cast l : (n : ℤ) < j)
    nlinarith [m.2]
  · have m : Measurable fun v => ∫⁻ e, min e (ord (.mk b) v) ∂ν v := h.lintegral measurable_id (by fun_prop)
    rw [← ENNReal.toReal_ofReal (n x), e x b, ← integral_toReal m.aemeasurable (ae_lt_top m (by simp [← e]))]
    exact integral_congr_ae ((ae_ord_ne_top (.mk b)).mono fun v f => by simp [k, depth, f])

end Random

variable (x : Λ) {s t : ℝ} (v : Spot Λ)

/-- `⨆ s : ℚ, ⨆ _ : t < s, ord (level x s) v`, as used in `Places.levelAt_le`, `Places.le_levelAt`. -/
def levelAt (t : ℝ) : ℝ≥0∞ := ⨆ s : ℚ, ⨆ _ : t < s, ord (level x s) v

theorem antitone_levelAt : Antitone (levelAt x v) := fun _ _ h => biSup_mono fun _ => h.trans_lt
theorem levelAt_le (h : 0 < t) : levelAt x v t ≤ ord (level x t) v := iSup₂_le fun _ l => ord_mono (level_anti x h l.le) v

theorem le_levelAt (h : 0 ≤ s) (l : s < t) : ord (level x t) v ≤ levelAt x v s :=
  (exists_rat_btwn l).elim fun q k => le_iSup₂_of_le q k.1 (ord_mono (level_anti x (h.trans_lt k.1) k.2.le) v)

theorem measurable_levelAt : Measurable fun a : Spot Λ × ℝ => levelAt x a.1 a.2 := .iSup fun s => by
  simp only [iSup_eq_if]; exact .ite (measurableSet_lt measurable_snd measurable_const) (by fun_prop) measurable_const

/-- `(volume.restrict (Ioc 0 1)).map (levelAt x v)`, as used in `Places.random`, `Places.lintegral_rand`. -/
def rand : Measure ℝ≥0∞ := (volume.restrict (Ioc 0 1)).map (levelAt x v)

instance : IsProbabilityMeasure (rand x v) := ⟨by simp [rand, Measure.map_apply (antitone_levelAt x v).measurable]⟩

theorem random : Random p (rand x) := by
  have m v := (antitone_levelAt x v).measurable
  refine .of_continuous (μ := fun v => ⟨rand x v, inferInstance⟩) ?_ ⟨_, countable_range fun s : ℚ => level x s, fun v u z => ?_⟩
  · refine ProbabilityMeasure.continuous_iff_forall_continuous_integral.2 fun g => continuous_iff_continuousAt.2 fun v => ?_
    simp only [ProbabilityMeasure.coe_mk, rand, integral_map (m _).aemeasurable g.continuous.aestronglyMeasurable]
    let f w (s : ℚ) := ord (level x s) w
    have l s : Tendsto (f · s) (comap f (𝓝 (f v))) (𝓝 (f v s)) := tendsto_pi_nhds.1 tendsto_comap s
    refine Tendsto.mono_left ?_ ((continuous_pi fun _ => continuous_ord _ : Continuous f).tendsto v).le_comap
    refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun w => (g.continuous.measurable.comp (m w)).aestronglyMeasurable)
      (.of_forall fun _ => .of_forall fun _ => g.norm_coe_le_norm _) (integrable_const ‖g‖) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, (antitone_levelAt x v).countable_not_continuousAt.ae_notMem _] with t q c
    refine (g.continuous.tendsto _).comp (tendsto_order.2 ⟨fun a h => ?_, fun a h => ?_⟩)
    · obtain ⟨s, k, h⟩ := lt_biSup_iff.1 h
      exact ((l s).eventually_const_lt h).mono fun w h => lt_biSup_iff.2 ⟨s, k, h⟩
    · obtain ⟨r, k, h, q⟩ := (((not_not.1 c).eventually_lt_const h).and (eventually_gt_nhds q.1)).exists_lt
      obtain ⟨s, k, k'⟩ := exists_rat_btwn k
      exact ((l s).eventually_lt_const ((le_levelAt x v q.le k).trans_lt h)).mono fun w =>
        ((antitone_levelAt x w k'.le).trans (levelAt_le x w (q.trans k))).trans_lt
  · refine (ae_map_iff (m v).aemeasurable (isClosed_grid u).measurableSet).2 (.of_forall fun t => ?_)
    have := sSup_mem_closure (Set.Nonempty.image (fun s : ℚ => ord (level x s) v) (s := {s | t < s}) (exists_rat_gt t))
    rw [sSup_image] at this
    exact closure_minimal (image_subset_iff.2 fun s _ => z _ (mem_range_self s)) (isClosed_grid u) this

theorem lintegral_rand {g : ℝ≥0∞ → ℝ≥0∞} (m : Measurable g) : ∫⁻ e, g e ∂rand x v = ∫⁻ t in Ioc 0 1, g (levelAt x v t) :=
  lintegral_map m (antitone_levelAt x v).measurable

theorem sFinite_restrict {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : ℚ → α → ℝ≥0∞} (m : ∀ s, Measurable (g s))
    (h : ∀ s, ∫⁻ v, g s v ∂μ ≠ ∞) : SFinite (μ.restrict (⋃ s, {v | g s v ≠ 0})) := by
  have i s := isFiniteMeasure_withDensity (h s)
  have := sfinite_sum_of_countable fun s => μ.withDensity (g s)
  refine sFinite_of_absolutelyContinuous (ν := .sum fun s => μ.withDensity (g s)) (.mk fun s k z => ?_)
  rw [Measure.restrict_apply k, inter_comm, iUnion_inter]
  exact measure_iUnion_null fun i => (withDensity_apply_eq_zero (m i)).1 (Measure.sum_apply_eq_zero.1 z i)

theorem Affine.eq_lintegral (h : Affine Ψ) (n : ∀ x, 0 ≤ Ψ x) {g : Spot Λ → ℝ≥0∞ → ℝ≥0∞} (m : Measurable fun a : Spot Λ × ℝ≥0∞ => g a.1 a.2)
    (l : ∀ v, Monotone (g v)) (e : ∀ J : IdealMonoid₂ Λ, .ofReal (Ψ J.rep) = ∫⁻ v, g v (ord J v)) (x : Λ) :
    .ofReal (Ψ x) = ∫⁻ v, ∫⁻ e, g v e ∂rand x v := by
  have m' J : Measurable fun v => g v (ord J v) := m.comp (measurable_id.prodMk (measurable_ord J))
  let S := ⋃ s : ℚ, {v | g v (ord (level x s) v) ≠ 0}
  have : SFinite (volume.restrict S) := sFinite_restrict (fun s : ℚ => m' (level x s)) fun s => (e _).symm.trans_ne ENNReal.ofReal_ne_top
  have z v (k : v ∉ S) t (q : 0 < t) : g v (levelAt x v t) = 0 := (exists_rat_btwn q).elim fun s q =>
    nonpos_iff_eq_zero.1 ((l v ((antitone_levelAt x v q.2.le).trans (levelAt_le x v q.1))).trans_eq (not_not.1 fun h => k (mem_iUnion_of_mem s h)))
  simp only [lintegral_rand x _ (l _).measurable]
  rw [← setLIntegral_eq_of_support_subset (s := S) (Function.support_subset_iff'.2 fun v k =>
      setLIntegral_eq_zero measurableSet_Ioc fun t q => z v k t q.1),
    lintegral_lintegral_swap (f := fun v t => g v (levelAt x v t)) (m.comp (measurable_fst.prodMk (measurable_levelAt x))).aemeasurable, (h x).2,
    ofReal_integral_eq_lintegral_ofReal (h x).1 (.of_forall fun _ => n _)]
  have a : Antitone fun t => ∫⁻ v, g v (levelAt x v t) := fun _ _ h => lintegral_mono fun v => l v (antitone_levelAt x v h)
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc, a.countable_not_continuousAt.ae_notMem _] with t q c
  rw [e, setLIntegral_eq_of_support_subset (Function.support_subset_iff'.2 fun v k => z v k t q.1)]
  refine le_antisymm (ge_of_tendsto ((not_not.1 c).continuousWithinAt (s := Iio t)) ?_) (lintegral_mono fun v => l v (levelAt_le x v q.1))
  filter_upwards [Ioo_mem_nhdsLT q.1] with s k using lintegral_mono fun v => l v (le_levelAt x v k.1.le k.2)

end GaussianFoundations.Places

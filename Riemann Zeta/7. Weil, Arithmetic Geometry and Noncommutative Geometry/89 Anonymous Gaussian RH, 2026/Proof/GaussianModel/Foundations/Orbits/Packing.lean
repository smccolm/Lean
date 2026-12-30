-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology MeasureTheory Set Metric Function Bornology
variable {Z : Flow} {Ω : Set Z} {δ : ℝ}

/-- Structure for packing with fields including `ι`, `set`, `pt`, `compact`. See `Orbits.fine_neBot`. -/
structure Packing (Ω : Set Z) where
  /-- Field of `Packing` used by `Orbits.Packing.sum_vol`, `Orbits.Packing.vol_nonneg`. -/
  ι : Type
  [fintype : Fintype ι]
  /-- Field of `Packing` used by `Orbits.Packing.sum_vol`, `Curve.eventually_land`. -/
  set : ι → Set Z
  /-- Field of `Packing` used by `Curve.eventually_land`, `Orbits.Packing.sum`. -/
  pt : ι → Z
  compact (i) : IsCompact (set i)
  pt_mem (i) : pt i ∈ set i
  subset (i) : set i ⊆ Ω
  disjoint : Pairwise (Disjoint on set)

namespace Packing
attribute [instance] fintype
variable (P : Packing Ω)

/-- `volume.real (P.set i)`, as used in `Orbits.Packing.sum_vol`, `Orbits.Packing.vol_nonneg`. -/
abbrev vol (i : P.ι) : ℝ := volume.real (P.set i)

/-- `∑ i, P.vol i * f (P.pt i)`, as used in `Orbits.tendsto_sum`. -/
def sum (f : Z → ℝ) : ℝ := ∑ i, P.vol i * f (P.pt i)

/-- Predicate for packing used in `Orbits.Packing.exists_fine`, `Orbits.eventually_fine`. -/
def Fine (δ : ℝ) : Prop := volume.real Ω - δ < ∑ i, P.vol i ∧ ∀ i, P.set i ⊆ ball (P.pt i) δ

theorem vol_nonneg (i) : 0 ≤ P.vol i := measureReal_nonneg

theorem sum_vol : ∑ i, P.vol i = volume.real (⋃ i, P.set i) :=
  (measureReal_iUnion_fintype P.disjoint (fun i => (P.compact i).measurableSet) fun i => (P.compact i).measure_ne_top).symm

theorem sum_vol_le (b : IsBounded Ω) : ∑ i, P.vol i ≤ volume.real Ω :=
  P.sum_vol.trans_le (measureReal_mono (iUnion_subset P.subset) b.measure_lt_top.ne)

theorem exists_fine (m : MeasurableSet Ω) (b : IsBounded Ω) (pos : 0 < δ) : ∃ P : Packing Ω, P.Fine δ := by
  classical
  obtain ⟨A, mA, bA, dA, all, dis⟩ := SeparableSpace.exists_measurable_partition_diam_le Z (half_pos pos)
  have fin n : volume (A n ∩ Ω) ≠ ⊤ := (b.subset inter_subset_right).measure_lt_top.ne
  have sum : ∑' n, volume (A n ∩ Ω) = volume Ω := by
    rw [← measure_iUnion (dis.mono fun _ _ h => h.mono inter_subset_left inter_subset_left) fun n => (mA n).inter m,
      ← iUnion_inter, all, univ_inter]
  have := ENNReal.hasSum_toReal (sum.trans_ne b.measure_lt_top.ne)
  rw [← ENNReal.tsum_toReal_eq fin, sum] at this
  obtain ⟨s, hs⟩ := (this.eventually_const_lt (sub_lt_self _ pos)).exists
  obtain ⟨η, η₀, hη⟩ := exists_pos_mul_lt (sub_pos.2 hs) (s.card : ℝ)
  choose K sub c lt using fun n => ((mA n).inter m).exists_isCompact_lt_add (fin n) (ENNReal.ofReal_pos.2 η₀).ne'
  let t := s.filter fun n => (K n).Nonempty
  choose pt mem using fun n : t => (Finset.mem_filter.1 n.2).2
  have sub' n := (sub n).trans inter_subset_left
  refine ⟨⟨t, (K ·), pt, (c ·), mem, fun n => (sub n).trans inter_subset_right,
    fun i j h => (dis (Subtype.coe_ne_coe.2 h)).mono (sub' i) (sub' j)⟩, ?_, fun (n : t) x h =>
    ((dist_le_diam_of_mem (bA n) (sub' n h) (sub' n (mem n))).trans (dA n)).trans_lt (half_lt_self pos)⟩
  change (volume Ω).toReal - δ < ∑ n : t, volume.real (K n)
  rw [Finset.sum_coe_sort t fun n => volume.real (K n), Finset.sum_filter_of_ne fun n _ => nonempty_of_measureReal_ne_zero]
  have := Finset.sum_le_sum (s := s) fun n _ => ENNReal.toReal_le_add (lt n).le (c n).measure_ne_top ENNReal.ofReal_ne_top
  simp only [ENNReal.toReal_ofReal η₀.le, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
  unfold Measure.real; linarith

end Packing

/-- `⨅ δ > 0, 𝓟 {P | P.Fine δ}`, as used in `Orbits.fine_neBot`, `Orbits.eventually_fine`. -/
def fine (Ω : Set Z) : Filter (Packing Ω) := ⨅ δ > 0, 𝓟 {P | P.Fine δ}

theorem eventually_fine (pos : 0 < δ) : ∀ᶠ P in fine Ω, P.Fine δ := mem_iInf_of_mem δ (mem_iInf_of_mem pos (mem_principal_self _))

theorem fine_neBot (m : MeasurableSet Ω) (b : IsBounded Ω) : (fine Ω).NeBot := by
  have mono {a b : ℝ} (l : a ≤ b) (P : Packing Ω) (h : P.Fine a) : P.Fine b := ⟨by linarith [h.1], fun i => (h.2 i).trans (ball_subset_ball l)⟩
  exact (hasBasis_biInf_principal' (p := fun δ : ℝ => δ > 0) (s := fun δ => {P : Packing Ω | P.Fine δ})
    (fun a p b q => ⟨min a b, lt_min p q, mono (min_le_left ..), mono (min_le_right ..)⟩) ⟨1, one_pos⟩).neBot_iff.2 (Packing.exists_fine m b)

theorem tendsto_sum (b : IsBounded Ω) {f : Z → ℝ} (c : Continuous f) : Tendsto (·.sum f) (fine Ω) (𝓝 (∫ z in Ω, f z)) := by
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  have k := b.isCompact_closure
  obtain ⟨C, C₀, bound⟩ := (k.image c).isBounded.exists_pos_norm_le
  obtain ⟨η, η₀, hη⟩ := exists_pos_mul_lt pos (volume.real Ω + C)
  obtain ⟨δ, δ₀, near⟩ := Metric.uniformContinuousOn_iff.1 (k.uniformContinuousOn_of_continuous c.continuousOn) η η₀
  filter_upwards [eventually_fine η₀, eventually_fine δ₀] with P ⟨gap, _⟩ ⟨_, mesh⟩
  have int : IntegrableOn f Ω := (c.continuousOn.integrableOn_compact k).mono_set subset_closure
  have m i := (P.compact i).measurableSet
  have rest := norm_setIntegral_le_of_norm_le_const (μ := volume) (b.subset (sdiff_subset (t := ⋃ i, P.set i))).measure_lt_top
    fun x h => bound _ ⟨x, subset_closure h.1, rfl⟩
  rw [setIntegral_sdiff (.iUnion m) int (iUnion_subset P.subset), integral_iUnion_fintype m P.disjoint fun i => int.mono_set (P.subset i),
    measureReal_sdiff (iUnion_subset P.subset) (.iUnion m) b.measure_lt_top.ne, ← P.sum_vol, ← dist_eq_norm'] at rest
  have each i : dist (P.vol i * f (P.pt i)) (∫ z in P.set i, f z) ≤ η * P.vol i := by
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => f z - f (P.pt i)) (P.compact i).measure_lt_top
      fun x h => (near _ (subset_closure (P.subset i h)) _ (subset_closure (P.subset i (P.pt_mem i))) (mesh i h)).le
    rwa [integral_sub (int.mono_set (P.subset i)) (integrableOn_const (P.compact i).measure_ne_top), setIntegral_const, ← dist_eq_norm'] at this
  have := dist_sum_sum_le_of_le Finset.univ fun i _ => each i
  rw [← Finset.mul_sum] at this
  refine ((dist_triangle ..).trans (add_le_add this rest)).trans_lt ?_
  nlinarith [P.sum_vol_le b]

theorem tendsto_sum_vol (b : IsBounded Ω) : Tendsto (fun P => ∑ i, P.vol i) (fine Ω) (𝓝 (volume.real Ω)) := by
  simpa [Packing.sum] using tendsto_sum b (continuous_const (y := 1))

end GaussianFoundations.Orbits

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.Defs

noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology MeasureTheory Measure Set
open scoped Pointwise

variable (Z : Flow)

theorem isCompact_preimage_pos {s : Set ℝ} (h : IsCompact s) : IsCompact (Z.pos ⁻¹' s) :=
  ((h.image Z.continuous_real).mul Z.isCompact_ker).of_isClosed_subset (h.isClosed.preimage Z.continuous_pos)
    fun z m => ⟨_, ⟨_, m, rfl⟩, _, Z.pos_phase z, Z.real_mul_phase z⟩

theorem isCompact_setOf_pos_mem_Icc (a b : ℝ) : IsCompact {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} := Z.isCompact_preimage_pos isCompact_Icc

theorem isProperMap_pos : IsProperMap Z.pos :=
  isProperMap_iff_isCompact_preimage.2 ⟨Z.continuous_pos, fun _ => Z.isCompact_preimage_pos⟩

/-- Construction for haar volume in terms of `Flow`, `Flow.carrier`. -/
def unitSlab : TopologicalSpace.PositiveCompacts Z :=
  ⟨⟨Z.pos ⁻¹' Icc 0 1, Z.isCompact_setOf_pos_mem_Icc 0 1⟩, Z.real (1 / 2),
    interior_maximal (preimage_mono Ioo_subset_Icc_self) (isOpen_Ioo.preimage Z.continuous_pos) (by norm_num)⟩

instance : MeasurableSpace Z := borel Z
instance : BorelSpace Z := ⟨rfl⟩
instance : MeasureSpace Z := ⟨haarMeasure Z.unitSlab⟩
instance : IsHaarMeasure (volume : Measure Z) := isHaarMeasure_haarMeasure _

@[fun_prop] theorem measurable_pos : Measurable Z.pos := Z.continuous_pos.measurable
@[fun_prop] theorem measurable_exp : Measurable Z.exp := Z.continuous_exp.measurable

theorem measurePreserving_pos : MeasurePreserving Z.pos := by
  refine ⟨Z.measurable_pos, ?_⟩
  have : IsFiniteMeasureOnCompacts (volume.map Z.pos) := ⟨fun s h => by
    rw [map_apply Z.measurable_pos h.measurableSet]; exact (Z.isCompact_preimage_pos h).measure_lt_top⟩
  have : IsAddLeftInvariant (volume.map Z.pos) := ⟨fun t => by
    conv_rhs => rw [← map_mul_left_eq_self volume (Z.real t)]
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    simp [Function.comp_def]⟩
  rw [addHaarMeasure_unique (volume.map Z.pos) .Icc01, addHaarMeasure_eq_volume,
    map_apply Z.measurable_pos TopologicalSpace.PositiveCompacts.Icc01.isCompact.measurableSet]
  convert one_smul ENNReal (volume : Measure ℝ)
  exact haarMeasure_self (K₀ := Z.unitSlab)

theorem volume_preimage_pos {s : Set ℝ} (h : MeasurableSet s) : volume (Z.pos ⁻¹' s) = volume s :=
  Z.measurePreserving_pos.measure_preimage h.nullMeasurableSet

theorem volume_setOf_pos_mem_Ico (a b : ℝ) : volume {z | a ≤ Z.pos z ∧ Z.pos z < b} = ENNReal.ofReal (b - a) :=
  (Z.volume_preimage_pos measurableSet_Ico).trans Real.volume_Ico

theorem volume_pos_mem_Icc (a b : ℝ) : volume {z | a ≤ Z.pos z ∧ Z.pos z ≤ b} = ENNReal.ofReal (b - a) :=
  (Z.volume_preimage_pos measurableSet_Icc).trans Real.volume_Icc

theorem volume_pos_mem_Ico_zero_one : volume {z | 0 ≤ Z.pos z ∧ Z.pos z < 1} = 1 := by simp [volume_setOf_pos_mem_Ico]

theorem eq_smul_volume (μ : Measure Z) [SigmaFinite μ] [IsMulLeftInvariant μ] : μ = μ (Z.pos ⁻¹' Icc 0 1) • volume := by
  have h := haarMeasure_unique μ Z.unitSlab
  exact h

theorem eq_volume (μ : Measure Z) [IsMulLeftInvariant μ] (h : MeasurePreserving Z.pos μ) : μ = volume := by
  have := h.sigmaFinite
  rw [Z.eq_smul_volume μ, h.measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp

private theorem preserving {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → Z} (m : Measurable f)
    (h : MeasurePreserving (fun x => Z.pos (f x)) μ) : MeasurePreserving Z.pos (μ.map f) :=
  ⟨Z.measurable_pos, (Measure.map_map Z.measurable_pos m).trans h.map_eq⟩

instance : IsMulRightInvariant (volume : Measure Z) :=
  ⟨fun g => Z.eq_volume _ (Z.preserving (by fun_prop) (by
    simpa [Function.comp_def] using (measurePreserving_add_right volume (Z.pos g)).comp Z.measurePreserving_pos))⟩

instance : IsInvInvariant (volume : Measure Z) :=
  ⟨Z.eq_volume _ (Z.preserving measurable_inv (by
    simpa [Function.comp_def] using (measurePreserving_neg volume).comp Z.measurePreserving_pos))⟩

instance : NullSingletonClass (volume : Measure Z) :=
  ⟨fun z => measure_mono_null (t := Z.pos ⁻¹' {Z.pos z}) (by simp) (by simp [Z.volume_preimage_pos])⟩

namespace Hom
variable {Z} {Z' : Flow} (f : Hom Z Z')

theorem measurePreserving : MeasurePreserving f := by
  have m := (map_continuous f).measurable
  have : IsMulLeftInvariant (volume.map f) := isMulLeftInvariant_map ⟨f, map_mul f⟩ m f.surjective
  exact ⟨m, Z'.eq_volume _ (Z'.preserving m (by simpa using Z.measurePreserving_pos))⟩

theorem isProperMap : IsProperMap f :=
  isProperMap_of_comp_of_t2 (map_continuous f) Z'.continuous_pos (by simpa [Function.comp_def] using Z.isProperMap_pos)

theorem isOpenMap : IsOpenMap f := MonoidHom.isOpenMap_of_sigmaCompact f.toMonoidHom f.surjective (map_continuous f)

theorem isOpenQuotientMap : IsOpenQuotientMap f := ⟨f.surjective, map_continuous f, f.isOpenMap⟩

theorem uniformContinuous : UniformContinuous f := uniformContinuous_of_continuousAt_one f (map_continuous f).continuousAt

end Hom
end GaussianFoundations.Flow

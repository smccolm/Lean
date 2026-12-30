-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Kakutani.UltrafilterSpace

noncomputable section

namespace GaussianFoundations.Places.Kakutani
open Cone Filter Set Topology MeasureTheory Function
open scoped ENNReal

variable {D : Type} [Cone D] {J K L : D} {s t : Set (Point D)}

instance : MeasurableSpace (Point D) where
  MeasurableSet' := BaireMeasurableSet
  measurableSet_empty := isOpen_empty.baireMeasurableSet
  measurableSet_compl _ := .compl
  measurableSet_iUnion _ := .iUnion

instance : OpensMeasurableSpace (Point D) := ⟨MeasurableSpace.generateFrom_le fun s (h : IsOpen s) => h.baireMeasurableSet⟩

theorem measurableSet_supp (J : D) : MeasurableSet (supp J) := (isOpen_supp J).measurableSet

/-- `∀ᶠ v in residual _, v ∈ supp J → v ∈ s`, as used in `Places.Kakutani.le_part`, `Places.Kakutani.part_spec`. -/
def Within (J : D) (s : Set (Point D)) : Prop := ∀ᶠ v in residual _, v ∈ supp J → v ∈ s

theorem Within.mono (h : Within K s) (hJ : J ≤ K) (hs : s ⊆ t) : Within J t :=
  Eventually.mono h fun _ h hv => hs (h (supp_mono hJ hv))

theorem Within.add (hJ : Within J s) (hK : Within K s) : Within (J + K) s :=
  (hJ.and hK).mono fun _ h => supp_add J K ▸ or_imp.2 h

theorem eq_zero_of_meagre (h : ∀ᶠ v in residual _, v ∉ supp J) : J = 0 := by
  by_contra h0
  obtain ⟨v, h1, h2⟩ := (dense_of_mem_residual h).inter_open_nonempty _ (isOpen_supp J) (supp_nonempty.2 h0)
  exact h2 h1

theorem exists_split (J : D) (s) : ∃ K, MeasurableSet s → ∃ L, J = K + L ∧ Within K s ∧ Within L sᶜ := by
  by_cases hs : MeasurableSet s
  · obtain ⟨u, hu, h⟩ := BaireMeasurableSet.residualEq_isOpen hs
    obtain ⟨K, L, hJ, hK, hL⟩ := exists_split_open J hu
    exact ⟨K, fun _ => ⟨L, hJ, (h.trans (closure_residualEq hu.isLocallyClosed).symm).mem_iff.mono fun v h hv => h.2 (hK hv),
      h.mem_iff.mono fun v h hv => mt h.1 (disjoint_left.1 hL hv)⟩⟩
  · exact ⟨0, fun h => (hs h).elim⟩

/-- `(exists_split J s).choose`, as used in `Places.Kakutani.le_part`, `Places.Kakutani.part_add`. -/
def part (J : D) (s : Set (Point D)) : D := (exists_split J s).choose

theorem part_spec (J : D) (hs : MeasurableSet s) : ∃ L, J = part J s + L ∧ Within (part J s) s ∧ Within L sᶜ :=
  (exists_split J s).choose_spec hs

theorem le_part (hs : MeasurableSet s) : K ≤ part J s ↔ K ≤ J ∧ Within K s := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  refine ⟨fun h => ⟨(le_add_right h).trans hJ.ge, hP.mono h le_rfl⟩,
    fun h => le_of_le_add (h.1.trans (hJ.trans (add_comm _ L)).le) (eq_zero_of_meagre ?_)⟩
  rw [supp_inf]
  filter_upwards [h.2, hL] with v h1 h2 hv using h2 hv.2 (h1 hv.1)

theorem part_add_eq (hs : MeasurableSet s) (hK : Within K s) (hL : Within L sᶜ) : part (K + L) s = K := by
  obtain ⟨h, hP⟩ := (le_part (J := K + L) hs).1 le_rfl
  refine (le_of_le_add (h.trans (add_comm K L).le) (eq_zero_of_meagre ?_)).antisymm ((le_part hs).2 ⟨le_self_add, hK⟩)
  rw [supp_inf]
  filter_upwards [hP, hL] with v h1 h2 hv using h2 hv.2 (h1 hv.1)

theorem part_add (J K : D) (hs : MeasurableSet s) : part (J + K) s = part J s + part K s := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  obtain ⟨M, hK, hQ, hM⟩ := part_spec K hs
  rw [← part_add_eq hs (hP.add hQ) (hL.add hM), add_add_add_comm, ← hJ, ← hK]

theorem part_eq_self (hs : MeasurableSet s) (h : Within J s) : part J s = J := by
  simpa using part_add_eq (L := 0) hs h (by simp [Within])

theorem part_eq_zero (hs : MeasurableSet s) : part J s = 0 ↔ Within J sᶜ := by
  refine ⟨fun h => ?_, fun h => by simpa using part_add_eq (K := 0) hs (by simp [Within]) h⟩
  obtain ⟨L, hJ, -, hL⟩ := part_spec J hs
  rwa [hJ, h, zero_add]

theorem part_union (J : D) (hs : MeasurableSet s) (ht : MeasurableSet t) (h : Disjoint s t) :
    part J (s ∪ t) = part J s + part J t := by
  obtain ⟨K, hJ, hP, hK⟩ := part_spec J hs
  obtain ⟨L, hKL, hQ, hL⟩ := part_spec K ht
  have : part J t = part K t := by
    rw [hJ, part_add _ _ ht, (part_eq_zero ht).2 (hP.mono le_rfl h.subset_compl_right), zero_add]
  rw [this, ← part_add_eq (L := L) (hs.union ht) ((hP.mono le_rfl subset_union_left).add (hQ.mono le_rfl subset_union_right)),
    add_assoc, ← hKL, ← hJ]
  exact ((hK.mono (le_add_self.trans hKL.ge) le_rfl).and hL).mono fun v h hv => not_or.2 ⟨h.1 hv, h.2 hv⟩

theorem hasSum_part (J : D) {s : ℕ → Set (Point D)} (hs : ∀ n, MeasurableSet (s n)) (h : Pairwise (Disjoint on s)) :
    HasSum (fun n => size (part J (s n))) (size (part J (⋃ n, s n))) := by
  let t (n : ℕ) := ⋃ i, s (i + n)
  have ht (n) : MeasurableSet (t n) := .iUnion fun _ => hs _
  have hd (n) : Disjoint (s n) (t (n + 1)) := disjoint_iUnion_right.2 fun i => h (by omega)
  have step (n) : part J (t n) = part J (s n) + part J (t (n + 1)) := by
    rw [← part_union J (hs n) (ht _) (hd n)]
    simpa [t, add_assoc, add_comm 1] using congrArg (part J) (union_iUnion_nat_succ fun i => s (i + n)).symm
  obtain ⟨K, hK, lim⟩ := complete (antitone_nat_of_succ_le (f := fun n => part J (t n)) fun n => le_add_self.trans (step n).ge)
  obtain rfl : K = 0 := eq_zero_of_meagre <| by
    filter_upwards [eventually_countable_forall.2 fun n => ((le_part (ht n)).1 (hK n)).2] with v h hv
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h 0 hv)
    exact disjoint_left.1 (hd n) hn (h _ hv)
  have (n : ℕ) : size (part J (s n)) = size (part J (t n)) - size (part J (t (n + 1))) := by rw [step n, size_add]; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg fun _ => size_nonneg _]
  simp_rw [this, Finset.sum_range_sub' fun n => size (part J (t n))]
  simpa [t] using lim.const_sub (size (part J (t 0)))

/-- Construction for kakutani used in `Places.Kakutani.mass_add`, `Places.Kakutani.mass_univ`. -/
def mass (J : D) : Measure (Point D) :=
  .ofMeasurable (fun s _ => .ofReal (size (part J s))) (by simp [(part_eq_zero (J := J) .empty).2 (by simp [Within])])
    fun s hs h => by
      rw [← (hasSum_part J hs h).tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => size_nonneg _) (hasSum_part J hs h).summable]

theorem mass_apply (J : D) (hs : MeasurableSet s) : mass J s = .ofReal (size (part J s)) := Measure.ofMeasurable_apply s hs

theorem mass_univ (J : D) : mass J univ = .ofReal (size J) := by
  rw [mass_apply J .univ, part_eq_self .univ (by simp [Within])]

instance : IsFiniteMeasure (mass J) := ⟨by simp [mass_univ]⟩

theorem mass_add (J K : D) : mass (J + K) = mass J + mass K := by
  ext s hs
  simp [mass_apply _ hs, part_add _ _ hs, size_add, ENNReal.ofReal_add, size_nonneg]

theorem mass_eq_zero (hs : MeasurableSet s) : mass J s = 0 ↔ Within J sᶜ := by
  rw [mass_apply J hs, ← part_eq_zero hs, ENNReal.ofReal_eq_zero]
  exact ⟨fun h => (eq_of_size_le zero_le (by simpa using h)).symm, fun h => by simp [h]⟩

variable (D) in
/-- `(exists_units D).choose`, as used in `Places.Kakutani.disjoint_units`, `Places.Kakutani.volume_unit`. -/
def units : Set D := (exists_units D).choose

theorem disjoint_units : Pairwise (Disjoint on fun E : units D => supp E.1) := (exists_units D).choose_spec.1.subtype _ _

theorem eventually_mem_unit : ∀ᶠ v in residual _, ∃ E : units D, v ∈ supp E.1 :=
  mem_of_superset (residual_of_dense_open (isOpen_iUnion fun _ => isOpen_supp _) (exists_units D).choose_spec.2)
    fun _ => mem_iUnion.1

instance : MeasureSpace (Point D) := ⟨.sum fun E : units D => mass E.1⟩

theorem volume_apply (hs : MeasurableSet s) : volume s = ∑' E : units D, mass E.1 s := Measure.sum_apply _ hs

theorem volume_unit (E : units D) : volume (supp E.1) < ∞ := by
  rw [volume_apply (measurableSet_supp _), tsum_eq_single E]
  · exact measure_lt_top _ _
  · exact fun F h => (mass_eq_zero (measurableSet_supp _)).2 (.of_forall (disjoint_units h).subset_compl_right)

theorem ae_eq_residual : ae (volume : Measure (Point D)) = residual _ := by
  refine le_antisymm (fun s h => ?_) fun s h => ?_
  · have hs : MeasurableSet sᶜ := (BaireMeasurableSet.of_mem_residual h).compl
    rw [mem_ae_iff, volume_apply hs, ENNReal.tsum_eq_zero]
    exact fun E => (mass_eq_zero hs).2 (mem_of_superset h fun v hv _ => not_not.2 hv)
  · obtain ⟨t, hst, ht, h0⟩ := exists_measurable_superset_of_null (mem_ae_iff.1 h)
    rw [volume_apply ht, ENNReal.tsum_eq_zero] at h0
    obtain ⟨u, hu, htu⟩ := BaireMeasurableSet.residualEq_isOpen ht
    filter_upwards [htu.mem_iff] with v hv
    by_contra hs
    obtain ⟨w, hw, E, hE⟩ := (dense_of_mem_residual eventually_mem_unit).inter_open_nonempty u hu ⟨v, hv.1 (hst hs)⟩
    obtain ⟨x, hx, h1, h2⟩ := (dense_of_mem_residual (htu.mem_iff.and ((mass_eq_zero ht).1 (h0 E)))).inter_open_nonempty _
      (hu.inter (isOpen_supp _)) ⟨w, hw, hE⟩
    exact h2 hx.2 (h1.2 hx.1)

theorem mass_eq_zero_iff_volume (hs : MeasurableSet s) : mass J s = 0 ↔ volume (s ∩ supp J) = 0 := by
  rw [mass_eq_zero hs, measure_eq_zero_iff_ae_notMem, ae_eq_residual]
  exact eventually_congr (.of_forall fun _ => not_and'.symm)

instance : (volume : Measure (Point D)).IsOpenPosMeasure where
  open_pos s hs hn h := not_isMeagre_of_isOpen hs hn (by rwa [IsMeagre, ← ae_eq_residual, compl_mem_ae_iff])

theorem exists_continuous {f : Point D → ℝ≥0∞} (hf : Measurable f) : ∃ g, Continuous g ∧ ∀ᵐ v, f v = g v :=
  ae_eq_residual (D := D) ▸ exists_continuous_residual fun _ => hf measurableSet_Iio

instance : SigmaFinite (volume.restrict (supp J)) := by
  let S := (fun E : units D => supp E.1) '' {E | 0 < mass J (supp E.1)}
  have hS : S.Countable := (Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_supp _) disjoint_units).image _
  refine Measure.sigmaFinite_of_countable (hS.insert (⋃₀ S)ᶜ) ?_ (by simp)
  rintro _ (rfl | ⟨E, -, rfl⟩)
  · refine lt_of_eq_of_lt ?_ ENNReal.zero_lt_top
    rw [Measure.restrict_apply' (measurableSet_supp J), measure_eq_zero_iff_ae_notMem, ae_eq_residual]
    refine eventually_mem_unit.mono fun v ⟨E, hE⟩ h => h.1 ⟨_, ⟨E, (pos_iff_ne_zero (a := mass J (supp E.1))).2 ?_, rfl⟩, hE⟩
    exact mt (mass_eq_zero_iff_volume (measurableSet_supp _)).1 (((isOpen_supp _).inter (isOpen_supp J)).measure_ne_zero _ ⟨v, hE, h.2⟩)
  · exact (Measure.restrict_apply_le _ _).trans_lt (volume_unit E)

theorem exists_density (J : D) : ∃ g, Continuous g ∧ volume.withDensity g = mass J := by
  obtain ⟨g, hg, h⟩ := exists_continuous (((mass J).measurable_rnDeriv (volume.restrict (supp J))).indicator (measurableSet_supp J))
  refine ⟨g, hg, ?_⟩
  rw [← withDensity_congr_ae h, withDensity_indicator (measurableSet_supp J), Measure.withDensity_rnDeriv_eq]
  exact .mk fun s hs h => by rwa [mass_eq_zero_iff_volume hs, ← Measure.restrict_apply hs]

/-- `(exists_density J).choose`, as used in `Places.Kakutani.ord_add`, `Places.Kakutani.min_ord`. -/
def ord (J : D) : Point D → ℝ≥0∞ := (exists_density J).choose

@[fun_prop] theorem continuous_ord (J : D) : Continuous (ord J) := (exists_density J).choose_spec.1

theorem withDensity_ord (J : D) : volume.withDensity (ord J) = mass J := (exists_density J).choose_spec.2

theorem lintegral_ord (J : D) : ∫⁻ v, ord J v = .ofReal (size J) := by simp [← mass_univ, ← withDensity_ord]

theorem ord_add (J K : D) : ord (J + K) = ord J + ord K := by
  refine Measure.eq_of_ae_eq (μ := volume) ?_ (by fun_prop) (by fun_prop)
  rw [← withDensity_eq_iff (by fun_prop) (by fun_prop) (by simp [lintegral_ord]), withDensity_add_left (by fun_prop)]
  simp only [withDensity_ord, mass_add]

theorem ord_eq_zero (J : D) : ∀ᵐ v, v ∉ supp J → ord J v = 0 := by
  have hs := (measurableSet_supp J).compl
  refine (setLIntegral_eq_zero_iff hs (by fun_prop)).1 ?_
  rw [← withDensity_apply _ hs, withDensity_ord, mass_eq_zero_iff_volume hs]
  simp

theorem min_ord (h : J ⊓ K = 0) (v) : min (ord J v) (ord K v) = 0 := by
  refine congrFun (Measure.eq_of_ae_eq (μ := volume) ?_ ((continuous_ord J).min (continuous_ord K)) continuous_zero) v
  filter_upwards [ord_eq_zero J, ord_eq_zero K] with v hJ hK
  by_cases hv : v ∈ supp J
  · simp [hK (disjoint_left.1 (disjoint_supp.2 h) hv)]
  · simp [hJ hv]

theorem ord_inf_sup (J K : D) (v) : ord (J ⊓ K) v = min (ord J v) (ord K v) ∧ ord (J ⊔ K) v = max (ord J v) (ord K v) := by
  obtain ⟨M, hM⟩ : ∃ M, J ⊓ K = M := ⟨_, rfl⟩
  obtain ⟨A, rfl⟩ := exists_add_of_le (hM.ge.trans inf_le_left)
  obtain ⟨B, rfl⟩ := exists_add_of_le (hM.ge.trans inf_le_right)
  have h0 : A ⊓ B = 0 := by simpa [← Cone.add_inf] using hM
  have : (M + A) ⊔ (M + B) = M + B + A := by
    refine (sup_le (by gcongr; exact le_self_add) le_self_add).antisymm ?_
    obtain ⟨E, hE⟩ := exists_add_of_le (le_sup_right : M + B ≤ (M + A) ⊔ _)
    rw [hE, add_le_add_iff_left]
    exact le_of_le_add (Cone.le_of_add_le_add (le_sup_left.trans (hE.trans (add_assoc ..)).le)) h0
  rw [hM, this]
  rcases min_eq_bot.1 (min_ord h0 v) with h | h <;> simp [ord_add, h]

theorem ord_part (J : D) (hs : MeasurableSet s) : ∀ᵐ v, ord (part J s) v = s.indicator (ord J) v := by
  obtain ⟨L, hJ, hP, hL⟩ := part_spec J hs
  rw [Within, ← ae_eq_residual] at hP hL
  filter_upwards [hP, hL, ord_eq_zero (part J s), ord_eq_zero L] with v h1 h2 h3 h4
  by_cases hv : v ∈ s
  · rw [indicator_of_mem hv, congrArg ord hJ, ord_add, Pi.add_apply, h4 fun h => h2 h hv, add_zero]
  · rw [indicator_of_notMem hv, h3 (mt h1 hv)]

theorem _root_.GaussianFoundations.Places.nonempty_spectrum (D : Type) [Cone D] : Nonempty (Spectrum D) := .intro {
  Ω := Point D
  semifinite {s} hs h := by
    rw [volume_apply hs, Ne, ENNReal.tsum_eq_zero, not_forall] at h
    obtain ⟨E, hE⟩ := h
    exact ⟨s ∩ supp E.1, inter_subset_left, hs.inter (measurableSet_supp _), mt (mass_eq_zero_iff_volume hs).2 hE,
      measure_ne_top_of_subset inter_subset_right (volume_unit E).ne⟩
  ord := ord
  continuous_ord := continuous_ord
  ord_add J K := congrFun (ord_add J K)
  ord_inf J K v := (ord_inf_sup J K v).1
  ord_sup J K v := (ord_inf_sup J K v).2
  lintegral_ord := lintegral_ord
  exists_restrict J _ hs := ⟨_, ord_part J hs⟩
  exists_ord_ne := by
    rintro s hs ⟨v, hv⟩
    obtain ⟨_, ⟨J, rfl⟩, hJ, h⟩ := isBasis.exists_subset_of_mem_open hv hs
    by_contra! h0
    refine (isOpen_supp J).measure_ne_zero volume ⟨v, hJ⟩ ?_
    rw [← inter_eq_right.2 h, ← mass_eq_zero_iff_volume hs.measurableSet, ← withDensity_ord, withDensity_apply _ hs.measurableSet]
    exact setLIntegral_eq_zero hs.measurableSet (h0 J)
  exists_continuous := exists_continuous }

end GaussianFoundations.Places.Kakutani

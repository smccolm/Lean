import GaussianModel.Foundations.Places.Defs
import GaussianModel.Foundations.Sheaves.Basic

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ] {F G : L.Sheaf ι} {X : L.Sub ι} {a b t : ℝ}

@[simp] theorem sheafCorank_nonneg (F : L.Sheaf ι) : 0 ≤ sheafCorank F := sub_nonneg.2 (rk_le_card _)
theorem cork_le_natCard (F : L.Sheaf ι) : sheafCorank F ≤ Nat.card ι := by simp [sheafCorank]
theorem sheafCorank_unit (I : L.Sheaf Unit) : sheafCorank I = 1 - rk (sat I) := by simp [sheafCorank]
@[simp] theorem sheafCorank_top : sheafCorank (⊤ : L.Sheaf ι) = 0 := by simp [sheafCorank]
@[simp] theorem cork_bot_eq_card : sheafCorank (⊥ : L.Sheaf ι) = Nat.card ι := by simp [sheafCorank]
theorem sheafCorank_sheaf (h : Bdl X) : sheafCorank (sheaf X) = Nat.card ι - rk X := by simp [sheafCorank, h]
theorem sheafCorank_anti (h : F ≤ G) : sheafCorank G ≤ sheafCorank F := sub_le_sub_left (rk_mono (sat.mono h)) _
@[simp] theorem cork_prod_eq_add (F : L.Sheaf ι) (G : L.Sheaf κ) : sheafCorank (F.prod G) = sheafCorank F + sheafCorank G := by
  simp [sheafCorank, Nat.card_sum]; ring
@[simp] theorem cork_reindex_eq (e : ι ≃ κ) (F : L.Sheaf ι) : sheafCorank (F.reindex e) = sheafCorank F := by simp [sheafCorank, Nat.card_congr e]

theorem exists_lt_real_Ioi {ν : Measure ℝ≥0∞} [IsFiniteMeasure ν] (h : t < ν.real (Ioi (.ofReal a))) :
    ∃ b > a, t < ν.real (Ioi (.ofReal b)) := by
  have m : Monotone fun n : ℕ => Ioi (ENNReal.ofReal (a + 1 / (n + 1))) := fun i j h => Ioi_subset_Ioi (by gcongr)
  have l : Tendsto (fun n : ℕ => ENNReal.ofReal (a + 1 / (n + 1))) atTop (𝓝 (.ofReal a)) :=
    ENNReal.tendsto_ofReal (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add a)
  have e : ⋃ n : ℕ, Ioi (ENNReal.ofReal (a + 1 / (n + 1))) = Ioi (.ofReal a) :=
    (iUnion_subset fun n => Ioi_subset_Ioi (by gcongr; exact le_add_of_nonneg_right (by positivity))).antisymm
      fun x hx => mem_iUnion.2 (l.eventually_lt_const hx).exists
  have := (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp (tendsto_measure_iUnion_atTop (μ := ν) m)
  rw [e] at this
  obtain ⟨n, hn⟩ := (this.eventually_const_lt h).exists
  exact ⟨_, lt_add_of_pos_right a (by positivity), hn⟩

theorem antitone_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] : Antitone fun a => ν.real (Ioi (.ofReal a)) :=
  fun _ _ h => measureReal_mono (Ioi_subset_Ioi (by gcongr))

theorem continuousWithinAt_real_Ioi (ν : Measure ℝ≥0∞) [IsFiniteMeasure ν] (a) :
    ContinuousWithinAt (fun a => ν.real (Ioi (.ofReal a))) (Ici a) a := by
  refine tendsto_order.2 ⟨fun t h => ?_, fun t h => eventually_nhdsWithin_of_forall fun b hb => (antitone_real_Ioi ν hb).trans_lt h⟩
  obtain ⟨b, hb, h⟩ := exists_lt_real_Ioi h
  filter_upwards [nhdsWithin_le_nhds (eventually_le_nhds hb)] with c hc using h.trans_le (antitone_real_Ioi ν hc)

theorem ext_of_real_Ioi {μ ν : Measure ℝ≥0∞} [IsFiniteMeasure μ] [IsFiniteMeasure ν] (u : μ univ = ν univ)
    (h : ∀ a ≥ 0, μ.real (Ioi (.ofReal a)) = ν.real (Ioi (.ofReal a))) : μ = ν := by
  refine Measure.ext_of_Iic μ ν fun a => ?_
  obtain rfl | ha := eq_or_ne a ∞
  · simpa using u
  have := h a.toReal (by simp)
  rw [measureReal_eq_measureReal_iff, ENNReal.ofReal_toReal ha] at this
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (by simp), measure_compl measurableSet_Ioi (by simp), u, this]

section
variable [Orders L] {v : L.Place}

@[simp] theorem law_real_univ (F : L.Sheaf ι) (v) : (law F v).real univ = Nat.card ι := by simp [Measure.real]
@[simp] theorem tail_nonneg (F : L.Sheaf ι) (v a) : 0 ≤ tail F v a := measureReal_nonneg
@[simp] theorem tail_le_card (F : L.Sheaf ι) (v a) : tail F v a ≤ Nat.card ι := law_real_univ F v ▸ measureReal_mono (subset_univ _)
@[simp] theorem tail_le_one (I : L.Sheaf Unit) (v a) : tail I v a ≤ 1 := measureReal_le_one
theorem antitone_tail (F : L.Sheaf ι) (v) : Antitone (tail F v) := antitone_real_Ioi _
theorem tail_of_nonpos (h : a ≤ 0) : tail F v a = tail F v 0 := by simp [tail, ENNReal.ofReal_of_nonpos h]
theorem exists_lt_tail (h : t < tail F v a) : ∃ b > a, t < tail F v b := exists_lt_real_Ioi h
theorem continuousWithinAt_tail (F : L.Sheaf ι) (v a) : ContinuousWithinAt (tail F v) (Ici a) a := continuousWithinAt_real_Ioi _ a

theorem law_eq_of_tail {G : L.Sheaf κ} {w} (c : Nat.card ι = Nat.card κ) (h : ∀ a ≥ 0, tail F v a = tail G w a) : law F v = law G w :=
  ext_of_real_Ioi (by simp [c]) h

theorem integrableOn_tail (F : L.Sheaf ι) (v a b) : IntegrableOn (tail F v) (Ioc a b) :=
  ((antitone_tail F v).intervalIntegrable (a := a) (b := b)).1

@[simp] theorem quantile_nonneg (F : L.Sheaf ι) (t v) : 0 ≤ quantile F t v := Real.sInf_nonneg fun _ h => h.1

theorem quantile_le (h0 : 0 ≤ a) (h : tail F v a ≤ t) : quantile F t v ≤ a := csInf_le ⟨0, fun _ h => h.1⟩ ⟨h0, h⟩

theorem lt_tail_of_lt_quantile (h0 : 0 ≤ a) (h : a < quantile F t v) : t < tail F v a := lt_of_not_ge fun l => (quantile_le h0 l).not_gt h

theorem lt_quantile_iff (e : ∃ b, tail F v b ≤ t) (h0 : 0 ≤ a) : a < quantile F t v ↔ t < tail F v a := by
  refine ⟨lt_tail_of_lt_quantile h0, fun h => ?_⟩
  obtain ⟨c, hc⟩ := e
  obtain ⟨b, hb, h⟩ := exists_lt_tail h
  exact hb.trans_le (le_csInf ⟨max c 0, le_max_right .., (antitone_tail F v (le_max_left ..)).trans hc⟩
    fun c hc => ((antitone_tail F v).reflect_lt (hc.2.trans_lt h)).le)

end

variable [Smith L] {v : L.Place}

@[fun_prop] theorem _root_.Measurable.tail {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v)
    (ha : Measurable a) : Measurable fun x => tail F (v x) (a x) := (measurable_tail F).comp (hv.prodMk ha)

@[simp] theorem tail_top (v a) : tail (⊤ : L.Sheaf ι) v a = 0 := by simpa using tail_sheaf (⊤ : L.Sub ι) v a
@[simp] theorem tail_bot (v a) : tail (⊥ : L.Sheaf ι) v a = Nat.card ι := by simpa using tail_sheaf (⊥ : L.Sub ι) v a
@[simp] theorem tail_move (g) (F : L.Sheaf ι) : tail (move g F) = tail F := by ext; simp [tail]
@[simp] theorem quantile_move (g) (F : L.Sheaf ι) : quantile (move g F) = quantile F := by ext; simp [quantile]

theorem tail_eq_of_bijective (f : Mat ι κ) {G : L.Sheaf κ} (h : sheaf (sat F) ⊓ G.comap f = F)
    (h' : sheaf (sat G) ≤ (sheaf (sat F)).map f ⊔ G) (v a) : tail G v a - sheafCorank G = tail F v a - sheafCorank F :=
  (tail_le_of_surjective f (map_le_iff.2 (h.ge.trans inf_le_right)) h' v a).antisymm (tail_le_of_injective f h v a)

theorem tail_map_of_neutral (f : Mat ι κ) {N : L.Sub ι} (hN : Neutral N) (h : F ≤ sheaf N) (k : sheaf N ⊓ ker f ≤ F) (v a) :
    tail (F.map f) v a - sheafCorank (F.map f) = tail F v a - sheafCorank F := by
  have hs : sheaf (sat F) ≤ sheaf N := sheaf_mono hN.1 ((le_sheaf_iff hN.1).1 h)
  have e : sheaf N ⊓ (F.map f).comap f = F := by
    rw [Lin.Sub.comap_map, inf_comm, sup_inf_assoc_of_le _ h, inf_comm, sup_eq_left.2 k]
  refine tail_eq_of_bijective f (le_antisymm ((inf_le_inf_right _ hs).trans e.le) (le_inf (le_sheaf_sat F) (map_le_iff.1 le_rfl)))
    (le_sup_of_le_left ?_) v a
  have e' : sheaf (sat F) = sheaf N ⊓ (sheaf (sat (F.map f))).comap f := by
    conv_lhs => rw [← e, Hom.map_inf, Hom.map_comap, sat_sheaf hN.1, sheaf_inf hN.1 (Bdl.comap (isBundle_sat _)), sheaf_comap _ (isBundle_sat _)]
  rw [e', map_inf_comap, ← sheaf_map f hN]
  exact le_inf (sheaf_mono (Bdl.map hN.1) (by rw [Hom.map_map]; exact Lin.Sub.map_mono f ((le_sheaf_iff hN.1).1 h))) le_rfl

@[simp] theorem tail_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : tail (F.reindex e) = tail F := by
  ext v a
  have := tail_map_of_neutral (F := F) (.pull e.symm) (N := ⊤) (by simp) (by simp) (fun x hx => by
    convert zero_mem F; ext i; simpa using congrFun (mem_bot.1 (mem_comap.1 hx.2)) (e i)) v a
  simpa [← reindex_eq_map] using this

@[simp] theorem law_reindex (e : ι ≃ κ) (F : L.Sheaf ι) (v : L.Place) : law (F.reindex e) v = law F v :=
  law_eq_of_tail (Nat.card_congr e.symm) (by simp)

@[simp] theorem locLen_nonneg (F : L.Sheaf ι) (v) : 0 ≤ locLen F v := integral_nonneg fun a => sub_nonneg.2 (corank_le_tail F v a)
@[simp] theorem locLen_sheaf (X : L.Sub ι) (v) : locLen (sheaf X) v = 0 := by simp [locLen, tail_sheaf]
@[simp] theorem locLen_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : locLen (F.reindex e) = locLen F := by ext; simp [locLen]

@[fun_prop] theorem measurable_locLen (F : L.Sheaf ι) : Measurable (locLen F) :=
  ((measurable_tail F).sub_const (sheafCorank F)).stronglyMeasurable.integral_prod_right'.measurable

theorem integral_locLen (F : L.Sheaf ι) : ∫ v, locLen F v = height F - hid F := by simp [hid]
@[simp] theorem hiddenDegree_sheaf (h : Bdl X) : hid (sheaf X) = ht X := by simp [hid, h]
@[simp] theorem hiddenDegree_reindex (e : ι ≃ κ) (F : L.Sheaf ι) : hid (F.reindex e) = hid F := by simp [hid]
theorem hiddenDegree_le_height (F : L.Sheaf ι) : hid F ≤ height F := sub_le_self _ (integral_nonneg (locLen_nonneg F))
theorem ht_sat_le_hiddenDegree (F : L.Sheaf ι) : ht (sat F) ≤ hid F := by simpa using hiddenLength_anti (le_sheaf_sat F) (by simp)
@[simp] theorem hiddenDegree_nonneg (F : L.Sheaf ι) : 0 ≤ hid F := (Degrees.ht_nonneg (isBundle_sat F)).trans (ht_sat_le_hiddenDegree F)
@[simp] theorem hiddenLength_top : hid (⊤ : L.Sheaf ι) = 0 := le_antisymm ((hiddenDegree_le_height _).trans_eq height_top) (hiddenDegree_nonneg _)
@[simp] theorem hiddenDegree_bot : hid (⊥ : L.Sheaf ι) = 0 := le_antisymm ((hiddenDegree_le_height _).trans_eq height_bot) (hiddenDegree_nonneg _)

theorem lintegral_tail (F : L.Sheaf ι) : ∫⁻ v, ∫⁻ a in Ioi 0, .ofReal (tail F v a - sheafCorank F) = .ofReal (height F - hid F) := by
  rw [← integral_locLen, ofReal_integral_eq_lintegral_ofReal (integrable_locLen F) (.of_forall (locLen_nonneg F))]
  refine lintegral_congr_ae ((ae_integrableOn_tail F).mono fun v h => ?_)
  exact (ofReal_integral_eq_lintegral_ofReal h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a))).symm

theorem ae_mul_tail_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ a ≥ 0, a * (tail F v a - sheafCorank F) ≤ locLen F v := by
  filter_upwards [ae_integrableOn_tail F] with v h a ha
  calc _ = ∫ _ in Ioc 0 a, (tail F v a - sheafCorank F) := by simp [ha.le]
    _ ≤ ∫ b in Ioc 0 a, (tail F v b - sheafCorank F) := setIntegral_mono_on (by simp) (h.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
        fun b hb => sub_le_sub_right (antitone_tail F v hb.2) _
    _ ≤ _ := setIntegral_mono_set h (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a)) (.of_forall Ioc_subset_Ioi_self)

theorem ae_tendsto_tail (F : L.Sheaf ι) : ∀ᵐ v : L.Place, Tendsto (tail F v) atTop (𝓝 (sheafCorank F)) := by
  filter_upwards [ae_mul_tail_le F] with v h
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero' (.of_forall fun a => sub_nonneg.2 (corank_le_tail F v a)) ?_
    (tendsto_id.const_div_atTop (locLen F v)))
  filter_upwards [eventually_gt_atTop 0] with a ha using (le_div_iff₀' ha).2 (h a ha.le)

theorem ae_lt_quantile_iff (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ t > sheafCorank F, ∀ a ≥ 0, a < quantile F t v ↔ t < tail F v a := by
  filter_upwards [ae_tendsto_tail F] with v h t ht a ha using lt_quantile_iff (h.eventually_le_const ht).exists ha

theorem ae_antitoneOn_quantile (F : L.Sheaf ι) : ∀ᵐ v : L.Place, AntitoneOn (quantile F · v) (Ioi (sheafCorank F)) := by
  filter_upwards [ae_lt_quantile_iff F] with v h s hs t _ l
  exact quantile_le (by simp) ((not_lt.1 fun k => lt_irrefl _ ((h s hs _ (quantile_nonneg F s v)).2 k)).trans l)

@[fun_prop] theorem _root_.Measurable.quantile {α : Type*} [MeasurableSpace α] {v : α → L.Place} {t : α → ℝ} (ht : Measurable t)
    (hv : Measurable v) : Measurable fun x => quantile F (t x) (v x) := by
  refine measurable_of_Ioi fun a => ?_
  obtain ha | ha := lt_or_ge a 0
  · convert MeasurableSet.univ; exact eq_univ_of_forall fun x => ha.trans_le (quantile_nonneg ..)
  convert_to MeasurableSet ((⋃ n : ℕ, {x | tail F (v x) n ≤ t x}) ∩ {x | t x < tail F (v x) a})
  · ext x
    simp only [mem_preimage, mem_Ioi, mem_inter_iff, mem_iUnion, mem_ofPred_eq]
    refine ⟨fun h => ⟨?_, lt_tail_of_lt_quantile ha h⟩, fun ⟨⟨n, hn⟩, h⟩ => (lt_quantile_iff ⟨n, hn⟩ ha).2 h⟩
    obtain e | ⟨b, -, hb⟩ := {a | 0 ≤ a ∧ tail F (v x) a ≤ t x}.eq_empty_or_nonempty
    · rw [Places.quantile, e, Real.sInf_empty] at h; linarith
    · exact ⟨⌈b⌉₊, (antitone_tail F _ (Nat.le_ceil b)).trans hb⟩
  · exact (MeasurableSet.iUnion fun n => measurableSet_le (by fun_prop) ht).inter (measurableSet_lt ht (by fun_prop))

theorem measurable_quantile (F : L.Sheaf ι) (t) : Measurable (quantile F t) := by fun_prop

theorem ae_quantile_le (F : L.Sheaf ι) : ∀ᵐ v : L.Place, ∀ t > sheafCorank F, quantile F t v ≤ locLen F v / (t - sheafCorank F) := by
  filter_upwards [ae_mul_tail_le F] with v h t ht
  have p := sub_pos.2 ht
  refine le_of_forall_lt_imp_le_of_dense fun a ha => (le_div_iff₀ p).2 ?_
  obtain h0 | h0 := le_total a 0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 p.le).trans (by simp)
  · exact le_trans (by gcongr; exact (lt_tail_of_lt_quantile h0 ha).le) (h a h0)

theorem integrable_quantile (h : sheafCorank F < t) : Integrable (quantile F t) :=
  ((integrable_locLen F).div_const (t - sheafCorank F)).mono' (measurable_quantile F t).aestronglyMeasurable
    ((ae_quantile_le F).mono fun v k => by simpa [abs_of_nonneg] using k t h)

theorem integral_quantile_le (h : sheafCorank F < t) : ∫ v, quantile F t v ≤ (height F - hid F) / (t - sheafCorank F) := by
  rw [← integral_locLen, ← integral_div]
  exact integral_mono_ae (integrable_quantile h) ((integrable_locLen F).div_const _) ((ae_quantile_le F).mono fun v k => k t h)

end GaussianFoundations.Places

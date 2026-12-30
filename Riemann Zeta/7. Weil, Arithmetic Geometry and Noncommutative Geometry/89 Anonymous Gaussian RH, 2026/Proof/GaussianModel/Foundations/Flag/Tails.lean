import Mathlib

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {Ω : Type*} [MeasurableSpace Ω]

theorem tendsto_real {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] (μ : Measure Ω) [IsFiniteMeasure μ]
    {S : ι → Set Ω} {T : Set Ω} (hS : ∀ i, MeasurableSet (S i)) (h : ∀ x, ∀ᶠ i in l, x ∈ S i ↔ x ∈ T) :
    Tendsto (fun i => μ.real (S i)) l (𝓝 (μ.real T)) :=
  (ENNReal.tendsto_toReal (by finiteness)).comp (tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure l μ hS h)

theorem eventually_le_iff (t x : ℝ) : ∀ᶠ s in 𝓝[≤] t, s ≤ x ↔ t ≤ x := by
  obtain h | h := le_or_gt t x
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≤ t) using iff_of_true (hs.trans h) h
  · filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds h)] with s (hs : x < s) using iff_of_false hs.not_ge h.not_ge

section
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

theorem tail_atTop : Tendsto (fun t => μ.real (Ici t)) atTop (𝓝 0) := by
  simpa using tendsto_real (l := atTop) (T := ∅) μ (fun t : ℝ => measurableSet_Ici (a := t)) fun x =>
    (eventually_gt_atTop x).mono (by simp)

theorem tail_atBot : Tendsto (fun t => μ.real (Ici t)) atBot (𝓝 (μ.real univ)) :=
  tendsto_real μ (fun _ => measurableSet_Ici) fun x => (eventually_le_atBot x).mono (by simp)

theorem tail_left (t : ℝ) : Tendsto (fun t => μ.real (Ici t)) (𝓝[≤] t) (𝓝 (μ.real (Ici t))) :=
  tendsto_real μ (fun _ => measurableSet_Ici) (eventually_le_iff t)

theorem ext_tail (ν : Measure ℝ) [IsFiniteMeasure ν] (h : ∀ t, μ.real (Ici t) = ν.real (Ici t)) : μ = ν :=
  Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 (h t)

end

theorem exists_tail {F : ℝ → ℝ} {m : ℝ} (anti : Antitone F) (left : ∀ t, Tendsto F (𝓝[≤] t) (𝓝 (F t)))
    (top : Tendsto F atTop (𝓝 0)) (bot : Tendsto F atBot (𝓝 m)) :
    ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, μ.real (Ici t) = F t := by
  let G : StieltjesFunction ℝ := ⟨fun t => F (-t), fun a b h => anti (neg_le_neg h), fun t =>
    ContinuousWithinAt.comp (t := Iic (-t)) (left (-t)) continuous_neg.continuousWithinAt fun s h => neg_le_neg (α := ℝ) h⟩
  have h0 : Tendsto G atBot (𝓝 0) := top.comp tendsto_neg_atBot_atTop
  have := G.isFiniteMeasure h0 (bot.comp tendsto_neg_atTop_atBot)
  refine ⟨G.measure.map fun t => -t, inferInstance, fun t => ?_⟩
  rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, neg_preimage, neg_Ici, Measure.real, G.measure_Iic h0]
  simpa [G] using anti.le_of_tendsto top t

theorem exists_tail_le (μ : Measure ℝ) [IsFiniteMeasure μ] {F : ℝ → ℝ} (anti : Antitone F)
    (h : ∀ s t, s ≤ t → F s - F t ≤ μ.real (Ici s) - μ.real (Ici t)) (h0 : ∀ t, 0 ≤ F t) (h1 : ∀ t, F t ≤ μ.real (Ici t)) :
    ∃ ν ≤ μ, ∀ t, ν.real (Ici t) = F t := by
  have key {F : ℝ → ℝ} (anti : Antitone F) (h : ∀ s t, s ≤ t → F s - F t ≤ μ.real (Ici s) - μ.real (Ici t)) (h0 : ∀ t, 0 ≤ F t)
      (h1 : ∀ t, F t ≤ μ.real (Ici t)) : ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ∀ t, ν.real (Ici t) = F t := by
    refine exists_tail anti (fun t => ?_) (squeeze_zero h0 h1 (tail_atTop μ))
      (tendsto_atBot_ciSup anti ⟨μ.real univ, forall_mem_range.2 fun t => (h1 t).trans (measureReal_mono (subset_univ _))⟩)
    rw [← tendsto_sub_nhds_zero_iff]
    exact squeeze_zero' (eventually_nhdsWithin_of_forall fun s hs => sub_nonneg.2 (anti hs))
      (eventually_nhdsWithin_of_forall fun s hs => h s t hs) (tendsto_sub_nhds_zero_iff.2 (tail_left μ t))
  obtain ⟨ν, _, e⟩ := key anti h h0 h1
  obtain ⟨ρ, _, e'⟩ := key (F := fun t => μ.real (Ici t) - F t) (fun s t l => by linarith [h s t l])
    (fun s t l => by linarith [anti l]) (fun t => by linarith [h1 t]) (fun t => by linarith [h0 t])
  refine ⟨ν, ?_, e⟩
  rw [ext_tail μ (ν + ρ) fun t => by rw [measureReal_add_apply, e, e']; ring]
  exact Measure.le_add_right le_rfl

theorem le_of_tail (ν μ : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, s ≤ t → ν.real (Ici s) - ν.real (Ici t) ≤ μ.real (Ici s) - μ.real (Ici t)) : ν ≤ μ := by
  obtain ⟨ρ, l, e⟩ := exists_tail_le μ (F := fun t => ν.real (Ici t)) (fun s t l => measureReal_mono (Ici_subset_Ici.2 l)) h
    (by simp) fun s => by
      simpa using le_of_tendsto_of_tendsto ((tail_atTop ν).const_sub _) ((tail_atTop μ).const_sub _) ((eventually_ge_atTop s).mono (h s))
  have := isFiniteMeasure_of_le μ l
  rwa [← ext_tail ρ ν e]

theorem exists_var (P : Measure Ω) [IsFiniteMeasure P] {S : ℚ → Set Ω} (hS : ∀ q, MeasurableSet (S q))
    (anti : ∀ q r, q ≤ r → ∀ᵐ ω ∂P, ω ∈ S r → ω ∈ S q) (top : Tendsto (fun q => P.real (S q)) atTop (𝓝 0))
    (bot : Tendsto (fun q => P.real (S q)) atBot (𝓝 (P.real univ))) :
    ∃ Z : Ω → ℝ, Measurable Z ∧ ∀ᵐ ω ∂P, ∀ q : ℚ, (ω ∈ S q → q ≤ Z ω) ∧ (q < Z ω → ω ∈ S q) := by
  classical
  let Z (ω) : EReal := ⨆ q, if ω ∈ S q then ((q : ℝ) : EReal) else ⊥
  refine ⟨fun ω => (Z ω).toReal, (Measurable.iSup fun q => Measurable.ite (hS q) measurable_const measurable_const).ereal_toReal, ?_⟩
  have h1 : ∀ᵐ ω ∂P, ∃ q, ω ∉ S q := (measureReal_eq_zero_iff).1 <|
    le_antisymm (ge_of_tendsto' top fun q => measureReal_mono fun ω h => by_contra fun n => h ⟨q, n⟩) (by simp)
  have h2 : ∀ᵐ ω ∂P, ∃ q, ω ∈ S q := (measureReal_eq_zero_iff).1 <| by
    refine le_antisymm ((ge_of_tendsto' (bot.const_sub (P.real univ)) fun q => ?_).trans (by simp)) (by simp)
    rw [← measureReal_compl (hS q)]; exact measureReal_mono fun ω h n => h ⟨q, n⟩
  have h3 : ∀ᵐ ω ∂P, ∀ q r, q ≤ r → ω ∈ S r → ω ∈ S q :=
    ae_all_iff.2 fun q => ae_all_iff.2 fun r => ae_all_iff.2 (anti q r)
  filter_upwards [h1, h2, h3] with ω ⟨a, ha⟩ ⟨b, hb⟩ h q
  have lo q (hq : ω ∈ S q) : ((q : ℝ) : EReal) ≤ Z ω := le_iSup_of_le q (by simp [hq])
  have hi q (hq : ω ∉ S q) : Z ω ≤ ((q : ℝ) : EReal) := iSup_le fun r => by
    split_ifs with hr
    · exact_mod_cast le_of_not_ge fun l => hq (h q r l hr)
    · simp
  have e := EReal.coe_toReal (ne_top_of_le_ne_top (by simp) (hi a ha)) (ne_bot_of_le_ne_bot (by simp) (lo b hb))
  rw [← e] at lo hi
  exact ⟨fun hq => EReal.coe_le_coe_iff.1 (lo q hq), fun l => by_contra fun hq => l.not_ge (EReal.coe_le_coe_iff.1 (hi q hq))⟩

theorem exists_plane (μ : Measure ℝ) [IsFiniteMeasure μ] {ν : ℝ → Measure ℝ} (le : ∀ t, ν t ≤ μ) (anti : Antitone ν)
    (top : Tendsto (fun t => (ν t).real univ) atTop (𝓝 0)) (bot : Tendsto (fun t => (ν t).real univ) atBot (𝓝 (μ.real univ)))
    (left : ∀ s t, Tendsto (fun t => (ν t).real (Ici s)) (𝓝[≤] t) (𝓝 ((ν t).real (Ici s)))) :
    ∃ J : Measure (ℝ × ℝ), J.map Prod.fst = μ ∧ ∀ s t, J.real (Ici s ×ˢ Ici t) = (ν t).real (Ici s) := by
  have fin t := isFiniteMeasure_of_le μ (le t)
  let U := volume.restrict (Ioc (0 : ℝ) 1)
  have : IsProbabilityMeasure U := ⟨by simp [U]⟩
  let P := μ.prod U
  let S (q : ℚ) : Set (ℝ × ℝ) := {p | ENNReal.ofReal p.2 ≤ (ν q).rnDeriv μ p.1}
  have hS q : MeasurableSet (S q) := measurableSet_le (by fun_prop) (by fun_prop)
  have key q {A} (hA : MeasurableSet A) : P.real (S q ∩ A ×ˢ univ) = (ν q).real A := by
    unfold Measure.real; congr 1
    rw [← Measure.restrict_apply (hS q), ← Measure.prod_restrict, Measure.prod_apply (hS q), Measure.restrict_univ,
      ← Measure.setLIntegral_rnDeriv' (le q).absolutelyContinuous hA]
    refine lintegral_congr_ae (ae_restrict_of_ae ((Measure.rnDeriv_le_one_of_le (le q)).mono fun x (h : _ ≤ (1 : ENNReal)) => ?_))
    have n := ne_top_of_le_ne_top ENNReal.one_ne_top h
    have e : Prod.mk x ⁻¹' S q = Iic ((ν q).rnDeriv μ x).toReal := by ext; exact ENNReal.ofReal_le_iff_le_toReal n
    dsimp only
    rw [e, Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioc_of_le (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top h)]
    simp [n]
  have tot q : P.real (S q) = (ν q).real univ := by simpa using key q .univ
  have hP : P.real univ = μ.real univ := by rw [← univ_prod_univ, measureReal_prod_prod]; simp
  obtain ⟨Z, mZ, hZ⟩ := exists_var P hS (fun q r l => by
      have : (ν r).rnDeriv μ ≤ᵐ[μ] (ν q).rnDeriv μ := ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop) fun A _ _ => by
        simp only [Measure.setLIntegral_rnDeriv (le _).absolutelyContinuous]; exact anti (by exact_mod_cast l) A
      exact (Measure.quasiMeasurePreserving_fst.ae this).mono fun p h h' => le_trans h' h)
    (by simp only [tot]; exact top.comp (tendsto_ratCast_atTop_iff.2 tendsto_id))
    (by simp only [tot, hP]; exact bot.comp (tendsto_ratCast_atBot_iff.2 tendsto_id))
  have m : Measurable fun p : ℝ × ℝ => (p.1, Z p) := by fun_prop
  refine ⟨P.map fun p => (p.1, Z p), ?_, fun s t => ?_⟩
  · rw [Measure.map_map measurable_fst m]; exact Measure.fst_prod
  rw [map_measureReal_apply m (by measurability)]
  have sub : 𝓝[<] t ≤ 𝓝[≤] t := nhdsWithin_mono _ Iio_subset_Iic_self
  apply le_antisymm
  · refine ge_of_tendsto ((left s t).mono_left sub) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hu)
    refine le_trans ?_ (ENNReal.toReal_mono (by finiteness) (anti h1.le (Ici s)))
    rw [← Measure.real, ← key q measurableSet_Ici]
    exact ENNReal.toReal_mono (by finiteness) (measure_mono_ae (hZ.mono fun p h hp => ⟨(h q).2 (h2.trans_le hp.2), hp.1, trivial⟩))
  · have := tendsto_real (l := 𝓝[≤] t) P (S := fun t => (fun p => (p.1, Z p)) ⁻¹' Ici s ×ˢ Ici t)
      (T := (fun p => (p.1, Z p)) ⁻¹' Ici s ×ˢ Ici t) (fun _ => m (by measurability))
      fun p => (eventually_le_iff t (Z p)).mono fun _ h => and_congr .rfl h
    refine ge_of_tendsto (this.mono_left sub) (eventually_nhdsWithin_of_forall fun u hu => ?_)
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mem_Iio.1 hu)
    refine (ENNReal.toReal_mono (by finiteness) (anti h2.le (Ici s))).trans ?_
    rw [← Measure.real, ← key q measurableSet_Ici]
    exact ENNReal.toReal_mono (by finiteness) (measure_mono_ae (hZ.mono fun p h hp => ⟨hp.2.1, h1.le.trans ((h q).1 hp.1)⟩))

theorem quadrant_atBot (J : Measure (ℝ × ℝ)) [IsFiniteMeasure J] (t : ℝ) :
    Tendsto (fun s => J.real (Ici s ×ˢ Ici t)) atBot (𝓝 ((J.map Prod.snd).real (Ici t))) := by
  rw [map_measureReal_apply measurable_snd measurableSet_Ici]
  exact tendsto_real J (fun _ => by measurability) fun x => (eventually_le_atBot x.1).mono fun _ h => and_iff_right h

theorem ext_quadrant (J K : Measure (ℝ × ℝ)) [IsFiniteMeasure J] [IsFiniteMeasure K]
    (h : ∀ s t, J.real (Ici s ×ˢ Ici t) = K.real (Ici s ×ˢ Ici t)) : J = K := by
  have e := (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)).symm
  have c : IsCountablySpanning (range (Ici : ℝ → _)) :=
    ⟨fun n => Ici (-n), fun _ => mem_range_self _, iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (-x)).imp fun _ => neg_le.1⟩
  refine ext_of_generate_finite _ (generateFrom_eq_prod e e c c).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩; exact (measureReal_eq_measureReal_iff).1 (h s t)
  · have := ext_tail (J.map Prod.snd) (K.map Prod.snd) fun t =>
      tendsto_nhds_unique (quadrant_atBot J t) (by simpa only [h] using quadrant_atBot K t)
    simpa [Measure.map_apply measurable_snd] using congrArg (· univ) this

end GaussianFoundations.Flag

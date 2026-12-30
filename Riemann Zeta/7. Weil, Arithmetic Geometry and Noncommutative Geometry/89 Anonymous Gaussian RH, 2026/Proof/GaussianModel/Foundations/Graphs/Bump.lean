-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.Profile

noncomputable section
namespace GaussianFoundations
open Filter Topology MeasureTheory Set Function Metric

/-- Structure for bump with fields including `s`, `γ`, `t₁`, `C₀`. See `Agreement.q_le`. -/
structure Agreement (Z : Flow) where
  /-- Field of `Agreement` used by `Agreement.s_one`, `Agreement.s_q_le`. -/
  s : Z → ℝ → ℝ
  /-- Field of `Agreement` used by `Agreement.s_one`, `Agreement.q_one_pos`. -/
  γ : ℝ
  /-- Field of `Agreement` used by `Agreement.s_q_le`, `Agreement.q_anti`. -/
  t₁ : ℝ
  /-- Field of `Agreement` used by `Agreement.integral_bump_le`, `Curve.exists_bump`. -/
  C₀ : ℝ
  t₁_pos : 0 < t₁
  t₁_lt : t₁ < γ
  γ_le_one : γ ≤ 1
  C₀_pos : 0 < C₀
  s_nonneg (σ h) : 0 ≤ s σ h
  s_le (σ h) : s σ h ≤ γ
  antitone_s (σ) : Antitone (s σ)
  exists_lt_s {σ t h} : t < s σ h → ∃ h' > h, t < s σ h'
  s_eq_iff {σ} : s σ 0 = γ ↔ σ = 1
  dist_le_one {σ} : t₁ < s σ 0 → dist σ 1 ≤ 1
  s_near : ∀ ε > 0, ∃ δ > 0, ∀ σ σ', dist σ σ' < δ → ∀ h, s σ h ≤ s σ' h + ε
  lintegral_le : ∫⁻ σ, ∫⁻ h in Ioi 0, .ofReal (s σ h - t₁) ≤ .ofReal C₀

namespace Agreement
variable {Z : Flow} (S : Agreement Z) {t t' a : ℝ} {σ : Z}

/-- `sInf {h | 0 ≤ h ∧ S.s σ h ≤ t}`, as used in `Agreement.q_le`, `Agreement.s_q_le`. -/
def q (t : ℝ) (σ : Z) : ℝ := sInf {h | 0 ≤ h ∧ S.s σ h ≤ t}

/-- `∫ h in Ioi 0, max (S.s σ h - t) 0`, as used in `Agreement.bump_nonneg`, `Agreement.ofReal_bump`. -/
def bump (t : ℝ) (σ : Z) : ℝ := ∫ h in Ioi 0, max (S.s σ h - t) 0

@[fun_prop] theorem continuous_s (h : ℝ) : Continuous fun σ => S.s σ h := Metric.continuous_iff.2 fun σ ε hε =>
  let ⟨δ, hδ, e⟩ := S.s_near _ (half_pos hε)
  ⟨δ, hδ, fun σ' d => abs_lt.2 ⟨by linarith [e σ σ' (dist_comm σ σ' ▸ d) h], by linarith [e σ' σ d h]⟩⟩

@[fun_prop] theorem measurable_s {α : Type*} [MeasurableSpace α] {σ : α → Z} {h : α → ℝ} (m : Measurable σ) (m' : Measurable h) :
    Measurable fun x => S.s (σ x) (h x) := by
  refine measurable_of_Ioi fun t => ?_
  convert MeasurableSet.iUnion fun r : ℚ => (m' (measurableSet_Iio (a := (r : ℝ)))).inter ((S.continuous_s r).measurable.comp m (measurableSet_Ioi (a := t)))
  ext x; simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff, mem_Iio, comp]
  refine ⟨fun l => ?_, fun ⟨r, l, k⟩ => k.trans_le (S.antitone_s _ l.le)⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  obtain ⟨r, h1, h2⟩ := exists_rat_btwn hb
  exact ⟨r, h1, l.trans_le (S.antitone_s _ h2.le)⟩

@[simp] theorem s_one : S.s 1 0 = S.γ := S.s_eq_iff.2 rfl

theorem exists_bound (ht : S.t₁ < t) : ∃ H > 0, ∀ σ, S.s σ H ≤ t := by
  have hε := half_pos (sub_pos.2 ht)
  obtain ⟨δ, hδ, e⟩ := S.s_near _ hε
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt (a := .ofReal ((t - S.t₁) / 2) * volume (ball (1 : Z) δ)) (b := .ofReal S.C₀)
    (mul_ne_zero (ENNReal.ofReal_pos.2 hε).ne' (measure_ball_pos _ _ hδ).ne') (by simp)
  refine ⟨n, Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at hn)), fun σ => not_lt.1 fun l => hn.not_ge (le_trans ?_ S.lintegral_le)⟩
  calc _ = ∫⁻ _ in ball σ δ, ∫⁻ _ in Ioc (0 : ℝ) n, .ofReal ((t - S.t₁) / 2) := by
        rw [← measure_preimage_mul_right volume σ⁻¹]; simp; ring
    _ ≤ _ := le_trans (setLIntegral_mono' measurableSet_ball fun σ' d => le_trans (setLIntegral_mono' measurableSet_Ioc fun h m =>
        ENNReal.ofReal_le_ofReal (by linarith [e σ σ' (mem_ball'.1 d) h, S.antitone_s σ m.2])) (lintegral_mono_set Ioc_subset_Ioi_self))
        (setLIntegral_le_lintegral _ _)

@[simp] theorem q_nonneg (t σ) : 0 ≤ S.q t σ := Real.sInf_nonneg fun _ h => h.1
theorem q_le (ha : 0 ≤ a) (h : S.s σ a ≤ t) : S.q t σ ≤ a := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ha, h⟩

theorem lt_q_iff (ht : S.t₁ < t) (ha : 0 ≤ a) : a < S.q t σ ↔ t < S.s σ a := by
  refine ⟨fun l => not_le.1 fun h => (S.q_le ha h).not_gt l, fun l => ?_⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  obtain ⟨H, hH, e⟩ := S.exists_bound ht
  exact hb.trans_le (le_csInf ⟨H, hH.le, e σ⟩ fun c h => ((S.antitone_s σ).reflect_lt (h.2.trans_lt l)).le)

theorem q_le_iff (ht : S.t₁ < t) (ha : 0 ≤ a) : S.q t σ ≤ a ↔ S.s σ a ≤ t := le_iff_le_iff_lt_iff_lt.2 (S.lt_q_iff ht ha)
theorem s_q_le (ht : S.t₁ < t) (σ) : S.s σ (S.q t σ) ≤ t := (S.q_le_iff ht (by simp)).1 le_rfl
theorem q_pos_iff (ht : S.t₁ < t) : 0 < S.q t σ ↔ t < S.s σ 0 := S.lt_q_iff ht le_rfl
theorem q_one_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < S.q t 1 := (S.q_pos_iff ht).2 (by simpa)
theorem q_eq_zero (l : S.s σ 0 ≤ t) : S.q t σ = 0 := (S.q_le le_rfl l).antisymm (by simp)
theorem q_anti (ht : S.t₁ < t) (l : t ≤ t') (σ) : S.q t' σ ≤ S.q t σ := S.q_le (by simp) ((S.s_q_le ht σ).trans l)
theorem antitoneOn_q (σ) : AntitoneOn (S.q · σ) (Ioi S.t₁) := fun _ h _ _ l => S.q_anti h l σ

theorem exists_q_le (ht : S.t₁ < t) : ∃ H > 0, ∀ t' ≥ t, ∀ σ, S.q t' σ ≤ H :=
  let ⟨H, h, e⟩ := S.exists_bound ht; ⟨H, h, fun _ l σ => S.q_le h.le ((e σ).trans l)⟩

theorem lowerSemicontinuous_q (ht : S.t₁ < t) : LowerSemicontinuous (S.q t) := fun σ a l => by
  obtain ha | ha := lt_or_ge a 0
  · exact .of_forall fun _ => ha.trans_le (by simp)
  · exact (((S.continuous_s a).tendsto σ).eventually_const_lt ((S.lt_q_iff ht ha).1 l)).mono fun _ => (S.lt_q_iff ht ha).2

theorem measurable_q (ht : S.t₁ < t) : Measurable (S.q t) := (S.lowerSemicontinuous_q ht).measurable

theorem support_q (ht : S.t₁ < t) : support (S.q t) = {σ | t < S.s σ 0} :=
  ext fun σ => (S.q_nonneg t σ).lt_iff_ne'.symm.trans (S.q_pos_iff ht)

theorem hasCompactSupport_q (ht : S.t₁ < t) : HasCompactSupport (S.q t) :=
  .of_support_subset_isCompact (isCompact_closedBall 1 1) (S.support_q ht ▸ fun _ h => S.dist_le_one (ht.trans h))

theorem isProfile_q (ht : S.t₁ < t) : IsProfile (S.q t) := by
  obtain ⟨H, -, e⟩ := S.exists_q_le ht
  refine ⟨by simp, (integrableOn_iff_integrable_of_support_subset (subset_tsupport _)).1 ?_, S.hasCompactSupport_q ht⟩
  exact Measure.integrableOn_of_bounded (M := H) (S.hasCompactSupport_q ht).measure_ne_top (S.measurable_q ht).aestronglyMeasurable
    (.of_forall fun σ => by simpa [abs_of_nonneg] using e t le_rfl σ)

theorem q_near (ht : S.t₁ < t) (l : t < t') : ∃ δ > 0, ∀ σ σ', dist σ σ' < δ → S.q t' σ ≤ S.q t σ' :=
  let ⟨δ, hδ, e⟩ := S.s_near _ (sub_pos.2 l)
  ⟨δ, hδ, fun σ σ' d => S.q_le (by simp) (by linarith [e σ σ' d (S.q t σ'), S.s_q_le ht σ'])⟩

theorem continuousAt_q (ht : S.t₁ < t) (c : ContinuousAt (S.q · σ) t) : ContinuousAt (S.q t) σ := by
  refine tendsto_order.2 ⟨S.lowerSemicontinuous_q ht σ, fun a l => ?_⟩
  obtain ⟨t', h, h1, h2⟩ := ((c.tendsto.eventually_lt_const l).and (lt_mem_nhds ht)).exists_lt
  obtain ⟨δ, hδ, e⟩ := S.q_near h2 h
  exact Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun σ' d => (e σ' σ d).trans_lt h1⟩

theorem countable_not_continuousAt (σ : Z) : {t | S.t₁ < t ∧ ¬ContinuousAt (S.q t) σ}.Countable :=
  (S.antitoneOn_q σ).countable_not_continuousWithinAt.mono fun t h => by
    exact ⟨h.1, fun c => h.2 (S.continuousAt_q h.1 (c.continuousAt (Ioi_mem_nhds h.1)))⟩

theorem exists_level {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ t, S.t₁ < t ∧ t < S.γ ∧ ∀ σ, t ≤ S.s σ 0 → σ ∈ V := by
  have : ∀ᶠ t in 𝓝 S.γ, ∀ σ ∈ closedBall 1 1 \ interior V, S.s σ 0 < t :=
    ((isCompact_closedBall _ _).diff isOpen_interior).eventually_forall_of_forall_eventually fun σ h =>
      (isOpen_lt ((S.continuous_s 0).comp continuous_snd) continuous_fst).mem_nhds
        ((S.s_le σ 0).lt_of_ne fun e => h.2 (S.s_eq_iff.1 e ▸ mem_interior_iff_mem_nhds.2 hV))
  obtain ⟨t, l, h, ht⟩ := (this.and (lt_mem_nhds S.t₁_lt)).exists_lt
  exact ⟨t, ht, l, fun σ k => interior_subset (by_contra fun n => (h σ ⟨S.dist_le_one (ht.trans_le k), n⟩).not_ge k)⟩

@[simp] theorem bump_nonneg (t σ) : 0 ≤ S.bump t σ := integral_nonneg fun _ => le_max_right ..

theorem bump_eq_of_le {H : ℝ} (h : S.s σ H ≤ t) : S.bump t σ = ∫ h in Ioc 0 H, max (S.s σ h - t) 0 :=
  setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun _ m =>
    max_eq_right (sub_nonpos.2 ((S.antitone_s σ (not_le.1 fun l => m.2 ⟨m.1, l⟩).le).trans h))

theorem integrableOn_bump (ht : S.t₁ < t) (σ) : IntegrableOn (fun h => max (S.s σ h - t) 0) (Ioi 0) := by
  obtain ⟨H, -, e⟩ := S.exists_bound ht
  have : Antitone fun h => max (S.s σ h - t) 0 := fun a b l => by have := S.antitone_s σ l; dsimp only; gcongr
  exact (this.intervalIntegrable (a := 0) (b := H)).1.of_forall_sdiff_eq_zero measurableSet_Ioi fun a m =>
    max_eq_right (sub_nonpos.2 ((S.antitone_s σ (not_le.1 fun l => m.2 ⟨m.1, l⟩).le).trans (e σ)))

theorem ofReal_bump (ht : S.t₁ < t) (σ) : .ofReal (S.bump t σ) = ∫⁻ h in Ioi 0, .ofReal (S.s σ h - t) := by
  simp [bump, ofReal_integral_eq_lintegral_ofReal (S.integrableOn_bump ht σ) (.of_forall fun _ => le_max_right ..)]

theorem continuous_bump (ht : S.t₁ < t) : Continuous (S.bump t) := by
  obtain ⟨H, -, e⟩ := S.exists_bound ht
  rw [show S.bump t = _ from funext fun σ => S.bump_eq_of_le (e σ)]
  refine continuous_of_dominated (bound := fun _ => max (S.γ - t) 0) (fun σ => Measurable.aestronglyMeasurable (by fun_prop))
    (fun σ => .of_forall fun h => ?_) (integrable_const _) (.of_forall fun h => by fun_prop)
  rw [Real.norm_of_nonneg (le_max_right ..)]; have := S.s_le σ h; gcongr

theorem bump_eq_integral_q (ht : S.t₁ < t) (σ) : S.bump t σ = ∫ t' in Ioc t S.γ, S.q t' σ := by
  rw [← setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self fun _ m =>
    S.q_eq_zero ((S.s_le σ 0).trans (not_le.1 fun l => m.2 ⟨m.1, l⟩).le),
    ← (measurePreserving_add_right volume t).setIntegral_preimage_emb (measurableEmbedding_addRight t), preimage_add_const_Ioi, sub_self,
    bump, (S.integrableOn_bump ht σ).integral_eq_integral_meas_lt (.of_forall fun _ => le_max_right ..)]
  refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) => ?_
  rw [measureReal_restrict_apply' measurableSet_Ioi]
  trans volume.real (Ioo 0 (S.q (x + t) σ))
  · congr 1; ext a; rw [mem_inter_iff, and_comm]
    exact and_congr_right fun ha => by simp [S.lt_q_iff (show S.t₁ < x + t by linarith) (le_of_lt ha), hx.not_gt, lt_sub_iff_add_lt]
  · simp

theorem bump_pos_iff (ht : S.t₁ < t) : 0 < S.bump t σ ↔ t < S.s σ 0 := by
  refine ⟨fun l => not_le.1 fun h => by simp [S.bump_eq_of_le h] at l, fun l => ?_⟩
  obtain ⟨b, hb, l⟩ := S.exists_lt_s l
  refine (setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ => le_max_right ..) (S.integrableOn_bump ht σ)).2 ?_
  refine lt_of_lt_of_le (b := volume (Ioc 0 b)) (by simpa) (measure_mono fun a m => ⟨?_, m.1⟩)
  simpa using l.trans_le (S.antitone_s σ m.2)

theorem bump_one_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < S.bump t 1 := (S.bump_pos_iff ht).2 (by simpa)

theorem support_bump (ht : S.t₁ < t) : support (S.bump t) = {σ | t < S.s σ 0} :=
  ext fun σ => (S.bump_nonneg t σ).lt_iff_ne'.symm.trans (S.bump_pos_iff ht)

theorem tsupport_bump (ht : S.t₁ < t) : tsupport (S.bump t) = tsupport (S.q t) := by simp only [tsupport, S.support_bump ht, S.support_q ht]

theorem tsupport_q_subset (ht : S.t₁ < t) : tsupport (S.q t) ⊆ {σ | t ≤ S.s σ 0} := by
  rw [tsupport, S.support_q ht]; exact closure_lt_subset_le continuous_const (S.continuous_s 0)

theorem isProfile_bump (ht : S.t₁ < t) : IsProfile (S.bump t) :=
  .of_continuous (S.continuous_bump ht) (by rw [HasCompactSupport, S.tsupport_bump ht]; exact S.hasCompactSupport_q ht) (by simp)

theorem integral_bump_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < ∫ σ, S.bump t σ :=
  (S.continuous_bump ht).integral_pos_of_hasCompactSupport_nonneg_nonzero (S.isProfile_bump ht).compact (S.bump_nonneg t) (S.bump_one_pos ht l).ne'

theorem integral_q_pos (ht : S.t₁ < t) (l : t < S.γ) : 0 < ∫ σ, S.q t σ := by
  rw [integral_pos_iff_support_of_nonneg (S.q_nonneg t) (S.isProfile_q ht).integrable, S.support_q ht]
  exact (isOpen_lt continuous_const (S.continuous_s 0)).measure_pos _ ⟨1, by simpa⟩

theorem integral_bump_le (ht : S.t₁ < t) : ∫ σ, S.bump t σ ≤ S.C₀ := by
  rw [← ENNReal.ofReal_le_ofReal_iff S.C₀_pos.le, ofReal_integral_eq_lintegral_ofReal (S.isProfile_bump ht).integrable (.of_forall (S.bump_nonneg t))]
  simp only [S.ofReal_bump ht]
  exact le_trans (by gcongr) S.lintegral_le

theorem exists_bump {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ t, S.t₁ < t ∧ t < S.γ ∧ tsupport (S.bump t) ⊆ V :=
  let ⟨t, ht, l, h⟩ := S.exists_level hV; ⟨t, ht, l, S.tsupport_bump ht ▸ (S.tsupport_q_subset ht).trans h⟩

end Agreement
end GaussianFoundations

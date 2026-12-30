-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.HarderNarasimhanLattice
open MeasureTheory Filter Topology Set

theorem le_of_increments {f m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (h : ∀ t s, a ≤ t → t ≤ s → s ≤ b → f s - f t ≤ (s - t) * (m s - m t)) : f b ≤ f a := by
  have H (n : ℕ) : ∀ t s, a ≤ t → t ≤ s → s ≤ b → f s - f t ≤ (s - t) * (m s - m t) * (1 / 2) ^ n := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      intro t s _ _ _
      have h1 := ih t ((t + s) / 2) ‹_› (by linarith) (by linarith)
      have h2 := ih ((t + s) / 2) s (by linarith) (by linarith) ‹_›
      rw [pow_succ]; linarith
  have := ge_of_tendsto' ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).const_mul _)
    fun n => H n a b le_rfl hab le_rfl
  linarith

/-- `∀ w v, f w + (v - w) * ρ w ≤ f v`, as used in `HarderNarasimhanLattice.HasSubgradient.le`, `HarderNarasimhanLattice.HasSubgradient.sub_eq`. -/
def HasSubgradient (f ρ : ℝ → ℝ) : Prop := ∀ w v, f w + (v - w) * ρ w ≤ f v

namespace HasSubgradient
variable {f g ρ σ : ℝ → ℝ}

theorem le_of_lt (h : HasSubgradient f ρ) (h' : HasSubgradient f σ) {w v : ℝ} (l : w < v) : ρ w ≤ σ v :=
  le_of_mul_le_mul_left (by linarith [h w v, h' v w]) (sub_pos.2 l)

theorem monotone (h : HasSubgradient f ρ) : Monotone ρ := monotone_iff_forall_lt.2 fun _ _ => h.le_of_lt h

theorem sub_eq (h : HasSubgradient f ρ) (h' : HasSubgradient g ρ) (w v : ℝ) : f w - g w = f v - g v := by
  have H {f g} (h : HasSubgradient f ρ) (h' : HasSubgradient g ρ) {w v} (l : w ≤ v) : f v - g v ≤ f w - g w :=
    le_of_increments (f := fun w => f w - g w) (m := ρ) l fun t s _ _ _ => by linarith [h s t, h' t s]
  obtain l | l := le_total w v <;> linarith [H h h' l, H h' h l]

theorem le (h : HasSubgradient f ρ) (h' : HasSubgradient f σ) {w : ℝ} (c : Tendsto σ (𝓝[>] w) (𝓝 (σ w))) : ρ w ≤ σ w :=
  ge_of_tendsto c (eventually_nhdsWithin_of_forall fun _ => h.le_of_lt h')

theorem integral (h : HasSubgradient f ρ) (w v : ℝ) : ∫ u in w..v, ρ u = f v - f w := by
  have m := h.monotone
  have : HasSubgradient (fun v => ∫ u in w..v, ρ u) ρ := fun a b => by
    beta_reduce
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := a) (c := b) m.intervalIntegrable m.intervalIntegrable, add_le_add_iff_left]
    obtain l | l := le_total a b
    · simpa using intervalIntegral.integral_mono_on (μ := volume) l (intervalIntegrable_const (c := ρ a)) m.intervalIntegrable fun _ h => m h.1
    · have := intervalIntegral.integral_mono_on (μ := volume) l m.intervalIntegrable (intervalIntegrable_const (c := ρ a)) fun _ h => m h.2
      rw [intervalIntegral.integral_const, smul_eq_mul] at this
      rw [intervalIntegral.integral_symm]; linarith
  have := h.sub_eq this w v
  rw [intervalIntegral.integral_same] at this; linarith

end HasSubgradient

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem integrable_posPart_add (h : Integrable (fun x => x) μ) (w : ℝ) : Integrable (fun x => max (x + w) 0) μ :=
  (h.add (integrable_const w)).pos_part

theorem exists_subgradient_integral {F : ℝ → ℝ} (h : ∀ w, Integrable (fun x => max (x + w) 0 - F x) μ) :
    HasSubgradient (fun w => ∫ x, max (x + w) 0 - F x ∂μ) fun w => μ.real (Ici (-w)) := fun w v => by
  have i := (integrable_const (μ := μ) (v - w)).indicator (measurableSet_Ici (a := -w))
  beta_reduce
  rw [mul_comm, ← smul_eq_mul, ← integral_indicator_const _ measurableSet_Ici, ← integral_add (h w) i]
  refine integral_mono ((h w).add i) (h v) fun x => ?_
  simp only [indicator_apply, mem_Ici]; grind

theorem hasSubgradient_integral_posPart_add (h : Integrable (fun x => x) μ) : HasSubgradient (fun w => ∫ x, max (x + w) 0 ∂μ) fun w => μ.real (Ici (-w)) := by
  simpa using exists_subgradient_integral (F := fun _ => 0) (by simpa using integrable_posPart_add h)

theorem tendsto_integral_posPart_add (h : Integrable (fun x => x) μ) : Tendsto (fun w => ∫ x, max (x + w) 0 ∂μ) atBot (𝓝 0) := by
  simpa using tendsto_integral_filter_of_dominated_convergence (l := atBot) (F := fun w x => max (x + w) 0) (f := fun _ => 0) _
    (.of_forall fun w => (integrable_posPart_add h w).1)
    ((eventually_le_atBot 0).mono fun w hw => .of_forall fun x => by simp only [Real.norm_eq_abs]; grind) h.abs
    (.of_forall fun x => tendsto_const_nhds.congr' ((eventually_le_atBot (-x)).mono fun w hw => by grind))

omit [IsFiniteMeasure μ] in
theorem tendsto_setIntegral {β : Type*} {l : Filter β} [l.IsCountablyGenerated] {g : ℝ → ℝ} (h : Integrable g μ) {s : β → Set ℝ} {t : Set ℝ}
    (hs : ∀ n, MeasurableSet (s n)) (ht : MeasurableSet t) (e : ∀ x, ∀ᶠ n in l, x ∈ s n ↔ x ∈ t) :
    Tendsto (fun n => ∫ x in s n, g x ∂μ) l (𝓝 (∫ x in t, g x ∂μ)) := by
  simp only [← integral_indicator (hs _), ← integral_indicator ht]
  exact tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun n => (h.indicator (hs n)).1)
    (.of_forall fun n => .of_forall fun x => norm_indicator_le_norm_self ..) h.norm
    (.of_forall fun x => tendsto_const_nhds.congr' ((e x).mono fun n h => by classical simp [indicator_apply, h]))

theorem tendsto_real_Ici (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ) :
    Tendsto (fun w => μ.real (Ici (-w))) (𝓝[>] w) (𝓝 (μ.real (Ici (-w)))) := by
  suffices h : _ by
    simpa using tendsto_setIntegral (l := 𝓝[>] w) (integrable_const (μ := μ) 1) (fun w => measurableSet_Ici (a := -w)) (measurableSet_Ici (a := -w)) h
  intro x
  obtain l | l := le_or_gt (-w) x
  · exact eventually_nhdsWithin_of_forall fun v hv => by grind
  · exact ((eventually_lt_nhds (lt_neg.1 l)).filter_mono nhdsWithin_le_nhds).mono fun v hv => by grind

theorem measure_ext_of_integral_posPart_add (hμ : Integrable (fun x => x) μ) (hν : Integrable (fun x => x) ν)
    (h : ∀ w, ∫ x, max (x + w) 0 ∂μ = ∫ x, max (x + w) 0 ∂ν) : μ = ν := by
  have a := hasSubgradient_integral_posPart_add hμ
  have b := hasSubgradient_integral_posPart_add hν
  simp only [h] at a
  refine Measure.ext_of_Ici _ _ fun t => (measureReal_eq_measureReal_iff).1 ?_
  simpa using (a.le b (tendsto_real_Ici ν (-t))).antisymm (b.le a (tendsto_real_Ici μ (-t)))

theorem HasSubgradient.integrable_and_eq_integral_posPart_add {f : ℝ → ℝ} {c : ℝ} (h : HasSubgradient f fun w => μ.real (Ici (-w))) (t : Tendsto f atBot (𝓝 0))
    (h0 : ∀ w, 0 ≤ f w) (h1 : ∀ w, c + w * μ.real univ ≤ f w) : Integrable (fun x => x) μ ∧ ∀ w, f w = ∫ x, max (x + w) 0 ∂μ := by
  have i (w : ℝ) : Integrable (fun x => max (x + w) 0 - max x 0) μ :=
    .of_bound (by fun_prop) |w| (.of_forall fun x => by simp only [Real.norm_eq_abs]; grind)
  have e w : ∫ x, max (x + w) 0 - max x 0 ∂μ = f w - f 0 := by
    have := h.sub_eq (exists_subgradient_integral i) w 0
    simp only [add_zero, sub_self, integral_zero] at this; linarith
  have I : Integrable (fun x => x) μ := by
    have k (n : ℕ) (x : ℝ) : min |x| n = n - ((max (x + n) 0 - max x 0) + (max (x + -n) 0 - max x 0)) := by
      have := n.cast_nonneg (α := ℝ); grind
    have j (n : ℕ) : Integrable (fun x => min |x| (n : ℝ)) μ := by simp only [k]; exact (integrable_const _).sub ((i _).add (i _))
    refine ⟨by fun_prop, (hasFiniteIntegral_iff_norm _).2 (lt_of_le_of_lt (b := .ofReal (2 * f 0 - c)) ?_ ENNReal.ofReal_lt_top)⟩
    refine le_of_tendsto' (lintegral_tendsto_of_tendsto_of_monotone (f := fun n x => .ofReal (min |x| n)) (fun n => by fun_prop)
      (.of_forall fun x m n l => by beta_reduce; gcongr) (.of_forall fun x => tendsto_const_nhds.congr' ?_)) fun n => ?_
    · exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop |x|).mono fun n h => by simp only [Real.norm_eq_abs, min_eq_left h]
    rw [← ofReal_integral_eq_lintegral_ofReal (j n) (.of_forall fun x => by simp)]
    apply ENNReal.ofReal_le_ofReal; simp only [k]
    rw [integral_sub (integrable_const _) (by exact (i _).add (i _)), integral_add (i _) (i _), e, e, integral_const, smul_eq_mul]
    linarith [h0 (-n), h1 n]
  refine ⟨I, fun w => sub_eq_zero.1 ?_⟩
  have := t.sub (tendsto_integral_posPart_add I)
  simpa only [funext fun v => h.sub_eq (hasSubgradient_integral_posPart_add I) v w, tendsto_const_nhds_iff, sub_zero] using this

theorem sub_le_setIntegral {φ g : ℝ → ℝ} {K : ℝ} (i : Integrable g μ) (hK : 0 ≤ K) (lip : ∀ s t, |g s - g t| ≤ K * |s - t|)
    (h : ∀ t s, t ≤ s → ∃ u ∈ Icc t s, φ s - φ t ≤ g u * μ.real (Ico t s)) {a b : ℝ} (l : a ≤ b) : φ b - φ a ≤ ∫ x in Ico a b, g x ∂μ := by
  suffices φ b - ∫ x in Ico a b, g x ∂μ ≤ φ a - ∫ x in Ico a a, g x ∂μ by simp at this; linarith
  refine le_of_increments (f := fun s => φ s - ∫ x in Ico a s, g x ∂μ) (m := fun s => K * μ.real (Ico a s)) l fun t s h1 h2 _ => ?_
  obtain ⟨u, hu, h⟩ := h t s h2
  have := setIntegral_mono_on (integrable_const (μ := μ) (g u - K * (s - t))).integrableOn i.integrableOn (measurableSet_Ico (a := t) (b := s))
    fun x hx => by linarith [(le_abs_self _).trans ((lip u x).trans (mul_le_mul_of_nonneg_left (show |u - x| ≤ s - t by grind) hK))]
  rw [setIntegral_const, smul_eq_mul] at this
  rw [← Ico_union_Ico_eq_Ico h1 h2, setIntegral_union Ico_disjoint_Ico_same measurableSet_Ico i.integrableOn i.integrableOn,
    measureReal_union Ico_disjoint_Ico_same measurableSet_Ico]
  linarith

omit [IsFiniteMeasure μ] in
theorem tendsto_integral_Ico {g : ℝ → ℝ} (i : Integrable g μ) : Tendsto (fun t => ∫ x in Ico (-t) t, g x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) := by
  simpa using tendsto_setIntegral (l := atTop) i (fun t => measurableSet_Ico (a := -t) (b := t)) .univ
    fun x => (eventually_gt_atTop |x|).mono fun t h => by grind

end GaussianFoundations.HarderNarasimhanLattice

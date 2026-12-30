-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Topology MeasureTheory Set

/-- `Antitone g ∧ (∀ a, 0 ≤ g a) ∧ ∀ a, 0 ≤ a → g a ≤ b a`, as used in `Cube.CubeVolumes.Under.mono`, `Cube.CubeVolumes.Under.riemann`. -/
def Under (b g : ℝ → ℝ) : Prop := Antitone g ∧ (∀ a, 0 ≤ g a) ∧ ∀ a, 0 ≤ a → g a ≤ b a

variable {b g : ℝ → ℝ}

theorem Under.mono {b' : ℝ → ℝ} (h : Under b g) (l : ∀ a, 0 ≤ a → b a ≤ b' a) : Under b' g :=
  ⟨h.1, h.2.1, fun a ha => (h.2.2 a ha).trans (l a ha)⟩

theorem Under.integrable (h : Under b g) (hb : IntegrableOn b (Ioi 0)) : IntegrableOn g (Ioi 0) :=
  hb.mono' h.1.measurable.aestronglyMeasurable <| ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => by
    simpa [abs_of_nonneg (h.2.1 a)] using h.2.2 a (le_of_lt ha)

theorem riemann_interval (hg : Antitone g) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    |h * ∑ n ∈ .range N, g (n * h) - ∫ a in 0..N * h, g a| ≤ h * (g 0 - g (N * h)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have l : (N : ℝ) * h ≤ (N + 1) * h := by linarith
    have a := intervalIntegral.integral_mono_on (μ := volume) l hg.intervalIntegrable intervalIntegrable_const
      fun _ hx => hg hx.1
    have b := intervalIntegral.integral_mono_on (μ := volume) l intervalIntegrable_const hg.intervalIntegrable
      fun _ hx => hg hx.2
    simp only [intervalIntegral.integral_const, smul_eq_mul] at a b
    rw [Finset.sum_range_succ, Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (b := N * h)
      hg.intervalIntegrable hg.intervalIntegrable]
    rw [abs_le] at *; constructor <;> linarith [ih.1, ih.2]

theorem Under.riemann (H : Under b g) (hb : IntegrableOn b (Ioi 0)) {h : ℝ} (hh : 0 ≤ h) (N : ℕ) :
    |h * ∑ n ∈ .range N, g (n * h) - ∫ a in Ioi 0, g a| ≤ h * b 0 + ∫ a in Ioi (N * h), b a := by
  have T : 0 ≤ N * h := by positivity
  have i := (H.integrable hb).mono_set (Ioi_subset_Ioi T)
  have h1 := setIntegral_mono_on i (hb.mono_set (Ioi_subset_Ioi T)) measurableSet_Ioi
    fun a ha => H.2.2 a (T.trans (le_of_lt ha))
  have h2 : 0 ≤ ∫ a in Ioi (N * h), g a := integral_nonneg H.2.1
  have h3 := (riemann_interval H.1 hh N).trans
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (H.2.1 _)).trans (H.2.2 0 le_rfl)) hh)
  rw [← intervalIntegral.integral_interval_add_Ioi (H.integrable hb) i]
  rw [abs_le] at *; constructor <;> linarith [h3.1, h3.2]

theorem exists_riemann (hb : IntegrableOn b (Ioi 0)) {η : ℝ} (hη : 0 < η) : ∃ h > 0, ∃ N : ℕ, ∀ g, Under b g →
    |h * ∑ n : Fin N, g (n * h) - ∫ a in Ioi 0, g a| < η := by
  obtain ⟨h, hh, l⟩ := exists_pos_mul_lt (half_pos hη) (b 0)
  obtain ⟨N, hN⟩ := ((tendsto_integral_Ioi_zero (f := b) (μ := volume)
    (tendsto_natCast_atTop_atTop.atTop_mul_const hh)).eventually_lt_const (half_pos hη)).exists
  refine ⟨h, hh, N, fun g H => ?_⟩
  rw [Fin.sum_univ_eq_sum_range fun n => g (n * h)]
  linarith [H.riemann hb hh.le N]

theorem isClosed_under : IsClosed {g | Under b g} := by
  simp only [Under, ofPred_and, ofPred_forall]
  exact isClosed_antitone.inter <| (isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)).inter <|
    isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (continuous_apply a) continuous_const

theorem continuousOn_integral (hb : IntegrableOn b (Ioi 0)) :
    ContinuousOn (fun g : ℝ → ℝ => ∫ a in Ioi 0, g a) {g | Under b g} := by
  refine continuousOn_of_uniform_approx_of_continuousOn fun u hu => ?_
  obtain ⟨η, hη, hu⟩ := Metric.mem_uniformity_dist.1 hu
  obtain ⟨h, -, N, H⟩ := exists_riemann hb hη
  exact ⟨fun g => h * ∑ n : Fin N, g (n * h), by fun_prop, fun g hg => hu (by rw [dist_comm]; exact H g hg)⟩

end GaussianFoundations.Cube.CubeVolumes

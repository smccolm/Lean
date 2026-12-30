-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CodesAndCurves.Defs

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set
variable {Z : Flow} {L : Lin} [World L] {K S T : Set Z}

namespace Shape.Fits
variable {b : Shape Z} {C : ℝ} {A : Z → L.Sub Unit}

theorem uniformContinuous (h : b.Fits C A) : UniformContinuous A := by
  refine Metric.uniformContinuous_iff.2 fun ε e => ?_
  obtain ⟨δ, d, H⟩ := Metric.eventually_nhds_iff.1 (b.tendsto_gap.eventually_lt_const e)
  exact ⟨δ, d, fun z z' l => h.dist_eq z z' ▸ H (by rwa [← div_self' z', dist_div_right])⟩

theorem continuous (h : b.Fits C A) : Continuous A := h.uniformContinuous.continuous

theorem neutral (h : b.Fits 0 A) (z) : Neutral (A z) := neutral_iff_le.2 ⟨h.bdl z, by simpa using h.ht_le z⟩

theorem dist_mul (h : b.Fits C A) (z z' u) : dist (A (z * u)) (A (z' * u)) = dist (A z) (A z') := by simp [h.dist_eq]

theorem injective (h : b.Fits C A) {L' : Lin} [World L'] {A' : Z → L'.Sub Unit} (h' : b.Fits C A') (inj : A.Injective) : A'.Injective :=
  fun z z' e => inj (by rwa [← dist_eq_zero, h.dist_eq, ← h'.dist_eq, dist_eq_zero])

theorem translate (h : b.Fits C A) (u : Z) : b.Fits (C * Z.exp u) fun z => A (z * u) :=
  ⟨fun _ => h.on _, fun _ => h.rk_eq _, by simp [h.dist_eq], fun _ => h.bdl _, fun z => (h.ht_le _).trans_eq (by simp; ring)⟩

theorem translate₀ (h : b.Fits 0 A) (u : Z) : b.Fits 0 fun z => A (z * u) := by simpa using h.translate u

theorem eventually_dist_le (h : b.Fits C A) (s : Z) {ε : ℝ} (e : 0 < ε) : ∀ᶠ σ in 𝓝 s, ∀ z, dist (A (z * σ)) (A (z * s)) ≤ ε := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous ε e
  exact Metric.eventually_nhds_iff.2 ⟨δ, d, fun σ l z => (H (by rwa [dist_mul_left])).le⟩

end Shape.Fits

theorem exists_cells (h : IsCompact K) {r : ℝ} (hr : 0 < r) : ∃ (q : Z → Z) (s : Finset Z), ∀ σ ∈ K, q σ ∈ s ∧ q σ ∈ K ∧ dist σ (q σ) < r := by
  obtain ⟨s, sub, fin, cov⟩ := h.finite_cover_balls hr
  have : ∀ σ ∈ K, ∃ τ ∈ s, dist σ τ < r := fun σ h => by simpa using cov h
  choose! q hq using this
  exact ⟨q, fin.toFinset, fun σ h => ⟨by simpa using (hq σ h).1, sub (hq σ h).1, (hq σ h).2⟩⟩

namespace Window
variable (J : Window L K)

@[simp] theorem empty : J.part ∅ = 0 := by simpa using J.inf (S := ∅) (T := ∅) (by simp)

theorem mono (h : S ⊆ T) : J.part S ≤ J.part T := by
  rw [← union_sdiff_cancel h, J.union disjoint_sdiff_right]; exact le_add_of_nonneg_right (J.nonneg _)

theorem eq_zero (h : Disjoint S K) : J.part S = 0 := (J.compl ▸ J.mono h.subset_compl_right).antisymm (J.nonneg S)

theorem eq_univ (h : K ⊆ S) : J.part S = J.part univ := by
  rw [← union_compl_self S, J.union disjoint_compl_right, J.eq_zero (disjoint_compl_left_iff_subset.2 h), add_zero]

theorem sum_cells (q : Z → Z) (s : Finset Z) : ∑ τ ∈ s, J.part (q ⁻¹' {τ}) = J.part (q ⁻¹' s) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih => rw [Finset.sum_cons, ih, Finset.coe_cons, insert_eq, preimage_union, J.union (.preimage q (by simpa))]

/-- `∀ U ∈ 𝓝 s, 0 < ddeg (J.part U)`, as used in `Probe.Window.exists_centre`, `Probe.Window.exists_centre_mem`. -/
def Centre (s : Z) : Prop := ∀ U ∈ 𝓝 s, 0 < ddeg (J.part U)

theorem exists_centre_mem (h : IsCompact S) (p : 0 < ddeg (J.part S)) : ∃ s ∈ S, J.Centre s := by
  by_contra! n
  refine p.not_ge (h.induction_on (p := fun S => ddeg (J.part S) ≤ 0) (by simp) (fun S T l => (divisor_degree_mono (J.mono l)).trans)
    (fun S T a b => ?_) fun s hs => ?_)
  · rw [← union_sdiff_self, J.union disjoint_sdiff_right, map_add]
    linarith [divisor_degree_mono (J.mono (sdiff_subset : T \ S ⊆ T))]
  · obtain ⟨U, hU, e⟩ : ∃ U ∈ 𝓝 s, ddeg (J.part U) ≤ 0 := by simpa [Centre] using n s hs
    exact ⟨U, nhdsWithin_le_nhds hU, e⟩

theorem exists_centre (h : IsCompact K) : ∃ s ∈ K, J.Centre s := J.exists_centre_mem h (by simp [J.eq_univ le_rfl, J.divisorDegree_part_univ])

variable {J} {t ε r : ℝ} {X : L.Sub Unit} {Y : Z → L.Sub Unit}

theorem Crosses.cell (h : J.Crosses t X Y ε) {s : Z} (hs : s ∈ S) (l : ∀ σ ∈ S, dist (Y σ) (Y s) ≤ r) :
    lenDist (t • J.part S) X (Y s) ≤ t * (ε + r * ddeg (J.part S)) := by
  classical
  have := h (fun σ => if σ ∈ S then s else σ) {s} r fun σ _ => by split; exacts [l _ ‹_›, by simpa using l s hs]
  rwa [Finset.sum_singleton, Finset.coe_singleton, show _ ⁻¹' {s} = S by ext; grind] at this

theorem Crosses.mono (h : J.Crosses t X Y ε) (p : 0 ≤ t) (l : ε ≤ r) : J.Crosses t X Y r :=
  fun q s r' e => (h q s r' e).trans (by gcongr)

end Window

theorem exists_congruent {b : Bounds Z} {A : Z → L.Sub Unit} (p : Probe b A) {s : Z} (hs : p.Centre s) {ε : ℝ} (e : 0 < ε) :
    ∃ t > (0 : ℝ), ∃ U, PosDiv (t • p.part U) ∧ ∀ z, distAt (Z.exp z • t • p.part U) (A z) (p.Y (z * s)) ≤ ε := by
  let U := {σ | ∀ z, dist (p.Y (z * σ)) (p.Y (z * s)) ≤ ε / 2}
  have m : 0 < ddeg (p.part U) := hs _ (p.fits.eventually_dist_le s (half_pos e))
  have η : 0 < ε / 2 * ddeg (p.part U) := by positivity
  have d := (PosDiv.mk (p.nonneg U) m).smul (b.depth_pos η)
  refine ⟨_, b.depth_pos η, U, d, fun z => le_of_mul_le_mul_left ?_ (d.smul (Z.exp_pos z)).pos⟩
  rw [smul_smul, mul_comm (Z.exp z)]
  refine ((p.crosses η z).cell (S := U) (s := s) (by simp [U, (half_pos e).le]) fun σ h => h z).trans_eq ?_
  simp only [map_smul, smul_eq_mul]; ring

end GaussianFoundations.Probe

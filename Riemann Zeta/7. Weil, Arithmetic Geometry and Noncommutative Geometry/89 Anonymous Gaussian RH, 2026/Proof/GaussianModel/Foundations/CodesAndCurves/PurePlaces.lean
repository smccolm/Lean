import GaussianModel.Foundations.CodesAndCurves.CellsAndCentres
import GaussianModel.Foundations.Places.Values

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology Set MeasureTheory Places
variable {Z : Flow} {L : Lin} [World L] {b : Bounds Z} {A : Z → L.Sub Unit} (p : Probe b A)

theorem exists_partition {r : ℝ} (hr : 0 < r) : ∃ (s : Finset Z) (V : Z → L.Div), ↑s ⊆ b.offsets ∧ (∀ τ, 0 ≤ V τ) ∧
    Pairwise (fun σ τ => V σ ⊓ V τ = 0) ∧ ∑ τ ∈ s, V τ = p.part univ ∧ ∀ ε > 0, ∀ z,
      ∑ τ ∈ s, lenDist ((b.depth ε * Z.exp z) • V τ) (A z) (p.Y (z * τ)) ≤ b.depth ε * Z.exp z * (ε + r) := by
  obtain ⟨δ, d, H⟩ := Metric.uniformContinuous_iff.1 p.fits.uniformContinuous r hr
  obtain ⟨q, s, hq⟩ := exists_cells b.isCompact d
  classical
  have e : p.part (q ⁻¹' s.filter (· ∈ b.offsets)) = p.part univ := p.eq_univ fun σ h => by simp [hq σ h]
  refine ⟨s.filter (· ∈ b.offsets), fun τ => p.part (q ⁻¹' {τ}), by simp [subset_def], fun _ => p.nonneg _,
    fun σ τ n => p.inf (.preimage q (by simpa)), (p.sum_cells ..).trans e, fun ε ε0 z => ?_⟩
  simpa only [e, p.divisorDegree_part_univ, mul_one] using p.crosses ε0 z q (s.filter (· ∈ b.offsets)) r fun σ h => (H (by simp [hq σ h])).le

theorem lipschitz (l : b.Lipschitz) : ∃ C, ∀ h > (0 : ℝ), ∃ (s : Finset Z) (V : Z → L.Div), (∀ τ, 0 ≤ V τ) ∧
    Pairwise (fun σ τ => V σ ⊓ V τ = 0) ∧ ∑ τ ∈ s, V τ = h • p.part univ ∧ ∑ τ ∈ s, lenDist (V τ) (A 1) (p.Y τ) ≤ C * h ^ 2 := by
  obtain ⟨C, C0, e⟩ := l
  refine ⟨C + 1, fun h h0 => ?_⟩
  obtain ⟨s, V, -, n, d, sum, H⟩ := p.exists_partition h0
  refine ⟨s, fun τ => h • V τ, fun τ => smul_nonneg h0.le (n τ), fun σ τ n => smul_inf_smul h0.le h0.le (d n), by rw [← sum, Finset.smul_sum], ?_⟩
  have := H (h * C) (by positivity) 1
  simp only [e, mul_div_cancel_right₀ _ C0.ne', Z.exp_one, mul_one, one_mul] at this
  linarith

theorem ae_tendsto_zero {X : Type} [MeasureSpace X] {G : ℕ → X → ℝ} (p : ∀ n, 0 ≤ G n) (i : ∀ n, Integrable (G n))
    (h : Tendsto (fun n => ∫ x, G n x) atTop (𝓝 0)) : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ᵐ x, Tendsto (fun n => G (f n) x) atTop (𝓝 0) := by
  refine TendstoInMeasure.exists_seq_tendsto_ae (g := 0) (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero ?_)
  simpa [eLpNorm_one_eq_lintegral_enorm (i _).1, ← ofReal_integral_norm_eq_lintegral_enorm (i _), abs_of_nonneg (p _ _)] using ENNReal.tendsto_ofReal h

variable [Sheaves L] [Places L]

theorem ae_order_sum {α : Type} (s : Finset α) {V : α → L.Div} (h : ∀ a, 0 ≤ V a) :
    ∀ᵐ v : L.Place, order (∑ a ∈ s, V a) v = ∑ a ∈ s, order (V a) v := by
  induction s using Finset.cons_induction with
  | empty => simpa using order_smul (L := L) le_rfl le_rfl
  | cons a s _ ih =>
    filter_upwards [ih, order_add (h a) (Finset.sum_nonneg (s := s) fun a _ => h a)] with v e e'
    simp only [Finset.sum_cons, e', e]

theorem ae_pure (cont : Continuous A) :
    ∀ᵐ v : L.Place, order (p.part univ) v ≠ 0 → ∃ σ ∈ b.offsets, ∀ z, val v (A z) = val v (p.Y (z * σ)) := by
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq Z
  choose s V sub V0 _ sum H using fun n : ℕ => p.exists_partition (r := (1 / 2) ^ n) (by positivity)
  let d z τ (v : L.Place) := dist (val v (A z)) (val v (p.Y (z * τ)))
  have int (V : L.Div) z τ : Integrable fun v => order V v * d z τ v :=
    (integrable_order V).mul_bdd (c := 1) (continuous_dist_val ..).aestronglyMeasurable (.of_forall fun v => by
      rw [Real.norm_of_nonneg dist_nonneg, dist_eq_rk]; exact (sub_le_self _ (rk_nonneg _)).trans (rk_le_one _))
  have mean n z : ∑ τ ∈ s n, ∫ v, order (V n τ) v * d z τ v ≤ (1 / 2) ^ n := le_of_forall_pos_le_add fun ε e => by
    have t := mul_pos (b.depth_pos e) (Z.exp_pos z)
    rw [add_comm, ← mul_le_mul_iff_right₀ t, Finset.mul_sum]
    refine (Finset.sum_le_sum fun τ _ => le_trans (le_of_eq ?_) (integral_dist_le (smul_nonneg t.le (V0 n τ)) ..)).trans (H n ε e z)
    rw [← integral_const_mul]
    exact integral_congr_ae ((order_smul (V0 n τ) t.le).mono fun v e => by simp only [e, d]; ring)
  let G n v := ∑ i ∈ Finset.range n, ∑ τ ∈ s n, order (V n τ) v * d (u i) τ v
  have G0 n : 0 ≤ G n := fun v => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (order_nonneg ..) dist_nonneg
  have int' n i := integrable_finsetSum (s n) fun τ _ => int (V n τ) (u i) τ
  obtain ⟨f, hf, lim⟩ := ae_tendsto_zero G0 (fun n => integrable_finsetSum _ fun i _ => int' n i) <|
    squeeze_zero (fun n => integral_nonneg (G0 n)) (fun n => by
      rw [integral_finsetSum _ fun i _ => int' n i]
      exact (Finset.sum_le_sum fun i _ => (integral_finsetSum _ fun τ _ => int ..).trans_le (mean n (u i))).trans (by simp))
    (tendsto_self_mul_const_pow_of_lt_one (r := 1 / 2) (by norm_num) (by norm_num))
  filter_upwards [lim, ae_all_iff.2 fun n => ae_order_sum (s n) (V0 n)] with v lim e ne
  simp only [sum] at e
  have best n : ∃ τ ∈ s n, ∀ i < n, order (p.part univ) v * d (u i) τ v ≤ G n v := by
    obtain ⟨τ, m, h⟩ := (s n).exists_min_image (fun τ => ∑ i ∈ Finset.range n, d (u i) τ v) (Finset.nonempty_of_sum_ne_zero (e n ▸ ne))
    refine ⟨τ, m, fun i l => ?_⟩
    rw [e n, Finset.sum_mul]; simp only [G]; rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun σ hσ => ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (h σ hσ)) (order_nonneg ..)
    exact Finset.single_le_sum (f := fun i => d (u i) τ v) (fun _ _ => dist_nonneg) (Finset.mem_range.2 l)
  choose τ m hτ using best
  obtain ⟨σ, hσ, g, hg, conv⟩ := b.isCompact.tendsto_subseq fun n => sub _ (m (f n))
  have := p.fits.continuous
  refine ⟨σ, hσ, fun z => hu.induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) fun i => dist_le_zero.1 ?_⟩
  have c : Continuous fun τ => order (p.part univ) v * d (u i) τ v := by fun_prop
  exact nonpos_of_mul_nonpos_right (le_of_tendsto_of_tendsto ((c.tendsto σ).comp conv) (lim.comp hg.tendsto_atTop)
    (((hf.comp hg).tendsto_atTop.eventually_gt_atTop i).mono fun n l => hτ _ i l)) ((order_nonneg ..).lt_of_ne' ne)

end GaussianFoundations.Probe

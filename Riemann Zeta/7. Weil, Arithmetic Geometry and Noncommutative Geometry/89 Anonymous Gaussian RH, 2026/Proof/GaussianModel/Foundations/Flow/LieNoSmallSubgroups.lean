import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Flow
open Filter Topology Set Metric

variable {Z Z' : Flow}

theorem lie_of_open {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (φ : AddChar E Z) (c : Continuous φ)
    (o : 𝓝 1 ≤ map φ (𝓝 0)) : Z.Lie := by
  by_contra h
  simp only [Lie, not_exists, not_and, not_forall, Subgroup.eq_bot_iff_forall] at h
  have (n : ℕ) : ∃ w, w ≠ 0 ∧ ‖w‖ ≤ 1 / (n + 1) ∧ (∀ k : ℤ, dist (φ (k • w)) 1 ≤ 1 / (n + 1)) ∧ ∀ w', φ w' = φ w → ‖w‖ ≤ ‖w'‖ := by
    have p : (0 : ℝ) < 1 / (n + 1) := by positivity
    obtain ⟨S, sub, z, m, ne⟩ := h _ (inter_mem (closedBall_mem_nhds _ p) (o (image_mem_map (closedBall_mem_nhds _ p))))
    obtain ⟨y, l, rfl⟩ := (sub m).2
    obtain ⟨w, e : φ w = φ y, d⟩ := (isClosed_eq c continuous_const).exists_infDist_eq_dist ⟨y, rfl⟩ 0
    have min (w') (e : φ w' = φ y) : ‖w‖ ≤ ‖w'‖ := by simpa using d.symm.trans_le (infDist_le_dist_of_mem e)
    refine ⟨w, by rintro rfl; simp [← e] at ne, (min y rfl).trans (by simpa using l), fun k => ?_, e ▸ min⟩
    rw [φ.map_zsmul_eq_zpow, e]; exact (sub (S.zpow_mem m k)).1
  choose w ne le near min using this
  obtain ⟨u, -, s, mono, lim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq (x := fun n => ‖w n‖⁻¹ • w n) (by simp [norm_smul, ne])
  have zero := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp mono.tendsto_atTop
  have line (t : ℝ) : φ (t • u) = 1 := by
    have a : Tendsto (fun n => ⌊t / ‖w (s n)‖⌋ * ‖w (s n)‖) atTop (𝓝 t) := by
      simpa using (squeeze_zero (fun n => Int.sub_floor_div_mul_nonneg t (norm_pos_iff.2 (ne (s n))))
        (fun n => (Int.sub_floor_div_mul_lt t (norm_pos_iff.2 (ne _))).le.trans (le _)) zero).const_sub t
    refine tendsto_nhds_unique ((c.tendsto _).comp (a.smul lim)) (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) zero))
    simpa [smul_smul, ne, Int.cast_smul_eq_zsmul] using near (s n) ⌊t / ‖w (s n)‖⌋
  obtain ⟨n, l⟩ := (Metric.tendsto_nhds.1 lim 1 one_pos).exists
  refine (min (s n) (‖w (s n)‖ • (‖w (s n)‖⁻¹ • w (s n) + -u)) ?_).not_gt ?_
  · rw [smul_add, φ.map_add_eq_mul, smul_neg, ← neg_smul, line]; simp [ne]
  · rw [norm_smul, norm_norm, ← sub_eq_add_neg, ← dist_eq_norm]; exact mul_lt_of_lt_one_right (norm_pos_iff.2 (ne _)) l

theorem Lie.exists_finset (lie : Z'.Lie) (f : Hom Z Z') {ι : Type*} (S : ι → Subgroup Z) (closed : ∀ i, IsClosed (S i : Set Z))
    (h : ∀ u, Z.pos u = 0 → (∀ i, u ∈ S i) → f u = 1) : ∃ T : Finset ι, ∀ u, Z.pos u = 0 → (∀ i ∈ T, u ∈ S i) → f u = 1 := by
  obtain ⟨V, n, k⟩ := lie
  rw [← mem_interior_iff_mem_nhds] at n
  obtain ⟨T, cover⟩ := (Z.isCompact_ker.diff ((isOpen_interior (s := V)).preimage (map_continuous f))).elim_finite_subcover
    (fun i => (S i : Set Z)ᶜ) (fun i => (closed i).isOpen_compl) fun u m => by
      by_contra a
      exact m.2 (by rwa [mem_preimage, h u m.1 (by simpa using a)])
  refine ⟨T, fun u p m => (k ((Z.ker ⊓ ⨅ i ∈ T, S i).map f.toMonoidHom) ?_).le ⟨u, ⟨p, by simpa⟩, rfl⟩⟩
  rintro _ ⟨u, ⟨p, m⟩, rfl⟩
  refine interior_subset (by_contra fun a => absurd (cover ⟨p, a⟩) (by simpa using m))

end GaussianFoundations.Flow

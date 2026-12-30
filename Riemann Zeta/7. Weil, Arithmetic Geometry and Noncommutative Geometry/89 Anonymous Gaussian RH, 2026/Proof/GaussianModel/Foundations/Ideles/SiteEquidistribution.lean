-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Volume

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory
open scoped Classical Pointwise

variable {K : Type} [Field K] [NumberField K] {C U : Set (Adele K)} {t : ℝ}

/-- `z + x.1 * algebraMap K _ a`, as used in `Ideles.site_sub`, `Ideles.sites_lt`. -/
def site (x : Idele K) (z : Adele K) (a : K) : Adele K := z + x.1 * algebraMap K _ a

@[simp] theorem site_zero (x : Idele K) (z) : site x z 0 = z := by simp [site]
@[simp] theorem site_site (x : Idele K) (z a b) : site x (site x z a) b = site x z (a + b) := by simp [site, mul_add, add_assoc]
theorem site_sub (x : Idele K) (z a b) : site x z a - site x z b = x.1 * algebraMap K _ (a - b) := by simp [site, mul_sub]
theorem site_mul_diag (x : Idele K) (b : Kˣ) (z a) : site (x * diag b) z a = site x z (b * a) := by simp [site, mul_assoc]
@[fun_prop] theorem continuous_site (x : Idele K) (a) : Continuous (site x · a) := continuous_add_const _
theorem measurePreserving_site (x : Idele K) (a) : MeasurePreserving (site x · a) := measurePreserving_add_right ..

theorem finite_sites (h : IsCompact C) (x z) : (site x z ⁻¹' C).Finite :=
  finite_of_isCompact (((Homeomorph.smul x).trans (.addLeft z)).isCompact_preimage.2 h)

variable (K) in
/-- `comap inorm (𝓝 0)`, as used in `Ideles.eventually_fine`, `Ideles.sites_lt`. -/
def fine : Filter (Idele K) := comap inorm (𝓝 0)

theorem tendsto_inorm : Tendsto inorm (fine K) (𝓝 0) := tendsto_comap

theorem eventually_fine {P : Idele K → Prop} : (∀ᶠ x in fine K, P x) ↔ ∃ δ > 0, ∀ x, inorm x ≤ δ → P x := by
  simp [fine, (Metric.nhds_basis_closedBall.comap _).eventually_iff, abs_of_pos (inorm_pos _)]

/-- `x * realIdele K (Real.log i)`, as used in `Ideles.shrink_mul`, `Ideles.mul_shrink`. -/
def shrink (x : Idele K) (i : ℕ) : Idele K := x * realIdele K (Real.log i)

theorem inorm_shrink (x : Idele K) {i : ℕ} (h : i ≠ 0) : inorm (shrink x i) = inorm x / i := by
  rw [shrink, map_mul, inorm_realIdele, Real.exp_neg, Real.exp_log (by positivity)]; rfl

theorem shrink_mul (x u : Idele K) (i) : shrink (x * u) i = shrink x i * u := mul_right_comm ..
theorem mul_shrink (u x : Idele K) (i) : shrink (u * x) i = u * shrink x i := mul_assoc ..

theorem tendsto_shrink (x : Idele K) : Tendsto (shrink x) atTop (fine K) :=
  tendsto_comap_iff.2 ((tendsto_const_div_atTop_nhds_zero_nat (inorm x)).congr' ((eventually_ne_atTop 0).mono fun _ h => (inorm_shrink x h).symm))

variable (K) in
theorem exists_reduced : ∃ A ≥ 1, ∀ x, ∀ r ≥ 0, A * inorm x ≤ r ^ finrank ℚ K → ∃ a : Kˣ, (x * diag a).1 ∈ cube K r := by
  have p := volume_cube_pos K one_pos
  refine ⟨2 ^ finrank ℚ K / volume.real (cube K 1) + 1, le_add_of_nonneg_left (by positivity), fun x r q h => ?_⟩
  obtain ⟨a, _, ⟨y, p, rfl⟩, _, ⟨z, q, rfl⟩, e⟩ := exists_algebraMap_mem (s := x⁻¹ • cube K (r / 2)) (isCompact_cube.smul _).measurableSet (by
    rw [volume_smul, ← ofReal_measureReal isCompact_cube.measure_ne_top, ← ENNReal.ofReal_mul (inorm_pos _).le, ENNReal.one_lt_ofReal,
      volume_cube (by positivity), map_inv, div_pow]
    have := inorm_pos x
    grw [← h]
    field_simp
    linarith)
  exact ⟨a, by simpa [← e, mul_sub, Units.smul_def] using sub_mem_cube p q⟩

theorem exists_round {V : Set (Adele K)} (h : V ∈ 𝓝 0) : ∀ᶠ x in fine K, ∀ z, ∃ g : Adele K → K,
    (∀ u, u - site x z (g u) ∈ V) ∧ ∀ A : Set K, A.Finite → volume (g ⁻¹' A) = .ofReal (inorm x * A.ncard) := by
  obtain ⟨N, n, sub⟩ := exists_small_subset h
  obtain ⟨r, p, dom⟩ := exists_domain_subset K
  obtain ⟨A, -, red⟩ := exists_reduced K
  obtain ⟨ε, q, l⟩ := exists_pos_mul_lt (show 0 < (N : ℝ)⁻¹ by positivity) (‖arch (N : Adele K)‖ * r)
  filter_upwards [(tendsto_inorm.const_mul A).eventually_le_const (show A * 0 < ε ^ finrank ℚ K by simp [q])] with x h z
  obtain ⟨b, tiny⟩ : ∃ b : Kˣ, (x * diag b) • domain K ⊆ V := by
    obtain ⟨a, m⟩ := red x ε q.le h
    refine ⟨a * .mk0 (N : K) (mod_cast n), image_subset_iff.2 fun d k => sub (small_mono dvd_rfl l.le ?_)⟩
    convert mul_mem_small (mul_mem_small (z := (N : Adele K)) (N := N) ⟨le_rfl, by simp [mem_multiples]⟩ (dom k)) m using 1
    simp; ring
  have : ∀ u : Adele K, ∃! a : K, u - site x z a ∈ (x * diag b) • domain K := fun u => by
    refine (Equiv.existsUnique_congr (Units.mulLeft (-b)) fun a => ?_).1 (existsUnique_add_mem_domain ((x * diag b)⁻¹.1 * (u - z)))
    rw [← smul_mem_smul_set_iff (a := x * diag b), Units.smul_def (α := Adele K), smul_eq_mul, mul_add, Units.mul_inv_cancel_left]
    simp [site, mul_assoc, ← sub_sub]
  choose g m uniq using this
  refine ⟨g, fun u => tiny (m u), fun A f => ?_⟩
  have fibre (a) : g ⁻¹' {a} = (· + -site x z a) ⁻¹' ((x * diag b) • domain K) := by
    simp only [← sub_eq_add_neg]
    exact Set.ext fun u => ⟨by rintro rfl; exact m u, fun k => (uniq u a k).symm⟩
  lift A to Finset K using f
  rw [← sum_measure_preimage_singleton A fun a _ => fibre a ▸ measurable_add_const _ (measurableSet_domain.const_smul _)]
  simp only [fibre, measure_preimage_add_right, volume_smul]
  simp [mul_comm]

theorem sites_lt (c : IsCompact C) (h : volume.real C < t) : ∀ᶠ x in fine K, ∀ z, inorm x * (site x z ⁻¹' C).ncard < t := by
  obtain ⟨O, sub, o, l⟩ := C.exists_isOpen_lt_of_lt (μ := volume) _ ((ENNReal.lt_ofReal_iff_toReal_lt c.measure_ne_top).2 h)
  obtain ⟨V, m, k⟩ := compact_open_separated_add_right c o sub
  filter_upwards [exists_round m] with x h z
  obtain ⟨g, near, vol⟩ := h z
  refine (ENNReal.ofReal_lt_ofReal_iff'.1 (lt_of_le_of_lt ?_ l)).1
  rw [← vol _ (finite_sites c x z)]
  exact measure_mono fun u m => k ⟨_, m, _, near u, add_sub_cancel ..⟩

theorem lt_sites (c : IsCompact C) (s : U ⊆ C) (h : t < volume.real (interior U)) :
    ∀ᶠ x in fine K, ∀ z, t < inorm x * (site x z ⁻¹' U).ncard := by
  rcases lt_or_ge t 0 with p | p
  · exact .of_forall fun x z => p.trans_le (mul_nonneg (inorm_pos x).le (Nat.cast_nonneg _))
  obtain ⟨D, sub, d, l⟩ := isOpen_interior.exists_lt_isCompact (μ := volume)
    ((ENNReal.ofReal_lt_iff_lt_toReal p (measure_ne_top_of_subset (interior_subset.trans s) c.measure_ne_top)).2 h)
  obtain ⟨V, m, k⟩ := compact_open_separated_add_right d isOpen_interior sub
  filter_upwards [exists_round (neg_mem_nhds_zero _ m)] with x h z
  obtain ⟨g, near, vol⟩ := h z
  refine (ENNReal.ofReal_lt_ofReal_iff'.1 (l.trans_le ?_)).1
  rw [← vol _ ((finite_sites c x z).subset (preimage_mono s))]
  exact measure_mono fun u m => interior_subset (s := U) (k ⟨_, m, _, near u, by simp⟩)

theorem sites_near (c : IsCompact C) (s : U ⊆ C) (null : volume (frontier U) = 0) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |inorm x * (site x z ⁻¹' U).ncard - volume.real U| < ε := by
  filter_upwards [sites_lt (t := volume.real U + ε) (c.closure_of_subset s) (by simpa [Measure.real, measure_closure_of_null_frontier null]),
    lt_sites (t := volume.real U - ε) c s (by simpa [Measure.real, measure_interior_of_null_frontier null])] with x a b z
  have := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 (ncard_le_ncard (preimage_mono subset_closure)
    (finite_sites (c.closure_of_subset s) x z))) (inorm_pos x).le
  exact abs_lt.2 ⟨by linarith [b z], by linarith [a z]⟩

theorem tendsto_sites (c : IsCompact C) (s : U ⊆ C) (null : volume (frontier U) = 0) {ι : Type*} {l : Filter ι} {x : ι → Idele K}
    (h : Tendsto x l (fine K)) (z : ι → Adele K) : Tendsto (fun i => inorm (x i) * (site (x i) (z i) ⁻¹' U).ncard) l (𝓝 (volume.real U)) :=
  Metric.tendsto_nhds.2 fun _ p => (h.eventually (sites_near c s null p)).mono fun i k => k (z i)

end GaussianFoundations.Ideles

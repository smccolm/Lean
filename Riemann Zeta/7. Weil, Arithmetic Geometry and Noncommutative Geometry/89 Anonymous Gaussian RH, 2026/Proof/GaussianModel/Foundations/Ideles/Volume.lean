-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Adeles

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding Set Module MeasureTheory Measure
open scoped Classical Pointwise ENNReal NNReal

variable {K : Type} [Field K] [NumberField K] {r : ℝ}

instance : MeasurableSpace (Adele K) := borel _
instance : BorelSpace (Adele K) := ⟨rfl⟩

theorem measurableSet_domain : MeasurableSet (domain K) :=
  (continuous_arch.measurable (ZSpan.fundamentalDomain_measurableSet _)).inter isOpen_integral.measurableSet

private theorem addHaar_ne_zero : addHaar (domain K) ≠ 0 := fun h => by
  have := countable K
  have sub : univ ⊆ ⋃ a : K, (· + algebraMap K (Adele K) a) ⁻¹' domain K := fun z _ => by
    obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
    exact mem_iUnion.2 ⟨a, m⟩
  refine NeZero.ne (addHaar (univ : Set (Adele K))) (measure_mono_null sub (measure_iUnion_null fun a => ?_))
  rwa [measure_preimage_add_right]

private theorem addHaar_ne_top : addHaar (domain K) ≠ ⊤ := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  exact measure_ne_top_of_subset h isCompact_cube.measure_ne_top

variable (K) in
private theorem exists_haar : ∃ μ : Measure (Adele K), IsAddHaarMeasure μ ∧ μ (domain K) = 1 :=
  ⟨_, .smul addHaar (ENNReal.inv_ne_zero.2 (addHaar_ne_top (K := K))) (ENNReal.inv_ne_top.2 addHaar_ne_zero),
    ENNReal.inv_mul_cancel addHaar_ne_zero addHaar_ne_top⟩

instance : MeasureSpace (Adele K) := ⟨(exists_haar K).choose⟩

instance : IsAddHaarMeasure (volume : Measure (Adele K)) := (exists_haar K).choose_spec.1

@[simp] theorem volume_domain : volume (domain K) = 1 := (exists_haar K).choose_spec.2

variable (K) in
/-- `volume.real (ZSpan.fundamentalDomain (latticeBasis K))`, as used in `Ideles.covol_pos`, `Ideles.volume_cylinder`. -/
def covol : ℝ := volume.real (ZSpan.fundamentalDomain (latticeBasis K))

variable (K) in
theorem covol_pos : 0 < covol K :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero _) (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne

theorem volume_cylinder {s : Set (mixedSpace K)} (h : MeasurableSet s) :
    volume.real {z | arch z ∈ s ∧ z ∈ integral K} = volume.real s / covol K := by
  let μ := (volume.restrict (integral K : Set (Adele K))).map arch
  have e {s} (h : MeasurableSet s) : μ s = volume {z | arch z ∈ s ∧ z ∈ integral K} := by
    rw [map_apply continuous_arch.measurable h, Measure.restrict_apply (continuous_arch.measurable h)]; rfl
  have : IsFiniteMeasureOnCompacts μ := ⟨fun s h => e h.measurableSet ▸ (isCompact_cylinder h).measure_lt_top⟩
  have : IsAddLeftInvariant μ := (forall_measure_preimage_add_iff μ).1 fun y s h => by
    rw [e h, e (measurable_const_add y h), eq_comm, ← measure_preimage_add _ (withArch y 0)]
    simp [mem_integral]
  have k {s} (h : MeasurableSet s) : volume.real {z | arch z ∈ s ∧ z ∈ integral K} = addHaarScalarFactor μ volume * volume.real s := by
    rw [Measure.real, ← e h, DFunLike.congr_fun (isAddLeftInvariant_eq_smul μ volume) s]; simp [Measure.real]
  have one : volume.real (domain K) = _ * covol K := k (ZSpan.fundamentalDomain_measurableSet _)
  rw [Measure.real, volume_domain, ENNReal.toReal_one] at one
  rw [k h, eq_div_iff (covol_pos K).ne', mul_right_comm, ← one, one_mul]

theorem volume_cube (h : 0 ≤ r) : volume.real (cube K r) = r ^ finrank ℚ K * volume.real (cube K 1) := by
  have (r : ℝ) : volume.real (cube K r) = volume.real (Metric.closedBall (0 : mixedSpace K) r) / covol K := by
    simpa [cube] using volume_cylinder (K := K) (measurableSet_closedBall (x := 0) (ε := r))
  rw [this, this, addHaar_real_closedBall' _ _ h, mixedEmbedding.finrank, mul_div_assoc]

theorem volume_small_pos {N : ℕ} (n : N ≠ 0) (h : 0 < r) : 0 < volume.real (small K N r) :=
  ENNReal.toReal_pos (measure_pos_of_mem_nhds _ (small_mem_nhds n h)).ne' isCompact_small.measure_ne_top

variable (K) in
theorem volume_cube_pos (h : 0 < r) : 0 < volume.real (cube K r) := by simpa using volume_small_pos (K := K) one_ne_zero h

private theorem char_mul (x : Idele K) (s : Set (Adele K)) : volume.real (x • s) = distribHaarChar (Adele K) x * volume.real s := by
  simp [Measure.real, ← distribHaarChar_mul]

theorem mem_smul {x : Idele K} {s : Set (Adele K)} {z : Adele K} : z ∈ x • s ↔ x⁻¹.1 * z ∈ s := mem_smul_set_iff_inv_smul_mem

private theorem char_unit (x : Idele K) (h : ∀ v, ‖ev v x.1‖ = 1) : distribHaarChar (Adele K) x = inorm x := by
  have m (f) : MeasurableSet (convexBodyLT K f) :=
    .prod (.univ_pi fun _ => measurableSet_ball) (.univ_pi fun _ => measurableSet_ball)
  have pos (w) : 0 < normAtPlace w (arch x.1) := (normAtPlace_nonneg ..).lt_of_ne' ((x.isUnit.map arch).map _).ne_zero
  have inv (w) : normAtPlace w (arch x⁻¹.1) = (normAtPlace w (arch x.1))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← map_mul, ← map_mul, x.inv_mul, map_one, map_one])
  have e : x • {z | arch z ∈ convexBodyLT K 1 ∧ z ∈ integral K} =
      {z | arch z ∈ convexBodyLT K (fun w => .mk _ (pos w).le) ∧ z ∈ integral K} := by
    have mem (f y) : y ∈ convexBodyLT K f ↔ ∀ w, normAtPlace w y < f w := by
      simp only [mem_prod, mem_univ_pi, mem_ball_zero_iff, Subtype.forall, ← normAtPlace_apply_of_isReal, ← normAtPlace_apply_of_isComplex]
      exact ⟨fun h w => w.isReal_or_isComplex.elim (h.1 w) (h.2 w), fun h => by simp [h]⟩
    ext z
    simp only [mem_smul, mem_ofPred, mem, map_mul, inv]
    simp [mem_integral, h, inv_mul_lt_one₀ (pos _)]
  have := char_mul x {z | arch z ∈ convexBodyLT K 1 ∧ z ∈ integral K}
  rw [e, volume_cylinder (m _), volume_cylinder (m _), ← mul_div_assoc, div_left_inj' (covol_pos K).ne'] at this
  simp only [Measure.real, convexBodyLT_volume] at this
  apply mul_left_cancel₀ (NNReal.coe_ne_zero.2 (convexBodyLTFactor_ne_zero K))
  generalize convexBodyLTFactor K = c at this
  simpa [inorm_eq, h, mixedEmbedding.norm_apply, mul_comm] using this.symm

private theorem char_prime (v : Place K) : distribHaarChar (Adele K) (primeIdele v) = (pnorm v : ℝ)⁻¹ := by
  have := Ring.HasFiniteQuotients.finiteQuotient v.ne_bot
  have := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  have mem (z) : z ∈ primeIdele v • cube K 1 ↔ z ∈ cube K 1 ∧ ‖ev v z‖ < 1 := by
    have a : arch (primeIdele v)⁻¹.1 = 1 := arch_eq_one_iff.2 (by simp)
    have b : ‖ev v ((primeIdele v)⁻¹.1 * z)‖ ≤ 1 ↔ ‖ev v z‖ < 1 := by
      rw [map_mul, ev_inv, norm_mul, norm_inv, inv_mul_le_one₀ (norm_ev_pos ..), norm_ev_primeIdele, norm_lt_one_iff]
    have c (v') (n : v' ≠ v) : ev v' ((primeIdele v)⁻¹.1 * z) = ev v' z := by simp [ev_primeIdele_ne n]
    simp only [mem_smul, cube, mem_ofPred, arch.map_mul, a, one_mul, mem_integral]
    refine ⟨fun h => ⟨⟨h.1, fun v' => ?_⟩, b.1 (h.2 v)⟩, fun h => ⟨h.1.1, fun v' => ?_⟩⟩ <;> rcases eq_or_ne v' v with rfl | n
    exacts [(b.1 (h.2 _)).le, c v' n ▸ h.2 v', b.2 h.2, (c v' n).symm ▸ h.1.2 v']
  let S (q : 𝓞 K ⧸ v.asIdeal) := (· + -withArch 0 (algebraMap K _ q.out)) ⁻¹' (primeIdele v • cube K 1)
  have memS (q z) : z ∈ S q ↔ z ∈ cube K 1 ∧ ‖ev v z - algebraMap K _ q.out‖ < 1 := by
    have : -withArch 0 (algebraMap K _ q.out) ∈ integral K := neg_mem (algebraMap_mem_integral q.out)
    simp only [S, mem_preimage, mem]
    simp [cube, add_mem_cancel_right this, sub_eq_add_neg]
  have near (a b : 𝓞 K) : ‖algebraMap K (v.adicCompletion K) a - algebraMap K _ b‖ < 1 ↔
      Ideal.Quotient.mk v.asIdeal a = Ideal.Quotient.mk _ b := by simpa [Ideal.Quotient.eq] using norm_int_lt_iff v (a - b)
  have union : ⋃ q, S q = cube K 1 := by
    refine subset_antisymm (iUnion_subset fun q z m => ((memS q z).1 m).1) fun z m => ?_
    obtain ⟨a, h⟩ := exists_int_near v (m.2 v) one_pos
    exact mem_iUnion.2 ⟨Ideal.Quotient.mk _ a, (memS ..).2 ⟨m, norm_sub_lt h ((near ..).2 (Ideal.Quotient.mk_out _))⟩⟩
  have sum := measureReal_iUnion_fintype (μ := volume) (f := S) (fun p q n => disjoint_left.2 fun z a b => n (by
    rw [memS, norm_sub_rev] at a b
    simpa using (near ..).1 (norm_sub_lt a.2 b.2))) (fun q => measurable_add_const _ (isCompact_cube.smul _).measurableSet)
    fun q => measure_ne_top_of_subset (union ▸ subset_iUnion S q) isCompact_cube.measure_ne_top
  have each (q) : volume.real (S q) = volume.real (primeIdele v • cube K 1) := congrArg ENNReal.toReal (measure_preimage_add_right ..)
  simp only [union, each, char_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.card_eq_fintype_card] at sum
  exact eq_inv_of_mul_eq_one_right ((mul_eq_right₀ (volume_cube_pos K one_pos).ne').1 sum.symm)

theorem volume_smul (x : Idele K) (s : Set (Adele K)) : volume (x • s) = .ofReal (inorm x) * volume s := by
  have : distribHaarChar (Adele K) x = inorm x := by
    induction x using Idele.induction with
    | unit x h => exact char_unit x h
    | step x v n h => simp [h, map_zpow, char_prime]
  rw [← distribHaarChar_mul, ← this, ENNReal.ofReal_coe_nnreal]

theorem exists_algebraMap_mem {s : Set (Adele K)} (m : MeasurableSet s) (h : 1 < volume s) : ∃ a : Kˣ, algebraMap K _ a ∈ s - s := by
  let L := AdeleRing.principalSubgroup (𝓞 K) K
  have := countable K
  have : Countable L := (countable_range (algebraMap K (Adele K))).to_subtype
  have fund : IsAddFundamentalDomain L (domain K) volume := .mk' measurableSet_domain.nullMeasurableSet fun z => by
    obtain ⟨a, p, u⟩ := existsUnique_add_mem_domain z
    simp only [add_comm z] at p u
    exact ⟨⟨_, a, rfl⟩, p, by rintro ⟨_, b, rfl⟩ q; obtain rfl := u b q; rfl⟩
  obtain ⟨⟨_, a, rfl⟩, ⟨_, b, rfl⟩, n, k⟩ := exists_pair_mem_lattice_not_disjoint_vadd fund m.nullMeasurableSet (by simpa)
  obtain ⟨_, ⟨y, p, rfl⟩, z, q, e : algebraMap K _ b + z = algebraMap K _ a + y⟩ := not_disjoint_iff.1 k
  exact ⟨.mk0 (a - b) (sub_ne_zero.2 (by rintro rfl; exact n rfl)), z, q, y, p, by simp; linear_combination e⟩

variable (K) in
theorem exists_compact : ∃ C : Set (Idele K), IsCompact C ∧ ∀ x, inorm x = 1 → ∃ a : Kˣ, x * diag a ∈ C := by
  obtain ⟨r, p, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and (((tendsto_pow_atTop (finrank_pos (R := ℚ) (M := K)).ne').atTop_mul_const
    (volume_cube_pos K one_pos)).eventually_gt_atTop 1)).exists
  rw [← volume_cube p, Measure.real, ← ENNReal.ofReal_lt_iff_lt_toReal zero_le_one isCompact_cube.measure_ne_top] at h
  let X := cube K (r + r)
  have c : IsCompact X := isCompact_cube
  have key (x : Idele K) (one : inorm x = 1) : ∃ a : Kˣ, (x * diag a).1 ∈ X := by
    obtain ⟨a, _, ⟨y, p, rfl⟩, _, ⟨z, q, rfl⟩, e⟩ := exists_algebraMap_mem (s := x⁻¹ • cube K r) (isCompact_cube.smul _).measurableSet
      (by simpa [volume_smul, one] using h)
    exact ⟨a, by simpa [← e, mul_sub, Units.smul_def] using sub_mem_cube p q⟩
  have f := (finite_of_isCompact (c.mul c)).image fun a => algebraMap K (Adele K) a⁻¹
  refine ⟨_, Units.isClosedEmbedding_embedProduct.isCompact_preimage (c.prod ((c.mul f.isCompact).image MulOpposite.continuous_op)),
    fun x one => ?_⟩
  obtain ⟨a, p⟩ := key x one
  obtain ⟨b, q⟩ := key x⁻¹ (by simpa)
  refine ⟨a, p, _, ⟨_, q, _, ⟨(a * b).1, ⟨_, p, _, q, ?_⟩, rfl⟩, rfl⟩, congrArg MulOpposite.op ?_⟩
  · exact congrArg Units.val (show x * diag a * (x⁻¹ * diag b) = diag (a * b) by rw [mul_mul_mul_comm]; simp)
  · dsimp only; rw [← Units.val_inv_eq_inv_val]
    exact congrArg Units.val (show x⁻¹ * diag b * diag (a * b)⁻¹ = (x * diag a)⁻¹ by rw [mul_inv x]; simp [mul_assoc])

theorem isCompact_ker : IsCompact {c : Class K | pos c = 0} := by
  obtain ⟨C, c, h⟩ := exists_compact K
  refine (c.image QuotientGroup.continuous_mk).of_isClosed_subset (isClosed_eq continuous_pos continuous_const)
    (QuotientGroup.forall_mk.2 fun x (e : pos _ = 0) => ?_)
  obtain ⟨a, m⟩ := h x (by simp [inorm_eq_exp, e])
  exact ⟨_, m, QuotientGroup.mk_mul_of_mem _ ⟨a, rfl⟩⟩

end GaussianFoundations.Ideles

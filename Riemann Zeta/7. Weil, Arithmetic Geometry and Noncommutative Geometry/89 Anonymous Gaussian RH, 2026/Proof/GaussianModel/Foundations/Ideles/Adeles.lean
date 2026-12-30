-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.FiniteCompletions

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField IsDedekindDomain Filter Topology Function mixedEmbedding Set Module
open scoped Classical Pointwise

variable (K : Type) [Field K] [NumberField K]

/-- Construction for adeles used in `Ideles.mem_integral`, `Ideles.isOpen_integral`. -/
def integral : Subring (Adele K) where
  carrier := {z | ∀ v, ‖ev v z‖ ≤ 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' := by simp
  add_mem' p q v := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p v) (q v))
  mul_mem' p q v := by rw [map_mul, norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (p v)).trans (q v)

/-- Construction for adeles used in `Ideles.multiples_le`, `Ideles.mem_multiples`. -/
def multiples (N : ℕ) : AddSubgroup (Adele K) where
  carrier := {z | ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖}
  zero_mem' := by simp
  neg_mem' := by simp
  add_mem' p q v := by rw [map_add]; exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (p v) (q v))

/-- `{z | ‖arch z‖ ≤ r ∧ z ∈ integral K}`, as used in `Ideles.cube_mono`, `Ideles.sub_mem_cube`. -/
def cube (r : ℝ) : Set (Adele K) := {z | ‖arch z‖ ≤ r ∧ z ∈ integral K}

/-- `{z | ‖arch z‖ ≤ r ∧ z ∈ multiples K N}`, as used in `Ideles.small_one`, `Ideles.small_mono`. -/
def small (N : ℕ) (r : ℝ) : Set (Adele K) := {z | ‖arch z‖ ≤ r ∧ z ∈ multiples K N}

/-- Construction for adeles used in `Ideles.exists_domain_subset`, `Ideles.existsUnique_add_mem_domain`. -/
def domain : Set (Adele K) := {z | arch z ∈ ZSpan.fundamentalDomain (latticeBasis K) ∧ z ∈ integral K}

variable {K} {z : Adele K} {N M : ℕ} {r s : ℝ}

theorem mem_integral : z ∈ integral K ↔ ∀ v, ‖ev v z‖ ≤ 1 := Iff.rfl
theorem mem_multiples : z ∈ multiples K N ↔ ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖ := Iff.rfl
@[simp] theorem mem_multiples_one : z ∈ multiples K 1 ↔ z ∈ integral K := by simp [mem_integral, mem_multiples]
@[simp] theorem small_one : small K 1 r = cube K r := by simp [small, cube]
theorem multiples_le (h : N ∣ M) : multiples K M ≤ multiples K N := fun _ m v => (m v).trans (norm_nat_le_of_dvd v h)
theorem integral_of_multiple (h : z ∈ multiples K N) : z ∈ integral K := fun v => (h v).trans (norm_nat_le v N)
theorem small_mono (h : N ∣ M) (l : r ≤ s) : small K M r ⊆ small K N s := fun _ m => ⟨m.1.trans l, multiples_le h m.2⟩
theorem small_subset_cube : small K N r ⊆ cube K r := fun _ m => ⟨m.1, integral_of_multiple m.2⟩
theorem cube_mono (l : r ≤ s) : cube K r ⊆ cube K s := fun _ m => ⟨m.1.trans l, m.2⟩

theorem add_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ small K N s) : z + z' ∈ small K N (r + s) :=
  ⟨by rw [map_add]; exact norm_add_le_of_le p.1 q.1, add_mem p.2 q.2⟩

@[simp] theorem neg_mem_small : -z ∈ small K N r ↔ z ∈ small K N r := by simp [small]

theorem sub_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ small K N s) : z - z' ∈ small K N (r + s) := by
  rw [sub_eq_add_neg]; exact add_mem_small p (neg_mem_small.2 q)

theorem sub_mem_cube {z' : Adele K} (p : z ∈ cube K r) (q : z' ∈ cube K s) : z - z' ∈ cube K (r + s) := by
  rw [← small_one] at *; exact sub_mem_small p q

theorem mul_mem_small {z' : Adele K} (p : z ∈ small K N r) (q : z' ∈ cube K s) : z * z' ∈ small K N (r * s) :=
  ⟨by rw [map_mul]; exact norm_mul_le_of_le p.1 q.1, fun v => by simpa using norm_mul_le_of_le (p.2 v) (q.2 v)⟩

theorem isOpen_integral : IsOpen (integral K : Set (Adele K)) := by
  have : IsOpen {z : Adele K | ∀ v : Place K, ev v z ∈ v.adicCompletionIntegers K} :=
    (RestrictedProduct.isOpen_forall_mem fun _ => Valued.isOpen_valuationSubring _).preimage continuous_snd
  simpa only [mem_integers] using! this

theorem isOpen_multiples (h : N ≠ 0) : IsOpen (multiples K N : Set (Adele K)) := by
  convert isOpen_integral.preimage (continuous_const_mul (algebraMap K (Adele K) (N : K)⁻¹))
  ext z
  refine forall_congr' fun v => ?_
  rw [map_mul, ev_algebraMap, map_inv₀, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_pos_iff.2 (mod_cast h))]

theorem isClosed_multiples : IsClosed (multiples K N : Set (Adele K)) := by
  change IsClosed {z | ∀ v, ‖ev v z‖ ≤ ‖(N : v.adicCompletion K)‖}
  rw [ofPred_forall]; exact isClosed_iInter fun v => isClosed_le (by fun_prop) continuous_const

theorem isClosed_integral : IsClosed (integral K : Set (Adele K)) := (integral K).toAddSubgroup.isClosed_of_isOpen isOpen_integral

theorem isCompact_cylinder {C : Set (mixedSpace K)} (h : IsCompact C) : IsCompact {z | arch z ∈ C ∧ z ∈ integral K} := by
  let f (y : ∀ v : Place K, v.adicCompletionIntegers K) : Adele K := (0, ⟨fun v => y v, .of_forall fun v => (y v).2⟩)
  have c : Continuous f := continuous_const.prodMk (RestrictedProduct.isEmbedding_structureMap (𝓕 := cofinite)
    (A := fun v : Place K => (v.adicCompletionIntegers K : Set (v.adicCompletion K)))).continuous
  exact ((h.prod (isCompact_range c)).image (continuous_withArch continuous_fst continuous_snd)).of_isClosed_subset
    ((h.isClosed.preimage continuous_arch).inter isClosed_integral) fun z m =>
    ⟨(arch z, f fun v => ⟨ev v z, mem_integers.2 (m.2 v)⟩), ⟨m.1, mem_range_self _⟩, Adele.ext (arch_withArch ..) fun _ => rfl⟩

theorem isCompact_cube : IsCompact (cube K r) := by simpa [cube] using isCompact_cylinder (isCompact_closedBall (0 : mixedSpace K) r)

theorem isCompact_small : IsCompact (small K N r) :=
  isCompact_cube.of_isClosed_subset ((isClosed_le continuous_arch.norm continuous_const).inter isClosed_multiples) small_subset_cube

theorem small_mem_nhds (h : N ≠ 0) (p : 0 < r) : small K N r ∈ 𝓝 0 :=
  ((continuous_arch.norm.tendsto' 0 0 (by simp)).eventually_le_const p).and ((isOpen_multiples h).mem_nhds (zero_mem _))

theorem cube_mem_nhds (p : 0 < r) : cube K r ∈ 𝓝 0 := by simpa using small_mem_nhds (K := K) one_ne_zero p

theorem exists_small_subset {V : Set (Adele K)} (h : V ∈ 𝓝 0) : ∃ N : ℕ, N ≠ 0 ∧ small K N (N : ℝ)⁻¹ ⊆ V := by
  have sub {N M : ℕ+} (h : N ∣ M) : small K M (M : ℝ)⁻¹ ⊆ small K N (N : ℝ)⁻¹ :=
    small_mono (PNat.dvd_iff.1 h) (inv_anti₀ (mod_cast N.pos) (mod_cast PNat.le_of_dvd h))
  obtain ⟨N, k⟩ := exists_subset_nhds_of_isCompact (V := fun N : ℕ+ => small K N (N : ℝ)⁻¹) (U := V)
    (fun N M => ⟨N * M, sub (dvd_mul_right ..), sub (dvd_mul_left ..)⟩) (fun _ => isCompact_small) <| mem_nhdsSet_iff_forall.2 fun z m => by
      rw [mem_iInter] at m
      convert h
      refine Adele.ext ?_ fun v => ?_ <;> rw [map_zero] <;> by_contra n
      · obtain ⟨N, p, l⟩ := Real.exists_nat_pos_inv_lt (norm_pos_iff.2 n)
        exact l.not_ge (m ⟨N, p⟩).1
      · obtain ⟨N, p, l⟩ := exists_nat_small {v} fun _ => norm_pos_iff.2 n
        exact (l v (by simp)).not_ge ((m ⟨N, p.bot_lt⟩).2 v)
  exact ⟨N, N.ne_zero, k⟩

theorem hasBasis_small : (𝓝 (0 : Adele K)).HasBasis (· ≠ 0) fun N : ℕ => small K N (N : ℝ)⁻¹ :=
  ⟨fun _ => ⟨exists_small_subset, fun ⟨N, n, h⟩ => mem_of_superset (small_mem_nhds n (by positivity)) h⟩⟩

instance : LocallyCompactSpace (Adele K) := isCompact_cube.locallyCompactSpace_of_mem_nhds_of_addGroup (cube_mem_nhds one_pos)

theorem exists_nat_mul_integral (z : Adele K) : ∃ N : ℕ, N ≠ 0 ∧ N * z ∈ integral K := by
  obtain ⟨N, n, h⟩ := exists_nat_small (eventually_cofinite.1 (eventually_norm_le z)).toFinset
    (ε := fun v => 1 / (‖ev v z‖ + 1)) fun _ => by positivity
  refine ⟨N, n, fun v => ?_⟩
  rw [map_mul, map_natCast, norm_mul]
  by_cases l : ‖ev v z‖ ≤ 1
  · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_nat_le v N)).trans l
  · linarith [(lt_div_iff₀ (by positivity)).1 (h v ((Finite.mem_toFinset _).2 l)), _root_.norm_nonneg (N : v.adicCompletion K)]

theorem exists_add_integral (z : Adele K) : ∃ a : K, z + algebraMap K _ a ∈ integral K := by
  obtain ⟨N, n, h⟩ := exists_nat_mul_integral z
  obtain ⟨a, k⟩ := exists_int_congr h n
  refine ⟨-a / N, fun v => ?_⟩
  have : (N : v.adicCompletion K) ≠ 0 := mod_cast n
  rw [← mul_le_iff_le_one_right (norm_pos_iff.2 this), ← norm_mul]
  simpa [mul_add, mul_div_cancel₀ _ this, sub_eq_add_neg] using k v

theorem algebraMap_mem_integral (a : 𝓞 K) : algebraMap K _ a ∈ integral K := (norm_int_le · a)

theorem existsUnique_add_mem_domain (z : Adele K) : ∃! a : K, z + algebraMap K _ a ∈ domain K := by
  obtain ⟨a, h⟩ := exists_add_integral z
  obtain ⟨⟨y, m⟩, p, u⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain (latticeBasis K) (arch (z + algebraMap K _ a))
  obtain ⟨b, rfl⟩ := (mem_span_latticeBasis K).1 m
  have e (b : K) : arch (z + algebraMap K _ (a + b)) = mixedEmbedding K b + arch (z + algebraMap K _ a) := by
    simp only [map_add, arch_algebraMap]; ring
  refine ⟨a + b, ⟨e b ▸ p, by rw [map_add, ← add_assoc]; exact add_mem h (algebraMap_mem_integral b)⟩, fun c k => ?_⟩
  obtain ⟨d, hd⟩ := exists_int_eq (a := c - a) (show algebraMap K _ (c - a) ∈ integral K by simpa using sub_mem k.2 h)
  obtain rfl : c = a + d := by rw [hd]; ring
  exact congrArg _ (mixedEmbedding_injective K (congrArg Subtype.val
    (u ⟨mixedEmbedding K d, (mem_span_latticeBasis K).2 ⟨d, rfl⟩⟩ (by have := k.1; rwa [e] at this))))

variable (K) in
theorem exists_domain_subset : ∃ r > 0, domain K ⊆ cube K r := by
  obtain ⟨r, p, h⟩ := (ZSpan.fundamentalDomain_isBounded (latticeBasis K)).exists_pos_norm_le
  exact ⟨r, p, fun z m => ⟨h _ m.1, m.2⟩⟩

instance : CompactSpace (Adele K ⧸ AdeleRing.principalSubgroup (𝓞 K) K) := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  refine ⟨((isCompact_cube (r := r)).image QuotientAddGroup.continuous_mk).of_isClosed_subset isClosed_univ ?_⟩
  rintro ⟨z⟩ -
  obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
  exact ⟨_, h m, QuotientAddGroup.mk_add_of_mem _ ⟨a, rfl⟩⟩

variable (K) in
theorem countable : Countable K := (finBasis ℚ K).equivFun.injective.countable

instance : SigmaCompactSpace (Adele K) := by
  obtain ⟨r, -, h⟩ := exists_domain_subset K
  have := countable K
  refine .of_countable (range fun a : K => (· + algebraMap K _ a) ⁻¹' cube K r) (countable_range _)
    (forall_mem_range.2 fun a => (Homeomorph.addRight _).isCompact_preimage.2 isCompact_cube) (eq_univ_of_forall fun z => ?_)
  obtain ⟨a, m, -⟩ := existsUnique_add_mem_domain z
  exact ⟨_, ⟨a, rfl⟩, h m⟩

instance : SecondCountableTopology (Adele K) := by
  let := IsTopologicalAddGroup.rightUniformSpace (Adele K)
  have := (hasBasis_small (K := K)).isCountablyGenerated
  have : (uniformity (Adele K)).IsCountablyGenerated := comap.isCountablyGenerated (𝓝 (0 : Adele K)) _
  infer_instance

theorem mixedNorm_le {y : mixedSpace K} (h : ‖y‖ ≤ r) : mixedEmbedding.norm y ≤ r ^ finrank ℚ K := by
  rw [mixedEmbedding.norm_apply, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => pow_nonneg (normAtPlace_nonneg ..) _)
    fun w _ => pow_le_pow_left₀ (normAtPlace_nonneg ..) (norm_le_iff_normAtPlace.1 h w) _

theorem finprod_le {x : Idele K} (h : x.1 ∈ integral K) (S : Finset (Place K)) : ∏ᶠ v, ‖ev v x.1‖ ≤ ∏ v ∈ S, ‖ev v x.1‖ := by
  rw [finprod_eq_prod_of_mulSupport_subset (s := S ∪ (eventually_cofinite.1 (eventually_unit x)).toFinset) (fun v => ‖ev v x.1‖)
    fun v m => Finset.mem_union_right _ ((Finite.mem_toFinset _).2 m)]
  exact Finset.prod_le_prod_of_subset_of_le_one₀ Finset.subset_union_left (fun _ _ => norm_nonneg _) fun v _ _ => h v

theorem inorm_le {x : Idele K} (h : x.1 ∈ cube K r) (S : Finset (Place K)) : inorm x ≤ r ^ finrank ℚ K * ∏ v ∈ S, ‖ev v x.1‖ := by
  rw [inorm_eq]
  exact mul_le_mul (mixedNorm_le h.1) (finprod_le h.2 S) (finprod_nonneg fun _ => norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h.1) _)

theorem eq_zero_of_mem_cube {a : K} (h : algebraMap K _ a ∈ cube K r) (l : r < 1) : a = 0 := by
  by_contra n
  exact (pow_lt_one₀ ((norm_nonneg _).trans h.1) l (finrank_pos (R := ℚ) (M := K)).ne').not_ge
    (by simpa using inorm_le (x := diag (.mk0 a n)) h ∅)

theorem finite_of_isCompact {C : Set (Adele K)} (h : IsCompact C) : (algebraMap K _ ⁻¹' C).Finite := by
  refine h.induction_on (p := fun C => (algebraMap K (Adele K) ⁻¹' C).Finite) finite_empty (fun _ _ s f => f.subset (preimage_mono s))
    (fun _ _ => Finite.union) fun z _ => ⟨(· - z) ⁻¹' cube K (1 / 3), mem_nhdsWithin_of_mem_nhds
      ((continuous_sub_right z).tendsto' z 0 (sub_self z) (cube_mem_nhds (by norm_num))), Subsingleton.finite fun a p b q => ?_⟩
  exact sub_eq_zero.1 (eq_zero_of_mem_cube (r := 1 / 3 + 1 / 3) (by simpa using sub_mem_cube p q) (by norm_num))

end GaussianFoundations.Ideles

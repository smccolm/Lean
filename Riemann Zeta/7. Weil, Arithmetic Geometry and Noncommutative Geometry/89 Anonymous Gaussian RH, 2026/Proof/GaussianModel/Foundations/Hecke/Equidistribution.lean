import GaussianModel.Foundations.Hecke.LaplaceTransforms
import GaussianModel.Foundations.Hecke.WeylCriterion

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Filter Topology MeasureTheory Set

variable {K : Type} [Field K] [NumberField K]

theorem tendsto_primeMass {ι Y : Type} [MetricSpace Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [μ.Regular]
    {l : Filter ι} {x : ι → DegOne K → Y} (fin : ∀ i S, IsCompact S → (x i ⁻¹' S).Finite)
    (h : ∀ f : Y → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun i => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (x i v)) l (𝓝 (∫ u, f u ∂μ)))
    {O : Set Y} (b : Bornology.IsBounded O) (null : μ (frontier O) = 0) : Tendsto (fun i => primeMass (x i ⁻¹' O)) l (𝓝 (μ.real O)) := by
  have sum (i) {f : Y → ℝ} (k : HasCompactSupport f) : Summable fun v : DegOne K => Real.log (pnorm v.1) / pnorm v.1 * f (x i v) :=
    summable_of_hasFiniteSupport ((fin i _ k).subset fun _ n => subset_tsupport f (right_ne_zero_of_mul n))
  have supp : HasCompactSupport (O.indicator (1 : Y → ℝ)) := .intro b.isCompact_closure fun _ n => indicator_of_notMem (mt (subset_closure ·) n) _
  have eq (i) : primeMass (x i ⁻¹' O) = ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * O.indicator 1 (x i v) := by
    rw [primeMass, finsum_mem_def, ← tsum_eq_finsum (L := .unconditional _)
      ((fin i _ b.isCompact_closure).subset (support_indicator_subset.trans (preimage_mono subset_closure)))]
    exact tsum_congr fun v => by by_cases m : x i v ∈ O <;> simp [m]
  have between {S U : Set Y} (k : IsCompact S) (o : IsOpen U) (sub : S ⊆ U) (fin : μ U ≠ ⊤) : ∃ f : Y → ℝ, Continuous f ∧ HasCompactSupport f ∧
      S.indicator 1 ≤ f ∧ f ≤ U.indicator 1 ∧ μ.real S ≤ ∫ u, f u ∂μ ∧ ∫ u, f u ∂μ ≤ μ.real U := by
    obtain ⟨f, one, zero, supp, m⟩ := exists_continuous_one_zero_of_isCompact k o.isClosed_compl (disjoint_compl_right_iff_subset.2 sub)
    have a : S.indicator 1 ≤ ⇑f := indicator_le' (fun _ k => (one k).ge) fun u _ => (m u).1
    have b : ⇑f ≤ U.indicator 1 := le_indicator (fun u _ => (m u).2) fun _ k => (zero k).le
    have i : Integrable f μ := f.2.integrable_of_hasCompactSupport supp
    rw [← integral_indicator_one k.measurableSet, ← integral_indicator_one o.measurableSet]
    exact ⟨f, f.2, supp, a, b, integral_mono ((integrableOn_const k.measure_ne_top).integrable_indicator k.measurableSet) i a,
      integral_mono i ((integrableOn_const fin).integrable_indicator o.measurableSet) b⟩
  refine tendsto_order.2 ⟨fun a lt => ?_, fun a lt => ?_⟩
  · obtain neg | pos := lt_or_ge a 0
    · exact .of_forall fun _ => neg.trans_le (primeMass_nonneg _)
    obtain ⟨S, sub, k, lt⟩ := isOpen_interior.exists_lt_isCompact
      (((ENNReal.ofReal_lt_iff_lt_toReal pos b.measure_lt_top.ne).2 lt).trans_eq (measure_interior_of_null_frontier null).symm)
    obtain ⟨f, c, s, -, le, i, -⟩ := between k isOpen_interior sub (b.subset interior_subset).measure_lt_top.ne
    filter_upwards [(h f c s).eventually_const_lt (((ENNReal.ofReal_lt_iff_lt_toReal pos k.measure_ne_top).1 lt).trans_le i)] with i lt
    refine lt.trans_le (eq i ▸ (sum i s).tsum_le_tsum (fun v => ?_) (sum i supp))
    gcongr; exact (le _).trans (indicator_le_indicator_of_subset interior_subset zero_le_one _)
  · obtain ⟨U, sub, o, lt⟩ := (closure O).exists_isOpen_lt_of_lt _
      ((measure_closure_of_null_frontier null).trans_lt ((ENNReal.lt_ofReal_iff_toReal_lt b.measure_lt_top.ne).2 lt))
    obtain ⟨f, c, s, le, -, -, i⟩ := between b.isCompact_closure o sub lt.ne_top
    filter_upwards [(h f c s).eventually_lt_const (i.trans_lt (ENNReal.toReal_lt_of_lt_ofReal lt))] with i lt
    refine lt.trans_le' (eq i ▸ (sum i supp).tsum_le_tsum (fun v => ?_) (sum i s))
    gcongr; exact (indicator_le_indicator_of_subset subset_closure zero_le_one _).trans (le _)

variable [Facts K]

theorem exists_char_class (a : Class K) (n : a ≠ 1) : ∃ χ : Class K →ₜ* Circle, χ a ≠ 1 := by
  by_cases z : pos a = 0
  swap; exact ⟨normChar K (Real.pi / pos a), fun e => Circle.exp_pi_ne_one (div_mul_cancel₀ Real.pi z ▸ e)⟩
  let G : Subgroup (Class K) := ⟨⟨⟨pos ⁻¹' {0}, by simp +contextual⟩, by simp⟩, by simp⟩
  have : CompactSpace G := isCompact_iff_compactSpace.1 (Facts.isCompact_preimage_pos isCompact_singleton)
  let f : Class K →ₜ* G := ⟨.mk' (fun z => ⟨z / real K (pos z), by simp [G]⟩) fun x y => by simp [real_add, mul_div_mul_comm],
    continuous_induced_rng.2 (by fun_prop : Continuous fun z => z / real K (pos z))⟩
  exact (exists_char (a := f a) fun e => (by simpa [z] : a / real K (pos a) ≠ 1) congr($e.1)).elim fun χ h => ⟨χ.comp f, h⟩

variable (K) in
theorem equidistribution : HeckeEquidistribution K := fun f c k => by
  have t := weyl (f := (f ·)) exists_char_class continuous_pos (fun _ _ => Facts.isCompact_preimage_pos isCompact_Icc)
    (by simp [sub_eq_add_neg]) (tame_primes K) (tame_half K) (fun χ => ?_) (by fun_prop) (k.comp_left Complex.ofReal_zero)
  · simp only [integral_complex_ofReal, ← Complex.ofReal_sub] at t
    obtain ⟨y, b⟩ := k.bddBelow_image continuous_pos.continuousOn
    refine tendsto_sub_nhds_zero_iff.1 ((tendsto_ofReal_iff.1 t).congr' (((eventually_gt_atTop (-y)).comap pos).mono fun z l => ?_))
    dsimp only
    rw [integral_primes, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun u n => ?_, integral_mul_right_eq_self]; rfl
    exact image_eq_zero_of_notMem_tsupport fun m => by have := b ⟨_, m, rfl⟩; simp at this n; linarith
  have an {μ} (h : Tame μ pos) (s : ℂ) (l : 1 < s.re) : ContinuousAt (fun s => laplace μ pos (χ ·) (s - 1)) s :=
    ((h.converges_char χ).analyticAt h.measurable (s - 1) (by simpa)).continuousAt.comp (f := (· - 1)) (by fun_prop)
  obtain ⟨G, e, a⟩ := ((residues_primes χ).sub (residues_half χ (c := 1) le_rfl)).exists_analytic fun s l =>
    (an (tame_primes K) s l).sub (an (tame_half K) s l)
  refine ⟨fun s => G (s + 1), fun s l => ?_, fun s l => by simpa using e (s + 1) (by simpa)⟩
  have l : 1 ≤ (s + 1).re := by simpa
  exact ((a _ (by linarith) (sub_eq_zero.2 (res_eq_polar χ l))).continuousAt.comp (f := (· + 1)) (by fun_prop)).continuousWithinAt

theorem hasCompactSupport_comp {Y : Type} [TopologicalSpace Y] {q : Class K → Y} {X : Y → ℝ} (c : Continuous X) (e : ∀ z, X (q z) = pos z)
    {f : Y → ℝ} (k : HasCompactSupport f) : HasCompactSupport fun z => f (q z) :=
  .intro (Facts.isCompact_preimage_pos (k.image c)) fun z n => image_eq_zero_of_notMem_tsupport fun m => n ⟨_, m, e z⟩

theorem tendsto_flow {Z : Flow} (q : Onto K Z) (f : Z → ℝ) (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun z => ∑' v : DegOne K, Real.log (pnorm v.1) / pnorm v.1 * f (q.map (primeClass v.1) * z⁻¹))
      (comap Z.pos atTop) (𝓝 (∫ u, f u)) := by
  have p := Facts.measurePreserving q
  rw [← map_comap_of_surjective q.surjective (comap _ _), tendsto_map'_iff, comap_comap, ← p.map_eq,
    integral_map p.aemeasurable c.aestronglyMeasurable]
  simpa [Function.comp_def] using equidistribution K _ (c.comp q.map.continuous) (hasCompactSupport_comp Z.continuous_pos q.pos_map k)

variable (K)

theorem tendsto_window {h : ℝ} (p : 0 ≤ h) :
    Tendsto (fun a => primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a (a + h)}) atTop (𝓝 h) := by
  have := tendsto_primeMass (x := fun a (v : DegOne K) => Real.log (pnorm v.1) - a) (l := atTop) (μ := volume)
    (fun a S k => k.bddAbove.elim fun y b => (finite_log_le K (y + a)).subset fun _ m => sub_le_iff_le_add.1 (b m))
    (fun f c k => ?_) (Metric.isBounded_Ioc 0 h) ((convex_Ioc 0 h).addHaar_frontier _)
  · simpa [p, preimage, add_comm h] using this
  have p := Facts.measurePreserving_pos (K := K)
  rw [← p.map_eq, integral_map p.aemeasurable c.aestronglyMeasurable]
  simpa [Function.comp_def, sub_eq_add_neg] using (equidistribution K _ (c.comp continuous_pos)
    (hasCompactSupport_comp continuous_id (fun _ => rfl) k)).comp (f := real K) (x := atTop) (by simp [Function.comp_def, Tendsto, ← map_le_iff_le_comap])

theorem mertens (ε : ℝ) (p : 0 < ε) : ∀ᶠ a : ℝ in atTop, ∀ b, a ≤ b →
    |primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a b} - (b - a)| ≤ ε * (b - a + 1) := by
  let M (a b : ℝ) := primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Ioc a b}
  have add {a b c} (x : a ≤ b) (y : b ≤ c) : M a c = M a b + M b c := by
    simp only [M, ← Ioc_union_Ioc_eq_Ioc x y]
    exact finsum_mem_union ((Ioc_disjoint_Ioc_of_le le_rfl).preimage _) ((finite_log_le K b).subset fun _ m => m.2)
      ((finite_log_le K c).subset fun _ m => m.2)
  have M₀ (a b) : 0 ≤ M a b := primeMass_nonneg _
  obtain ⟨h, h₀, lt⟩ := exists_pos_mul_lt p (1 + ε)
  obtain ⟨y, near⟩ : ∃ y, ∀ a ≥ y, |M a (a + h) - h| < ε * h := Metric.tendsto_atTop.1 (tendsto_window K h₀.le) _ (mul_pos p h₀)
  refine eventually_atTop.2 ⟨y, fun a ge b le => show |M a b - _| ≤ _ from ?_⟩
  obtain ⟨n, u⟩ := exists_lt_nsmul h₀ (b - a)
  induction n generalizing a with
  | zero => rw [zero_smul] at u; linarith
  | succ n ih =>
    obtain ⟨_, _⟩ := abs_lt.1 (near a ge)
    obtain c | c := le_total b (a + h)
    · refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [add le c, M₀ a b, M₀ b (a + h)]
    obtain ⟨_, _⟩ := abs_le.1 (ih (a + h) (by linarith) c (by rw [succ_nsmul] at u; linarith))
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [add (by linarith : a ≤ a + h) c]

theorem chebyshev : ∃ C > 0, ∀ a b : ℝ, a ≤ b → primeMass {v : DegOne K | Real.log (pnorm v.1) ∈ Icc a b} ≤ C * (b - a + 1) := by
  obtain ⟨C, fin, le⟩ := (tame_primes K).window
  refine ⟨C.toReal + 1, by positivity, fun a b l => ?_⟩
  have p := sub_nonneg.2 l
  have : primes K (pos ⁻¹' Icc a b) ≤ primes K (⋃ n ∈ Finset.range (⌊b - a⌋₊ + 1), pos ⁻¹' Icc (a + n) (a + n + 1)) := measure_mono fun z m =>
    mem_iUnion₂.2 ⟨⌊pos z - a⌋₊, Finset.mem_range_succ_iff.2 (Nat.floor_mono (by linarith [m.2])),
      by linarith [Nat.floor_le (sub_nonneg.2 m.1)], by linarith [Nat.lt_floor_add_one (pos z - a)]⟩
  grw [measure_biUnion_finset_le, Finset.sum_le_card_nsmul _ _ _ fun _ _ => le _, primes_apply fun _ m => m.2, nsmul_eq_mul,
    ENNReal.ofReal_le_iff_le_toReal (by finiteness), ENNReal.toReal_mul, ENNReal.toReal_natCast, Finset.card_range, Nat.cast_succ,
    Nat.floor_le p] at this
  simp only [mem_preimage, pos_primeClass] at this
  linarith

instance instPrimeFacts : PrimeFacts K where
  equidistribution := equidistribution K
  tendsto_flow := tendsto_flow
  tendsto_set {Z} q _ := tendsto_primeMass (fun z S k => (k.bddAbove_image Z.continuous_pos.continuousOn).elim fun y b =>
    (finite_log_le K (y + Z.pos z)).subset fun v m => by simpa using b ⟨_, m, rfl⟩) (tendsto_flow q)
  mertens := mertens K
  chebyshev := chebyshev K
  exists_prime c l := by
    have p := Real.log_pos l
    filter_upwards [Real.tendsto_log_atTop.eventually ((tendsto_window K p.le).eventually_ne p.ne'), eventually_gt_atTop 0] with x n x₀
    obtain ⟨v, ⟨a, b⟩, -⟩ := exists_ne_zero_of_finsum_mem_ne_zero n
    have : (0 : ℝ) < pnorm v.1 := mod_cast v.2.pos
    rw [add_comm, ← Real.log_mul (by positivity) x₀.ne'] at b
    exact ⟨v, (Real.log_lt_log_iff x₀ this).1 a, (Real.log_le_log_iff this (by positivity)).1 b⟩

end GaussianFoundations.HeckeCharacters₂

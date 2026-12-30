-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Volume

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory mixedEmbedding Asymptotics
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α β : Type*} {N M : ℕ} {y y₁ : Adele K → α} {y' : Adele K → β} {δ : ℝ}

/-- In the treatment of test functions, `jumps` denotes `{z ∈ cube K 1 | ∃ z' ∈ cube K 1, z' - z ∈ small K N δ ∧ y z' ≠ y z}`. -/
def jumps (N : ℕ) (y : Adele K → α) (δ : ℝ) : Set (Adele K) := {z ∈ cube K 1 | ∃ z' ∈ cube K 1, z' - z ∈ small K N δ ∧ y z' ≠ y z}

/-- Construction for test functions used in `Ideles.closure_edge`, `Ideles.IsTest.volume_edge`. -/
def edge (N : ℕ) (y : Adele K → α) (δ : ℝ) : Set (Adele K) := {z ∈ cube K 1 | ∃ z', z' - z ∈ small K N δ ∧ ¬(z' ∈ cube K 1 ∧ y z' = y z)}

/-- Conditions for test functions with fields including `ne_zero`, `level`, `finite`, `measurableSet_eq`. See `Ideles.IsTest.pi`. -/
structure IsTest (N : ℕ) (y : Adele K → α) : Prop where
  ne_zero : N ≠ 0
  level : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, z' - z ∈ small K N 0 → y z' = y z
  finite : (y '' cube K 1).Finite
  measurableSet_eq : ∀ t, MeasurableSet {z ∈ cube K 1 | y z = t}
  isBigO : (fun δ => volume.real (jumps N y δ)) =O[𝓝[>] 0] id

theorem measurableSet_cube {r : ℝ} : MeasurableSet (cube K r) := isCompact_cube.measurableSet

theorem volume_sep_ne_top (P : Adele K → Prop) : volume {z ∈ cube K 1 | P z} ≠ ⊤ :=
  measure_ne_top_of_subset (sep_subset ..) isCompact_cube.measure_ne_top

private theorem isBigO_volume_of_eventually_le {s : ℝ → Set (Adele K)} {f : ℝ → ℝ} (o : f =O[𝓝[>] 0] id) (h : ∀ᶠ δ in 𝓝[>] 0, volume.real (s δ) ≤ f δ) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id :=
  (IsBigO.of_norm_eventuallyLE (h.mono fun δ l => by simpa [abs_of_nonneg] using l)).trans o

private theorem shell (c : mixedSpace K) {ρ : ℝ} (p : 0 < ρ) {s : ℝ → Set (Adele K)}
    (h : ∀ δ, ∀ z ∈ s δ, z ∈ integral K ∧ ∃ z', ‖arch (z' - z)‖ ≤ δ ∧ ¬(‖arch z' - c‖ ≤ ρ ↔ ‖arch z - c‖ ≤ ρ)) :
    (fun δ => volume.real (s δ)) =O[𝓝[>] 0] id := by
  let f (δ : ℝ) := ((ρ + δ) ^ finrank ℚ K - (ρ - δ) ^ finrank ℚ K) * volume.real (cube K 1)
  have : DifferentiableAt ℝ f 0 := by fun_prop
  refine isBigO_volume_of_eventually_le (f := f) (by simpa [f] using! this.isBigO_sub.mono nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT p] with δ ⟨a, b⟩
  dsimp only [f]
  rw [sub_mul, ← volume_cube (by linarith), ← volume_cube (by linarith),
    ← measureReal_sdiff (cube_mono (by linarith)) measurableSet_cube isCompact_cube.measure_ne_top]
  refine ENNReal.toReal_mono (measure_ne_top_of_subset sdiff_subset isCompact_cube.measure_ne_top)
    ((measure_mono fun z m => ?_).trans_eq (measure_preimage_add_right _ (-withArch c 0) _))
  obtain ⟨i, z', l, n⟩ := h δ z m
  have := abs_le.1 ((abs_norm_sub_norm_le (arch z' - c) (arch z - c)).trans (by simpa using l))
  have e : arch (z + -withArch c 0) = arch z - c := by simp [sub_eq_add_neg]
  refine ⟨⟨?_, by simpa [mem_integral] using i⟩, fun k => ?_⟩
  · rw [e]; by_contra! k; exact n (iff_of_false (by linarith) (by linarith))
  · have k := k.1; rw [e] at k; exact n (iff_of_true (by linarith) (by linarith))

namespace IsTest

theorem measurableSet (h : IsTest N y) (P : α → Prop) : MeasurableSet {z ∈ cube K 1 | P (y z)} := by
  convert (h.finite.sep P).measurableSet_biUnion fun t _ => h.measurableSet_eq t
  refine Subset.antisymm (fun z m => mem_iUnion₂.2 ⟨y z, ⟨⟨z, m.1, rfl⟩, m.2⟩, m.1, rfl⟩) (iUnion₂_subset fun t p z m => ⟨m.1, m.2 ▸ p.2⟩)

theorem of_dependsOn (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M) (k : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, y z' = y z → y' z' = y' z) :
    IsTest M y' := by
  have e (z) (m : z ∈ cube K 1) : y' (invFunOn y (cube K 1) (y z)) = y' z := k _ m _ (invFunOn_apply_mem m) (invFunOn_apply_eq m)
  refine ⟨n, fun z a z' b m => k z a z' b (h.level z a z' b (small_mono d le_rfl m)), ?_, fun t => ?_, isBigO_volume_of_eventually_le h.isBigO <| .of_forall fun δ =>
    measureReal_mono (fun z ⟨a, z', b, m, n⟩ => ⟨a, z', b, small_mono d le_rfl m, mt (k z a z' b) n⟩) (volume_sep_ne_top _)⟩
  · rw [← image_congr e, ← image_image (fun t => y' (invFunOn y (cube K 1) t))]; exact h.finite.image _
  · convert h.measurableSet fun s => y' (invFunOn y (cube K 1) s) = t using 1
    exact sep_ext_iff.2 fun z m => by rw [e z m]

theorem mono (h : IsTest N y) (n : M ≠ 0) (d : N ∣ M) : IsTest M y := h.of_dependsOn n d fun _ _ _ _ => id
theorem comp (h : IsTest N y) (f : α → β) : IsTest N fun z => f (y z) := h.of_dependsOn h.ne_zero dvd_rfl fun _ _ _ _ => congrArg f

theorem congr (h : IsTest N y) (e : EqOn y y₁ (cube K 1)) : IsTest N y₁ :=
  h.of_dependsOn h.ne_zero dvd_rfl fun _ a _ b k => by rwa [← e a, ← e b]

theorem pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele K → α i} (n : N ≠ 0) (h : ∀ i, IsTest N (y i)) :
    IsTest N fun z i => y i z := by
  have := Fintype.ofFinite ι
  refine ⟨n, fun z a z' b m => funext fun i => (h i).level z a z' b m,
    (Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun t => ?_,
    isBigO_volume_of_eventually_le (.fun_sum (s := .univ) fun i _ => (h i).isBigO) (.of_forall fun δ => le_trans (measureReal_mono ?_
      (measure_ne_top_of_subset (iUnion_subset fun _ => sep_subset _ _) isCompact_cube.measure_ne_top))
      (measureReal_iUnion_fintype_le fun i => jumps N (y i) δ))⟩
  · convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet_eq (t i))
    ext z; simp +contextual [funext_iff]
  · rintro z ⟨a, z', b, m, n⟩
    obtain ⟨i, n⟩ := ne_iff.1 n
    exact mem_iUnion.2 ⟨i, a, z', b, m, n⟩

theorem prod (h : IsTest N y) (k : IsTest N y') : IsTest N fun z => (y z, y' z) :=
  (pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) h.ne_zero (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    h.ne_zero dvd_rfl fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem of_finite (n : N ≠ 0) (h : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, z' - z ∈ multiples K N → y z' = y z) : IsTest N y := by
  have := isCompact_iff_compactSpace.1 (isCompact_cube (K := K) (r := 1))
  have c : IsLocallyConstant fun z : cube K 1 => y z := (IsLocallyConstant.iff_exists_open _).2 fun z =>
    ⟨(fun z' : cube K 1 => z'.1 - z) ⁻¹' multiples K N, (isOpen_multiples n).preimage (by fun_prop), by simp, fun z' => h z z.2 z' z'.2⟩
  refine ⟨n, fun z a z' b m => h z a z' b m.2, image_eq_range .. ▸ c.range_finite, fun t => ?_, isBigO_volume_of_eventually_le (isBigO_zero ..) (.of_forall fun δ => ?_)⟩
  · convert measurableSet_cube.subtype_image (c.isOpen_fiber t).measurableSet
    ext z; simp [and_comm]
  · simp [eq_empty_of_forall_notMem (s := jumps N y δ) fun z ⟨a, z', b, m, n⟩ => n (h z a z' b m.2)]

theorem const (n : N ≠ 0) (t : α) : IsTest N fun _ : Adele K => t := of_finite n (by simp)

theorem ball (n : N ≠ 0) (c : mixedSpace K) {ρ : ℝ} (p : 0 < ρ) : IsTest N fun z : Adele K => ‖arch z - c‖ ≤ ρ where
  ne_zero := n
  level z _ z' _ m := by rw [show arch z' = arch z by simpa [sub_eq_zero] using m.1]
  finite := toFinite _
  measurableSet_eq t := measurableSet_cube.inter <| (measurableSet_setOfPred.1
    (isClosed_le (f := fun z : Adele K => ‖arch z - c‖) (by fun_prop) continuous_const).measurableSet) (measurableSet_singleton t)
  isBigO := shell c p fun _ _ ⟨a, z', _, m, n⟩ => ⟨a.2, z', m.1, mt propext n⟩

private theorem volume_near_integer_le {ψ : Adele K → ℝ} (c : Continuous ψ) {e : mixedSpace K} (h : ∀ z (t : ℝ), ψ (z + withArch (t • e) 0) = ψ z + t)
    {s : ℝ} (p : 0 < s) (q : s ≤ 1) :
    volume.real {z ∈ cube K 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3} ≤ 2 * volume.real (cube K (1 + ‖e‖)) * s := by
  set S := {z ∈ cube K 1 | ∃ m : ℤ, |ψ z - m| ≤ s / 3}
  have m : MeasurableSet S := measurableSet_cube.inter <| measurableSet_setOfPred.2 <| .exists fun m =>
    measurableSet_setOfPred.1 (isClosed_le (by fun_prop) continuous_const).measurableSet
  let T (k : ℕ) := (· + withArch ((k * s) • e) 0) ⁻¹' S
  have lt {k} (h : k ∈ Finset.range ⌊1 / s⌋₊) : (k + 1) * s ≤ 1 :=
    (le_div_iff₀ p).1 (mod_cast (Nat.le_floor_iff (by positivity)).1 (Finset.mem_range.1 h))
  have sub : ⋃ k ∈ Finset.range ⌊1 / s⌋₊, T k ⊆ cube K (1 + ‖e‖) := iUnion₂_subset fun k l z m => by
    have : ‖(k * s) • e‖ ≤ ‖e‖ := by
      rw [_root_.norm_smul, Real.norm_of_nonneg (by positivity)]; exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [lt l])
    simpa using sub_mem_cube (z' := withArch ((k * s) • e) 0) (s := ‖e‖) m.1 ⟨by rwa [arch_withArch], by simp [mem_integral]⟩
  have dis (j k : ℕ) (l : j < k) (b : k ∈ Finset.range ⌊1 / s⌋₊) : Disjoint (T j) (T k) := by
    refine disjoint_left.2 fun z ⟨_, m, x⟩ ⟨_, n, y⟩ => ?_
    simp only [h, abs_le] at x y
    have l : (j + 1 : ℝ) ≤ k := mod_cast l
    have b := lt b
    have : (0 : ℝ) ≤ j * s := by positivity
    have a : m < n := by rify; nlinarith
    have b : n < m + 1 := by rify; linarith
    omega
  have le := measureReal_mono (μ := volume) sub isCompact_cube.measure_ne_top
  have each (k) : volume (T k) = volume S := measure_preimage_add_right ..
  rw [measureReal_biUnion_finset (fun j a k b n => n.lt_or_gt.elim (dis j k · b) fun l => (dis k j l a).symm)
    (fun _ _ => measurable_add_const _ m) fun k _ => each k ▸ volume_sep_ne_top _] at le
  simp only [show ∀ k, volume.real (T k) = volume.real S from fun k => congrArg ENNReal.toReal (each k), Finset.sum_const, Finset.card_range, nsmul_eq_mul] at le
  have a := (div_lt_iff₀ p).1 (Nat.lt_floor_add_one (1 / s))
  have b : (1 : ℝ) ≤ ⌊1 / s⌋₊ := mod_cast Nat.floor_pos.2 ((one_le_div p).2 q)
  have : 1 ≤ 2 * ⌊1 / s⌋₊ * s := by nlinarith
  grw [← le]; nlinarith [measureReal_nonneg (μ := volume) (s := S)]

theorem floor (n : N ≠ 0) (l : mixedSpace K →L[ℝ] ℝ) {g : Adele K → ℝ}
    (h : ∀ z ∈ integral K, ∀ z' ∈ integral K, z' - z ∈ multiples K N → g z' = g z) : IsTest N fun z => ⌊l (arch z) + g z⌋ := by
  rcases eq_or_ne l 0 with rfl | ne
  · exact of_finite n fun z a z' b m => by simp [h z a.2 z' b.2 m]
  obtain ⟨e, one : l e = 1⟩ := LinearMap.surjective (f := l.toLinearMap) (ContinuousLinearMap.coe_injective.ne ne) 1
  let g' (z) := if z ∈ integral K then g z else 0
  have inv (z z') (m : z' - z ∈ multiples K N) : g' z' = g' z := by
    have : z' ∈ integral K ↔ z ∈ integral K := by simpa using add_mem_cancel_left (y := z) (integral_of_multiple m)
    simp only [g', this]; split_ifs with k
    exacts [h z k z' (this.2 k) m, rfl]
  let ψ (z) := l (arch z) + g' z
  have c : Continuous ψ := (l.continuous.comp continuous_arch).add ((IsLocallyConstant.iff_exists_open g').2 fun z =>
    ⟨(· - z) ⁻¹' multiples K N, (isOpen_multiples n).preimage (by fun_prop), by simp, inv z⟩).continuous
  have lip {z z' δ} (m : z' - z ∈ small K N δ) : |ψ z' - ψ z| ≤ ‖l‖ * δ := by simpa [ψ, inv z z' m.2] using l.le_opNorm_of_le m.1
  refine congr (y := fun z => ⌊ψ z⌋) ⟨n, fun z _ z' _ m => congrArg _ (by simpa [sub_eq_zero] using lip m), ?_,
    fun t => measurableSet_cube.inter (c.measurable.floor (measurableSet_singleton t)), ?_⟩ fun z m => by simp [ψ, g', m.2]
  · rw [← image_image Int.floor]
    exact (Int.floor_mono.map_bddBelow (isCompact_cube.image c).bddBelow).finite_of_bddAbove (Int.floor_mono.map_bddAbove (isCompact_cube.image c).bddAbove)
  have p : 0 < 3 * ‖l‖ := mul_pos three_pos (norm_pos_iff.2 ne)
  refine isBigO_volume_of_eventually_le (((isBigO_refl id _).const_mul_left (3 * ‖l‖)).const_mul_left (2 * volume.real (cube K (1 + ‖e‖)))) ?_
  filter_upwards [Ioc_mem_nhdsGT (one_div_pos.2 p)] with δ ⟨a, b⟩
  refine (measureReal_mono ?_ (volume_sep_ne_top _)).trans (volume_near_integer_le c (e := e) (fun z t => ?_) (mul_pos p a) ((le_div_iff₀' p).1 b))
  · rintro z ⟨a, z', -, m, n⟩
    have := abs_le.1 (lip m)
    rw [id]
    rcases n.lt_or_gt with k | k
    · exact ⟨a, ⌊ψ z⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z)])⟩
    · exact ⟨a, ⌊ψ z'⌋, abs_le.2 (by constructor <;> linarith [Int.floor_lt.1 k, Int.floor_le (ψ z')])⟩
  · simp [ψ, inv z (z + withArch (t • e) 0) (by simp [mem_multiples]), one, add_right_comm]

theorem volume_edge (h : IsTest N y) : ∃ C > 0, ∀ δ > 0, volume.real (edge N y δ) ≤ C * δ := by
  have s := shell (K := K) 0 one_pos (s := edge N fun _ => ()) fun δ z ⟨a, z', m, n⟩ => ⟨a.2, z', m.1, fun k =>
    n ⟨⟨by simpa [a.1] using k, by simpa using add_mem (integral_of_multiple m.2) a.2⟩, rfl⟩⟩
  obtain ⟨C, p, k⟩ := (isBigO_volume_of_eventually_le (s := edge N y) (h.isBigO.add s) (.of_forall fun δ => le_trans (measureReal_mono
    (fun z ⟨a, z', m, n⟩ => (em (z' ∈ cube K 1)).imp (fun b => ⟨a, z', b, m, by tauto⟩) fun b => ⟨a, z', m, by tauto⟩)
    (measure_union_ne_top (volume_sep_ne_top _) (volume_sep_ne_top _))) (measureReal_union_le (jumps N y δ) (edge N (fun _ => ()) δ)))).exists_pos
  obtain ⟨ε, q : 0 < ε, k⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 k.bound
  refine ⟨max C (volume.real (cube K 1) / ε), by positivity, fun δ a => ?_⟩
  rcases le_total δ ε with l | l
  · grw [← le_max_left]; simpa [abs_of_nonneg, a.le] using k ⟨a, l⟩
  · grw [← le_max_right, ← l, div_mul_cancel₀ _ q.ne']; exact measureReal_mono (sep_subset ..) isCompact_cube.measure_ne_top

theorem null_frontier (h : IsTest N y) (P : α → Prop) : volume (frontier {z ∈ cube K 1 | P (y z)}) = 0 := by
  have sub (δ) (p : 0 < δ) : frontier {z ∈ cube K 1 | P (y z)} ⊆ edge N y δ := fun z m => by
    have n := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds h.ne_zero p)
    rw [frontier_eq_closure_inter_closure] at m
    obtain ⟨a, a₁, a₂⟩ := mem_closure_iff_nhds.1 m.1 _ n
    obtain ⟨b, b₁, b₂⟩ := mem_closure_iff_nhds.1 m.2 _ n
    refine ⟨closure_minimal (sep_subset ..) isCompact_cube.isClosed m.1, ?_⟩
    by_cases k : P (y z)
    exacts [⟨b, b₁, fun e => b₂ ⟨e.1, e.2 ▸ k⟩⟩, ⟨a, a₁, fun e => k (e.2 ▸ a₂.2)⟩]
  obtain ⟨C, p, k⟩ := h.volume_edge
  rw [← measureReal_eq_zero_iff (measure_ne_top_of_subset (sub 1 one_pos) (volume_sep_ne_top _))]
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun ε q => (measureReal_mono (sub _ (div_pos q p)) (volume_sep_ne_top _)).trans
    ((k _ (div_pos q p)).trans_eq (mul_div_cancel₀ _ p.ne'))) measureReal_nonneg

end IsTest

theorem closure_edge (n : N ≠ 0) (p : 0 < δ) : closure (edge N y δ) ⊆ edge N y (δ + δ) := fun z m => by
  have near := (continuous_sub_right z).tendsto' z 0 (sub_self z) (small_mem_nhds n p)
  obtain ⟨a, l : a - z ∈ small K N δ, -, b, k, ne⟩ := mem_closure_iff_nhds.1 m _ near
  refine ⟨closure_minimal (fun _ h => h.1) (isCompact_cube (r := 1)).isClosed m, ?_⟩
  by_cases e : y a = y z
  exacts [⟨b, by simpa using add_mem_small k l, e ▸ ne⟩, ⟨a, small_mono dvd_rfl (by linarith) l, fun h => e h.2⟩]

end GaussianFoundations.Ideles

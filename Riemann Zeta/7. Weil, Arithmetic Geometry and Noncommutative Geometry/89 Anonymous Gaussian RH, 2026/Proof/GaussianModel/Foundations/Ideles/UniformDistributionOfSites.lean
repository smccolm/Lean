-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.Boxes

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α β : Type*} {N j : ℕ} {y : Adele K → α} {x : Idele K} {z : Adele K} {a b : K} {v : Place K}

theorem integral_at_iff : ‖ev v (x.1 * algebraMap K _ a)‖ ≤ 1 ↔ v.valuation K a ≤ WithZero.exp (ord v x) := by
  rw [map_mul, norm_mul, norm_ev, zpow_neg, inv_mul_le_one₀ (zpow_pos (pnorm_pos v) _), ev_algebraMap, norm_le_zpow_iff, valued_algebraMap]

private theorem arch_site : arch (site (x * primeIdele v ^ j) z a) = arch (site x z a) := by simp [site]

private theorem ev_site {v'} (h : v' ≠ v) : ev v' (site (x * primeIdele v ^ j) z a) = ev v' (site x z a) := by simp [site, ev_primeIdele_ne h]

theorem mem_box_prime (v : Place K) (j : ℕ) (m : z ∈ cube K 1) :
    a ∈ box x z ↔ a ∈ box (x * primeIdele v ^ j) z ∧ v.valuation K a ≤ WithZero.exp (ord v x) := by
  have key (x : Idele K) : ‖ev v (site x z a)‖ ≤ 1 ↔ ‖ev v (x.1 * algebraMap K _ a)‖ ≤ 1 := by
    rw [site, map_add, ← mem_integers, ← mem_integers, add_mem_cancel_left (mem_integers.2 (m.2 v))]
  rw [← integral_at_iff, mem_box, mem_box]
  refine ⟨fun h => ⟨⟨by rw [arch_site]; exact h.1, fun v' => ?_⟩, (key x).1 (h.2 v)⟩, fun h => ⟨by rw [← arch_site]; exact h.1.1, fun v' => ?_⟩⟩ <;>
    rcases eq_or_ne v' v with rfl | n
  · rw [key, Units.val_mul, mul_right_comm, map_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ((key x).1 (h.2 _))
    rw [Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' _).le)
  · rw [ev_site n]; exact h.2 v'
  · exact (key x).2 h.2
  · rw [← ev_site n]; exact h.1.2 v'

theorem IsTest.site_prime (t : IsTest N y) (n : ‖(N : v.adicCompletion K)‖ = 1) (m : z ∈ cube K 1) (h : a ∈ box x z) :
    y (site (x * primeIdele v ^ j) z a) = y (site x z a) := by
  have k := mem_box.1 ((mem_box_prime v j m).1 h).1
  refine t.level _ (mem_box.1 h) _ k ⟨by simp [arch_site], fun v' => ?_⟩
  rcases eq_or_ne v' v with rfl | ne
  · rw [n]; exact sub_mem k.2 (mem_box.1 h).2 _
  · simp [ev_site ne]

theorem mem_bubble (h : a ∈ box (x * primeIdele v ^ j) z) : b ∈ box x (site (x * primeIdele v ^ j) z a) ↔
    a + b ∈ box (x * primeIdele v ^ j) z ∧ v.valuation K b ≤ WithZero.exp (ord v x) := by
  rw [mem_box_prime v j (mem_box.1 h), mem_box_site]

theorem bubble_eq (h : a ∈ box (x * primeIdele v ^ j) z) :
    {b ∈ box (x * primeIdele v ^ j) z | v.valuation K (b - a) ≤ WithZero.exp (ord v x)} =
      (box x (site (x * primeIdele v ^ j) z a)).map (Equiv.addLeft a).toEmbedding := by
  ext b
  rw [Finset.mem_map_equiv, mem_bubble h]; simp [neg_add_eq_sub]

theorem IsTest.site_bubble (t : IsTest N y) (n : ‖(N : v.adicCompletion K)‖ = 1) (h : a ∈ box (x * primeIdele v ^ j) z)
    (k : b ∈ box x (site (x * primeIdele v ^ j) z a)) :
    y (site (x * primeIdele v ^ j) z (a + b)) = y (site x (site (x * primeIdele v ^ j) z a) b) := by
  rw [← site_site, t.site_prime n (mem_box.1 h) k]

variable (x) in
/-- `(finite_sites (isCompact_cube (r := 2)) x 0).toFinset`, as used in `Ideles.mem_differences`, `Ideles.box_subset`. -/
def differences : Finset K := (finite_sites (isCompact_cube (r := 2)) x 0).toFinset

theorem mem_differences : a ∈ differences x ↔ x.1 * algebraMap K _ a ∈ cube K 2 := by simp [differences, site]

theorem box_subset (m : z ∈ cube K 1) : box x z ⊆ differences x :=
  fun _ h => mem_differences.2 (by simpa using sub_mem_of_box h (zero_mem_box.2 m))

/-- Conditions for uniform distribution of sites with fields `finite`, `measurableSet`. See `Ideles.IsStep.pi`. -/
structure IsStep (F : Adele K → β) : Prop where
  finite : (F '' cube K 1).Finite
  measurableSet : ∀ z ∈ cube K 1, MeasurableSet {z' ∈ cube K 1 | F z' = F z}

theorem IsStep.of_dependsOn {F : Adele K → β} (h : IsStep y) (k : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, y z' = y z → F z' = F z) : IsStep F := by
  obtain ⟨S, sub, f, e⟩ := (exists_subset_image_finite_and (p := (· = y '' cube K 1))).1 ⟨_, Subset.rfl, h.finite, rfl⟩
  refine ⟨(f.image F).subset (image_subset_iff.2 fun z m => ?_), fun z _ => ?_⟩
  · obtain ⟨s, p, q⟩ := e.ge ⟨z, m, rfl⟩
    exact ⟨s, p, k z m s (sub p) q⟩
  convert (f.sep (F · = F z)).measurableSet_biUnion fun s m => h.measurableSet s (sub m.1)
  refine Subset.antisymm (fun z' m => ?_) (iUnion₂_subset fun s p z' m => ⟨m.1, (k s (sub p.1) z' m.1 m.2).trans p.2⟩)
  obtain ⟨s, p, q⟩ := e.ge ⟨z', m.1, rfl⟩
  exact mem_iUnion₂.2 ⟨s, ⟨p, (k z' m.1 s (sub p) q).trans m.2⟩, m.1, q.symm⟩

theorem IsTest.isStep (t : IsTest N y) : IsStep y := ⟨t.finite, fun _ _ => t.measurableSet_eq _⟩
theorem IsStep.comp (h : IsStep y) (f : α → β) : IsStep fun z => f (y z) := h.of_dependsOn fun _ _ _ _ => congrArg f

theorem IsStep.pi {ι : Type*} [Finite ι] {α : ι → Type*} {y : ∀ i, Adele K → α i} (h : ∀ i, IsStep (y i)) : IsStep fun z i => y i z := by
  refine ⟨(Finite.pi' fun i => (h i).finite).subset (image_subset_iff.2 fun z m i => ⟨z, m, rfl⟩), fun z m => ?_⟩
  convert (measurableSet_cube (r := 1)).inter (.iInter fun i => (h i).measurableSet z m)
  ext z; simp +contextual [funext_iff]

theorem IsStep.prod {y' : Adele K → β} (h : IsStep y) (k : IsStep y') : IsStep fun z => (y z, y' z) :=
  (IsStep.pi (y := fun (b : Bool) z => cond b (Sum.inl (y z)) (.inr (y' z))) (Bool.rec (k.comp _) (h.comp _))).of_dependsOn
    fun _ _ _ _ e => Prod.ext (Sum.inl.inj (congrFun e true)) (Sum.inr.inj (congrFun e false))

theorem IsTest.isStep_of_box (t : IsTest N y) (x : Idele K) {F : Adele K → β} (h : ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1,
    box x z' = box x z → (∀ a ∈ box x z, y (site x z' a) = y (site x z a)) → F z' = F z) : IsStep F := by
  let Y (z) : Option α := if z ∈ cube K 1 then y z else none
  have m : ∀ o, MeasurableSet {z | Y z = o}
    | none => by simpa [Y] using (measurableSet_cube (K := K) (r := 1)).mem.not
    | some s => by simpa [Y] using t.measurableSet_eq s
  have step (a : differences x) : IsStep fun z => Y (site x z a) :=
    ⟨((t.finite.image some).insert none).subset (image_subset_iff.2 fun z _ => by
      simp only [Y, mem_preimage]; split_ifs with k
      exacts [.inr ⟨_, ⟨_, k, rfl⟩, rfl⟩, .inl rfl]), fun z _ => measurableSet_cube.inter ((continuous_site x a).measurable (m _))⟩
  refine (IsStep.pi step).of_dependsOn fun z p z' q e => ?_
  have key {z z' a} (p : z ∈ cube K 1) (e : (fun a : differences x => Y (site x z' a)) = fun a : differences x => Y (site x z a)) (k : a ∈ box x z) :
      a ∈ box x z' ∧ y (site x z' a) = y (site x z a) := by simpa [Y, mem_box, mem_box.1 k] using congrFun e ⟨a, box_subset p k⟩
  exact h z p z' q (Finset.ext fun a => ⟨fun k => (key q e.symm k).1, fun k => (key p e k).1⟩) fun a k => (key p e k).2

theorem isStep_box (x : Idele K) : IsStep (box x) := (IsTest.const one_ne_zero ()).isStep_of_box x fun _ _ _ _ e _ => e

theorem IsStep.integrableOn_mul {F f : Adele K → ℝ} (h : IsStep F) (i : IntegrableOn f (cube K 1)) : IntegrableOn (fun z => F z * f z) (cube K 1) := by
  refine ((integrableOn_finite_biUnion (t := fun r => {z ∈ cube K 1 | F z = r}) h.finite).2 (forall_mem_image.2 fun z m => ?_)).mono_set
    fun z m => mem_iUnion₂.2 ⟨F z, ⟨z, m, rfl⟩, m, rfl⟩
  exact IntegrableOn.congr_fun ((i.mono_set (sep_subset ..)).const_mul (F z)) (fun z' k => by simp [k.2]) (h.measurableSet z m)

theorem integrable_law_iff {f : Adele K → ℝ} : Integrable f (law K) ↔ IntegrableOn f (cube K 1) :=
  integrable_inv_smul_measure (Measure.measure_pos_of_mem_nhds _ (cube_mem_nhds one_pos)).ne' isCompact_cube.measure_ne_top

theorem IsStep.integrable {F : Adele K → ℝ} (h : IsStep F) : Integrable F (law K) :=
  integrable_law_iff.2 (by simpa using h.integrableOn_mul (integrable_law_iff.1 (integrable_const 1)))

theorem integral_site (x : Idele K) {f : Adele K → ℝ} (i : Integrable f (law K)) :
    Integrable (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) (law K) ∧
      ∫ z, (∑ a ∈ box x z, f (site x z a)) / (box x z).card ∂law K = ∫ z, f z ∂law K := by
  let F (a : K) := (cube K 1).indicator fun z => (if -a ∈ box x z then ((box x z).card : ℝ)⁻¹ else 0) * f z
  have int (a) : Integrable (F a) := (integrable_indicator_iff measurableSet_cube).2
    (((isStep_box x).comp fun X => if -a ∈ X then (X.card : ℝ)⁻¹ else 0).integrableOn_mul (integrable_law_iff.1 i))
  have int' (a) : Integrable fun z => F a (site x z a) := (int a).comp_add_right _
  have left : (cube K 1).indicator (fun z => (∑ a ∈ box x z, f (site x z a)) / (box x z).card) = fun z => ∑ a ∈ differences x, F a (site x z a) := by
    ext z
    simp only [F, indicator_apply, ← mem_box, mem_box_site, add_neg_cancel, zero_mem_box, card_box_site]
    split_ifs with m
    · rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 (box_subset m), ← Finset.mul_sum, div_eq_inv_mul]
    · simp
  have right : (cube K 1).indicator f = fun z => ∑ a ∈ differences x, F a z := by
    ext z
    rw [Finset.sum_equiv (.neg K) (t := differences x) (g := fun a => F (-a) z) (by simp [mem_differences, cube]) (by simp)]
    by_cases m : z ∈ cube K 1
    · simp [F, m, Finset.inter_eq_right.2 (box_subset m), Finset.ne_empty_of_mem (zero_mem_box.2 m)]
    · simp [F, m]
  constructor
  · rw [integrable_law_iff, ← integrable_indicator_iff measurableSet_cube, left]; exact integrable_finsetSum _ fun a _ => int' a
  simp only [law, ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator measurableSet_cube]
  rw [left, right, integral_finsetSum _ fun a _ => int' a, integral_finsetSum _ fun a _ => int a]
  simp only [site, integral_add_right_eq_self]

end GaussianFoundations.Ideles

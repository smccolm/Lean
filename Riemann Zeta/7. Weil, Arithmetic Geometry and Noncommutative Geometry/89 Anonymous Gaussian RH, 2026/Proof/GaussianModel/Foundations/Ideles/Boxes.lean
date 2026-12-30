-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.SiteEquidistribution
import GaussianModel.Foundations.Ideles.TestFunctions
import GaussianModel.Foundations.Ideles.Main

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Set Module MeasureTheory
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α : Type*} {N : ℕ} {y : Adele K → α} {x u : Idele K} {z z' : Adele K} {a b : K} {δ ε : ℝ}

/-- `(finite_sites (isCompact_cube (r := 1)) x z).toFinset`, as used in `Ideles.mem_box`, `Ideles.card_box`. -/
def box (x : Idele K) (z : Adele K) : Finset K := (finite_sites (isCompact_cube (r := 1)) x z).toFinset

theorem mem_box : a ∈ box x z ↔ site x z a ∈ cube K 1 := Finite.mem_toFinset _
@[simp] theorem zero_mem_box : 0 ∈ box x z ↔ z ∈ cube K 1 := by simp [mem_box]

theorem mem_box_site : b ∈ box x (site x z a) ↔ a + b ∈ box x z := by simp [mem_box]

theorem card_box_site : (box x (site x z a)).card = (box x z).card := Finset.card_equiv (.addLeft a) fun _ => mem_box_site

theorem mem_box_diag {b : Kˣ} : a ∈ box (x * diag b) z ↔ b * a ∈ box x z := by simp [mem_box, site_mul_diag]

theorem sub_mem_of_box (p : a ∈ box x z) (q : b ∈ box x z) : x.1 * algebraMap K _ (a - b) ∈ cube K 2 := by
  rw [← site_sub x z, ← one_add_one_eq_two]; exact sub_mem_cube (mem_box.1 p) (mem_box.1 q)

theorem mem_cube_of_small {r : ℝ} (h : z' - z ∈ small K N 0) (m : z ∈ cube K r) : z' ∈ cube K r := by
  simpa using sub_mem_cube m (small_subset_cube (neg_mem_small.2 h))

theorem site_sub_site (m : z ∈ cube K 1) (h : a ∈ box x z) (p : u.1 - 1 ∈ small K N δ) (q : z' - z ∈ small K N ε) :
    site (u * x) z' a - site x z a ∈ small K N (δ * 2 + ε) := by
  convert add_mem_small (mul_mem_small p (sub_mem_of_box h (zero_mem_box.2 m))) q using 1
  simp [site]; ring

theorem box_level (m : z ∈ cube K 1) (h : u ∈ level K N) : box (u * x) z = box x z := by
  have key (x u) (h : u ∈ level K N) : box x z ⊆ box (u * x) z := fun a k => mem_box.2 <| mem_cube_of_small (N := N)
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small])) (mem_box.1 k)
  exact subset_antisymm (by simpa using key (u * x) u⁻¹ (inv_mem h)) (key x u h)

theorem IsTest.site_level (t : IsTest N y) (m : z ∈ cube K 1) (h : u ∈ Ideles.level K N) (k : a ∈ box x z) : y (site (u * x) z a) = y (site x z a) :=
  t.level _ (mem_box.1 k) _ (mem_box.1 (by rwa [box_level m h]))
    (by simpa using site_sub_site (z' := z) (ε := 0) m k (sub_one_of_level h) (by simp [small]))

theorem ncard_sites (P : Adele K → Prop) [DecidablePred fun a => P (site x z a)] :
    (site x z ⁻¹' {s ∈ cube K 1 | P s}).ncard = {a ∈ box x z | P (site x z a)}.card := by
  rw [← ncard_coe_finset]; simp [mem_box]

theorem card_box : (box x z).card = (site x z ⁻¹' cube K 1).ncard := (ncard_eq_toFinset_card _ _).symm

theorem null_frontier_cube : volume (frontier (cube K 1)) = 0 := by
  simpa using (IsTest.const (K := K) one_ne_zero ()).null_frontier fun _ => True

theorem card_box_near (p : 0 < ε) : ∀ᶠ x in fine K, ∀ z, |inorm x * (box x z).card - volume.real (cube K 1)| < ε := by
  simpa only [card_box] using sites_near isCompact_cube Subset.rfl (null_frontier_cube (K := K)) p

variable (K) in
theorem card_box_bounds : ∀ᶠ x in fine K, ∀ z,
    volume.real (cube K 1) / 2 ≤ inorm x * (box x z).card ∧ inorm x * (box x z).card ≤ 2 * volume.real (cube K 1) :=
  (card_box_near (half_pos (volume_cube_pos K one_pos))).mono fun x h z => by constructor <;> linarith [abs_lt.1 (h z)]

variable (K) in
/-- `ProbabilityTheory.cond volume (cube K 1)`, as used in `Ideles.law_real`, `Ideles.ae_mem_cube`. -/
def law : Measure (Adele K) := ProbabilityTheory.cond volume (cube K 1)

instance : IsProbabilityMeasure (law K) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite (Measure.measure_pos_of_mem_nhds _ (cube_mem_nhds one_pos)).ne' isCompact_cube.measure_ne_top

theorem ae_mem_cube : ∀ᵐ z ∂law K, z ∈ cube K 1 := ProbabilityTheory.ae_cond_mem measurableSet_cube

theorem law_real (s : Set (Adele K)) : (law K).real s = volume.real (cube K 1 ∩ s) / volume.real (cube K 1) := by
  simp [Measure.real, law, ProbabilityTheory.cond_apply measurableSet_cube, div_eq_inv_mul]

theorem proportion_near {P : Adele K → Prop} [DecidablePred P] (null : volume (frontier {s ∈ cube K 1 | P s}) = 0) (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |{a ∈ box x z | P (site x z a)}.card / ((box x z).card : ℝ) - (law K).real {s | P s}| < ε := by
  have t : Tendsto Prod.fst (fine K ×ˢ 𝓟 (univ : Set (Adele K))) (fine K) := tendsto_fst
  have a := tendsto_sites (isCompact_cube (r := 1)) (U := {s ∈ cube K 1 | P s}) (fun _ h => h.1) null t Prod.snd
  have b := tendsto_sites (isCompact_cube (r := 1)) Subset.rfl null_frontier_cube t Prod.snd
  have c := Metric.tendsto_nhds.1 (a.div b (volume_cube_pos K one_pos).ne') ε p
  simp only [Pi.div_apply, mul_div_mul_left _ _ (inorm_pos _).ne', ncard_sites, ← card_box, Real.dist_eq, eventually_prod_principal_iff,
    mem_univ, true_imp_iff] at c
  rw [law_real, inter_ofPred_eq_sep]
  exact c

theorem IsTest.proportion_near (t : IsTest N y) (P : α → Prop) [DecidablePred P] (p : 0 < ε) :
    ∀ᶠ x in fine K, ∀ z, |{a ∈ box x z | P (y (site x z a))}.card / ((box x z).card : ℝ) - (law K).real {s | P (y s)}| < ε :=
  Ideles.proportion_near (P := fun s => P (y s)) (t.null_frontier P) p

/-- Construction for boxes used in `Ideles.mem_exceptions`, `Ideles.IsTest.card_exceptions`. -/
def exceptions (y : Adele K → α) (x : Idele K) (z : Adele K) (x' : Idele K) (z' : Adele K) : Finset K :=
  {a ∈ box x z ∪ box x' z' | ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a))}

theorem mem_exceptions {x' : Idele K} : a ∈ exceptions y x z x' z' ↔
    (a ∈ box x z ∨ a ∈ box x' z') ∧ ¬(a ∈ box x z ∧ a ∈ box x' z' ∧ y (site x z a) = y (site x' z' a)) := by
  rw [exceptions, Finset.mem_filter, Finset.mem_union]

theorem inorm_le_of_small (h : u.1 - 1 ∈ small K N δ) (l : δ ≤ 1) : inorm u ≤ 2 ^ finrank ℚ K := by
  have := sub_mem_cube (z' := -1) (s := 1) (cube_mono l (small_subset_cube h)) ⟨by simp, neg_mem (one_mem _)⟩
  rw [sub_neg_eq_add, sub_add_cancel, one_add_one_eq_two] at this
  simpa using inorm_le this ∅

theorem IsTest.card_exceptions (t : IsTest N y) : ∃ C > 0, ∀ δ > 0, δ ≤ 1 → ∀ᶠ x in fine K, ∀ z ∈ cube K 1, ∀ z' ∈ cube K 1, ∀ u : Idele K,
    z' - z ∈ small K N δ → u.1 - 1 ∈ small K N δ → u⁻¹.1 - 1 ∈ small K N δ →
      ((exceptions y x z (u * x) z').card : ℝ) ≤ C * δ * (box x z).card := by
  obtain ⟨C, p, h⟩ := t.volume_edge
  have vol := volume_cube_pos K one_pos
  refine ⟨(1 + 2 ^ finrank ℚ K) * (7 * C) / (volume.real (cube K 1) / 2), by positivity, fun δ q l => ?_⟩
  have c : IsCompact (closure (edge N y (δ * 2 + δ))) := (isCompact_cube (r := 1)).closure_of_subset fun _ m => m.1
  obtain ⟨ε, e, few⟩ := eventually_fine.1 (sites_lt (t := 7 * C * δ) c <|
    ((measureReal_mono (closure_edge t.ne_zero (by positivity)) (volume_sep_ne_top _)).trans (h _ (by positivity))).trans_lt (by linarith [mul_pos p q]))
  filter_upwards [card_box_bounds K, tendsto_inorm.eventually_le_const e,
    (tendsto_inorm.const_mul _).eventually_le_const (show (2 : ℝ) ^ finrank ℚ K * 0 < ε by simpa)] with x big l₁ l₂ z m z' m' u near a b
  have f₁ := (few x l₁ z).le
  have f₂ := (few (u * x) (by have := inorm_pos x; grw [map_mul, inorm_le_of_small a l, l₂]) z').le
  have sub : (exceptions y x z (u * x) z' : Set K) ⊆
      site x z ⁻¹' closure (edge N y (δ * 2 + δ)) ∪ site (u * x) z' ⁻¹' closure (edge N y (δ * 2 + δ)) := fun s k => by
    obtain ⟨k | k, n⟩ := mem_exceptions.1 k
    · exact .inl (subset_closure ⟨mem_box.1 k, _, site_sub_site m k a near, fun e => n ⟨k, mem_box.2 e.1, e.2.symm⟩⟩)
    · exact .inr (subset_closure ⟨mem_box.1 k, site x z s,
        by simpa using site_sub_site m' k b (neg_sub z' z ▸ neg_mem_small.2 near), fun e => n ⟨mem_box.2 e.1, k, e.2⟩⟩)
  have le := (ncard_le_ncard sub ((finite_sites c _ _).union (finite_sites c _ _))).trans (ncard_union_le ..)
  rw [ncard_coe_finset] at le
  replace f₂ := mul_le_mul (inorm_le_of_small b l) f₂ (mul_nonneg (inorm_pos _).le (Nat.cast_nonneg _)) (by positivity)
  rw [← mul_assoc, ← map_mul, inv_mul_cancel_left] at f₂
  have pos := inorm_pos x
  refine le_of_mul_le_mul_left ?_ pos
  grw [mul_left_comm, ← (big z).1, le, Nat.cast_add, mul_add, f₁, f₂]
  field_simp; rfl

theorem archIdele_mul_sub_one {y : (mixedEmbedding.mixedSpace K)ˣ} (h : ‖y.1 - 1‖ ≤ δ) (m : u ∈ level K N) :
    (archIdele y * u).1 - 1 ∈ small K N δ := by
  rw [mem_level] at m; exact ⟨by simpa [m.1] using h, fun v => by simpa using (m.2 v).2⟩

end GaussianFoundations.Ideles

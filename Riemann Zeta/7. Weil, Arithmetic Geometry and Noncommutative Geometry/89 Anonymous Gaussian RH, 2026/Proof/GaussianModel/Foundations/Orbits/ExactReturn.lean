-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology Set MeasureTheory Metric Subgroup
open scoped ENNReal
variable {Z : Flow} {H : Subgroup Z} {r L : ℝ} {π : Z}

variable (Z) in
/-- `∀ u : Z, (∀ n : ℕ, dist (u ^ n) 1 < r) → u = 1`, as used in `Orbits.no_short`, `Orbits.mem_of_near`. -/
def Small (r : ℝ) : Prop := ∀ u : Z, (∀ n : ℕ, dist (u ^ n) 1 < r) → u = 1

theorem exists_small (lie : Z.Lie) : ∃ r > 0, Small Z r := by
  obtain ⟨V, v, h⟩ := lie
  obtain ⟨r, p, sub⟩ := Metric.mem_nhds_iff.1 v
  refine ⟨r, p, fun u k => zpowers_eq_bot.1 (h _ ?_)⟩
  rintro _ ⟨n | n, rfl⟩ <;> apply sub
  · simpa using k n
  · rw [mem_ball, ← dist_inv_inv]; simpa using k _

theorem no_short (small : Small Z r) (le : 2 * r ≤ L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → dist u 1 < r) (u) (m : u ∈ H) (l : |Z.pos u| ≤ L) : u = 1 :=
  small u fun n => by
    induction n with
    | zero => simpa using dist_nonneg.trans_lt (h u m l)
    | succ n ih =>
      refine h _ (pow_mem m _) ?_
      have := (Z.abs_pos_sub_le _ _).trans (Z.dist_mul_mul_le (u ^ n) u 1 1)
      rw [mul_one, Z.pos_one, sub_zero, ← pow_succ] at this
      linarith [h u m l]

theorem exists_period (L₀ : 0 < L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → u = 1) (ne : H ≠ ⊥) : ∃ τ, L < Z.pos τ ∧ H = zpowers τ := by
  let A : AddSubgroup ℝ := (H.map Z.posHom).toAddSubgroup'
  have mem t : t ∈ A ↔ ∃ u ∈ H, Z.pos u = t := .rfl
  obtain ⟨a, e⟩ := AddSubgroup.cyclic_of_isolated_zero (H := A) L₀ <| Set.disjoint_left.2 fun t m ⟨p, q⟩ => by
    obtain ⟨u, n, rfl⟩ := (mem t).1 m
    simp [h u n (by rw [abs_of_pos p]; exact q.le)] at p
  rw [← AddSubgroup.zmultiples_eq_closure, ← zmultiples_abs] at e
  obtain ⟨τ, m, p⟩ := (mem |a|).1 (by simp [e])
  have : H = zpowers τ := le_antisymm (fun u n => by
    obtain ⟨k, q⟩ := AddSubgroup.mem_zmultiples_iff.1 (e ▸ (mem _).2 ⟨u, n, rfl⟩)
    exact ⟨k, div_eq_one.1 (h _ (div_mem (zpow_mem m _) n) (by simp [← q, p, L₀.le]))⟩) (zpowers_le.2 m)
  exact ⟨τ, lt_of_not_ge fun l => ne (by rw [this, zpowers_eq_bot]; exact h τ m (by simpa [p] using l)), this⟩

theorem mem_of_near [IsMulCommutative Z] (small : Small Z r) (le : 3 * r ≤ L) (h : ∀ u ∈ H, |Z.pos u| ≤ L → u = 1)
    (near : ∀ k : ℕ, ∃ u ∈ H, dist (π ^ k) u < r) : π ∈ H := by
  choose u m d using near
  have p k := abs_le.1 ((Z.abs_pos_sub_le _ _).trans (d k).le)
  have e k : u k = u 1 ^ k := by
    induction k with
    | zero => rw [pow_zero]; exact h _ (m 0) (by have := p 0; simp only [pow_zero, Z.pos_one] at this; grind)
    | succ k ih =>
      rw [pow_succ, ← ih, ← div_eq_one]
      refine h _ (div_mem (m _) (mul_mem (m _) (m _))) ?_
      have a := p (k + 1); have b := p k; have c := p 1
      rw [pow_add, Z.pos_mul] at a
      rw [Z.pos_div, Z.pos_mul, abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]
  convert m 1
  refine mul_inv_eq_one.1 (small _ fun n => ?_)
  rw [Commute.mul_pow (mul_comm' _ _), inv_pow, ← e, ← dist_mul_right _ _ (u n)]
  simpa using d n

variable {Ω : Type*} [MeasurableSpace Ω]

theorem measure_no_difference (μ : Measure Ω) {B : ℕ → Set Ω} {ε} (h : ∀ j, μ (B j) ≤ ε) : μ {v | ∃ k, ∀ j, v ∈ B j ∨ v ∈ B (k + j)} ≤ 4 * ε := by
  let S (K : ℕ) := {v | ∃ k ≤ K, ∀ j, v ∈ B j ∨ v ∈ B (k + j)}
  refine le_trans (measure_mono (t := ⋃ K, S K) fun v ⟨k, e⟩ => mem_iUnion.2 ⟨k, k, le_rfl, e⟩) ?_
  rw [Monotone.measure_iUnion (s := S) fun _ _ l v ⟨k, m, e⟩ => ⟨k, m.trans l, e⟩]
  refine iSup_le fun K => (ENNReal.mul_le_mul_iff_right (a := (K + 1 : ℕ)) (by simp) (by simp)).1 ?_
  let f j : Ω → ℝ≥0∞ := (toMeasurable μ (B j)).indicator 1
  have m j : Measurable (f j) := measurable_one.indicator (measurableSet_toMeasurable ..)
  refine le_trans ?_ ((mul_meas_ge_le_lintegral (μ := μ) (f := fun v => 2 * ∑ j ∈ .range (2 * (K + 1)), f j v) (by fun_prop) (K + 1 : ℕ)).trans ?_)
  · refine mul_le_mul_right (measure_mono (s := S K) fun v ⟨k, l, e⟩ => ?_) _
    calc _ = ∑ _ ∈ Finset.range (K + 1), (1 : ℝ≥0∞) := by simp
      _ ≤ ∑ j ∈ Finset.range (K + 1), (f j v + f (k + j) v) := Finset.sum_le_sum fun j _ => by
          obtain e | e := e j <;> simp [f, subset_toMeasurable μ _ e]
      _ ≤ _ := by
          rw [Finset.sum_add_distrib, two_mul]
          refine add_le_add (Finset.sum_le_sum_of_subset (by simp)) (le_trans ?_ (Finset.sum_le_sum_of_subset (s := .range (k + (K + 1))) (by simp; omega)))
          rw [Finset.sum_range_add _ k]; exact le_add_self
  · rw [lintegral_const_mul _ (by fun_prop), lintegral_finsetSum _ fun j _ => m j]
    calc _ ≤ 2 * ∑ _ ∈ Finset.range (2 * (K + 1)), ε := by gcongr with j; simpa [f] using h j
      _ = _ := by simp; ring

theorem tendsto_union {P : Type*} {l : Filter P} {μ : P → Measure Ω} {A B C : P → Set Ω} (a : Tendsto (fun p => μ p (A p)) l (𝓝 0))
    (b : Tendsto (fun p => μ p (B p)) l (𝓝 0)) (sub : ∀ p, C p ⊆ A p ∪ B p) : Tendsto (fun p => μ p (C p)) l (𝓝 0) :=
  tendsto_nhds_bot_mono' (by simpa using a.add b) fun p => (measure_mono (sub p)).trans (measure_union_le ..)

theorem tendsto_periodic [IsMulCommutative Z] (lie : Z.Lie) {P : Type*} {l : Filter P} {μ : P → Measure Ω} {H : Ω → Subgroup Z} {π : P → Z}
    (ne : ∀ p, π p ≠ 1) (free : ∀ u ≠ 1, ∃ V ∈ 𝓝 u, Tendsto (μ · {v | ∃ z ∈ V, z ∈ H v}) l (𝓝 0))
    (near : ∀ r > 0, ∀ ε > 0, ∀ᶠ p in l, ∀ j : ℕ, μ p {v | ¬∃ u ∈ H v, dist (π p ^ (j + 1)) u < r} ≤ ε) (L : ℝ) :
    Tendsto (fun p => μ p {v | ¬∃ τ, L < Z.pos τ ∧ H v = zpowers τ ∧ π p ∈ H v}) l (𝓝 0) := by
  obtain ⟨r, r₀, small⟩ := exists_small lie
  obtain ⟨M, LM, rM⟩ := exists_ge_ge L (3 * r)
  have one {K : Set Z} (c : IsCompact K) (n : 1 ∉ K) : Tendsto (μ · {v | ∃ z ∈ K, z ∈ H v}) l (𝓝 0) :=
    c.induction_on (p := fun K => Tendsto (μ · {v | ∃ z ∈ K, z ∈ H v}) l (𝓝 0)) (by simpa using tendsto_const_nhds)
      (fun _ _ s t => tendsto_union t t fun _ _ ⟨z, m, e⟩ => .inl ⟨z, s m, e⟩)
      (fun _ _ a b => tendsto_union a b fun _ _ ⟨z, m, e⟩ => m.imp (⟨z, ·, e⟩) (⟨z, ·, e⟩))
      fun u m => (free u (ne_of_mem_of_not_mem m n)).imp fun _ h => ⟨mem_nhdsWithin_of_mem_nhds h.1, h.2⟩
  have two : Tendsto (fun p => μ p {v | ¬∀ k : ℕ, ∃ u ∈ H v, dist (π p ^ k) u < r}) l (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε pos => (near _ (half_pos r₀) (ε / 4) (by simpa using pos.ne')).mono fun p h => ?_
    refine (measure_mono fun v n => ?_).trans ((measure_no_difference _ h).trans ENNReal.mul_div_le)
    refine (not_forall.1 n).imp fun k n j => not_and_or.1 fun ⟨⟨u, m, a⟩, u', m', b⟩ => n ⟨_, mul_mem m' (inv_mem m), ?_⟩
    have := Z.dist_mul_mul_le (π p ^ (k + j + 1)) (π p ^ (j + 1))⁻¹ u' u⁻¹
    rw [dist_inv_inv, show π p ^ (k + j + 1) * (π p ^ (j + 1))⁻¹ = π p ^ k by group] at this
    linarith
  refine tendsto_union (one ((Z.isCompact_setOf_pos_mem_Icc (-M) M).diff (isOpen_ball (x := 1) (ε := r))) (by simp [r₀])) two fun p v n => ?_
  refine or_iff_not_imp_left.2 fun a b => n ?_
  have h := no_short (H := H v) (L := M) small (by linarith) fun u m l => not_not.1 fun n => a ⟨u, ⟨abs_le.1 l, n⟩, m⟩
  have m := mem_of_near small rM h b
  exact (exists_period (by linarith) h fun e => ne p (by simpa [e] using m)).imp fun τ e => ⟨by linarith [e.1], e.2, m⟩

end GaussianFoundations.Orbits

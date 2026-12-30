-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Boxes.Profile

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {A A' B : Set Z}

/-- Conditions for additive content with fields `measurable`, `bounded`. See `Boxes.Piece.ball`. -/
structure Piece (A : Set Z) : Prop where
  measurable : MeasurableSet A
  bounded : Bornology.IsBounded A

namespace Piece
theorem of_compact (h : IsCompact A) : Piece A := ⟨h.measurableSet, h.isBounded⟩
theorem empty : Piece (∅ : Set Z) := of_compact isCompact_empty
theorem ball (z : Z) (r : ℝ) : Piece (ball z r) := ⟨measurableSet_ball, isBounded_ball⟩
theorem inter (h : Piece A) (m : MeasurableSet B) : Piece (A ∩ B) := ⟨h.1.inter m, h.2.subset inter_subset_left⟩
theorem union (h : Piece A) (h' : Piece B) : Piece (A ∪ B) := ⟨h.1.union h'.1, h.2.union h'.2⟩
theorem left (h : Piece A) (u : Z) : Piece ((u * ·) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_left u).antilipschitzWith.isBounded_preimage h.2⟩
theorem right (h : Piece A) (u : Z) : Piece ((· * u) ⁻¹' A) := ⟨h.1.preimage (by fun_prop), (isometry_mul_right u).antilipschitzWith.isBounded_preimage h.2⟩
theorem finite (h : Piece A) : volume A ≠ ⊤ := h.2.measure_lt_top.ne

theorem induction {K : Set Z} (k : IsCompact K) {P : Set Z → Prop} (empty : P ∅)
    (union : ∀ A B, Piece A → Piece B → Disjoint A B → P A → P B → P (A ∪ B))
    {r : ℝ} (hr : 0 < r) (small : ∀ x ∈ K, ∀ A, Piece A → A ⊆ Metric.ball x r → P A) : P K := by
  classical
  obtain ⟨s, m, c⟩ := k.elim_nhds_subcover (Metric.ball · r) fun z _ => ball_mem_nhds z hr
  suffices ∀ A, Piece A → A ⊆ ⋃ x ∈ s, Metric.ball x r → P A from this K (of_compact k) c
  clear c
  induction s using Finset.induction with
  | empty => simp +contextual [empty]
  | insert x s _ ih =>
    intro A h c
    have a := h.inter (ball x r).1
    have b := h.inter (ball x r).1.compl
    exact inter_union_compl A _ ▸ union _ _ a b (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (small x (m x (by simp)) _ a inter_subset_right)
      (ih (fun y h => m y (by simp [h])) _ b fun y h => (Finset.set_biUnion_insert x s _ ▸ c h.1).resolve_left h.2)

end Piece

/-- Conditions for additive content with fields `nonneg`, `le`, `add`. See `Boxes.Content.mul`. -/
structure Content (m : Set Z → ℝ) : Prop where
  nonneg {A : Set Z} : Piece A → 0 ≤ m A
  le : ∃ C, ∀ A, Piece A → m A ≤ C * volume.real A
  add {A B : Set Z} : Piece A → Piece B → Disjoint A B → m (A ∪ B) = m A + m B

namespace Content
variable {m m' : Set Z → ℝ}

theorem empty (h : Content m) : m ∅ = 0 := by simpa using h.add .empty .empty

theorem mul (h : Content m) {c : ℝ} (hc : 0 ≤ c) : Content fun A => c * m A :=
  ⟨fun a => mul_nonneg hc (h.1 a), h.2.elim fun C l => ⟨c * C, fun A a => by grw [l A a, mul_assoc]⟩, fun a b d => by rw [h.3 a b d, mul_add]⟩

theorem exists_measure (h : Content m) (a : Piece A) : ∃ μ : Measure Z, IsFiniteMeasure μ ∧ ∀ s, MeasurableSet s → μ s = .ofReal (m (A ∩ s)) := by
  obtain ⟨C, l⟩ := h.le
  have := isFiniteMeasure_restrict.2 a.finite
  let v := VectorMeasure.of_additive_of_le_measure (μ := C.toNNReal • volume.restrict A)
    (fun s => open Classical in if MeasurableSet s then m (A ∩ s) else 0)
    (fun s => by
      split_ifs with k
      · grw [Real.enorm_eq_ofReal (h.1 (a.inter k)), l _ (a.inter k), ENNReal.ofReal_mul' measureReal_nonneg, ofReal_measureReal (a.inter k).finite]
        simp [k, inter_comm, ENNReal.ofReal]
      · simp)
    (fun s t k k' d => by
      simp [k, k', inter_union_distrib_left, h.add (a.inter k) (a.inter k') (d.mono inter_subset_right inter_subset_right)])
    fun s k => by simp [k]
  have e s (k : MeasurableSet s) : v s = m (A ∩ s) := ite_eq_left k
  refine ⟨.ofMeasurable (fun s _ => .ofReal (m (A ∩ s))) (by simp [h.empty]) fun f k d => ?_,
    ⟨by simp [Measure.ofMeasurable_apply]⟩, fun s k => Measure.ofMeasurable_apply s k⟩
  have := v.m_iUnion k d
  simp only [e _ (k _), e _ (.iUnion k)] at this
  rw [← this.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => h.1 (a.inter (k i))) this.summable]

theorem lintegral (h : Content m) (a : Piece A) (b : Piece B) {T : Z → Z → Z} (c : Continuous (uncurry T)) (p : ∀ x, MeasurePreserving (T · x)) :
    ∫⁻ u, .ofReal (m (A ∩ T u ⁻¹' B)) = .ofReal (m A * volume.real B) := by
  obtain ⟨μ, _, e⟩ := h.exists_measure a
  have k := b.1.preimage c.measurable
  have := (Measure.prod_apply (μ := volume) (ν := μ) k).symm.trans (Measure.prod_apply_symm k)
  have v x : volume ((fun u => (u, x)) ⁻¹' (uncurry T ⁻¹' B)) = volume B := (p x).measure_preimage b.1.nullMeasurableSet
  simp only [v, lintegral_const, e _ .univ, e _ (measurable_prodMk_left k), inter_univ] at this
  rw [ENNReal.ofReal_mul (h.1 a), ofReal_measureReal b.finite, mul_comm]; exact this

theorem compare_left (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, u * x ∈ A' → ∀ X, Piece X → m ((u * ·) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => u * x) (by fun_prop) (measurePreserving_mul_right _),
    ← h'.lintegral a' a (T := fun u x => u⁻¹ * x) (by fun_prop) fun x => (measurePreserving_mul_right _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (u * ·) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.left u⁻¹).1))

theorem compare_right (h : Content m) (h' : Content m') (a : Piece A) (a' : Piece A')
    (l : ∀ x ∈ A, ∀ u, x * u ∈ A' → ∀ X, Piece X → m ((· * u) ⁻¹' X) ≤ m' X) : m A * volume.real A' ≤ m' A' * volume.real A := by
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (h'.1 a') measureReal_nonneg),
    ← h.lintegral a a' (T := fun u x => x * u) (by fun_prop) (measurePreserving_mul_left _),
    ← h'.lintegral a' a (T := fun u x => x * u⁻¹) (by fun_prop) fun x => (measurePreserving_mul_left _ x).comp (Measure.measurePreserving_inv _)]
  refine lintegral_mono fun u => ?_
  obtain e | ⟨x, k, k'⟩ := (A ∩ (· * u) ⁻¹' A').eq_empty_or_nonempty
  · simp [e, h.empty]
  · exact ENNReal.ofReal_le_ofReal (by simpa [preimage_preimage, inter_comm] using l x k u k' _ (a'.inter (a.right u⁻¹).1))

end Content

theorem eq_zero_of_density {D : Set Z → Set Z → ℝ}
    (left : ∀ A A' B, Piece A → Piece A' → Piece B → Disjoint A A' → D (A ∪ A') B = D A B + D A' B)
    (right : ∀ A B B', Piece A → Piece B → Piece B' → Disjoint B B' → D A (B ∪ B') = D A B + D A B')
    (small : ∀ ε > 0, ∀ p : Z × Z, ∃ r > 0, ∀ A B, Piece A → Piece B → A ⊆ ball p.1 r → B ⊆ ball p.2 r → |D A B| ≤ ε * (volume.real A * volume.real B))
    (a : IsCompact A) (b : IsCompact B) : D A B = 0 := by
  suffices ∀ ε > 0, |D A B| ≤ ε * (volume.real A * volume.real B) from
    abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) ((Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall this))
  intro ε hε
  choose r hr H using small ε hε
  obtain ⟨δ, hδ, c⟩ := lebesgue_number_lemma_of_metric (a.prod b) (fun p => isOpen_ball (x := p) (ε := r p)) fun p _ => mem_iUnion.2 ⟨p, mem_ball_self (hr p)⟩
  refine Piece.induction a (P := fun A => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using left _ _ _ .empty .empty (.of_compact b)) (fun A A' a a' d l l' => ?_) hδ fun x hx A a s => ?_
  · grw [left _ _ _ a a' (.of_compact b) d, measureReal_union d a'.1 a.finite a'.finite, abs_add_le]; linarith
  refine Piece.induction b (P := fun B => |D A B| ≤ ε * (volume.real A * volume.real B))
    (by simpa using right _ _ _ a .empty .empty) (fun B B' b b' d l l' => ?_) hδ fun y hy B b t => ?_
  · grw [right _ _ _ a b b' d, measureReal_union d b'.1 b.finite b'.finite, abs_add_le]; linarith
  obtain ⟨⟨x', y'⟩, k⟩ := c (x, y) ⟨hx, hy⟩
  rw [← ball_prod_same, ← ball_prod_same, prod_subset_prod_iff' (by simpa)] at k
  exact H (x', y') _ _ a b (s.trans k.1) (t.trans k.2)

end GaussianFoundations.Boxes

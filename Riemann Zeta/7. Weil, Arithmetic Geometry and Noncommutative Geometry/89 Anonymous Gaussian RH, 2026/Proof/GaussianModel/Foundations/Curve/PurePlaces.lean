import GaussianModel.Foundations.Curve.GenericPointExistence

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {ι : Type} [Finite ι]

theorem Places.continuous_dist_val₂ {T : Type*} [TopologicalSpace T] {v : T → L.Place} {X Y : T → L.Sub ι} (hv : Continuous v)
    (hX : Continuous X) (hY : Continuous Y) : Continuous fun t => dist (val (v t) (X t)) (val (v t) (Y t)) := by
  have := continuous_prod_of_continuous_lipschitzWith (fun p : (L.Sub ι × L.Sub ι) × L.Place => dist (val p.2 p.1.1) (val p.2 p.1.2)) 2
    (fun p => continuous_dist_val p.1 p.2) fun v => .of_dist_le_mul fun p q => (dist_dist_dist_le ..).trans <| by
      rw [Prod.dist_eq]; push_cast
      linarith [(val v).dist_le p.1 q.1, (val v).dist_le p.2 q.2, le_max_left (dist p.1 q.1) (dist p.2 q.2),
        le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  exact (this.comp ((hX.prodMk hY).prodMk hv) :)

namespace Curve.Point
variable {c : Curve L Z} {y : c.Point} {X Y : L.Sub ι} {v : L.Place} {s s' u : Z} {S S' : Set Z}

theorem dist_val (v : L.Place) (h : y.Dom X) (h' : y.Dom Y) : dist (val v (y X)) (val v (y Y)) = dist X Y := by
  rw [c.dist_val_const v (y.const X) (y.const Y), y.emb.dist_eq h h']

namespace Pure
variable (p : y.Pure v s)
include p

theorem val_eq (h : y.Dom X) : val v X = val v (y (c.tr s X)) :=
  (y.dom_le ((PartialRankEmbedding.id y.Dom).closed_agree (s • y).emb v (fun _ => (s • y).neutral _) y.closed)
    (fun _ _ X m => ⟨m.1, congrArg (val v ·) ((s • y).map_const m.2).symm⟩)
    (fun g z m => ⟨m, show val v (perm g _) = val v (y (c.tr s _)) by simp [val_perm, p z]⟩) h).2

theorem val_tr (u) (h : y.Dom X) : val v (c.tr u X) = val v (y (c.tr (u * s) X)) := by rw [p.val_eq (y.dom_tr u h), tr_tr]

theorem dist_eq (h : y.Dom X) (h' : y.Dom Y) : dist (val v X) (val v (y Y)) = dist (c.tr s X) Y := by
  rw [p.val_eq h, dist_val v (y.dom_tr s h) h']

theorem dist_code (z z') : dist (val v (c.A z)) (val v (y (c.A z'))) = dist (c.A (z * s)) (c.A z') := by simp [p.dist_eq]

theorem unique (p' : y.Pure v s') : s = s' := c.injective (by simpa [p' 1, eq_comm] using p.dist_code 1 s')

theorem offset_eq : y.offset v = s := by
  have h : ∃ s, y.Pure v s := ⟨s, p⟩
  rw [offset, dite_eq_left h]; exact h.choose_spec.unique p

theorem near : y.Near v := ⟨1, s, by simp [p.dist_code, c.gap_pos]⟩
theorem mem_Ω : v ∈ y.Ω S ↔ s ∈ S := ⟨fun ⟨_, m, p'⟩ => p'.unique p ▸ m, fun m => ⟨s, m, p⟩⟩

end Pure

@[simp] theorem pure_smul : (u • y).Pure v s ↔ y.Pure v (s * u) := by simp [Pure, mul_assoc]
@[simp] theorem Ω_smul : (u • y).Ω S = y.Ω ((· * u) '' S) := by simp only [Ω, pure_smul, exists_mem_image]

@[simp] theorem near_smul : (u • y).Near v ↔ y.Near v :=
  exists_congr fun _ => ⟨fun ⟨z, h⟩ => ⟨z * u, by simpa using h⟩, fun ⟨z, h⟩ => ⟨z * u⁻¹, by simpa using h⟩⟩

theorem pure_offset : v ∈ y.Ω S → y.Pure v (y.offset v) := fun ⟨_, _, p⟩ => p.offset_eq ▸ p
theorem offset_mem : v ∈ y.Ω S → y.offset v ∈ S := fun ⟨_, m, p⟩ => p.offset_eq ▸ m
theorem offset_smul (h : v ∈ y.Ω S) : (u • y).offset v = y.offset v * u⁻¹ := Pure.offset_eq (by simpa using pure_offset h)

variable (y)

@[gcongr] theorem Ω_mono (h : S ⊆ S') : y.Ω S ⊆ y.Ω S' := fun _ ⟨s, m, p⟩ => ⟨s, h m, p⟩

theorem Ω_eq (S) : y.Ω S = y.Ω univ ∩ y.offset ⁻¹' S :=
  Set.ext fun _ => ⟨fun h => ⟨y.Ω_mono (subset_univ _) h, offset_mem h⟩, fun h => ⟨_, h.2, pure_offset h.1⟩⟩

@[simp] theorem Ω_empty : y.Ω ∅ = ∅ := by simp [Ω]
theorem Ω_union (S S') : y.Ω (S ∪ S') = y.Ω S ∪ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_inter (S S') : y.Ω (S ∩ S') = y.Ω S ∩ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_diff (S S') : y.Ω (S \ S') = y.Ω S \ y.Ω S' := by rw [y.Ω_eq, y.Ω_eq S, y.Ω_eq S']; grind
theorem Ω_iUnion {α : Sort*} (S : α → Set Z) : y.Ω (⋃ a, S a) = ⋃ a, y.Ω (S a) := by ext; simp [Ω]; tauto
theorem disjoint_Ω (h : Disjoint S S') : Disjoint (y.Ω S) (y.Ω S') := by rw [disjoint_iff_inter_eq_empty, ← Ω_inter, h.inter_eq, Ω_empty]

theorem isClosed_pure : IsClosed {p : Z × L.Place | y.Pure p.2 p.1} := by
  simp only [Pure, ← dist_eq_zero (x := val _ (c.A _)), ofPred_forall]
  exact isClosed_iInter fun z => isClosed_eq
    (continuous_dist_val₂ continuous_snd continuous_const (y.continuous_code.comp (by fun_prop))) continuous_const

theorem isClosed_Ω (h : IsCompact S) : IsClosed (y.Ω S) := by
  have := isCompact_iff_compactSpace.1 h
  convert isClosedMap_snd_of_compactSpace (X := S) _ (y.isClosed_pure.preimage (continuous_subtype_val.prodMap continuous_id))
  ext; simp [Ω]

theorem isOpen_near : IsOpen {v | y.Near v} := by
  simp only [Near, ofPred_exists]
  exact isOpen_iUnion fun _ => isOpen_iUnion fun _ => isOpen_lt (continuous_dist_val _ _) continuous_const

private theorem measurableSet_of_closed (h : IsClosed S) : MeasurableSet (y.Ω S) := by
  rw [← Metric.iUnion_inter_closedBall_nat S 1, Ω_iUnion]
  exact .iUnion fun n => (y.isClosed_Ω ((isCompact_closedBall _ _).inter_left h)).measurableSet

@[fun_prop] theorem measurable_offset : Measurable y.offset := measurable_of_isClosed fun S h => by
  convert (y.measurableSet_of_closed h).union ((MeasurableSet.const (1 ∈ S)).diff (y.measurableSet_of_closed isClosed_univ))
  ext v
  by_cases p : ∃ s, y.Pure v s
  · obtain ⟨s, p⟩ := p; simp [p.mem_Ω, p.offset_eq]
  · simp [offset, Ω, not_exists.1 p]

theorem measurableSet_Ω (h : MeasurableSet S) : MeasurableSet (y.Ω S) :=
  y.Ω_eq S ▸ (y.measurableSet_of_closed isClosed_univ).inter (y.measurable_offset h)

end Curve.Point
end GaussianFoundations

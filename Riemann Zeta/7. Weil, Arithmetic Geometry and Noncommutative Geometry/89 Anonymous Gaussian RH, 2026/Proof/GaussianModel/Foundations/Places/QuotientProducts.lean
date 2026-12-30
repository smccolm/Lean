-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Basic

noncomputable section
namespace GaussianFoundations.Places
open Lin.Sub Sheaf MeasureTheory Set Filter Topology
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] {ι κ : Type} [Finite ι] [Finite κ]

section
variable [Smith L] {F G F' G' : L.Sheaf ι}

/-- Predicate for quotient products used in `Places.pure_iff`, `Places.Pure.symm`. -/
def Pure (F G : L.Sheaf ι) : Prop := ∀ v a, tail (F ⊔ G) v a + tail (F ⊓ G) v a = tail F v a + tail G v a

theorem tail_add_eq_iff (v) : (∀ a, tail F v a + tail G v a = tail F' v a + tail G' v a) ↔
    ∀ a, lenTo F v a + lenTo G v a = lenTo F' v a + lenTo G' v a := by
  refine ⟨fun h a => ?_, fun h a => ?_⟩
  · simp only [lenTo, ← integral_add (integrableOn_sub_tail ..) (integrableOn_sub_tail ..)]
    congr; ext b; linarith [h b]
  have d (F : L.Sheaf ι) := hasDerivWithinAt_lenTo F v (le_max_right a 0)
  have := (uniqueDiffWithinAt_Ici _).eq_deriv _ ((d F).add (d G)) (((d F').add (d G')).congr (fun a _ => h a) (h _))
  simp [tail] at this ⊢; linarith

theorem pure_iff : Pure F G ↔ ∀ v a, lenTo F v a + lenTo G v a ≤ lenTo (F ⊔ G) v a + lenTo (F ⊓ G) v a :=
  forall_congr' fun v => (tail_add_eq_iff v).trans (forall_congr' fun a => (lenTo_sup_add_inf F G v a).ge_iff_eq.symm)

theorem Pure.symm (h : Pure F G) : Pure G F := fun v a => by rw [sup_comm, inf_comm, h, add_comm]

theorem Pure.mono (h : Pure F G) (l : G' ≤ G) (e : F ⊓ G ≤ G') : Pure F G' := pure_iff.2 fun v a => by
  have := lenTo_sup_sub_le l F v a
  rw [sup_comm G, sup_comm G'] at this
  rw [show F ⊓ G' = F ⊓ G by order]; linarith [pure_iff.1 h v a]

theorem Pure.tail_sup (h : Pure F G) (l : G' ≤ G) (e : F ⊓ G ≤ G') (v a) : tail (F ⊔ G') v a = tail (F ⊔ G) v a + tail G' v a - tail G v a := by
  have := h.mono l e v a
  rw [show F ⊓ G' = F ⊓ G by order] at this; linarith [h v a]

theorem exists_isOpen_ae {s : Set L.Place} (m : MeasurableSet s) : ∃ U, IsOpen U ∧ ∀ᵐ v, v ∈ s ↔ v ∈ U := by
  obtain ⟨g, c, e⟩ := Orders.exists_continuous ((measurable_one (α := ℝ≥0∞)).indicator m)
  exact ⟨{v | g v ≠ 0}, isOpen_ne.preimage c, e.mono fun v h => by simp [← h]⟩

theorem ae_forall_of_isClosed {α : Sort*} {s : Set L.Place} {P : α → L.Place → Prop} (m : MeasurableSet s) (c : ∀ i, IsClosed {v | P i v})
    (h : ∀ i, ∀ᵐ v, v ∈ s → P i v) : ∀ᵐ v, v ∈ s → ∀ i, P i v := by
  obtain ⟨U, o, e⟩ := exists_isOpen_ae m
  filter_upwards [e] with v k hv i
  exact closure_minimal (fun v h => h.2.2 (h.2.1.2 h.1)) (c i) ((Measure.dense_of_ae (e.and (h i))).open_subset_closure_inter o (k.1 hv))

theorem measure_inter_iUnion_null {α : Sort*} {s : Set L.Place} {U : α → Set L.Place} (m : MeasurableSet s) (o : ∀ i, IsOpen (U i))
    (h : ∀ i, volume (s ∩ U i) = 0) : volume (s ∩ ⋃ i, U i) = 0 := by
  simp only [measure_eq_zero_iff_ae_notMem, mem_inter_iff, not_and, mem_iUnion, not_exists] at h ⊢
  exact ae_forall_of_isClosed m (fun i => (o i).isClosed_compl) h

end

variable [Places L] {F : L.Sheaf ι} {G : L.Sheaf κ} {X : L.Sub ι} {Y : L.Sub κ}

@[simp] theorem tail_left (F : L.Sheaf ι) (v a) : tail (F.left κ) v a = Nat.card κ * tail F v a := by
  simpa [mul_comm] using tail_left_sup_right (F := F) (G := (⊥ : L.Sheaf κ)) (by simp) v a

@[simp] theorem tail_right (G : L.Sheaf κ) (v a) : tail (G.right ι) v a = Nat.card ι * tail G v a := by
  simpa using tail_left_sup_right (G := G) (F := (⊥ : L.Sheaf ι)) (by simp) v a

theorem pure_sheaf_left (b : Bdl X) (h : Sheaf.Apart (sheaf X) G) : Pure ((sheaf X).left κ) (G.right ι) := fun v a => by
  have := tail_sheaf_product b h v a
  simp [sheaf_product h, tens, tail_left_sup_right h, tail_sheaf, sheafCorank_sheaf b] at this ⊢; linarith

theorem pure_sheaf_right (b : Bdl Y) (h : Sheaf.Apart F (sheaf Y)) : Pure ((sheaf Y).right ι) (F.left κ) := .symm fun v a => by
  have := tail_sheaf_product b h.symm v a
  rw [product_comm, tail_reindex] at this
  simp [product_sheaf h, tens, tail_left_sup_right h, tail_sheaf, sheafCorank_sheaf b] at this ⊢; linarith

theorem tail_product_sup (h : Sheaf.Apart F G) (hX : Sheaf.Apart (sheaf X) G) (hY : Sheaf.Apart F (sheaf Y)) (bX : Bdl X) (bY : Bdl Y)
    (lX : sheaf X ≤ F) (lY : sheaf Y ≤ G) (v a) :
    tail (F ⊠ G ⊔ (sheaf X).left κ ⊔ (sheaf Y).right ι) v a = tail (F ⊠ G) v a - rk X * tail G v a - rk Y * tail F v a := by
  rw [sup_comm, (pure_sheaf_right bY hY).tail_sup (sup_le (product_le_left ..) (by gcongr))
      (le_sup_of_le_left ((inf_comm ..).le.trans ((product_sheaf hY).ge.trans (product_mono_right h lY)))),
    sup_comm (F ⊠ G), (pure_sheaf_left bX hX).tail_sup (product_le_right ..) ((sheaf_product hX).ge.trans (product_mono_left h lX)),
    sup_comm, tail_left_sup_right hY, tail_left_sup_right hX]
  simp [tail_sheaf, sheafCorank_sheaf, bX, bY]; ring

end GaussianFoundations.Places

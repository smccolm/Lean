-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Cut.Relabelling

open Classical Finset

namespace GaussianFoundations.Seed.Cut

variable {α β ι W T : Type}

lemma exists_enum {D : Multiset α} (h : D.Nodup) :
    ∃ (n : ℕ) (e : Fin n → α), Function.Injective e ∧ D = univ.val.map e := by
  induction D using Quotient.inductionOn with | _ l =>
  exact ⟨l.length, l.get, List.nodup_iff_injective_get.1 h, by simp⟩

lemma graph_equiv [Fintype ι] {e : ι → α} (he : Function.Injective e) (Pr : Multiset (α × β) → Prop) :
    Nonempty ({z : ι → β // Pr (univ.val.map fun i => (e i, z i))} ≃
      {K : Multiset (α × β) // K.map Prod.fst = univ.val.map e ∧ Pr K}) := by
  refine ⟨.ofBijective (fun z => ⟨_, by simp, z.2⟩) ⟨fun z z' h => Subtype.ext (funext fun i => ?_), ?_⟩⟩
  · have := congrArg (fun K => (e i, z'.1 i) ∈ K.1) h
    simpa [he.eq_iff] using this
  rintro ⟨K, hK, hP⟩
  have : ∀ i, ∃ b, (e i, b) ∈ K := fun i => by simpa using congrArg (e i ∈ ·) hK
  choose z hz using this
  have : univ.val.map (fun i => (e i, z i)) = K := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset (univ.nodup.map (f := fun i => (e i, z i))
      fun i j h => he (Prod.mk.inj h).1)).2
      (Multiset.forall_mem_map_iff.2 fun i _ => hz i)) ?_
    simpa using (congrArg Multiset.card hK).le
  exact ⟨⟨z, this ▸ hP⟩, Subtype.ext this⟩

/-- `{K | K.map Prod.fst = D ∧ ∀ a ∈ K, a.2 ∈ F a.1}`, as used in `Seed.Cut.card_lifts`, `Seed.Cut.PlaneGluingFamily.shapes`. -/
def lifts (D : Multiset α) (F : α → Set β) : Set (Multiset (α × β)) := {K | K.map Prod.fst = D ∧ ∀ a ∈ K, a.2 ∈ F a.1}

lemma card_lifts {D : Multiset α} (h : D.Nodup) {F : α → Set β} (hF : ∀ a, (F a).Finite) :
    (lifts D F).Finite ∧ (lifts D F).ncard = (D.map fun a => (F a).ncard).prod := by
  obtain ⟨n, e, he, rfl⟩ := exists_enum h
  obtain ⟨E⟩ := graph_equiv he fun K => ∀ a ∈ K, a.2 ∈ F a.1
  have E : lifts (univ.val.map e) F ≃ ∀ i, F (e i) := E.symm.trans
    ((Equiv.subtypeEquivRight (by simp only [Multiset.forall_mem_map_iff]; simp)).trans
      (Equiv.subtypePiEquivPi (p := fun i b => b ∈ F (e i))))
  have := fun a => (hF a).to_subtype
  refine ⟨Set.finite_coe_iff.1 (.of_equiv _ E.symm), ?_⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr E, Nat.card_pi, Multiset.map_map]
  rfl

lemma isPatch_count [Fintype T] {n m Q : ℕ} (e : Fin n → List (Port W)) {B : List (Port W)}
    (hB : (B : Multiset _) = loose (univ.val.map e)) (hn : (allPorts (univ.val.map e)).Nodup)
    (h3 : ∀ i, (e i).length ≤ 3) (Val : Fin n → T → (W → ℕ) → Prop)
    (hV : ∀ i t y y', Val i t y → (Val i t y' ↔ ∀ d ∈ e i, y' d.1 = y d.1)) (hm : Fintype.card T ≤ m) (hQ : 4 * n ≤ Q) :
    IsPatch m Q B.length fun ys =>
      Nat.card {z : Fin n → T // ∃ y : W → ℕ, ys = B.map (fun d => y d.1) ∧ ∀ i, Val i (z i) y} := by
  obtain ⟨c⟩ : Nonempty (T ↪ Fin m) := Function.Embedding.nonempty_of_card_le (by simpa)
  have le : (B : Multiset _) ≤ allPorts (univ.val.map e) := hB ▸ Multiset.filter_le ..
  have out (j : Fin B.length) (i) : mate (B.get j) ∉ e i := fun h => by
    have : B.get j ∈ loose (univ.val.map e) := hB ▸ B.get_mem j
    exact (Multiset.mem_filter.1 this).2 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ (mem_univ_val i), h⟩)
  let pts : Fin B.length ⊕ Fin n → List (Port W) := Sum.elim (fun j => [mate (B.get j)]) e
  have own {d p p'} : d ∈ pts p → d ∈ pts p' → p = p' := by
    obtain j | i := p <;> obtain j' | i' := p' <;> simp only [pts, Sum.elim_inl, Sum.elim_inr, List.mem_singleton]
    · rintro rfl h
      rw [List.nodup_iff_injective_get.1 (Multiset.nodup_of_le le hn) (mate_injective h)]
    · rintro rfl h; exact (out _ _ h).elim
    · rintro h rfl; exact (out _ _ h).elim
    · intro h h'; rw [eq_of_mem_of_nodup_allPorts hn (mem_univ_val i) (mem_univ_val i') h h']
  let V : Fin B.length ⊕ Fin n → ℕ → (W → ℕ) → Prop :=
    Sum.elim (fun j a y => y (B.get j).1 = a) fun i a y => ∃ t, (c t : ℕ) = a ∧ Val i t y
  have det {p a y} (h : V p a y) (y') : V p a y' ↔ ∀ d ∈ pts p, y' d.1 = y d.1 := by
    obtain j | i := p
    · obtain rfl : _ = a := h
      simp [V, pts]
    · obtain ⟨t, rfl, h⟩ := h
      exact Iff.trans (by simp [V, Fin.val_inj]) (hV i t y y' h)
  refine ⟨n, fun p => insert p ((pts p).toFinset.biUnion fun d => univ.filter fun p' => mate d ∈ pts p'),
    fun p p' a a' => ∃ y, V p a y ∧ V p' a' y, ?_, fun p => ?_, fun p p' => ?_, fun ys hys => ?_⟩
  · have h1 := Multiset.card_le_card le
    have h2 := sum_le_sum (s := univ) fun i _ => h3 i
    simp only [allPorts, Multiset.card_bind, Multiset.map_map, Function.comp_apply, Multiset.coe_card,
      sum_map_val] at h1
    simp at h2; omega
  · have h1 := card_biUnion_le_card_mul (pts p).toFinset (fun d => univ.filter fun p' => mate d ∈ pts p') 1 fun d _ => by
      simp only [card_le_one, mem_filter, mem_univ, true_and]
      exact fun a ha b hb => own ha hb
    have h2 := List.toFinset_card_le (pts p)
    have h4 : (pts p).length ≤ 3 := by obtain j | i := p <;> simp [pts, h3]
    exact (card_insert_le _ _).trans (by omega)
  · simp only [mem_insert, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
    exact Or.imp Eq.symm fun ⟨d, h, h'⟩ => ⟨_, h', by rwa [mate_mate]⟩
  simp only [mem_insert, mem_biUnion, List.mem_toFinset, mem_filter, mem_univ, true_and]
  refine Nat.card_eq_of_bijective (fun z => ⟨c ∘ z.1, ?_⟩)
    ⟨fun z z' h => Subtype.ext (c.injective.comp_left (congrArg Subtype.val h)), ?_⟩
  · obtain ⟨z, y, rfl, h⟩ := z
    have this (p) : V p (assign (B.map fun d => y d.1) (c ∘ z) p) y := by
      obtain j | i := p
      · simp [V, assign]
      · exact ⟨_, rfl, h i⟩
    exact fun p p' _ => ⟨y, this p, this p'⟩
  rintro ⟨z, hz⟩
  choose y hy _ using fun p => hz p p (.inl rfl)
  obtain ⟨Y, hY⟩ := glue (fun p w => ∃ s, (w, s) ∈ pts p) y <| by
    rintro p p' w ⟨s, h⟩ ⟨s', h'⟩
    obtain rfl | rfl := Bool.eq_or_eq_not s' s
    · rw [own h h']
    obtain ⟨y', h1, h2⟩ := hz p p' (.inr ⟨_, h, h'⟩)
    exact ((det (hy p) _).1 h1 (w, s) h).symm.trans ((det (hy p') _).1 h2 (w, !s) h')
  have all (p) := (det (hy p) Y).2 fun d hd => hY p _ ⟨_, hd⟩
  have this (i) : ∃ t, (c t : ℕ) = z i ∧ Val i t Y := all (.inr i)
  choose t ht hv using this
  refine ⟨⟨t, Y, List.ext_getElem (by simpa using hys.1) fun j h1 h2 => ?_, hv⟩,
    Subtype.ext (funext fun i => Fin.ext (ht i))⟩
  have : Y _ = ys.getD j 0 := all (.inl ⟨j, hys.1 ▸ h1⟩)
  simpa [h1] using this.symm

end GaussianFoundations.Seed.Cut

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical

namespace GaussianFoundations.Seed.Cut

variable {W W' L L' E E' X : Type}

/-- Construction for relabelling used in `Seed.Cut.disc_relabel`, `Seed.Cut.turns_relabel`. -/
def relabel (f : W → W') (v : List (Port W)) : List (Port W') := v.map fun d => (f d.1, d.2)

lemma rename_eq (f : E → E') : rename (L := L) f = relabel (Sum.map id f) := rfl

lemma relabel_relabel (f : W → W') (g : W' → X) (v) : relabel g (relabel f v) = relabel (fun w => g (f w)) v := by
  simp [relabel]

lemma relabel_eq_iff {f g : W → W'} {v} : relabel f v = relabel g v ↔ ∀ d ∈ v, f d.1 = g d.1 := by
  simp only [relabel, List.map_inj_left, Prod.mk.injEq, and_true]

lemma relabel_eq_self {f : W → W} {v : List (Port W)} (h : ∀ d ∈ v, f d.1 = d.1) : relabel f v = v :=
  (relabel_eq_iff (g := id).2 h).trans (by simp [relabel])

lemma allPorts_relabel (f : W → W') (G : Net W) :
    allPorts (G.map (relabel f)) = (allPorts G).map fun d => (f d.1, d.2) := by
  simp [allPorts, Multiset.bind_map, Multiset.map_bind, relabel]

lemma relabel_rim_eq_rim_map (a : L → L') (f : E → E') (ls) : relabel (Sum.map a f) (outerVertex ls) = outerVertex (ls.map a) := by
  simp [relabel, outerVertex]

lemma paired_relabel (f : W → W') {G : Net W} (h : Paired G) : Paired (G.map (relabel f)) := by
  rw [Paired, allPorts_relabel]
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma paired_rim_map_relabel (a : L → L') (f : E → E') {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) :
    Paired (outerVertex (ls.map a) ::ₘ G.map (relabel (Sum.map a f))) := by
  simpa only [Multiset.map_cons, relabel_rim_eq_rim_map] using paired_relabel (Sum.map a f) h

lemma paired_rename (f : E → E') {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) :
    Paired (outerVertex ls ::ₘ G.map (rename f)) := by
  simpa only [List.map_id, rename_eq] using paired_rim_map_relabel id f h

lemma mem_any {G : Net W} (h : Paired G) {w s} (hd : (w, s) ∈ allPorts G) (s') : (w, s') ∈ allPorts G := by
  have : (w, !s) ∈ allPorts G := h ▸ Multiset.mem_map_of_mem mate hd
  cases s <;> cases s' <;> assumption

lemma inner_any {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {e s} (hd : (.inr e, s) ∈ allPorts G) (s') :
    (.inr e, s') ∈ allPorts G := by
  simpa [outerVertex] using mem_any h (w := .inr e) (s := s) (by simp [hd]) s'

lemma leg_mem {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {l} (hl : l ∈ ls) : (.inl l, true) ∈ allPorts G := by
  simpa [outerVertex] using mem_any h (w := .inl l) (s := false) (by simp [outerVertex, hl]) true

lemma exists_factor [Nonempty X] {ls} {G : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ G)) {u : E → E'}
    (hn : (allPorts (G.map (rename u))).Nodup) (g : E → X) : ∃ f, ∀ v ∈ G, rename f (rename u v) = rename g v := by
  rw [rename_eq, allPorts_relabel] at hn
  have inj : Function.Injective fun e : {e // (.inr e, true) ∈ allPorts G} => u e := fun e e' he =>
    Subtype.ext (by simpa using Multiset.inj_on_of_nodup_map hn _ e.2 _ e'.2 (by simpa using he))
  refine ⟨Function.extend (fun e : {e // (.inr e, true) ∈ allPorts G} => u e) (g ·) fun _ => Classical.arbitrary X,
    fun v hv => ?_⟩
  simp only [rename_eq, relabel_relabel, relabel_eq_iff]
  rintro ⟨l | e, s⟩ hd
  · rfl
  · exact congrArg Sum.inr (inj.extend_apply _ _ ⟨e, inner_any h (mem_allPorts.2 ⟨v, hv, hd⟩) _⟩)

lemma rename_id (v : List (Port (L ⊕ E))) : rename id v = v := by simp [rename]

lemma turns_relabel (f : W → W') (φ : Port W' → ZMod 2) (a b v) :
    Turns φ a (relabel f v) b ↔ Turns (fun d => φ (f d.1, d.2)) a v b := by
  induction v generalizing a with
  | nil => rfl
  | cons d v ih => exact and_congr Iff.rfl (ih _)

lemma disc_relabel {ls : List L} {ls' : List L'} {G : Net (L ⊕ E)} (h : IsDisc ls G) (F : L ⊕ E → L' ⊕ E')
    (σ : L' ⊕ E' → L ⊕ E) (hσ : ∀ d ∈ allPorts G, σ (F d.1) = d.1) (hr : relabel F (outerVertex ls) = outerVertex ls')
    (hl : ∀ l, (.inl l, false) ∉ allPorts (G.map (relabel F))) : IsDisc ls' (G.map (relabel F)) := by
  have e : outerVertex ls' ::ₘ G.map (relabel F) = (outerVertex ls ::ₘ G).map (relabel F) := by rw [Multiset.map_cons, hr]
  refine ⟨e ▸ paired_relabel F h.paired, ?_, hl, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · rw [allPorts_relabel]
    refine h.nodup.map_on fun d hd d' hd' he => ?_
    rw [Prod.mk.injEq] at he
    exact Prod.ext (by rw [← hσ d hd, he.1, hσ d' hd']) he.2
  · exact Multiset.forall_mem_map_iff.2 fun v hv => by simpa [relabel] using h.linked.ne v hv
  · simp only [allPorts_relabel, Multiset.forall_mem_map_iff] at hc ⊢
    simp only [relabel, List.forall_mem_map] at hc
    exact h.linked.spread (fun w => c (F w)) hc
  have hσ' : ∀ d ∈ allPorts (outerVertex ls ::ₘ G), σ (F d.1) = d.1 := by
    intro d hd
    rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hd
      exact hσ (.inl l, true) (leg_mem h.paired (List.mem_reverse.1 hl))
    · exact hσ d hd
  have hp := h.paired
  have hq := h.plane
  rw [e]
  generalize outerVertex ls ::ₘ G = K at hσ' hp hq
  intro c hc
  obtain ⟨φ, h1, h2⟩ := hq (fun w => if (w, true) ∈ allPorts K then c (F w) else 0) ⟨fun v hv => by
    refine Eq.trans ?_ (hc.even _ (Multiset.mem_map_of_mem _ hv))
    rw [relabel, List.map_map]
    exact congrArg _ (List.map_congr_left fun d hd => ite_eq_left (mem_any hp (mem_allPorts.2 ⟨v, hv, hd⟩) _)),
    fun d hd => ite_eq_right fun h => hd (mem_any hp h _)⟩
  refine ⟨fun d => φ (σ d.1, d.2), ?_, Multiset.forall_mem_map_iff.2 fun v hv => ?_⟩
  · rw [allPorts_relabel]
    refine Multiset.forall_mem_map_iff.2 fun d hd => ?_
    simpa [hσ' d hd, mem_any hp hd true, mate] using h1 d hd
  · simp only [← turns_relabel, relabel_relabel]
    rw [relabel_eq_self fun d hd => hσ' d (mem_allPorts.2 ⟨v, hv, hd⟩)]
    exact h2 v hv

lemma disc_of_rename {ls : List ℕ} {G : Net (ℕ ⊕ E)} {u : E → E'} (hp : Paired (outerVertex ls ::ₘ G))
    (h : IsDisc ls (G.map (rename u))) : IsDisc ls G := by
  obtain ⟨f, hf⟩ := exists_factor (X := ℕ ⊕ E) hp h.nodup Sum.inr
  have hf : ∀ d ∈ allPorts G, Sum.elim .inl f (Sum.map id u d.1) = d.1 := by
    intro d hd
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    have := hf v hv
    simp only [rename_eq, relabel_relabel, relabel_eq_iff] at this
    have := this d hd
    obtain ⟨l | e, s⟩ := d
    · rfl
    · simpa using this
  have e : (G.map (rename u)).map (relabel (Sum.elim .inl f)) = G := by
    rw [Multiset.map_map]
    refine (Multiset.map_congr rfl fun v hv => ?_).trans G.map_id
    exact (relabel_relabel ..).trans (relabel_eq_self fun d hd => hf d (mem_allPorts.2 ⟨v, hv, hd⟩))
  rw [← e]
  refine disc_relabel h _ (Sum.map id u) ?_ (by simp [relabel, outerVertex]) fun l hl => h.legs l ?_
  · rw [rename_eq, allPorts_relabel]
    exact Multiset.forall_mem_map_iff.2 fun d hd => congrArg _ (hf d hd)
  · rw [e] at hl
    rw [rename_eq, allPorts_relabel]
    exact Multiset.mem_map.2 ⟨_, hl, rfl⟩

lemma eq_of_mem_of_nodup_allPorts {R : Multiset X} {f : X → List (Port W)} (h : (allPorts (R.map f)).Nodup) {s t d} (hs : s ∈ R)
    (ht : t ∈ R) (h1 : d ∈ f s) (h2 : d ∈ f t) : s = t := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hs
  obtain rfl | ht := Multiset.mem_cons.1 ht
  · rfl
  rw [Multiset.map_cons, allPorts_cons, Multiset.nodup_add] at h
  exact (Multiset.disjoint_left.1 h.2.2 h1 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ ht, h2⟩)).elim

lemma nodup_of_ports {G : Net W} (h : (allPorts G).Nodup) (hne : ∀ v ∈ G, v ≠ []) : G.Nodup := by
  refine Multiset.nodup_iff_ne_cons_cons.2 ?_
  rintro v G rfl
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hne v (by simp))
  rw [allPorts_cons, Multiset.nodup_add] at h
  exact Multiset.disjoint_left.1 h.2.2 hd (by simp [hd])

lemma paired_loose {p G : Net W} (h : (allPorts p).Nodup) {v : List (Port W)} (hv : (v : Multiset _) = loose p) :
    Paired (p + G) ↔ Paired (v ::ₘ G) := by
  have e : ((allPorts p).filter fun d => mate d ∈ allPorts p).map mate = (allPorts p).filter fun d => mate d ∈ allPorts p := by
    refine (((h.filter _).map mate_injective).ext (h.filter _)).2 fun d => ?_
    conv_lhs => rw [← mate_mate d, Multiset.mem_map_of_injective mate_injective]
    simp only [Multiset.mem_filter, mate_mate, and_comm]
  have e' : allPorts p = ((allPorts p).filter fun d => mate d ∈ allPorts p) + loose p := by
    rw [loose]; convert (Multiset.filter_add_not _ _).symm
  generalize ((allPorts p).filter fun d => mate d ∈ allPorts p) = I at e e'
  simp only [Paired, allPorts_add, allPorts_cons, hv, e', add_assoc, Multiset.map_add, e, add_right_inj]

lemma replace_all {Pr : Net W → Prop} {bd : Net W → List (Port W)} {r : Prop → Prop → Prop} (hr : ∀ a, r a a)
    (ht : ∀ a b c, r a b → r b c → r a c) {H : Multiset (Net W)} (h : ∀ p ∈ H, ∀ G, r (Pr (p + G)) (Pr (bd p ::ₘ G)))
    (G) : r (Pr (G + H.join)) (Pr (G + H.map bd)) := by
  induction H using Multiset.induction generalizing G with
  | empty => exact hr _
  | cons p H ih =>
    rw [Multiset.forall_mem_cons] at h
    rw [Multiset.join_cons, add_left_comm]
    refine ht _ _ _ (h.1 _) ?_
    simpa using ih h.2 (bd p ::ₘ G)

lemma paired_join {bd : Net W → List (Port W)} (hb : ∀ p, (bd p : Multiset _) = loose p) {H : Multiset (Net W)}
    (h : ∀ p ∈ H, (allPorts p).Nodup) (v) : Paired (v ::ₘ H.join) ↔ Paired (v ::ₘ H.map bd) :=
  replace_all (Pr := Paired) (r := Iff) Iff.refl (fun _ _ _ => Iff.trans) (fun p hp _ => paired_loose (h p hp) (hb p)) {v}

lemma glue {ι : Type} (S : ι → W → Prop) (y : ι → W → ℕ) (h : ∀ i j w, S i w → S j w → y i w = y j w) :
    ∃ Y : W → ℕ, ∀ i w, S i w → Y w = y i w :=
  ⟨fun w => if e : ∃ i, S i w then y e.choose w else 0, fun i w hw =>
    (dite_eq_left ⟨i, hw⟩).trans (h _ _ _ (Exists.choose_spec (p := (S · w)) _) hw)⟩

end GaussianFoundations.Seed.Cut

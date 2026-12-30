-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Cut.Shapes

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {α β W Λ T : Type} {b M g Q m : ℕ}

lemma eq_of_piece {K : Multiset α} {f : α → Net W} (h : (allPorts (K.map f).join).Nodup) {s t d} (hs : s ∈ K)
    (ht : t ∈ K) (h1 : d ∈ allPorts (f s)) (h2 : d ∈ allPorts (f t)) : s = t := by
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem hs
  obtain rfl | ht := Multiset.mem_cons.1 ht
  · rfl
  obtain ⟨R, rfl⟩ := Multiset.exists_cons_of_mem ht
  rw [Multiset.map_cons, Multiset.join_cons, allPorts_add, Multiset.nodup_add] at h
  exact (Multiset.disjoint_left.1 h.2.2 h1 (by simp [h2])).elim

/-- Construction for count used in `Seed.Cut.tag_both`, `Seed.Cut.word_both`. -/
def both (x : ℕ → Bool) (u : Λ → ℕ) : ℕ ⊕ Λ → ℕ := Sum.elim (fun k => (x k).toNat) u

lemma word_both (x) (u : Λ → ℕ) : word (both x u) = Sum.map (fun k => (k, (x k).toNat)) u := by
  ext1 (l | e) <;> rfl

lemma tag_both (x) (u : Λ → ℕ) : tag (both x u) = Sum.map (fun k => (k, (x k).toNat)) fun e => (e, u e) := by
  ext1 (l | e) <;> rfl

/-- `relabel (Sum.map Prod.fst id)`, as used in `Seed.Cut.strip_word`, `Seed.Cut.disc_strip`. -/
def strip : List (Port ((ℕ × ℕ) ⊕ ℕ)) → List (Port (ℕ ⊕ ℕ)) := relabel (Sum.map Prod.fst id)

lemma strip_word (x) (u : Λ → ℕ) (v) : strip (relabel (word (both x u)) v) = rename u v := by
  rw [strip, relabel_relabel, rename_eq, relabel_eq_iff]
  rintro ⟨l | e, s⟩ - <;> rfl

lemma word_rename (x) (u : Λ → ℕ) (v) : relabel (word (both x id)) (rename u v) = relabel (word (both x u)) v := by
  rw [rename_eq, relabel_relabel, relabel_eq_iff]
  rintro ⟨l | e, s⟩ - <;> rfl

lemma disc_strip {x} {G : Net ((ℕ × ℕ) ⊕ ℕ)} (h : IsDisc (legWords b x) G) :
    IsDisc (List.range b) (G.map strip) ∧ ∀ v ∈ G, relabel (word (both x id)) (strip v) = v := by
  have key : ∀ d ∈ allPorts G, word (both x id) (Sum.map Prod.fst id d.1) = d.1 := by
    rintro ⟨l | e, s⟩ hd
    · have : l ∈ legWords b x := by
        simpa [outerVertex, h.legs l] using mem_any h.paired (w := .inl l) (s := s) (by simp [hd]) false
      obtain ⟨k, -, rfl⟩ := List.mem_map.1 this
      rfl
    · rfl
  refine ⟨disc_relabel h _ _ key (by simp [relabel_rim_eq_rim_map, legWords, Function.comp_def]) fun l hl => ?_, fun v hv =>
    (relabel_relabel ..).trans (relabel_eq_self fun d hd => key d (mem_allPorts.2 ⟨v, hv, hd⟩))⟩
  rw [allPorts_relabel] at hl
  obtain ⟨⟨k | e, s⟩, hd, ⟨⟩⟩ := Multiset.mem_map.1 hl
  exact h.legs _ hd

namespace PlaneGluingFamily

/-- Construction for count used in `Seed.Cut.PlaneGluingFamily.piece_mem`, `Seed.Cut.PlaneGluingFamily.Over.tile`. -/
abbrev Filled (A : PlaneGluingFamily b M g Q) (Z : Finset Counter) (m : ℕ) (T : Type) :=
  ((A.box Z).expand m).Tile × Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T)

variable {A : PlaneGluingFamily b M g Q} {Z : Finset Counter}

/-- `a.1.1.1.map Prod.fst`, as used in `Seed.Cut.PlaneGluingFamily.piece_mem`, `Seed.Cut.PlaneGluingFamily.pieces_mem`. -/
def piece (a : A.Filled Z m T) : Net (ℕ ⊕ A.Λ) := a.1.1.1.map Prod.fst

lemma piece_mem (a : A.Filled Z m T) : piece a ∈ A.Ps := (mem_shapes.1 a.1.1.2).1

lemma pieces_mem (K : Multiset (A.Filled Z m T)) : ∀ p ∈ K.map piece, p ∈ A.Ps :=
  Multiset.forall_mem_map_iff.2 fun a _ => piece_mem a

/-- `(K.bind Prod.snd).map Prod.snd`, as used in `Seed.Cut.PlaneGluingFamily.bijOn_tiles`, `Seed.Cut.PlaneGluingFamily.Over.tiles_eq`. -/
def tiles (K : Multiset (A.Filled Z m T)) : Multiset T := (K.bind Prod.snd).map Prod.snd

variable (ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))) (count : T → Counter)

/-- Conditions for count with fields `shape`, `idx`, `tile`. See `Seed.Cut.PlaneGluingFamily.exists_local`. -/
structure Local (y : ℕ ⊕ A.Λ → ℕ) (a : A.Filled Z m T) : Prop where
  shape : a.2.map Prod.fst = a.1.1.1
  idx : idx a.1 = (A.bd (piece a)).map fun d => y d.1
  tile : ∀ c ∈ a.2, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1

/-- Conditions for count with fields `paired`, `loc`. See `Seed.Cut.PlaneGluingFamily.Over.tile`. -/
structure Over (y : ℕ ⊕ A.Λ → ℕ) (K : Multiset (A.Filled Z m T)) : Prop where
  paired : Paired (outerVertex (List.range b) ::ₘ (K.map piece).map A.bd)
  loc : ∀ a ∈ K, Local ports count y a

variable {ports count} {K K' : Multiset (A.Filled Z m T)} {x : ℕ → Bool} {y : ℕ ⊕ A.Λ → ℕ} {u u' : A.Λ → ℕ}

lemma Local.piece_eq {a : A.Filled Z m T} (h : Local ports count y a) : piece a = a.2.map fun c => c.1.1 := by
  rw [piece, ← h.shape, Multiset.map_map]; rfl

lemma Over.join_eq (h : Over ports count y K) : (K.map piece).join = (K.bind Prod.snd).map fun c => c.1.1 := by
  rw [Multiset.map_bind]
  exact Multiset.bind_congr fun a ha => (h.loc a ha).piece_eq

lemma Over.tile (h : Over ports count y K) {c} (hc : c ∈ K.bind Prod.snd) :
    count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1 := by
  obtain ⟨a, ha, hc⟩ := Multiset.mem_bind.1 hc
  exact (h.loc a ha).tile c hc

lemma Over.tiles_eq (h : Over ports count y K) : (tiles K).map ports = (K.map piece).join.map (relabel (word y)) := by
  rw [h.join_eq, tiles, Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun c hc => (h.tile hc).2

lemma Over.tiles_paired (h : Over ports count (both x u) K) : Paired (outerVertex (legWords b x) ::ₘ (tiles K).map ports) := by
  rw [h.tiles_eq, word_both]
  exact paired_rim_map_relabel _ _ ((paired_join A.bd_eq (fun p hp => A.nodup p (pieces_mem K p hp)) _).2 h.paired)

lemma Over.diagram (h : Over ports count (both x u) K) :
    K.map Prod.fst ∈ ((A.box Z).expand m).diagrams (legWords b x) := by
  have := paired_rim_map_relabel (fun k => (k, (x k).toNat)) (fun e => (e, u e)) h.paired
  have e : (K.map Prod.fst).map ((A.box Z).expand m).ports =
      ((K.map piece).map A.bd).map (relabel (tag (both x u))) := by
    simp only [Multiset.map_map]
    exact Multiset.map_congr rfl fun a ha => expand_ports (h.loc a ha).idx
  rw [← tag_both, ← e] at this
  exact this

lemma exists_over (hD : K.map Prod.fst ∈ ((A.box Z).expand m).diagrams (legWords b x))
    (hK : ∀ a ∈ K, a.2 ∈ A.fills ports count a.1.1.1 (idx a.1)) : ∃ u, Over ports count (both x u) K := by
  have hp : Paired (outerVertex (List.range b) ::ₘ (K.map piece).map A.bd) := by
    have := expand_diagram hD
    rw [Multiset.map_map] at this ⊢
    exact this
  have nd := (A.sound _ (pieces_mem K) hp).2.2.1.nodup
  choose y hy ht using fun a : {a // a ∈ K} => (hK a.1 a.2).2
  have mem (d : Port ((ℕ × ℕ) ⊕ A.Λ × ℕ)) :
      d ∈ allPorts (W := (ℕ × ℕ) ⊕ A.Λ × ℕ) ((K.map Prod.fst).map ((A.box Z).expand m).ports) ↔
      ∃ a : {a // a ∈ K}, d ∈ relabel (tag (y a)) (A.bd (piece a.1)) := by
    refine mem_allPorts.trans ⟨?_, fun ⟨a, h⟩ =>
      ⟨_, Multiset.mem_map.2 ⟨_, Multiset.mem_map_of_mem Prod.fst a.2, expand_ports (hy a)⟩, h⟩⟩
    rintro ⟨v, hv, hd⟩
    obtain ⟨s, hs, e⟩ := Multiset.mem_map.1 hv
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hs
    obtain rfl : relabel (tag (y ⟨a, ha⟩)) (A.bd (piece a)) = v := (expand_ports (hy ⟨a, ha⟩)).symm.trans e
    exact ⟨⟨a, ha⟩, hd⟩
  obtain ⟨G, hG, mem⟩ : ∃ G : Net ((ℕ × ℕ) ⊕ A.Λ × ℕ), Paired (outerVertex (legWords b x) ::ₘ G) ∧
    ∀ d, d ∈ allPorts G ↔ ∃ a : {a // a ∈ K}, d ∈ relabel (tag (y a)) (A.bd (piece a.1)) := ⟨_, hD, mem⟩
  have leg (a : {a // a ∈ K}) {k s} (h : (.inl k, s) ∈ allPorts (piece a.1)) : y a (.inl k) = (x k).toNat := by
    obtain rfl : s = true := by cases s; exacts [(A.no_leg (piece_mem _) _ h).elim, rfl]
    have := (mem _).2 ⟨a, List.mem_map_of_mem (A.mem_bd.2 ⟨h, A.no_leg (piece_mem _) _⟩)⟩
    have := mem_any hG (by rw [allPorts_cons]; exact Multiset.mem_add.2 (.inr this)) false
    rw [allPorts_cons, Multiset.mem_add, mem] at this
    obtain h | ⟨a', h⟩ := this
    · simp [outerVertex, legWords, tag] at h
      exact h.2.symm
    · obtain ⟨⟨w, s⟩, h, e⟩ := List.mem_map.1 h
      obtain ⟨e, rfl⟩ := Prod.mk.inj e
      obtain ⟨rfl, -⟩ := tag_inj e
      exact (A.no_leg (piece_mem _) _ (A.mem_bd.1 h).1).elim
  obtain ⟨u, hu⟩ := glue (fun (a : {a // a ∈ K}) e => ∃ s, (.inr e, s) ∈ allPorts (piece a.1))
    (fun a e => y a (.inr e)) <| by
    rintro a a' e ⟨s, h⟩ ⟨s', h'⟩
    by_cases ne : (.inr e, s') ∈ allPorts (piece a.1)
    · rw [Subtype.ext (eq_of_piece nd a.2 a'.2 ne h')]
    obtain rfl | rfl := Bool.eq_or_eq_not s' s
    · exact (ne h).elim
    have : (.inr (e, y a (.inr e)), s) ∈ allPorts G := (mem _).2 ⟨a, List.mem_map.2 ⟨_, A.mem_bd.2 ⟨h, ne⟩, rfl⟩⟩
    obtain ⟨a'', h⟩ := (mem _).1 (inner_any hG this !s)
    obtain ⟨⟨w, s''⟩, h, eq⟩ := List.mem_map.1 h
    obtain ⟨eq, rfl⟩ := Prod.mk.inj eq
    obtain ⟨rfl, eq'⟩ := tag_inj (y' := y a) (w' := .inr e) eq
    rw [← eq', Subtype.ext (eq_of_piece nd a''.2 a'.2 (A.mem_bd.1 h).1 h')]
  refine ⟨u, hp, fun a ha => ?_⟩
  have eq : ∀ d ∈ allPorts (piece a), both x u d.1 = y ⟨a, ha⟩ d.1 := by
    rintro ⟨k | e, s⟩ hd
    exacts [(leg ⟨a, ha⟩ hd).symm, hu ⟨a, ha⟩ e ⟨s, hd⟩]
  refine ⟨(hK a ha).1, (hy ⟨a, ha⟩).trans (List.map_congr_left fun d hd => (eq d (A.mem_bd.1 hd).1).symm),
    fun c hc => (ht ⟨a, ha⟩ c hc).imp_right fun h => h.trans (relabel_eq_iff.2 fun d hd => word_eq_iff.2 (eq d ?_))⟩
  exact mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ ((hK a ha).1 ▸ Multiset.mem_map_of_mem _ hc), hd⟩

lemma exists_local (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) {p} (hp : p ∈ A.Ps) {R : Multiset T}
    (h : p.Rel (fun v t => relabel (word (both x u)) v = ports t) R) (hZ : ∀ t, count t ∈ Z) :
    ∃ a : A.Filled Z m T, Local ports count (both x u) a ∧ piece a = p ∧ a.2.map Prod.snd = R := by
  obtain ⟨q, rfl, rfl, hq⟩ : ∃ q : Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T), (q.map Prod.fst).map Prod.fst = p ∧
      q.map Prod.snd = R ∧ ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word (both x u)) c.1.1 := by
    clear hp
    induction h with
    | zero => exact ⟨0, by simp⟩
    | @cons v t _ _ h _ ih =>
      obtain ⟨q, rfl, rfl, hq⟩ := ih
      exact ⟨((v, count t), t) ::ₘ q, by simp, by simp, Multiset.forall_mem_cons.2 ⟨⟨rfl, h.symm⟩, hq⟩⟩
  have hs : q.map Prod.fst ∈ A.shapes Z :=
    mem_shapes.2 ⟨hp, Multiset.forall_mem_map_iff.2 fun c hc => (hq c hc).1 ▸ hZ _⟩
  obtain ⟨d, h1, h2⟩ := expand_exists (S := A.box Z) (m := m) ⟨_, hs⟩
    (ys := (A.bd ((q.map Prod.fst).map Prod.fst)).map fun d => both x u d.1) ⟨List.length_map _, by
    rw [List.forall_mem_map]
    rintro ⟨k | e, s⟩ hd
    · exact (Bool.toNat_lt _).trans_le h2
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 (A.mem_bd.1 hd).1
    rw [Multiset.map_map] at hv
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hv
    exact hm c.2 _ s ((hq c hc).2 ▸ List.mem_map.2 ⟨_, hd, rfl⟩)⟩
  have e : piece (A := A) (d, q) = (q.map Prod.fst).map Prod.fst := congrArg (fun s => s.1.map Prod.fst) h1
  exact ⟨(d, q), ⟨(congrArg Subtype.val h1).symm, e ▸ h2, hq⟩, e, rfl⟩

lemma exists_locals (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    {H : Multiset _} (hH : ∀ p ∈ H, p ∈ A.Ps) {R : Multiset T}
    (h : H.join.map (relabel (word (both x u))) = R.map ports) :
    ∃ K : Multiset (A.Filled Z m T), (∀ a ∈ K, Local ports count (both x u) a) ∧ K.map piece = H ∧ tiles K = R := by
  rw [← Multiset.rel_eq, Multiset.rel_map] at h
  induction H using Multiset.induction generalizing R with
  | empty => exact ⟨0, by simp, rfl, (Multiset.rel_zero_left.1 h).symm⟩
  | cons p H ih =>
    rw [Multiset.forall_mem_cons] at hH
    rw [Multiset.join_cons, Multiset.rel_add_left] at h
    obtain ⟨R, R', h, h', rfl⟩ := h
    obtain ⟨a, ha, rfl, rfl⟩ := exists_local h2 hm hH.1 h hZ
    obtain ⟨K, hK, rfl, rfl⟩ := ih hH.2 h'
    exact ⟨a ::ₘ K, Multiset.forall_mem_cons.2 ⟨ha, hK⟩, by simp, by simp [tiles]⟩

lemma Over.unique (h : Over ports count (both x u) K) (h' : Over ports count (both x u') K') (eR : tiles K = tiles K')
    (nd : (allPorts ((tiles K).map ports)).Nodup) (eH : K.map piece = K'.map piece)
    (eu : ∀ v ∈ (K.map piece).join, rename u v = rename u' v) : K = K' := by
  have disc := (A.sound _ (pieces_mem K) h.paired).2.1
  refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
    (nodup_of_ports disc.nodup disc.linked.ne).of_map.of_map).2 fun a ha => ?_)
    (by simpa using (congrArg Multiset.card eH).ge)
  obtain ⟨a', ha', e⟩ := Multiset.mem_map.1 (eH ▸ Multiset.mem_map_of_mem piece ha)
  have l := h.loc a ha
  have l' := h'.loc a' ha'
  have ew : ∀ v ∈ piece a, relabel (word (both x u)) v = relabel (word (both x u')) v := fun v hv => by
    rw [← word_rename, eu v (Multiset.mem_bind.2 ⟨a, ha, hv⟩), word_rename]
  have e' := e
  rw [l.piece_eq, l'.piece_eq] at e'
  have e2 : a.2 = a'.2 := by
    refine Multiset.eq_of_le_of_card_le ((Multiset.le_iff_subset
      (l.piece_eq ▸ A.piece_nodup (piece_mem a)).of_map).2 fun c hc => ?_)
      (by simpa using (congrArg Multiset.card e').le)
    have hv := Multiset.mem_map_of_mem (fun c => c.1.1) hc
    obtain ⟨c', hc', ev⟩ := Multiset.mem_map.1 (e' ▸ hv)
    rw [← l.piece_eq] at hv
    have ep : ports c.2 = ports c'.2 := by rw [(l.tile c hc).2, (l'.tile c' hc').2, ev, ew _ hv]
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil (ports c.2)
      (by simpa [(l.tile c hc).2, relabel] using (A.vertex _ (piece_mem a) _ hv).1)
    have m' : c'.2 ∈ tiles K' := Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨a', ha', hc'⟩)
    have et : c.2 = c'.2 :=
      eq_of_mem_of_nodup_allPorts nd (Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨a, ha, hc⟩)) (eR ▸ m') hd (ep ▸ hd)
    rwa [show c = c' from Prod.ext (Prod.ext ev.symm (by rw [← (l.tile c hc).1, et, (l'.tile c' hc').1])) et]
  rwa [show a = a' from Prod.ext (expand_ext (Subtype.ext (by rw [← l.shape, e2, l'.shape])) ?_) e2]
  rw [l.idx, l'.idx, e]
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 (A.mem_bd.1 hd).1
  exact (word_eq_iff.1 (relabel_eq_iff.1 (ew v hv) d hd)).symm

theorem bijOn_tiles (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    (h3 : ∀ t, (ports t).length ≤ 3) (good : ∀ R : Multiset T, Paired (outerVertex (legWords b x) ::ₘ R.map ports) →
      R.card ≤ M ∧ IsDisc (legWords b x) (R.map ports)) :
    Set.BijOn tiles {K : Multiset (A.Filled Z m T) | ∃ u, Over ports count (both x u) K}
      {R | Paired (outerVertex (legWords b x) ::ₘ R.map ports)} := by
  have ex {R : Multiset T} (hR : Paired (outerVertex (legWords b x) ::ₘ R.map ports)) :=
    A.exist _ (disc_strip (good R hR).2).1 (by simpa using (good R hR).1) (by
      simp only [Multiset.forall_mem_map_iff]; simp [strip, relabel, h3])
  refine ⟨fun K ⟨u, h⟩ => h.tiles_paired, ?_, fun R hR => ?_⟩
  · rintro K ⟨u, h⟩ K' ⟨u', h'⟩ e
    obtain ⟨H, u₀, -, -, -, uniq⟩ := ex h.tiles_paired
    obtain ⟨rfl, e1⟩ := uniq _ u (pieces_mem K) h.paired (by simp only [h.tiles_eq, Multiset.map_map,
      Function.comp_apply, strip_word])
    obtain ⟨e2, e3⟩ := uniq _ u' (pieces_mem K') h'.paired (by simp only [e, h'.tiles_eq, Multiset.map_map,
      Function.comp_apply, strip_word])
    exact h.unique h' e (good _ h.tiles_paired).2.nodup e2.symm fun v hv => (e1 v hv).trans (e3 v hv).symm
  obtain ⟨H, u, hH, hp, e, -⟩ := ex hR
  have e := congrArg (Multiset.map (relabel (word (both x id)))) e
  rw [Multiset.map_map, Multiset.map_map] at e
  simp only [Function.comp_apply, word_rename] at e
  rw [Multiset.map_congr rfl (disc_strip (good R hR).2).2, Multiset.map_id'] at e
  obtain ⟨K, hK, rfl, rfl⟩ := exists_locals h2 hm hZ hH e
  exact ⟨K, ⟨u, hp, hK⟩, rfl⟩

end PlaneGluingFamily

end GaussianFoundations.Seed.Cut

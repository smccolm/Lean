-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Pieces
import GaussianModel.Foundations.PlanarCrossing.Division.Euler
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Finset Classical

namespace GaussianFoundations.Seed.Division

section Map

variable {W W' : Type} (ι : W → W') {N : Net W}

lemma allPorts_map : allPorts (N.map (List.map (Prod.map ι id))) = (allPorts N).map (Prod.map ι id) := by
  simp [allPorts, Multiset.bind_map, Multiset.map_bind]

lemma paired_map (h : Paired N) : Paired (N.map (List.map (Prod.map ι id))) := by
  rw [Paired, allPorts_map]
  conv_rhs => rw [← h]
  simp only [Multiset.map_map]; rfl

lemma linked_map (h : Linked N) : Linked (N.map (List.map (Prod.map ι id))) := by
  refine ⟨Multiset.forall_mem_map_iff.2 fun v hv => by simpa using h.ne v hv, fun c hc => ?_⟩
  simp only [allPorts_map, Multiset.forall_mem_map_iff, List.forall_mem_map] at hc ⊢
  exact h.spread (c ∘ ι) hc

lemma loose_map_le : (loose (N.map (List.map (Prod.map ι id)))).card ≤ (loose N).card := by
  rw [loose, allPorts_map, Multiset.filter_map, Multiset.card_map]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun d hd m => hd (Multiset.mem_map_of_mem (Prod.map ι id) m))

lemma countP_ports (ports : ℕ → List (Port W)) (S : Finset ℕ) (P : Port W → Prop) [DecidablePred P] :
    ((allPorts (S.val.map ports)).filter P).card = ∑ v ∈ S, (ports v).countP (P ·) := by
  induction S using Finset.cons_induction with
  | empty => rfl
  | cons a S _ ih => rw [sum_cons, ← ih, cons_val]; simp [List.countP_eq_length_filter]

lemma countP_le_add {α : Type} (P Q : α → Bool) (l : List α) (F : ℕ → ℕ)
    (h : ∀ j d, l[j]? = some d → P d → Q d ∨ 0 < F j) : l.countP P ≤ l.countP Q + ∑ j ∈ range l.length, F j := by
  induction l generalizing F with
  | nil => simp
  | cons a l ih =>
    have h1 := ih (F <| · + 1) fun j => h (j + 1)
    have h2 := h 0 a rfl
    simp only [List.countP_cons, List.length_cons, sum_range_succ']; clear h ih; grind

end Map

theorem piecesClaim : PiecesClaim := by
  intro L E p ports G ls γ hs hG
  obtain ⟨n, hw⟩ := hs.exists_isEdgeNumberingWire
  obtain ⟨Γ, rfl, rfl⟩ : ∃ Γ : Cubic, Γ.G = G ∧ Γ.n = n := ⟨⟨G, n, hw.mem, hw.symm⟩, rfl, rfl⟩
  obtain ⟨r, ht⟩ := Cubic.exists_true hG (sparse hs hw)
  obtain ⟨f, h, hr⟩ := exists_labels hG ht.lt
  choose! o o1 o2 using fun d => (mem_ports (G := Γ.G) (f := ports) (d := d)).1
  have own {v d} (hv : v ∈ Γ.G) (hd : d ∈ ports v) : o d = v :=
    have m := mem_ports.2 ⟨v, hv, hd⟩; hs.owner (o1 d m) hv (o2 d m) hd
  let ι : L ⊕ E → L ⊕ E × ℕ × ℕ :=
    Sum.map id fun e => (e, fld p.hb (f (o (.inr e, true))) 3, fld p.hb (f (o (.inr e, false))) 3)
  have net {S : Finset ℕ} (hS : S ⊆ Γ.G) :
      (S.val.map f).map (p.labelledPorts ports) = (S.val.map ports).map (List.map (Prod.map ι id)) := by
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun v hv => List.ext_getElem? fun j => ?_
    replace hv := hS hv
    simp only [Function.comp, Par.labelledPorts, h.vert v hv, List.getElem?_mapIdx, List.getElem?_map]
    rcases he : (ports v)[j]? with _ | ⟨l | e, b⟩
    · rfl
    · rfl
    have hj := hs.lt hv he
    have e1 := own hv (List.mem_of_getElem? he)
    have e2 := own (Γ.mem v hv j hj) (hw.edge v hv j _ _ he)
    cases b <;> simp only [Bool.not_true, Bool.not_false] at e2 <;> simp [ι, e1, e2, h.nb v hv j hj]
  refine ⟨pieces p Γ r f, fun H => ⟨fun ⟨a, b, c⟩ => h.only hs hw ht.toSolves hr a b c, ?_⟩,
    forall_mem_image.2 fun A _ => ⟨card_image_le.trans (ht.card_le A), fun ne => ?_⟩, ?_⟩
  · rintro rfl
    rw [h.bind_pieces, net subset_rfl]
    refine ⟨h.passes hw ht hr, ?_, ?_⟩
    · rw [Multiset.map_map]; exact (Multiset.map_congr rfl h.vert).trans (Multiset.map_id' _)
    · convert paired_map ι hs.paired using 1
      rw [Multiset.map_cons]; congr 1; simp [outerVertex, ι]
  · rw [h.val, net (filter_subset _ _)]
    refine linked_map ι ⟨Multiset.forall_mem_map_iff.2 fun v hv => ne v (mem_filter.1 hv).1, fun c hc d hd d' hd' cd => ?_⟩
    replace hc (v) (hv : v ∈ Γ.G) (e : r v p.s = A) := hc _ (Multiset.mem_map_of_mem _ (mem_filter.2 ⟨hv, e⟩))
    have := ht.conn.spread (fun v => r v p.s = A → ∀ d ∈ ports v, c d.1) fun v hv j hj e => by
      obtain e' | ⟨w, b, d1, d2⟩ := hw.cases hv j
      · rw [e']
      replace d1 := List.mem_of_getElem? d1
      exact ⟨fun a e' d hd => hc _ (Γ.mem v hv j hj) e' _ d2 _ hd (a (e.symm.trans e') (_, b) d1),
        fun a e' d hd => hc _ hv e' _ d1 _ hd (a (e.trans e') (_, !b) d2)⟩
    obtain ⟨u, hu, du⟩ := mem_ports.1 hd
    obtain ⟨v, hv, dv⟩ := mem_ports.1 hd'
    rw [mem_filter] at hu hv
    have a := (this u hu.1).1 fun e x hx => hc u hu.1 e _ du _ hx cd
    exact (this v hv.1).2 (by rw [hv.2]; rwa [hu.2] at a) hv.2 _ dv
  have legs : ∑ v ∈ Γ.G, (ports v).countP (fun d => decide d.1.isLeft) ≤ ls.length := by
    rw [← countP_ports, ← List.length_map (fun l => ((.inl l, true) : Port (L ⊕ E))), ← Multiset.coe_card]
    refine Multiset.card_le_card ((Multiset.le_iff_subset (hs.nodup.filter _)).2 fun d hd => ?_)
    have no (l) : (.inl l, false) ∉ allPorts (Γ.G.val.map ports) := fun m =>
      have ⟨v, hv, m⟩ := mem_ports.1 m; hs.legs v hv l m
    obtain ⟨m, e⟩ := Multiset.mem_filter.1 hd
    obtain ⟨l | _, _ | _⟩ := d
    · exact (no l m).elim
    · simpa [no, outerVertex] using mate_mem hs.paired (d := (.inl l, true)) (by simp [m])
    all_goals cases e
  suffices le : ∑ X ∈ pieces p Γ r f, (loose (X.val.map (p.labelledPorts ports))).card ≤ ls.length + Γ.cut (r · p.s) by
    linarith [Nat.mul_le_mul_left (2 ^ p.k) le, ht.cut_le]
  refine le_trans ?_ (Nat.add_le_add_right legs _)
  rw [h.sum_pieces, Cubic.cut, ← sum_add_distrib,
    ← sum_fiberwise_of_maps_to (s := Γ.G) fun v hv => mem_image_of_mem (r · p.s) hv]
  refine sum_le_sum fun A _ => ?_
  rw [h.val, net (filter_subset _ _)]
  refine (loose_map_le ι).trans ?_
  rw [loose, @countP_ports]
  refine sum_le_sum fun v m => ?_
  obtain ⟨hv, rfl⟩ := mem_filter.1 m
  refine (countP_le_add _ _ _ _ ?_).trans (Nat.add_le_add_left (sum_le_sum_of_subset (range_mono (hs.deg v hv))) _)
  rintro j ⟨l | e, b⟩ he no
  · simp
  rw [@decide_eq_true_eq] at no
  refine .inr (Nat.pos_of_ne_zero fun z => no (mem_ports.2 ⟨_, mem_filter.2 ⟨Γ.mem v hv j (hs.lt hv he), ?_⟩,
    hw.edge v hv j _ _ he⟩))
  simpa using z

lemma rename_labelledPorts {L E : Type} (p : Par) (ports : ℕ → List (Port (L ⊕ E))) (y : ℕ) :
    rename Prod.fst (p.labelledPorts ports y) = ports (p.vert y) := by
  refine List.ext_getElem? fun j => ?_
  simp only [rename, Par.labelledPorts, List.getElem?_mapIdx, List.getElem?_map]
  rcases (ports (p.vert y))[j]? with _ | ⟨l | e, b⟩ <;> rfl

lemma exists_subsets (Q : ℕ) {n m : ℕ} (h : n ≤ m) (hm : 0 < m) :
    ∃ All : Finset (Finset ℕ), #All ≤ (Q + 1) * m ^ Q ∧ ∀ X, X ∈ All ↔ #X ≤ Q ∧ ∀ y ∈ X, y < n := by
  refine ⟨(range (Q + 1)).biUnion (powersetCard · (range n)), ?_, by simp [subset_iff]⟩
  refine (card_biUnion_le_card_mul _ _ (m ^ Q) fun i hi => ?_).trans (by rw [card_range])
  rw [card_powersetCard, card_range]
  exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hm (mem_range_succ_iff.1 hi)))

theorem divisionClaim : DivisionClaim := by
  intro g
  obtain ⟨Q, hQ⟩ : ∃ Q, ∀ a, (Par.mk (g + 1) a).Q = Q := ⟨2 ^ (69 * (g + 1 + 2)), fun _ => by rw [Par.Q]⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ a, 1 ≤ a → (Par.mk (g + 1) (a + 1)).hb * 5 ≤ a * C :=
    ⟨(Par.mk (g + 1) 2).hb * 5, fun a ha => by
      simp only [Par.hb, Par.d, Par.s, ← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by nlinarith))⟩
  refine ⟨Q + C * Q, fun E N deg => ?_⟩
  obtain ⟨p, hk, rfl, ha, hb⟩ : ∃ p : Par, p.k = g + 1 ∧ p.Q = Q ∧ #N ≤ 2 ^ p.a ∧ 2 ^ (p.hb * 5) ≤ (#N + 2) ^ C := by
    refine ⟨⟨g + 1, Nat.log 2 (#N + 2) + 1⟩, rfl, hQ _, le_self_add.trans (Nat.lt_pow_succ_log_self one_lt_two _).le, ?_⟩
    refine (Nat.pow_le_pow_right two_pos (hC _ (Nat.log_pos one_lt_two (by omega)))).trans ?_
    rw [pow_mul]; exact Nat.pow_le_pow_left (Nat.pow_log_le_self _ (by omega)) _
  obtain ⟨ports, idx, i1, i2⟩ : ∃ (ports : ℕ → List (Port (ℕ ⊕ E))) (idx : _ → ℕ),
      (∀ i < #N, ports i ∈ N ∧ idx (ports i) = i) ∧ ∀ v ∈ N, idx v < #N ∧ ports (idx v) = v :=
    ⟨fun i => if h : i < #N then N.equivFin.symm ⟨i, h⟩ else [], fun v => if h : v ∈ N then N.equivFin ⟨v, h⟩ else 0,
      fun i h => by simp [h], fun v h => by simp [h]⟩
  let net (X : Finset ℕ) := X.val.map (p.labelledPorts ports)
  obtain ⟨All, count, mem⟩ := exists_subsets p.Q hb (by positivity)
  let Ok := All.filter fun X => p.Passes ports X ∧ Linked (net X) ∧ ∀ y ∈ X, p.vert y < #N
  refine ⟨ℕ × ℕ, Ok.image net, card_image_le.trans ((card_filter_le _ _).trans ?_), forall_mem_image.2 fun X hX => ?_,
    fun ls G disc sub => ?_⟩
  · rw [pow_add, pow_mul]
    have (n : ℕ) : n + 1 ≤ (#N + 2) ^ n := Nat.lt_pow_self (by omega)
    exact count.trans (Nat.mul_le_mul_right _ (this p.Q))
  · obtain ⟨a, b, c, d⟩ := mem_filter.1 hX
    exact ⟨by simpa [net] using b.nonempty.ne_empty, le_add_right (by simpa [net] using ((mem X).1 a).1), c,
      Multiset.forall_mem_map_iff.2 fun y hy => rename_labelledPorts p ports y ▸ (i1 _ (d y hy)).1⟩
  have back : (G.map idx).map ports = G := by
    rw [Multiset.map_map]; exact (Multiset.map_congr rfl fun v hv => (i2 v (sub v hv)).2).trans (Multiset.map_id' _)
  have nd : G.Nodup := Multiset.nodup_iff_ne_cons_cons.2 fun v G' e => by
    obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (disc.linked.ne v (by simp [e]))
    have := disc.nodup
    rw [e, allPorts_cons, Multiset.nodup_add] at this
    exact Multiset.disjoint_left.1 this.2.2 (Multiset.mem_coe.2 hd) (by simp [hd])
  obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, G.map idx = V.val := ⟨⟨G.map idx, .of_map ports (back.symm ▸ nd)⟩, rfl⟩
  rw [hV] at back
  have inG (v) (hv : v ∈ V) : ports v ∈ G := back ▸ Multiset.mem_map_of_mem _ hv
  have lt : ∀ v ∈ V.val, v < #N := hV ▸ Multiset.forall_mem_map_iff.2 fun v hv => (i2 v (sub v hv)).1
  have surf : OnSurface ports V ls 0 := by
    refine ⟨fun v hv => deg _ (sub _ (inG v hv)), fun v hv l m => disc.legs l (mem_allPorts.2 ⟨_, inG v hv, m⟩),
      back.symm ▸ disc.nodup, back.symm ▸ disc.paired, 0, ?_⟩
    rw [back]
    intro f hf _
    obtain ⟨φ, a, b⟩ := disc.plane f ⟨Multiset.forall_mem_cons.2 ⟨List.sum_eq_zero (by
      simp only [outerVertex, List.forall_mem_map]; exact fun l _ => hf.supp _ (disc.legs l)), hf.even⟩,
      fun d hd => hf.supp d fun m => hd (by simp [m])⟩
    exact ⟨φ, fun d m => a d (by simp [m]), fun v m => b v (by simp [m])⟩
  obtain ⟨H₀, only, small, cut⟩ := piecesClaim _ _ p ports V ls 0 surf fun v hv => (lt v hv).trans_le ha
  have join (H : Multiset (Finset ℕ)) : (H.map net).join = (H.bind Finset.val).map (p.labelledPorts ports) :=
    (Multiset.map_bind ..).symm
  have erase (Y : Multiset ℕ) : (Y.map (p.labelledPorts ports)).map (rename Prod.fst) = (Y.map p.vert).map ports := by
    simp [rename_labelledPorts]
  refine ⟨H₀.val.map net, ?_, fun H => ⟨fun ⟨a, b, c⟩ => ?_, ?_⟩⟩
  · rw [Multiset.map_map, ← back, Multiset.card_map]
    change g * ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card ≤ #V + _
    generalize ∑ X ∈ H₀, (loose (X.val.map (p.labelledPorts ports))).card = x at cut
    rw [hk, pow_succ] at cut
    obtain le | le := le_total x ls.length
    · nlinarith
    · obtain ⟨y, rfl⟩ := exists_add_of_le le
      linarith [Nat.mul_le_mul_right y (Nat.lt_two_pow_self (n := g)).le]
  · choose! X X1 X2 using fun q hq => mem_image.1 (a q hq)
    have e : (H.map X).map net = H := by
      rw [Multiset.map_map]; exact (Multiset.map_congr rfl X2).trans (Multiset.map_id' _)
    rw [← e, join] at b c
    rw [← (only (H.map X)).1 ⟨Multiset.forall_mem_map_iff.2 fun q hq => (mem_filter.1 (X1 q hq)).2.1, ?_, c⟩, e]
    rw [← hV, ← b, erase]; simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun y hy => (i1 _ ?_).2.symm
    rw [Multiset.bind_map] at hy
    obtain ⟨q, hq, hy⟩ := Multiset.mem_bind.1 hy
    exact (mem_filter.1 (X1 q hq)).2.2.2 y hy
  · rintro rfl
    obtain ⟨a, b, c⟩ := (only _).2 rfl
    rw [join, erase, b]
    refine ⟨Multiset.forall_mem_map_iff.2 fun X hX => mem_image_of_mem _ (mem_filter.2 ?_), back, c⟩
    exact ⟨(mem X).2 ⟨(small X hX).1, (a X hX).lt⟩, a X hX, (small X hX).2 fun v hv => disc.linked.ne _ (inG v hv),
      fun y hy => lt _ (b ▸ Multiset.mem_map_of_mem _ (Multiset.mem_bind.2 ⟨X, hX, hy⟩))⟩

end GaussianFoundations.Seed.Division

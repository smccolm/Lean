-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.SimpleGraphs

open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E E' : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ : Port (ℕ ⊕ E) → Mark} {v : List (Port (ℕ ⊕ E))} {ls : List ℕ}

/-- `(d.1.map id f, d.2)`, as used in `Seed.PlanarityCertificateLabels.mate_relabel`, `Seed.PlanarityCertificateLabels.edged_relabel`. -/
def relabel (f : E → E') (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E') := (d.1.map id f, d.2)

@[simp] lemma edged_relabel {f : E → E'} {d} : Edged (relabel f d) ↔ Edged d := by
  obtain ⟨l | e, s⟩ := d <;> simp [relabel, edged_inr]

@[simp] lemma relabel_eq_leg {f : E → E'} {d l s} : relabel f d = (.inl l, s) ↔ d = (.inl l, s) := by
  obtain ⟨l | e, s⟩ := d <;> simp [relabel]

@[simp] lemma mate_relabel {f : E → E'} {d} : mate (relabel f d) = relabel f (mate d) := rfl

lemma passes_relabel (f : E → E') {μ' : Port (ℕ ⊕ E') → Mark}
    (inj : ∀ d ∈ v, ∀ c ∈ v, relabel f d = relabel f c → d = c) (h : ∀ d, d ∈ v ∨ Edged d → μ' (relabel f d) = μ d) :
    Passes b B μ' (v.map (relabel f)) ↔ Passes b B μ v := by
  have h1 (d) (hd : d ∈ v) := h d (.inl hd)
  have h2 (d) (he : Edged d) := h d (.inr he)
  have hl (l s) : (.inl l, s) ∈ v.map (relabel f) ↔ (.inl l, s) ∈ v := by
    simp only [List.mem_map, relabel_eq_leg, exists_eq_right]
  have h3 (l) (hd : leg l ∈ v) : μ' (leg l) = μ (leg l) := h1 _ hd
  have hb (d) : Branch μ' (relabel f d) ↔ Branch μ d := by by_cases he : Edged d <;> simp [Branch, he, h2]
  have hc (d) : Chord μ' (relabel f d) ↔ Chord μ d := by simp [Chord, hb]
  have hx (d) : cross μ' (relabel f d) = relabel f (cross μ d) := by by_cases h : Branch μ d <;> simp [cross, hb, h]
  have hr (d) : rise μ' (relabel f d) = rise μ d := by
    by_cases h : Chord μ d
    · simp [rise, hc, h, h2, h.1]
    · simp [rise, hc, h]
  have hf (d) (hd : d ∈ v) : (v.map (relabel f)).find? (fun d => decide (Edged d ∧ (μ' (mate d)).depth < (μ' d).depth)) =
      some (relabel f d) ↔ v.find? (fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth)) = some d := by
    rw [List.find?_map, find_congr (q := fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth))
      fun c _ => by by_cases he : Edged c <;> simp [he, h2], Option.map_eq_some_iff]
    exact ⟨fun ⟨c, hc, e⟩ => by rwa [← inj c (List.mem_of_find?_eq_some hc) d hd e], fun h => ⟨d, h, rfl⟩⟩
  have hs : (∀ p ∈ corners (v.map (relabel f)), Step b μ' (cross μ' p.1) p.2) ↔
      ∀ p ∈ corners v, Step b μ (cross μ p.1) p.2 := by
    rw [corners, ← List.map_rotate, List.zip_map, List.forall_mem_map]
    refine forall₂_congr fun p hp => ?_
    obtain ⟨p1, p2⟩ := mem_of_corner hp
    have := h (cross μ p.1) (by unfold cross; split_ifs with h; exacts [.inr h.1, .inl p1])
    constructor <;> rintro ⟨a1, a2, a3⟩ <;> constructor <;>
      simp only [Prod.map_fst, Prod.map_snd, hx, hr, this, h1 _ p2, edged_relabel, ne_eq, relabel_eq_leg] at a1 a2 a3 ⊢ <;>
      assumption
  have mm {d} (hd : d ∈ v) : relabel f d ∈ v.map (relabel f) := List.mem_map_of_mem hd
  constructor <;> rintro ⟨⟨t1, t2, t3, t4, t5⟩, s, l, c, m⟩
  · refine ⟨⟨fun d hd c hc => ?_, fun h => ?_, fun d hd he => ?_, fun d hd => ?_, t5.imp (hl _ _).1 ?_⟩, hs.1 s,
      fun k s h => ?_, fun d hd h => ?_, fun d hd => ⟨?_, fun he => ?_⟩⟩
    · rw [← h1 d hd, ← h1 c hc, t1 _ (mm hd) _ (mm hc)]
    · rw [← h3 _ h, t2 ((hl _ _).2 h)]
    · simpa [he, h2] using t3 _ (mm hd)
    · rw [← h1 d hd, t4 _ (mm hd), hf d hd]
    · rintro ⟨_, h, hu⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      exact ⟨d, hd, h1 d hd ▸ hu⟩
    · obtain ⟨rfl, a⟩ := l k s ((hl _ _).2 h); exact ⟨rfl, h3 k h ▸ a⟩
    · simpa [h.1, h2] using c _ (mm hd) ((hc d).2 h)
    · exact h1 d hd ▸ (m _ (mm hd)).1
    · simpa [he, h2] using (m _ (mm hd)).2
  · refine ⟨⟨List.forall_mem_map.2 fun d hd => List.forall_mem_map.2 fun c hc => ?_, fun h => ?_,
      List.forall_mem_map.2 fun d hd he => ?_, List.forall_mem_map.2 fun d hd => ?_,
      t5.imp (hl _ _).2 fun ⟨d, hd, hu⟩ => ⟨_, mm hd, (h1 d hd).symm ▸ hu⟩⟩, hs.2 s, fun k s h => ?_,
      List.forall_mem_map.2 fun d hd h => ?_, List.forall_mem_map.2 fun d hd => ⟨?_, fun he => ?_⟩⟩
    · rw [h1 d hd, h1 c hc, t1 _ hd _ hc]
    · rw [hl] at h; rw [h3 _ h, t2 h]
    · rw [edged_relabel] at he; simpa [he, h2] using t3 _ hd
    · rw [h1 d hd, t4 _ hd, hf d hd]
    · rw [hl] at h; obtain ⟨rfl, a⟩ := l k s h; exact ⟨rfl, (h3 k h).symm ▸ a⟩
    · rw [hc] at h; simpa [h.1, h2] using c _ hd h
    · exact (h1 d hd).symm ▸ (m _ hd).1
    · rw [edged_relabel] at he; simpa [he, h2] using (m _ hd).2

/-- Predicate for soundness used in `Seed.PlanarityCertificateLabels.glue`, `Seed.PlanarityCertificateLabels.tight`. -/
def Locally (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop :=
  ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ Passes b B ν v

lemma Locally.legs (h : Locally b B μ v) {l s} (hd : (.inl l, s) ∈ v) : s = true ∧ l < b :=
  (h.choose_spec.2.legs l s hd).imp_right And.left

lemma no_false_leg (h : ∀ v ∈ G, Locally b B μ v) (l : ℕ) : (.inl l, false) ∉ allPorts G := fun hd => by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using (h v hv).legs hd

/-- Construction for soundness used in `Seed.PlanarityCertificateLabels.allCorners_fst`, `Seed.PlanarityCertificateLabels.allCorners_snd`. -/
def allCorners (G : Net (ℕ ⊕ E)) : Multiset (Port (ℕ ⊕ E) × Port (ℕ ⊕ E)) := G.bind fun v => .ofList (corners v)

lemma allCorners_fst : (allCorners G).map Prod.fst = allPorts G := by
  simp [allCorners, allPorts, Multiset.map_bind, corners, List.map_fst_zip]

lemma allCorners_snd : (allCorners G).map Prod.snd = allPorts G := by
  rw [allCorners, Multiset.map_bind]
  exact Multiset.bind_congr fun v _ => by simpa [corners, List.map_snd_zip] using v.rotate_perm 1

theorem tight (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex ls ::ₘ G)) (h0 : ls.count 0 = 1) :
    ls.Perm (List.range b) := by
  let S (g : ℕ → ℕ) (d : Port (ℕ ⊕ E)) : ℕ := d.1.elim g fun _ => (μ d).seen
  have e1 : (allPorts G).map (S id) = (allPorts G).map (S fun l => (l + 1) % b) := by
    conv_rhs => rw [← map_cross (μ := μ) fun _ => count_mate hp, ← allCorners_fst]
    rw [← allCorners_snd]
    simp only [Multiset.map_map]
    refine Multiset.map_congr rfl fun p hp => ?_
    obtain ⟨v, hv, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨ν, e, P⟩ := h v hv
    obtain ⟨p1, p2⟩ := mem_of_corner hp
    have key (g d) (hd : d ∈ v ∨ Edged d) : S g d = if Edged d then (ν d).seen else g (ν d).seen := by
      obtain ⟨l | a, s⟩ := d
      · obtain ⟨rfl, -, a, -⟩ := P.legs l s (by simpa using hd); simp [S, a]
      · simp [S, e, edged_inr]
    have hb : Branch μ p.1 ↔ Branch ν p.1 := and_congr_right fun he => by rw [e _ he, e (mate _) he]
    have hx : cross μ p.1 = cross ν p.1 := by simp only [cross, hb]
    simp only [Function.comp]
    rw [key _ _ (.inl p2), id, ite_self, hx, (P.step p hp).seen, key]
    unfold cross; split_ifs with h; exacts [.inr h.1, .inl p1]
  have e2 : (allPorts G).filter (¬ Edged ·) = (ls : Multiset ℕ).map leg := by
    ext ⟨l | e, s⟩
    · rw [Multiset.count_filter_of_pos (by simp)]
      cases s
      · rw [Multiset.count_eq_zero.2 (no_false_leg h l), Multiset.count_eq_zero.2 (by simp)]
      · rw [count_leg hp (no_false_leg h), Multiset.count_map_eq_count' leg _ fun _ _ => by simp, Multiset.coe_count]
    · rw [Multiset.count_filter_of_neg (by simp [edged_inr]), Multiset.count_eq_zero.2 (by simp)]
  have e3 (g) : (allPorts G).map (S g) = ((allPorts G).filter Edged).map (fun d => (μ d).seen) + (ls : Multiset ℕ).map g := by
    conv_lhs => rw [← Multiset.filter_add_not Edged (allPorts G)]
    rw [Multiset.map_add, e2, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl ?_
    rintro ⟨l | e, s⟩ <;> simp [S]
  rw [e3, e3, add_right_inj, Multiset.map_id] at e1
  have lt (l) (hl : l ∈ ls) : l < b := by
    rw [← List.count_pos_iff, ← count_leg hp (no_false_leg h), Multiset.count_pos] at hl
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hl
    exact ((h v hv).legs hd).2
  refine List.perm_iff_count.2 fun l => ?_
  rw [List.count_range]
  split_ifs with hl
  · induction l with
    | zero => exact h0
    | succ l ih =>
      rw [← Multiset.coe_count, e1, Multiset.count_map]
      conv_rhs => rw [← ih (by omega), ← Multiset.coe_count, Multiset.count_eq_card_filter_eq]
      refine congrArg _ (Multiset.filter_congr fun k hk => ?_)
      obtain a | a : k + 1 < b ∨ k + 1 = b := by have := lt k hk; omega
      · rw [Nat.mod_eq_of_lt a]; omega
      · rw [a, Nat.mod_self]; omega
  · exact List.count_eq_zero.2 (mt (lt l) hl)

lemma glue (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    ∃ ν : Port (ℕ ⊕ E) → Mark, (∀ d, Edged d → ν d = μ d) ∧ ∀ v ∈ G, Passes b B ν v := by
  have hl := no_false_leg h
  have : Nonempty Mark := ⟨μ (leg 0)⟩
  choose! ν e P using h
  refine ⟨fun d => if Edged d then μ d else ν (vx G d) d, fun d h => ite_eq_left h, fun v hv => ?_⟩
  have r : relabel (id : E → E) = id := by funext d; simp [relabel]
  refine (passes_relabel id (μ' := ν v) (by rw [r]; exact fun _ _ _ _ h => h) fun d hd => ?_).1 (by simpa [r] using P v hv)
  rw [r, id]
  split_ifs with he
  · exact e v hv d he
  have hd := hd.resolve_right he
  have w := vx_mem_and_mem_vx (mem_ports hv hd)
  rw [vertex_unique ?_ hv w.1 hd w.2]
  obtain ⟨l | a, s⟩ := d
  · cases s
    · simp [hl]
    · rw [count_leg hp hl]; exact List.nodup_iff_count_le_one.1 List.nodup_range l
  · simp [edged_inr] at he

theorem times_nodup (h : ∀ v ∈ G, Passes b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    ((allPorts G).map fun d => (μ d).time).Nodup := by
  have key (p) (hp : p ∈ allCorners G) : (μ p.2).time = if p.2 = leg 0 then 0 else (μ (cross μ p.1)).time + 1 := by
    obtain ⟨v, hv, hp⟩ := Multiset.mem_bind.1 hp
    split_ifs with e
    · rw [e]; exact ((h v hv).legs 0 true (e ▸ (mem_of_corner hp).2 : leg 0 ∈ v)).2.2.2.2 rfl
    · exact ((h v hv).step p hp).time e
  have mono {α β : Type} [DecidableEq α] [DecidableEq β] (f : _ → α) (g : _ → β) (a c)
      (h : ∀ p ∈ allCorners G, a = f p → c = g p) : ((allCorners G).map f).count a ≤ ((allCorners G).map g).count c := by
    rw [Multiset.count_map, Multiset.count_map]
    exact Multiset.card_le_card (Multiset.le_filter.2 ⟨Multiset.filter_le _ _,
      fun p hp => h p (Multiset.mem_filter.1 hp).1 (Multiset.mem_filter.1 hp).2⟩)
  refine Multiset.nodup_iff_count_le_one.2 fun t => ?_
  induction t with
  | zero =>
    refine le_trans ?_ (List.nodup_iff_count_le_one.1 (List.nodup_range (n := b)) 0)
    rw [← count_leg hp (no_false_leg fun v hv => ⟨μ, fun _ _ => rfl, h v hv⟩), ← allCorners_snd, Multiset.map_map]
    refine mono _ _ _ _ fun p hp e => by_contra fun n => ?_
    simp [key p hp, Ne.symm n] at e
  | succ t ih =>
    refine le_trans ?_ ih
    conv_rhs => rw [← map_cross (μ := μ) fun _ => count_mate hp, ← allCorners_fst]
    rw [← allCorners_snd]
    simp only [Multiset.map_map]
    refine mono _ _ _ _ fun p hp => ?_
    simp only [Function.comp, key p hp]
    split_ifs <;> simp

theorem sound (hb : 0 < b) (h : ∀ v ∈ G, Locally b B μ v) (hp : Paired (outerVertex (List.range b) ::ₘ G)) :
    G.card ≤ B ∧ IsDisc (List.range b) G := by
  obtain ⟨ν, -, P⟩ := glue h hp
  have n := times_nodup P hp
  have S := Simple.of_paired hb hp (n.of_map _) (no_false_leg h)
  have T := S.tour P
  refine ⟨?_, hp, S.nodup, no_false_leg h, T.linked, T.plane_of_nested (S.nested P)⟩
  calc G.card = (G.map fun _ => 1).sum := by simp
    _ ≤ (allPorts G).card := by
      rw [allPorts, Multiset.card_bind]
      exact Multiset.sum_map_le_sum_map _ _ fun v hv => List.length_pos_iff.2 (T.linked.ne v hv)
    _ ≤ B := by
      have : (allPorts G).map (fun d => (ν d).time) ⊆ Multiset.range B := fun t ht => by
        obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.1 ht
        obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
        exact Multiset.mem_range.2 ((P v hv).small d hd).1.2.1
      simpa using Multiset.card_le_card ((Multiset.le_iff_subset n).2 this)

end GaussianFoundations.Seed.PlanarityCertificateLabels

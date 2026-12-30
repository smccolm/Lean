import GaussianModel.Foundations.PlanarCrossing.Drawing.Basic

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W L E : Type}

lemma allPorts_peel (u A v B : List (Port W)) (G : Net W) :
    allPorts ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) =
      allPorts ((u ++ (A ++ v)) ::ₘ G) + ((B : Multiset _) + (B : Multiset (Port W)).map mate) := by
  simp only [allPorts_cons]
  simp only [← Multiset.coe_add, Multiset.coe_reverse, Multiset.map_coe]; abel

lemma mem_both {B : List (Port W)} {d : Port W} :
    d ∈ (B : Multiset _) + (B : Multiset (Port W)).map mate ↔ d.1 ∈ B.map Prod.fst := by
  obtain ⟨e, _ | _⟩ := d <;> simp [or_comm]

lemma nodup_both {B : List (Port W)} (h : (B.map Prod.fst).Nodup) :
    ((B : Multiset _) + (B : Multiset (Port W)).map mate).Nodup := by
  have nd : (B : Multiset (Port W)).Nodup := h.of_map _
  refine Multiset.nodup_add.2 ⟨nd, nd.map mate_injective, Multiset.disjoint_right.2 ?_⟩
  intro d hd hd'
  obtain ⟨d, hd₀, rfl⟩ := Multiset.mem_map.1 hd
  exact mate_ne d (List.inj_on_of_nodup_map h hd' hd₀ rfl)

lemma flat_peel {u A v B : List (Port W)} {G : Net W} (nd : (B.map Prod.fst).Nodup)
    (fr : ∀ d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G), d.1 ∉ B.map Prod.fst) (h : Flat ((u ++ (A ++ v)) ::ₘ G)) :
    Flat ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) := by
  intro f hf
  have ev : ∀ w ∈ _, flux f w = 0 := hf.even
  simp only [Multiset.forall_mem_cons, flux_append_eq_add, flux_reverse_eq, flux_map_mate] at ev
  obtain ⟨φ, h1, h2⟩ := h (fun e => if e ∈ B.map Prod.fst then 0 else f e) ⟨fun w hw => by
    refine (flux_congr_of_eq (f := fun e => if e ∈ B.map Prod.fst then 0 else f e) (g := f) fun d hd =>
      ite_eq_right (fr d (mem_allPorts.2 ⟨w, hw, hd⟩))).trans ?_
    obtain rfl | hw := Multiset.mem_cons.1 hw
    · obtain ⟨e1, e2, -⟩ := ev
      simp only [flux_append_eq_add]; clear * - e1 e2; grind
    · exact ev.2.2 w hw, fun d hd => by
    split_ifs with hB
    · rfl
    · exact hf.supp d (by rw [allPorts_peel, Multiset.mem_add, mem_both]; tauto)⟩
  replace h1 (d) (hd) : f d.1 = φ d + φ (mate d) := (ite_eq_right (fr d hd)).symm.trans (h1 d hd)
  simp only [Multiset.forall_mem_cons, turns_append] at h2
  obtain ⟨⟨a, b, tu, c, tA, tv⟩, h2⟩ := h2
  obtain ⟨ψ, tB, hψ⟩ := exists_turns f nd b
  have : b + flux f B = c := by
    have e1 := eq_add_flux_of_turns tA fun d hd => h1 d (by simp [hd])
    have e2 := ev.2.1
    clear * - e1 e2; grind
  rw [this] at tB
  let χ (d : Port W) := if d.1 ∈ B.map Prod.fst then ψ d else φ d
  have old {a w b} (t : Turns φ a w b) (hw : ∀ d ∈ w, d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G)) : Turns χ a w b :=
    turns_congr t fun d hd d' e => ite_eq_right (e ▸ fr d (hw d hd))
  have new : Turns χ b B c := turns_congr tB fun d hd d' e => ite_eq_left (e ▸ List.mem_map_of_mem hd)
  refine ⟨χ, fun d hd => ?_, ?_⟩
  · rw [allPorts_peel, Multiset.mem_add, mem_both] at hd
    by_cases hB : d.1 ∈ B.map Prod.fst
    · simpa only [χ, mate_fst, hB, ite_true] using hψ d
    · simpa only [χ, mate_fst, hB, ite_false] using h1 d (hd.resolve_right hB)
  · simp only [Multiset.forall_mem_cons, turns_append]
    exact ⟨⟨a, b, old tu fun d hd => by simp [hd], c, new, old tv fun d hd => by simp [hd]⟩,
      ⟨b, c, old tA fun d hd => by simp [hd], turns_reverse new⟩,
      fun w hw => (h2 w hw).imp fun a t => old t fun d hd => mem_allPorts.2 ⟨w, by simp [hw], hd⟩⟩

lemma isDisc_peel {ls : List L} {u A v B : List (Port (L ⊕ E))} {G : Net (L ⊕ E)} (hB : B ≠ [])
    (nd : (B.map Prod.fst).Nodup) (hr : ∀ l, .inl l ∉ B.map Prod.fst)
    (fr : ∀ d ∈ allPorts ((u ++ (A ++ v)) ::ₘ G), d.1 ∉ B.map Prod.fst) (h : IsDisc ls ((u ++ (A ++ v)) ::ₘ G)) :
    IsDisc ls ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G) := by
  have ne := Multiset.forall_mem_cons.1 h.linked.ne
  refine ⟨?_, ?_, fun l => ?_, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · rw [paired_iff, allPorts_cons, allPorts_peel, ← add_assoc, (balanced_both _).add_iff, ← allPorts_cons]
    exact h.paired
  · rw [allPorts_peel]
    exact Multiset.nodup_add.2 ⟨h.nodup, nodup_both nd, Multiset.disjoint_left.2 fun hd hd' => fr _ hd (mem_both.1 hd')⟩
  · rw [allPorts_peel, Multiset.mem_add, mem_both, not_or]; exact ⟨h.legs l, hr l⟩
  · simp only [Multiset.forall_mem_cons]; exact ⟨by simp [hB], by simp [hB], ne.2⟩
  · simp only [Multiset.forall_mem_cons] at hc
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ hB
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ ne.1
    have c1 (d) (hd : d ∈ u ++ (B ++ v)) : c d.1 ↔ c b.1 := ⟨hc.1 d hd b (by simp [hb]), hc.1 b (by simp [hb]) d hd⟩
    have hb' : mate b ∈ A ++ (B.map mate).reverse := List.mem_append_right _ (List.mem_reverse.2 (List.mem_map_of_mem hb))
    have c2 (d) (hd : d ∈ u ++ (A ++ v)) : c d.1 ↔ c b.1 := by
      by_cases hA : d ∈ A
      · exact ⟨hc.2.1 d (by simp [hA]) (mate b) hb', hc.2.1 (mate b) hb' d (by simp [hA])⟩
      · exact c1 d (by simp only [List.mem_append] at hd ⊢; clear * - hd hA; tauto)
    have sp := h.linked.spread c (Multiset.forall_mem_cons.2 ⟨fun d hd d' hd' => by rw [c2 d hd, c2 d' hd']; exact id,
      hc.2.2⟩)
    have ha' := mem_allPorts.2 ⟨_, Multiset.mem_cons_self _ G, ha⟩
    have c3 (d) (hd : d ∈ allPorts ((u ++ (B ++ v)) ::ₘ (A ++ (B.map mate).reverse) ::ₘ G)) : c d.1 ↔ c b.1 := by
      rw [allPorts_peel, Multiset.mem_add, mem_both, List.mem_map] at hd
      obtain hd | ⟨d', hd', e⟩ := hd
      · exact Iff.trans ⟨sp d hd a ha', sp a ha' d hd⟩ (c2 a ha)
      · exact e ▸ c1 d' (by simp [hd'])
    intro d hd d' hd'
    rw [c3 d hd, c3 d' hd']; exact id
  · rw [Multiset.cons_swap, Multiset.cons_swap (outerVertex ls)]
    refine flat_peel nd (fun d hd => ?_) (by rw [Multiset.cons_swap]; exact h.plane)
    rw [Multiset.cons_swap, allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 hd; exact hr l
    · exact fr d hd

end GaussianFoundations.Seed.Draw

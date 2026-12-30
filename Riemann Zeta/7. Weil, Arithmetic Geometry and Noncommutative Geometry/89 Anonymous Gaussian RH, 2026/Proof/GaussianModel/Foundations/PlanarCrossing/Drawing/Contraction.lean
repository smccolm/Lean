import GaussianModel.Foundations.PlanarCrossing.Drawing.Basic

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {W : Type}

lemma mem_loose {G : Net W} {d : Port W} : d ∈ loose G ↔ d ∈ allPorts G ∧ mate d ∉ allPorts G := by
  simp [loose]

lemma allPorts_glue (u₁ u₂ v₁ v₂ : List (Port W)) (d : Port W) (G : Net W) :
    allPorts ((u₁ ++ d :: u₂) ::ₘ (v₁ ++ mate d :: v₂) ::ₘ G) =
      d ::ₘ mate d ::ₘ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G) := by
  simp only [allPorts_cons]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]; abel

lemma flat_glue {u₁ u₂ v₁ v₂ : List (Port W)} {d : Port W} {G : Net W}
    (hd : ∀ d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G), d'.1 ≠ d.1)
    (h : Flat ((u₁ ++ d :: u₂) ::ₘ (v₁ ++ mate d :: v₂) ::ₘ G)) : Flat ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G) := by
  intro f hf
  let g := Function.update f d.1 (flux f u₁ + flux f u₂)
  have gd : g d.1 = flux f u₁ + flux f u₂ := Function.update_self ..
  have e (d') (h : d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ G)) : g d'.1 = f d'.1 :=
    Function.update_of_ne (hd d' h) ..
  have e1 : flux g u₁ = flux f u₁ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e2 : flux g u₂ = flux f u₂ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e3 : flux g v₁ = flux f v₁ := flux_congr_of_eq fun d h => e d (by simp [h])
  have e4 : flux g v₂ = flux f v₂ := flux_congr_of_eq fun d h => e d (by simp [h])
  have ev : flux f _ = 0 := hf.even _ (Multiset.mem_cons_self ..)
  simp only [flux_append_eq_add] at ev
  obtain ⟨φ, h1, h2⟩ := h g ⟨by
    simp only [Multiset.forall_mem_cons]
    refine ⟨?_, ?_, fun v hv => ?_⟩ <;> change flux g _ = 0
    · simp only [flux_append_eq_add, flux_cons, e1, e2, gd]; clear * -; grind
    · simp only [flux_append_eq_add, flux_cons, e3, e4, mate_fst, gd]; linear_combination ev
    · have hv := Multiset.mem_cons_of_mem (b := u₁ ++ (v₂ ++ (v₁ ++ u₂))) hv
      exact (flux_congr_of_eq fun d h => e d (mem_allPorts.2 ⟨v, hv, h⟩)).trans (hf.even v hv), fun d' hd' => by
    simp only [allPorts_glue, Multiset.mem_cons, not_or] at hd'
    exact (Function.update_of_ne (fun e => (eq_or_eq_mate e).elim hd'.1 hd'.2.1) ..).trans (hf.supp _ hd'.2.2)⟩
  simp only [Multiset.forall_mem_cons, allPorts_glue, turns_append, Turns] at h1 h2
  refine ⟨φ, fun d' hd' => (e d' hd').symm.trans (h1.2.2 d' hd'), ?_⟩
  simp only [Multiset.forall_mem_cons, turns_append]
  obtain ⟨⟨a, _, t1, rfl, t2⟩, ⟨b, _, t3, rfl, t4⟩, h2⟩ := h2
  rw [mate_mate] at t4
  exact ⟨⟨a, _, t1, _, t4, _, t3, t2⟩, h2⟩

lemma flat_filter {v : List (Port W)} {G : Net W} (p : Port W → Bool) (hd : ∀ d ∈ v, d ∉ allPorts G)
    (h : Flat (v ::ₘ G)) : Flat (v.filter p ::ₘ G) := by
  intro f hf
  have z : ∀ d ∈ v, ¬ p d → f d.1 = 0 := fun d h hp => hf.supp d (by simp [hp, hd d h])
  have sub (d) (h : d ∈ allPorts (v.filter p ::ₘ G)) : d ∈ allPorts (v ::ₘ G) := by
    simp at h ⊢; tauto
  have e : flux f v = flux f (v.filter p) := by
    clear * - z
    induction v with
    | nil => rfl
    | cons d v ih =>
      rw [List.forall_mem_cons] at z
      rw [List.filter_cons]; split_ifs with hp
      · simp [ih z.2]
      · simp [ih z.2, z.1 hp]
  have ev := Multiset.forall_mem_cons.1 hf.even
  obtain ⟨φ, h1, h2⟩ := h f ⟨Multiset.forall_mem_cons.2 ⟨e.trans ev.1, ev.2⟩, fun d h => hf.supp d (mt (sub d) h)⟩
  obtain ⟨⟨a, t⟩, h2⟩ := Multiset.forall_mem_cons.1 h2
  refine ⟨φ, fun d h => h1 d (sub d h), Multiset.forall_mem_cons.2 ⟨⟨a, turns_filter p t fun d h hp => ?_⟩, h2⟩⟩
  have := (z d h hp).symm.trans (h1 d (by simp [h]))
  clear * - this; grind

lemma exists_flat (q : Net W) (z : List (Port W)) (nd : (allPorts (z ::ₘ q)).Nodup)
    (hc : ∀ q' ≤ q, q' ≠ 0 → ∃ d ∈ allPorts (z ::ₘ q), d ∉ allPorts q' ∧ mate d ∈ allPorts q') :
    ∃ v : List (Port W), (v : Multiset _) = loose (z ::ₘ q) ∧
      ∀ G, (∀ d ∈ allPorts (z ::ₘ q), d ∉ allPorts G) → Flat (z ::ₘ q + G) → Flat (v ::ₘ G) := by
  induction q using Multiset.strongInductionOn generalizing z with | _ q ih
  obtain rfl | hq := eq_or_ne q 0
  · refine ⟨z.filter fun d => mate d ∉ z, by simp [loose, allPorts], fun G hG h => flat_filter _ ?_ (by simpa using h)⟩
    exact fun d hd => hG d (mem_allPorts.2 ⟨z, by simp, hd⟩)
  obtain ⟨d, h1, h2, h3⟩ := hc q le_rfl hq
  obtain ⟨y, hy, h3⟩ := mem_allPorts.1 h3
  obtain ⟨u₁, u₂, rfl⟩ := List.append_of_mem (show d ∈ z by simpa [h2] using h1)
  obtain ⟨v₁, v₂, rfl⟩ := List.append_of_mem h3
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hy
  have nd₀ := nd
  simp only [allPorts_glue, Multiset.nodup_cons, Multiset.mem_cons, not_or] at nd
  obtain ⟨v, hv, fl⟩ := ih q (Multiset.lt_cons_self ..) _ nd.2.2 fun q' hq' h0 => by
    obtain ⟨d', h1, h2⟩ := hc q' (hq'.trans (Multiset.le_cons_self ..)) h0
    have : mate d' ∈ allPorts ((u₁ ++ (v₂ ++ (v₁ ++ u₂))) ::ₘ q) := by
      obtain ⟨r, e⟩ := exists_add_of_le hq'; simp [e, h2.2]
    simp only [allPorts_glue, Multiset.mem_cons] at h1
    obtain rfl | rfl | h1 := h1
    · exact (nd.2.1 this).elim
    · rw [mate_mate] at this; exact (nd.1.2 this).elim
    · exact ⟨d', h1, h2⟩
  refine ⟨v, hv.trans ?_, fun G hG h => ?_⟩
  · refine (Multiset.Nodup.ext (nd.2.2.filter _) (nd₀.filter _)).2 fun d' => ?_
    simp only [Multiset.mem_filter, allPorts_glue, Multiset.mem_cons]
    have := mate_mate d
    have := mate_mate d'
    clear hc ih fl hv; grind
  simp only [allPorts_glue, Multiset.forall_mem_cons] at hG
  refine fl G hG.2.2 ?_
  simp only [Multiset.cons_add] at h ⊢
  refine flat_glue (fun d' hd' e => ?_) h
  rw [← Multiset.cons_add, allPorts_add, Multiset.mem_add] at hd'
  obtain rfl | rfl := eq_or_eq_mate e
  · exact hd'.elim nd.1.2 hG.1
  · exact hd'.elim nd.2.1 hG.2.1

lemma exists_exit {p q : Net W} (h : Linked (p + q)) (nd : (allPorts (p + q)).Nodup) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ d ∈ allPorts p, d ∉ allPorts q ∧ mate d ∈ allPorts q := by
  rw [allPorts_add, Multiset.nodup_add, Multiset.disjoint_left] at nd
  by_contra! hn
  have no (d) (hd : d ∈ allPorts p) : ¬ ∃ d' ∈ allPorts q, d'.1 = d.1 := by
    rintro ⟨d', hd', e⟩
    obtain rfl | rfl := eq_or_eq_mate e
    exacts [nd.2.2 hd hd', hn d hd (nd.2.2 hd) hd']
  obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hp
  obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hq
  obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (h.ne u (by simp [hu]))
  obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (h.ne v (by simp [hv]))
  have ha := mem_allPorts.2 ⟨u, hu, ha⟩
  have hb := mem_allPorts.2 ⟨v, hv, hb⟩
  refine no a ha (h.spread (fun e => ∃ d' ∈ allPorts q, d'.1 = e) (fun w hw d hd d' hd' hc => ?_) b (by simp [hb]) a
    (by simp [ha]) ⟨b, hb, rfl⟩)
  obtain hw | hw := Multiset.mem_add.1 hw
  · exact (no d (mem_allPorts.2 ⟨w, hw, hd⟩) hc).elim
  · exact ⟨d', mem_allPorts.2 ⟨w, hw, hd'⟩, rfl⟩

lemma isDisc_contract {E : Type} {ls : List ℕ} {p G : Net (ℕ ⊕ E)} {v : List (Port (ℕ ⊕ E))}
    (hv : (v : Multiset _) = loose p) (hls : ls ≠ []) (hp : p ≠ 0) (h : IsDisc ls (p + G))
    (fl : Flat (outerVertex ls ::ₘ v ::ₘ G)) : IsDisc ls (v ::ₘ G) := by
  have nd := h.nodup
  rw [allPorts_add, Multiset.nodup_add, Multiset.disjoint_left] at nd
  have mem (d) : d ∈ v ↔ d ∈ allPorts p ∧ mate d ∉ allPorts p := by rw [← mem_loose, ← hv]; rfl
  obtain ⟨I, hI, e⟩ : ∃ I, Bal I ∧ allPorts (p + G) = allPorts (v ::ₘ G) + I := by
    refine ⟨(allPorts p).filter fun d => mate d ∈ allPorts p, ?_, ?_⟩
    · refine (Multiset.Nodup.ext ((nd.1.filter _).map mate_injective) (nd.1.filter _)).2 fun d => ?_
      conv_lhs => rw [← mate_mate d, Multiset.mem_map_of_injective mate_injective]
      simp [and_comm]
    · rw [allPorts_add, allPorts_cons, hv, add_right_comm, add_comm (loose p)]
      congr 1
      convert (Multiset.filter_add_not (fun d => mate d ∈ allPorts p) (allPorts p)).symm using 2
      unfold loose; congr
  have sub (d) (hd : d ∈ allPorts (v ::ₘ G)) : d ∈ allPorts (p + G) := e ▸ Multiset.mem_add.2 (.inl hd)
  refine ⟨?_, (Multiset.nodup_add.1 (e ▸ h.nodup)).1, fun l hl => h.legs l (sub _ hl), ⟨?_, fun c hc => ?_⟩, fl⟩
  · have := h.paired
    rwa [paired_iff, allPorts_cons, e, ← add_assoc, hI.add_iff, ← allPorts_cons] at this
  · refine Multiset.forall_mem_cons.2 ⟨?_, fun w hw => h.linked.ne w (by simp [hw])⟩
    obtain rfl | hG := eq_or_ne G 0
    · obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hls
      have := Bal.mem h.paired (d := (.inl l, false)) (d' := (.inl l, true)) (by simp [mem_outerVertex, hl]) rfl
      exact List.ne_nil_of_mem ((mem (.inl l, true)).2 ⟨by simpa [mem_outerVertex] using this, by simpa using h.legs l⟩)
    · obtain ⟨d, h1, -, h2⟩ := exists_exit h.linked h.nodup hp hG
      exact List.ne_nil_of_mem ((mem d).2 ⟨h1, fun h => nd.2.2 h h2⟩)
  rw [Multiset.forall_mem_cons] at hc
  let c' (e : ℕ ⊕ E) : Prop := if ∃ d ∈ allPorts p, d.1 = e then ∃ d ∈ v, c d.1 else c e
  have inp (d) (hd : d ∈ allPorts p) : c' d.1 = ∃ d ∈ v, c d.1 := ite_eq_left ⟨d, hd, rfl⟩
  have inv (d) (hd : d ∈ v) : c' d.1 ↔ c d.1 := by
    rw [inp d ((mem d).1 hd).1]
    exact ⟨fun ⟨d', h1, h2⟩ => hc.1 d' h1 d hd h2, fun h => ⟨d, hd, h⟩⟩
  have same (d) (hd : d ∈ allPorts (v ::ₘ G)) : c' d.1 ↔ c d.1 := by
    rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · exact inv d hd
    by_cases ex : ∃ d' ∈ allPorts p, d'.1 = d.1
    · obtain ⟨d', h1, e⟩ := ex
      obtain rfl | rfl := eq_or_eq_mate e
      · exact (nd.2.2 h1 hd).elim
      · exact inv (mate d) ((mem _).2 ⟨h1, fun h => nd.2.2 h (by simpa using hd)⟩)
    · exact iff_of_eq (ite_eq_right ex)
  intro d hd d' hd'
  rw [← same d hd, ← same d' hd']
  refine h.linked.spread c' (fun w hw d hd d' hd' => ?_) d (sub _ hd) d' (sub _ hd')
  obtain hw | hw := Multiset.mem_add.1 hw
  · rw [inp d (mem_allPorts.2 ⟨w, hw, hd⟩), inp d' (mem_allPorts.2 ⟨w, hw, hd'⟩)]; exact id
  · rw [same d (mem_allPorts.2 ⟨w, by simp [hw], hd⟩), same d' (mem_allPorts.2 ⟨w, by simp [hw], hd'⟩)]
    exact hc.2 w hw d hd d' hd'

theorem contract : ContractClaim := by
  intro E p
  by_cases ok : p ≠ 0 ∧ Linked p ∧ (allPorts p).Nodup
  swap
  · exact ⟨(loose p).toList, Multiset.coe_toList _, fun ls G _ h1 h2 h =>
      (ok ⟨h1, h2, (Multiset.nodup_add.1 (allPorts_add p G ▸ h.nodup)).1⟩).elim⟩
  obtain ⟨hp, hl, nd⟩ := ok
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hp
  obtain ⟨q, rfl⟩ := Multiset.exists_cons_of_mem hz
  obtain ⟨v, hv, fl⟩ := exists_flat q z nd fun q' hq' h0 => by
    obtain ⟨r, rfl⟩ := exists_add_of_le hq'
    rw [add_comm, ← Multiset.cons_add] at hl nd ⊢
    obtain ⟨d, h1, h2⟩ := exists_exit hl nd (by simp) h0
    exact ⟨d, by rw [allPorts_add]; exact Multiset.mem_add.2 (.inl h1), h2⟩
  refine ⟨v, hv, fun ls G hls _ _ h => isDisc_contract hv hls hp h ?_⟩
  rw [Multiset.cons_swap]
  refine fl _ (fun d hd hd' => ?_) (by rw [Multiset.add_cons]; exact h.plane)
  rw [allPorts_cons, Multiset.mem_add] at hd'
  obtain hd' | hd' := hd'
  · obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 hd'
    exact h.legs l (by rw [allPorts_add]; exact Multiset.mem_add.2 (.inl hd))
  · exact Multiset.disjoint_left.1 (Multiset.nodup_add.1 (allPorts_add _ G ▸ h.nodup)).2.2 hd hd'

end GaussianFoundations.Seed.Draw

import GaussianModel.Foundations.PlanarCrossing.Surface.FillingIncidence

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {P : CountedTileSet} {h w b : ℕ} {x : ℕ → ℕ} {R : Multiset (P.Placed h w)}

lemma mem_diagrams {D : Multiset P.Tile} {z} : D ∈ P.diagrams (legWords b z) ↔
    (∀ k y, (allPorts (D.map P.ports)).count (.inl (k, y), true) = if k < b ∧ (z k).toNat = y then 1 else 0) ∧
      ∀ e, (allPorts (D.map P.ports)).count (.inr e, true) = (allPorts (D.map P.ports)).count (.inr e, false) := by
  refine (paired_rim_cons_counts _ (box_legs _ _)).trans ?_
  simp only [Prod.forall, count_legWords]

lemma leg_mem {D : Multiset P.Tile} {z} (hD : D ∈ P.diagrams (legWords b z)) {k y s} :
    (.inl (k, y), s) ∈ allPorts (D.map P.ports) ↔ s = true ∧ k < b ∧ (z k).toNat = y := by
  cases s
  · simp only [box_legs]; simp
  · rw [← Multiset.count_pos, (mem_diagrams.1 hD).1]; split_ifs with e <;> simp [e]

lemma toNat_inj {a b : Bool} (e : a.toNat = b.toNat) : a = b := by revert a b; decide

lemma exists_bits (hT : P.Tight Prod.fst b) {D : Multiset P.Tile} {β : ℕ}
    (h0 : ∀ y, (allPorts (D.map P.ports)).count (.inl (0, y), true) = if β = y then 1 else 0)
    (h2 : ∀ k y, (.inl (k, y), true) ∈ allPorts (D.map P.ports) → y < 2)
    (he : ∀ e, (allPorts (D.map P.ports)).count (.inr e, true) = (allPorts (D.map P.ports)).count (.inr e, false)) :
    ∃ z, D ∈ P.diagrams (legWords b z) := by
  obtain ⟨ls, hls⟩ : ∃ ls : List (ℕ × ℕ), ∀ l,
      (allPorts (D.map P.ports)).count (.inl l, true) = (ls : Multiset (ℕ × ℕ)).count l := by
    generalize allPorts (D.map P.ports) = A
    induction A using Multiset.induction with
    | empty => exact ⟨[], by simp⟩
    | cons d A ih =>
      obtain ⟨ls, ih⟩ := ih
      by_cases e : ∃ l, (.inl l, true) = d
      · obtain ⟨l, rfl⟩ := e
        refine ⟨l :: ls, fun l' => ?_⟩
        rw [← Multiset.cons_coe, Multiset.count_cons, Multiset.count_cons, ih]; simp
      · exact ⟨ls, fun l => by rw [Multiset.count_cons_of_ne fun h => e ⟨l, h⟩, ih]⟩
  have hm (l) : l ∈ ls ↔ (.inl l, true) ∈ allPorts (D.map P.ports) := by
    rw [← Multiset.count_pos, hls, Multiset.count_pos]; rfl
  have hp := hT ls D ((paired_rim_cons_counts _ (box_legs _ _)).2 ⟨hls, he⟩) <| by
    have e := (hls (0, β)).symm.trans (h0 β)
    rw [ite_eq_left rfl, Multiset.count_eq_card_filter_eq] at e
    rw [← Multiset.coe_count, ← Multiset.map_coe, Multiset.count_map, ← e]
    refine congrArg _ (Multiset.filter_congr ?_)
    rintro ⟨k, y⟩ hl
    refine ⟨?_, congrArg Prod.fst⟩
    rintro (rfl : 0 = k)
    have := Multiset.count_pos.2 ((hm _).1 hl)
    rw [h0] at this; split_ifs at this with e
    exacts [by rw [e], by omega]
  have hi := List.inj_on_of_nodup_map (hp.nodup_iff.2 List.nodup_range)
  refine ⟨fun k => (k, 1) ∈ ls, (paired_rim_cons_counts _ (box_legs _ _)).2 ⟨fun l => (hls l).trans (congrArg _ ?_), he⟩⟩
  rw [legWords, ← Multiset.coe_eq_coe.2 (hp.map _), List.map_map, List.map_congr_left (g := id), List.map_id]
  rintro ⟨k, y⟩ hl
  have := h2 k y ((hm _).1 hl)
  interval_cases y
  · simpa using fun h => by simpa using hi hl h rfl
  · simpa using hl

lemma count_inputLegs (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (y) :
    (inputLegs h x : Multiset (ℕ × ℕ × ℕ)).count (i.1, k, y) =
      if ((input h x i).testBit k).toNat = y then 1 else 0 := by
  rw [Multiset.count_eq_of_nodup (Multiset.coe_nodup.2 (nodup_inputLegs h x))]
  simp only [Multiset.mem_coe, mem_inputLegs, i.2, hk, true_and]

lemma exists_setting (hh : 1 ≤ h) (hT : P.Tight Prod.fst (numLegs h w)) (hR : R ∈ P.surfaces h w x) :
    ∃ y, (y, part R) ∈ P.fillings h w x := by
  obtain ⟨h1, h2⟩ := (paired_rim_cons_counts _ (whole_legs R)).1 hR
  have hin (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (y) :
      (near R i).count (.inl (k, y), true) = if ((input h x i).testBit k).toNat = y then 1 else 0 := by
    rw [← count_gp R i (.input k y hk), gp_input_leg hk, h1, count_inputLegs i hk]
  have (i : Fin (2 ^ h)) : ∃ z, part R i ∈ P.diagrams (legWords (numLegs h w) z) := by
    refine exists_bits hT (hin i (by positivity)) (fun k y hd => ?_) fun e => ?_
    · obtain ⟨t, -, -, hd⟩ := mem_near.1 hd
      exact (t.2.2 _ _ _ hd).2
    · rw [← count_gp R i (.inner _ _), ← count_gp R i (.inner _ _)]; exact h2 _
  choose z hz using this
  refine ⟨fun i r p => z i (pos h w r p), fun i => ?_⟩
  convert hz i using 2
  refine List.map_congr_left fun k hk => congrArg _ ?_
  rw [List.mem_range] at hk
  have hc : 0 < (near R i).count (.inl (k, (z i k).toNat), true) :=
    Multiset.count_pos.2 ((leg_mem (hz i)).2 ⟨rfl, hk, rfl⟩)
  obtain hk | ⟨r, hr, p, hp, rfl | rfl⟩ := place_cases hk
  · rw [hin i hk] at hc; rw [nodeBits_input hk]; split_ifs at hc <;> omega
  · rw [nodeBits_pos_eq_setting hr hp]
  · rw [← count_gp R i (.other _ _ _ hr hp), gp_other_node hp, ← h2, ← gp_same_node hp _ _ true,
      count_gp R _ (.own _ _ _ hr hp), Multiset.count_pos, leg_mem (hz _)] at hc
    rw [nodeBits_other hr hp]; exact hc.2.2

lemma mem_surfaces {y} (hy : (y, part R) ∈ P.fillings h w x) : R ∈ P.surfaces h w x := by
  have h1 (i) := (mem_diagrams.1 (hy i)).1
  have h2 (i) := (mem_diagrams.1 (hy i)).2
  dsimp only at h1 h2
  have hin (i : Fin (2 ^ h)) {k} (hk : k < h ^ 3) (β) :
      (whole R).count (.inl (i, k, β), true) = (inputLegs h x : Multiset (ℕ × ℕ × ℕ)).count (i.1, k, β) := by
    rw [← gp_input_leg (w := w) hk _ _ true, count_gp R i (.input _ _ hk), h1, count_inputLegs i hk, nodeBits_input hk]
    simp only [lt_numLegs hk, true_and]
  have hrib (i : Fin (2 ^ h)) {r p} (hr : r < h) (hp : p < w) (β) :
      (whole R).count (.inr (.inl (neighbour i r, pos h w r p, β)), true) =
      (whole R).count (.inr (.inl (neighbour i r, pos h w r p, β)), false) := by
    rw [← gp_same_node hp _ _ true, ← gp_other_node hp _ _ true, count_gp R _ (.own _ _ _ hr hp),
      count_gp R _ (.other _ _ _ hr hp), h1, h1, nodeBits_pos_eq_setting hr hp, nodeBits_other hr hp]
    simp (disch := omega) only [pos_lt, true_and]
  refine paired_of_mem fun d hd => ?_
  rw [allPorts_cons, Multiset.mem_add] at hd
  rcases hd with hd | hd
  · obtain ⟨⟨i, k, β⟩, hl, rfl⟩ := List.mem_map.1 hd
    obtain ⟨hi, hk, -⟩ := mem_inputLegs.1 (List.mem_reverse.1 hl)
    simp only [mate_mk, Bool.not_false, count_true_allPorts_rim_cons, count_false_allPorts_rim_cons _ (whole_legs R)]
    exact hin ⟨i, hi⟩ hk β
  obtain ⟨i, d, ok, rfl⟩ := mem_whole hd
  rcases ok with ⟨e, s⟩ | ⟨k, β, hk⟩ | ⟨r, p, β, hr, hp⟩ | ⟨r, p, β, hr, hp⟩ <;>
  simp (disch := assumption) only [gp_inr_eq, gp_input_leg, gp_same_node, gp_other_node, mate_mk, Bool.not_false, Bool.not_true,
    count_true_allPorts_rim_cons, count_inr_allPorts_rim_cons, count_false_allPorts_rim_cons _ (whole_legs R)]
  · refine (count_gp R i (.inner e (!s))).trans (.trans ?_ (count_gp R i (.inner e s)).symm)
    cases s; exacts [h2 i e, (h2 i e).symm]
  · exact (hin i hk β).symm
  · obtain ⟨j, rfl⟩ := (neighbour_bijective r).2 i
    exact (hrib j hr hp β).symm
  · exact hrib i hr hp β

lemma count_part (R : Multiset (P.Placed h w)) (t : P.Placed h w) : (part R t.1).count t.2.1 = R.count t := by
  rw [part, Multiset.count_map, Multiset.filter_filter, Multiset.count_eq_card_filter_eq]
  refine congrArg _ (Multiset.filter_congr fun s _ => ⟨fun e => Prod.ext e.2.symm (Subtype.ext e.1), ?_⟩)
  rintro rfl; exact ⟨rfl, rfl⟩

lemma part_injective : Function.Injective (part (P := P) (h := h) (w := w)) := fun R R' e =>
  Multiset.ext.2 fun t => by rw [← count_part, e, count_part]

lemma exists_part {y D} (hD : (y, D) ∈ P.fillings h w x) : ∃ R : Multiset (P.Placed h w), part R = D := by
  refine ⟨∑ t : P.Placed h w, (D t.1).count t.2.1 • {t}, funext fun i => Multiset.ext.2 fun t => ?_⟩
  by_cases ht : ∀ k y s, (.inl (k, y), s) ∈ P.ports t → k < numLegs h w ∧ y < 2
  · obtain ⟨u, rfl, rfl⟩ : ∃ u : P.Placed h w, u.1 = i ∧ u.2.1 = t := ⟨(i, ⟨t, ht⟩), rfl, rfl⟩
    simp [count_part, Multiset.count_sum', Multiset.count_singleton]
  · rw [Multiset.count_eq_zero_of_notMem, Multiset.count_eq_zero_of_notMem] <;> refine fun hm => ht ?_
    · intro k β s hd
      obtain ⟨-, hk, rfl⟩ := (leg_mem (hD i)).1 (mem_allPorts.2 ⟨_, Multiset.mem_map_of_mem _ hm, hd⟩)
      exact ⟨hk, Bool.toNat_lt _⟩
    · obtain ⟨u, -, rfl⟩ := Multiset.mem_map.1 hm
      exact u.2.2

lemma setting_unique {y y' D} (hD : (y, D) ∈ P.fillings h w x) (hD' : (y', D) ∈ P.fillings h w x) : y = y' := by
  funext i r p
  have := ((leg_mem (hD i)).1 ((leg_mem (hD' i)).2 ⟨rfl, pos_lt r.2 (by omega : p.1 < 2 * w), rfl⟩)).2.2
  rw [nodeBits_pos_eq_setting r.2 p.2, nodeBits_pos_eq_setting r.2 p.2] at this
  exact toNat_inj this

lemma sum_tally (R : Multiset (P.Placed h w)) : ∑ i, P.diagramCounter (part R i) = P.frameTotalCount R := by
  simp only [CountedTileSet.diagramCounter, CountedTileSet.frameTotalCount, Finset.sum_add_distrib, sum_part R fun _ => P.count, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]

theorem value_eq (hh : 1 ≤ h) (hT : P.Tight Prod.fst (numLegs h w)) :
    P.value h w x = ∑ᶠ R ∈ P.surfaces h w x, weight (P.frameTotalCount R) := by
  choose! y hy using fun R => exists_setting (x := x) (R := R) hh hT
  refine (finsum_mem_eq_of_bijOn (fun R => (y R, part R)) ⟨hy, ?_, ?_⟩ fun R _ => by rw [sum_tally]).symm
  · exact fun R _ R' _ e => part_injective (congrArg Prod.snd e)
  · rintro ⟨y', D⟩ hD
    obtain ⟨R, rfl⟩ := exists_part hD
    exact ⟨R, mem_surfaces hD, Prod.ext (setting_unique (hy R (mem_surfaces hD)) hD) rfl⟩

end GaussianFoundations.Seed.Surface

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Nested

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b B : ℕ} {G : Net (ℕ ⊕ E)} {μ μ' : Port (ℕ ⊕ E) → Mark}

/-- Conditions for simple graphs with fields `time`, `height`, `seen`. See `Seed.PlanarityCertificateLabels.Simple.step`. -/
structure Step (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (d d' : Port (ℕ ⊕ E)) : Prop where
  time : d' ≠ leg 0 → (μ d').time = (μ d).time + 1
  height : ((μ d').height : ℤ) = (μ d).height + rise μ d
  seen : (μ d').seen = if Edged d then (μ d).seen else ((μ d).seen + 1) % b

/-- In the treatment of simple graphs, `Small` denotes `m.depth < B ∧ m.time < B ∧ m.height < B ∧ m.seen < b`. -/
def Mark.Small (b B : ℕ) (m : Mark) : Prop := m.depth < B ∧ m.time < B ∧ m.height < B ∧ m.seen < b

/-- Conditions for simple graphs with fields including `tree`, `step`, `legs`, `chord`. See `Seed.PlanarityCertificateLabels.Simple.step`. -/
structure Passes (b B : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop where
  tree : TreeAt μ v
  step : ∀ p ∈ corners v, Step b μ (cross μ p.1) p.2
  legs : ∀ l s, (.inl l, s) ∈ v →
    s = true ∧ l < b ∧ (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0)
  chord : ∀ d ∈ v, Chord μ d → (μ d).time < (μ (mate d)).time → (μ (mate d)).height = (μ d).height + 1
  small : ∀ d ∈ v, (μ d).Small b B ∧ (Edged d → (μ (mate d)).Small b B)

namespace Simple

variable (S : Simple b G) (h : ∀ v ∈ G, Passes b B μ v)
include S h

lemma step {d} (hd : d ∈ allPorts G) : Step b μ d (after G μ d) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (S.cross_mem (μ := μ) hd)
  simpa [after] using (S.forall_corners hv).1 (h v hv).step _ hc

lemma at_leg {l} (hl : l < b) : (μ (leg l)).seen = l ∧ (μ (leg l)).height = 0 ∧ (l = 0 → (μ (leg l)).time = 0) := by
  obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (S.leg_mem.2 ⟨rfl, hl⟩)
  exact ((h v hv).legs _ _ hc).2.2

lemma tour : Tour b G μ := ⟨⟨S, fun v hv => (h v hv).tree⟩, (S.at_leg h S.pos).2.2 rfl, fun _ hd => (S.step h hd).time⟩

theorem nested : Nested b G μ := by
  have T := S.tour h
  have hh : ∀ d ∈ allPorts G, (μ d).height = (opened G μ (μ d).time).card := by
    refine T.walk (by simp [T.time_root, (S.at_leg h S.pos).2.1]) fun d hd _ ih => ?_
    have := T.sum_opened_after (fun _ => (1 : ℤ)) hd
    simp only [sum_const, nsmul_eq_mul, smul_eq_mul, mul_one] at this
    have := (S.step h hd).height
    omega
  have key (l k) (hl : l < b) (h1 : passed b μ (μ (leg l)).time = range k) (h2 : (μ (leg l)).seen = k % b) : k = l := by
    have : l ∉ range k := by simp [← h1, mem_passed]
    rw [mem_range] at this
    rw [(S.at_leg h hl).1, Nat.mod_eq_of_lt (by omega)] at h2
    exact h2.symm
  have hs : ∀ d ∈ allPorts G, ∃ k, passed b μ (μ d).time = range k ∧ (μ d).seen = k % b := by
    refine T.walk ⟨0, by simp [T.time_root, (S.at_leg h S.pos).1]⟩ fun d hd hn ⟨k, h1, h2⟩ => ?_
    rw [T.time_after d hd hn, (S.step h hd).seen]
    split_ifs with he
    · exact ⟨k, by rwa [T.passed_edged hd he], h2⟩
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      obtain rfl := key l k hl h1 h2
      exact ⟨k + 1, by rw [T.passed_leg hl, h1, range_add_one], by rw [(S.at_leg h hl).1]⟩
  refine ⟨fun d => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · induction d using (measure fun d => (μ d).time).wf.induction with | _ d ih =>
    intro hd hc hl
    refine (eq_of_subset_of_card_le (insert_subset (mem_opened.2 ⟨hd, hc, hl, le_rfl⟩) fun c h => ?_) ?_).symm
    · obtain ⟨c1, c2, c3, c4⟩ := mem_opened.1 h
      have a : d ∉ opened G μ (μ (mate c)).time := by
        rw [ih c c3 c1 c2 (by omega), mem_insert, mem_opened]
        rintro (rfl | h) <;> omega
      have := mt (T.time_inj hd (T.mate_mem c1 c2.1)) (by rintro rfl; rw [mate_mate] at hl; omega)
      simp only [mem_opened, hd, hc, true_and] at a
      exact mem_opened.2 ⟨c1, c2, by omega, by omega⟩
    · obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd
      rw [card_insert_of_notMem (by simp [mem_opened]), ← hh d hd, ← hh _ (T.mate_mem hd hc.1),
        (h v hv).chord d hdv hc hl]
  · rw [← card_eq_zero, ← hh (leg l) (S.leg_mem.2 ⟨rfl, hl⟩), (S.at_leg h hl).2.1]
  · obtain ⟨k, h1, h2⟩ := hs (leg l) (S.leg_mem.2 ⟨rfl, hl⟩)
    rwa [key l k hl h1 h2] at h1

end Simple

lemma Tree.depth_le (T : Tree b G μ) (T' : Tree b G μ') : ∀ d ∈ allPorts G, (μ' d).depth ≤ (μ d).depth := by
  refine T.descend ?_ (fun v hv d hd d' hd' h => ?_) fun d hd hu h => ?_
  · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 T.root_mem
    simp [(T'.test v hv).root hd]
  · rwa [(T.test v hv).same d' hd' d hd, (T'.test v hv).same d' hd' d hd]
  · obtain ⟨he, hl⟩ := T.of_up hd hu
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    have := (T'.test v hv).near d hd he
    omega

lemma find_congr {α : Type} {p q : α → Bool} {v : List α} (h : ∀ a ∈ v, p a = q a) : v.find? p = v.find? q := by
  rw [← List.head?_filter, ← List.head?_filter, List.filter_congr h]

theorem Simple.unique (S : Simple b G) (h : ∀ v ∈ G, Passes b B μ v) (h' : ∀ v ∈ G, Passes b B μ' v) :
    ∀ d ∈ allPorts G, μ' d = μ d := by
  have T := S.tour h
  have T' := S.tour h'
  have e1 (d) (hd : d ∈ allPorts G) : (μ' d).depth = (μ d).depth :=
    (T.depth_le T'.toTree d hd).antisymm (T'.depth_le T.toTree d hd)
  have e2 (d) (hd : d ∈ allPorts G) : (μ' d).up = (μ d).up := by
    obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    rw [Bool.eq_iff_iff, (T.test v hv).up d hd, (T'.test v hv).up d hd]
    refine Eq.congr_left (find_congr fun c hc => decide_eq_decide.2 (and_congr_right fun he => ?_))
    rw [e1 c (mem_ports hv hc), e1 _ (S.mate_mem (mem_ports hv hc) he)]
  have eb (d) (hd : d ∈ allPorts G) : Branch μ' d ↔ Branch μ d :=
    and_congr_right fun he => by rw [e2 d hd, e2 _ (S.mate_mem hd he)]
  have st (d) (hd : d ∈ allPorts G) : Step b μ' d (after G μ d) := by
    simpa only [after, cross, eb d hd] using S.step h' hd
  have e3 : ∀ d ∈ allPorts G, (μ' d).time = (μ d).time :=
    T.walk (by rw [T.time_root, T'.time_root]) fun d hd hn ih => by rw [(st d hd).time hn, T.time_after d hd hn, ih]
  have er (d) (hd : d ∈ allPorts G) : rise μ' d = rise μ d := by
    by_cases he : Edged d
    · simp only [rise, show Chord μ' d ↔ Chord μ d from and_congr_right' (eb d hd).not, e3 d hd, e3 _ (S.mate_mem hd he)]
    · simp [rise, Chord, he]
  have e4 : ∀ d ∈ allPorts G, (μ' d).height = (μ d).height ∧ (μ' d).seen = (μ d).seen := by
    refine T.walk (by simp [S.at_leg h S.pos, S.at_leg h' S.pos]) fun d hd _ ih => ⟨?_, ?_⟩
    · zify; rw [(st d hd).height, (S.step h hd).height, er d hd, ih.1]
    · rw [(st d hd).seen, (S.step h hd).seen, ih.2]
  exact fun d hd => Mark.ext (e1 d hd) (e2 d hd) (e3 d hd) (e4 d hd).1 (e4 d hd).2

/-- Construction for simple graphs in terms of `Seed.Net`, `Seed.Port`. -/
def Joined (G : Net (ℕ ⊕ E)) : ℕ → List (Port (ℕ ⊕ E)) → Prop
  | 0, v => leg 0 ∈ v
  | k + 1, v => ∃ d ∈ v, Edged d ∧ Joined G k (vx G (mate d))

lemma Simple.exists_tree (S : Simple b G) (hl : Linked G) : ∃ μ, Tree b G μ := by
  have key (d) (hd : d ∈ allPorts G) (h : ∃ c ∈ allPorts G, c.1 = d.1 ∧ ∃ k, Joined G k (vx G c)) :
      ∃ k, Joined G k (vx G d) := by
    obtain ⟨c, hc, e, k, h⟩ := h
    obtain rfl | rfl := eq_or_mate e
    exacts [⟨k, h⟩, ⟨k + 1, d, (vx_mem_and_mem_vx hd).2, S.edged_of_mate hd hc, h⟩]
  have all (d) (hd : d ∈ allPorts G) : ∃ k, Joined G k (vx G d) := by
    refine key d hd (hl.spread (fun e => ∃ c ∈ allPorts G, c.1 = e ∧ ∃ k, Joined G k (vx G c))
      (fun v hv d hd d' hd' h => ⟨d', mem_ports hv hd', rfl, ?_⟩) _ S.root_mem d hd
      ⟨_, S.root_mem, rfl, 0, (vx_mem_and_mem_vx S.root_mem).2⟩)
    rw [S.vertexOf_eq₂ hv hd', ← S.vertexOf_eq₂ hv hd]; exact key d (mem_ports hv hd) h
  obtain ⟨δ, δ1, δ2⟩ : ∃ δ : List (Port (ℕ ⊕ E)) → ℕ, (∀ d ∈ allPorts G, Joined G (δ (vx G d)) (vx G d)) ∧
      ∀ v k, Joined G k v → δ v ≤ k :=
    ⟨fun v => sInf {k | Joined G k v}, fun d hd => Nat.sInf_mem (all d hd), fun _ _ h => Nat.sInf_le h⟩
  refine ⟨fun d => ⟨δ (vx G d), (vx G d).find? (fun d => decide (Edged d ∧ δ (vx G (mate d)) < δ (vx G d))) = some d,
    0, 0, 0⟩, S, fun v hv => ⟨fun d hd d' hd' => ?_, fun h => ?_, fun d hd he => ?_, fun d hd => ?_, ?_⟩⟩ <;> dsimp only
  · rw [S.vertexOf_eq₂ hv hd, S.vertexOf_eq₂ hv hd']
  · rw [S.vertexOf_eq₂ hv h]; exact Nat.le_zero.1 (δ2 v 0 h)
  · rw [S.vertexOf_eq₂ hv hd]; exact δ2 v _ ⟨d, hd, he, δ1 _ (S.mate_mem (mem_ports hv hd) he)⟩
  · rw [decide_eq_true_iff, S.vertexOf_eq₂ hv hd]
  obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil v (hl.ne v hv)
  have := δ1 d (mem_ports hv hd)
  rw [S.vertexOf_eq₂ hv hd] at this
  cases e : δ v with
  | zero => rw [e] at this; exact .inl this
  | succ k =>
    rw [e] at this
    obtain ⟨c, hc, he, h⟩ := this
    have : (v.find? fun d => decide (Edged d ∧ δ (vx G (mate d)) < δ (vx G d))).isSome :=
      List.find?_isSome.2 ⟨c, hc, decide_eq_true ⟨he, by rw [S.vertexOf_eq₂ hv hc, e]; exact Nat.lt_succ_of_le (δ2 _ _ h)⟩⟩
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 this
    have hcv := List.mem_of_find?_eq_some hc
    exact .inr ⟨c, hcv, by rwa [decide_eq_true_iff, S.vertexOf_eq₂ hv hcv]⟩

lemma Tree.exists_tour (T : Tree b G μ) : ∃ μ, Tour b G μ := by
  obtain ⟨τ, τ1, τ2⟩ : ∃ τ : Port (ℕ ⊕ E) → ℕ, (∀ d ∈ allPorts G, (after G μ)^[τ d] (leg 0) = d) ∧
      ∀ d k, (after G μ)^[k] (leg 0) = d → τ d ≤ k :=
    ⟨fun d => sInf {k | (after G μ)^[k] (leg 0) = d}, fun d hd => Nat.sInf_mem (T.reach d hd), fun _ _ h => Nat.sInf_le h⟩
  have mem (k) : (after G μ)^[k] (leg 0) ∈ allPorts G := by
    induction k with
    | zero => exact T.root_mem
    | succ k ih => rw [Function.iterate_succ_apply']; exact T.after_mem ih
  refine ⟨fun d => {μ d with time := τ d}, ⟨T.toSimple, fun v hv => have t := T.test v hv; ⟨t.1, t.2, t.3, t.4, t.5⟩⟩,
    Nat.le_zero.1 (τ2 _ 0 rfl), fun d hd (hn : after G μ d ≠ leg 0) => show τ (after G μ d) = τ d + 1 from ?_⟩
  refine (τ2 _ _ (by rw [Function.iterate_succ_apply', τ1 d hd])).antisymm ?_
  have := τ1 _ (T.after_mem (μ := μ) hd)
  cases e : τ (after G μ d) with
  | zero => rw [e] at this; exact absurd this.symm hn
  | succ k =>
    rw [e, Function.iterate_succ_apply'] at this
    exact Nat.succ_le_succ (τ2 _ _ (T.after_inj (mem k) hd this))

lemma lt_card_of_descent {α : Type} {s : Multiset α} (a : α → ℕ) (h : ∀ d ∈ s, a d ≠ 0 → ∃ c ∈ s, a d = a c + 1)
    {d} (hd : d ∈ s) : a d < s.card := by
  have (n : ℕ) : ∀ d ∈ s, a d = n → Multiset.range (n + 1) ⊆ s.map a := by
    induction n with
    | zero => exact fun d hd e => by simpa using ⟨d, hd, e⟩
    | succ n ih =>
      intro d hd e
      obtain ⟨c, hc, e'⟩ := h d hd (by omega)
      rw [Multiset.range_succ]
      exact Multiset.cons_subset.2 ⟨Multiset.mem_map.2 ⟨d, hd, e⟩, ih c hc (by omega)⟩
  simpa using Multiset.card_le_card ((Multiset.le_iff_subset (Multiset.nodup_range _)).2 (this _ d hd rfl))

theorem exists_certificate (hb : 0 < b) (D : IsDisc (List.range b) G) (hB : (allPorts G).card < B) :
    ∃ μ, ∀ v ∈ G, Passes b B μ v := by
  obtain ⟨μ, T⟩ := ((Simple.of_paired hb D.paired D.nodup D.legs).exists_tree D.linked).choose_spec.exists_tour
  have N := T.nested_of_plane D.plane
  let ν (d) : Mark := {μ d with height := (opened G μ (μ d).time).card, seen := (passed b μ (μ d).time).card % b}
  have small (d) (hd : d ∈ allPorts G) : (ν d).Small b B := by
    refine ⟨(lt_card_of_descent (fun d => (μ d).depth) (fun d hd h => ?_) hd).trans hB,
      (lt_card_of_descent (fun d => (μ d).time) (fun d hd h => ?_) hd).trans hB,
      ((card_filter_le _ _).trans (Multiset.toFinset_card_le _)).trans_lt hB, Nat.mod_lt _ hb⟩
    · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
      have t := T.test v hv
      obtain r | ⟨c, hc, hu⟩ := t.ex
      · exact absurd ((t.same d hd _ r).trans (t.root r)) h
      obtain ⟨he, hl⟩ := T.of_up (mem_ports hv hc) hu
      have := t.near c hc he
      exact ⟨_, T.mate_mem (mem_ports hv hc) he, by rw [t.same d hd c hc]; omega⟩
    · obtain ⟨c, hc, rfl⟩ := T.after_surj μ hd
      exact ⟨c, hc, T.time_after c hc fun e => h (by rw [e, T.time_root])⟩
  have step (d) (hd : d ∈ allPorts G) : Step b ν d (after G μ d) := by
    refine ⟨T.time_after d hd, ?_, (T.passed_after (fun s => s.card % b) (by simp) hd).trans ?_⟩
    · rw [show rise ν d = rise μ d from rfl]
      simpa [ν] using T.sum_opened_after (fun _ => (1 : ℤ)) hd
    split_ifs with he
    · rw [T.passed_edged hd he]
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      rw [T.passed_leg hl, card_insert_of_notMem (by simp [mem_passed])]; simp [ν]
  refine ⟨ν, fun v hv => ⟨have t := T.test v hv; ⟨t.1, t.2, t.3, t.4, t.5⟩, (T.forall_corners hv).2 fun d hd => ?_,
    fun l s h => ?_, fun d hd hc hl => ?_,
    fun d hd => ⟨small d (mem_ports hv hd), fun he => small _ (T.mate_mem (mem_ports hv hd) he)⟩⟩⟩
  · have := step _ (T.cross_mem (μ := μ) (mem_ports hv hd))
    rwa [after_cross] at this
  · obtain ⟨rfl, hl⟩ := T.leg_mem.1 (mem_ports hv h)
    exact ⟨rfl, hl, by simp [ν, N.order l hl, Nat.mod_eq_of_lt hl], by simp [ν, N.closed l hl], fun e => e ▸ T.time_root⟩
  · simp only [ν]
    rw [N.chord d (mem_ports hv hd) hc hl, card_insert_of_notMem (by simp [mem_opened])]

end GaussianFoundations.Seed.PlanarityCertificateLabels

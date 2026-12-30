-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.SpanningTreeTour

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d c : Port (ℕ ⊕ E)} {μ : Port (ℕ ⊕ E) → Mark} {t l : ℕ}

/-- Construction for nested used in `Seed.PlanarityCertificateLabels.mem_opened`, `Seed.PlanarityCertificateLabels.opened_zero`. -/
def opened (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset (Port (ℕ ⊕ E)) :=
  (allPorts G).toFinset.filter fun d => Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time

/-- Construction for nested used in `Seed.PlanarityCertificateLabels.mem_passed`, `Seed.PlanarityCertificateLabels.passed_zero`. -/
def passed (b : ℕ) (μ : Port (ℕ ⊕ E) → Mark) (t : ℕ) : Finset ℕ := (range b).filter fun l => (μ (leg l)).time < t

/-- Construction for nested used in `Seed.PlanarityCertificateLabels.Tour.sum_opened_after`. -/
def rise (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : ℤ :=
  if Chord μ d then if (μ d).time < (μ (mate d)).time then 1 else -1 else 0

lemma mem_opened : d ∈ opened G μ t ↔ d ∈ allPorts G ∧ Chord μ d ∧ (μ d).time < t ∧ t ≤ (μ (mate d)).time := by
  simp [opened]

lemma mem_passed : l ∈ passed b μ t ↔ l < b ∧ (μ (leg l)).time < t := by simp [passed]

@[simp] lemma opened_zero : opened G μ 0 = ∅ := by simp [opened]
@[simp] lemma passed_zero : passed b μ 0 = ∅ := by simp [passed]

/-- Conditions for nested with fields `chord`, `closed`, `order`. See `Seed.PlanarityCertificateLabels.Tour.plane_of_nested`. -/
structure Nested (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop where
  chord : ∀ d ∈ allPorts G, Chord μ d → (μ d).time < (μ (mate d)).time →
    opened G μ (μ (mate d)).time = insert d (opened G μ (μ d).time)
  closed : ∀ l < b, opened G μ (μ (leg l)).time = ∅
  order : ∀ l < b, passed b μ (μ (leg l)).time = range l

/-- Construction for nested used in `Seed.PlanarityCertificateLabels.Tour.colour_after`, `Seed.PlanarityCertificateLabels.Tour.colour_of_plane`. -/
def colour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (g : ℕ ⊕ E → ZMod 2) (d : Port (ℕ ⊕ E)) : ZMod 2 :=
  ∑ c ∈ opened G μ (μ d).time, g c.1 + ∑ l ∈ passed b μ (μ d).time, g (.inl l)

lemma planarityCertificate_lemma2 (n : ℕ) : outerVertex (E := E) (List.range (n + 1)) = (.inl n, false) :: outerVertex (List.range n) := by
  simp [outerVertex, List.range_succ]

lemma planarityCertificate_lemma3 (f : ℕ ⊕ E → ZMod 2) (n : ℕ) :
    ((outerVertex (E := E) (List.range n)).map fun d => f d.1).sum = ∑ l ∈ range n, f (.inl l) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [planarityCertificate_lemma2, List.map_cons, List.sum_cons, ih, sum_range_succ, add_comm]

namespace Tour

variable (T : Tour b G μ)
include T

lemma mem_opened_succ (hd : d ∈ allPorts G) (h : Chord μ c → c ≠ d ∧ c ≠ mate d) :
    c ∈ opened G μ ((μ d).time + 1) ↔ c ∈ opened G μ (μ d).time := by
  simp only [mem_opened]
  refine and_congr_right fun hc => and_congr_right fun hh => ?_
  have h1 := mt (T.time_inj hc hd) (h hh).1
  have h2 := mt (T.time_inj (T.mate_mem hc hh.1) hd) fun e => (h hh).2 (by simp [← e])
  omega

lemma opened_after (hd : d ∈ allPorts G) : opened G μ (μ (after G μ d)).time = opened G μ ((μ d).time + 1) := by
  by_cases h : after G μ d = leg 0
  · rw [h, T.time_root, opened_zero, eq_comm, eq_empty_iff_forall_notMem]
    intro c hc
    rw [mem_opened] at hc
    have := T.time_last hd h _ (T.mate_mem hc.1 hc.2.1.1)
    omega
  · rw [T.time_after d hd h]

lemma sum_opened_after {A : Type} [AddCommGroup A] (g : ℕ ⊕ E → A) (hd : d ∈ allPorts G) :
    ∑ c ∈ opened G μ (μ (after G μ d)).time, g c.1 = ∑ c ∈ opened G μ (μ d).time, g c.1 + rise μ d • g d.1 := by
  rw [T.opened_after hd, rise]
  split_ifs with hc hl
  · have : opened G μ ((μ d).time + 1) = insert d (opened G μ (μ d).time) := by
      ext c
      by_cases h1 : c = d
      · simp [h1, mem_opened, hd, hc, hl]
      by_cases h2 : c = mate d
      · simp [h2, mem_opened, mate_ne, hl.not_gt]
      simp [h1, T.mem_opened_succ hd fun _ => ⟨h1, h2⟩]
    rw [this, sum_insert (by simp [mem_opened]), one_smul, add_comm]
  · have hl : (μ (mate d)).time < (μ d).time := by have := T.time_mate hd hc.1; omega
    have : opened G μ (μ d).time = insert (mate d) (opened G μ ((μ d).time + 1)) := by
      ext c
      by_cases h2 : c = mate d
      · simp [h2, mem_opened, T.mate_mem hd hc.1, hc, hl]
      by_cases h1 : c = d
      · simp [h1, mem_opened, (mate_ne d).symm, hl.not_gt]
      simp [h2, T.mem_opened_succ hd fun _ => ⟨h1, h2⟩]
    rw [this, sum_insert (by simp [mem_opened])]; simp
  · rw [zero_smul, add_zero]
    refine sum_congr (ext fun c => T.mem_opened_succ hd fun h => ?_) fun _ _ => rfl
    constructor <;> rintro rfl <;> simp [hc] at h

lemma passed_after {α : Type} (F : Finset ℕ → α) (hF : F (range b) = F ∅) (hd : d ∈ allPorts G) :
    F (passed b μ (μ (after G μ d)).time) = F (passed b μ ((μ d).time + 1)) := by
  by_cases h : after G μ d = leg 0
  · rw [h, T.time_root, passed_zero, ← hF, passed, filter_true_of_mem]
    exact fun l hl => Nat.lt_succ_of_le (T.time_last hd h _ (T.leg_mem.2 ⟨rfl, mem_range.1 hl⟩))
  · rw [T.time_after d hd h]

lemma mem_passed_succ (hd : d ∈ allPorts G) (h : leg l ≠ d) :
    l ∈ passed b μ ((μ d).time + 1) ↔ l ∈ passed b μ (μ d).time := by
  simp only [mem_passed]
  refine and_congr_right fun hl => ?_
  have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) hd) h
  omega

lemma passed_edged (hd : d ∈ allPorts G) (he : Edged d) : passed b μ ((μ d).time + 1) = passed b μ (μ d).time :=
  ext fun l => T.mem_passed_succ hd (by rintro rfl; simp at he)

lemma passed_leg (hl : l < b) : passed b μ ((μ (leg l)).time + 1) = insert l (passed b μ (μ (leg l)).time) := by
  ext k
  by_cases h : k = l
  · simp [h, mem_passed, hl]
  · simp [h, T.mem_passed_succ (l := k) (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) (by simpa)]

lemma colour_after {g : ℕ ⊕ E → ZMod 2} (hg : ∑ l ∈ range b, g (.inl l) = 0) (hd : d ∈ allPorts G) :
    colour b G μ g (after G μ d) = colour b G μ g d + if Branch μ d then 0 else g d.1 := by
  rw [colour, colour, T.sum_opened_after g hd, T.passed_after (fun s => ∑ l ∈ s, g (.inl l)) (by simpa) hd]
  by_cases he : Edged d
  · rw [T.passed_edged hd he]
    by_cases hb : Branch μ d <;> simp [rise, Chord, he, hb, add_right_comm]
  · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
    rw [T.passed_leg hl, sum_insert (by simp [mem_passed])]
    simp [rise, Chord, Branch]; ring

lemma planarityCertificate_lemma1 {g : ℕ ⊕ E → ZMod 2} (hg : ∑ l ∈ range b, g (.inl l) = 0) (hd : d ∈ allPorts G) :
    colour b G μ g (nx G d) = if Branch μ d then colour b G μ g (mate d) else colour b G μ g d + g d.1 := by
  rw [← after_cross (μ := μ), T.colour_after hg (T.cross_mem hd)]
  by_cases hb : Branch μ d <;> simp [cross, hb]

theorem plane_of_nested (N : Nested b G μ) (f) (hf : IsCycle (outerVertex (List.range b) ::ₘ G) f) :
    IsBoundary (outerVertex (List.range b) ::ₘ G) f := by
  have hg : ∑ l ∈ range b, f (.inl l) = 0 := by rw [← planarityCertificate_lemma3]; exact hf.even _ (Multiset.mem_cons_self ..)
  obtain ⟨φ, h1, h2⟩ : ∃ φ : Port (ℕ ⊕ E) → ZMod 2, (∀ d ∈ allPorts G, φ d = colour b G μ f d) ∧
      ∀ l, φ (.inl l, false) = colour b G μ f (leg l) + f (.inl l) :=
    ⟨fun d => if d ∈ allPorts G then colour b G μ f d else colour b G μ f (mate d) + f d.1, fun d h => ite_eq_left h,
      fun l => ite_eq_right (by simp [T.leg_mem])⟩
  have h3 (d) (hd : d ∈ allPorts G) (hb : ¬ Branch μ d) : φ (mate d) = φ d + f d.1 := by
    rw [h1 d hd]
    by_cases he : Edged d
    · have key (d) (hd : d ∈ allPorts G) (hc : Chord μ d) (hl : (μ d).time < (μ (mate d)).time) :
          colour b G μ f (mate d) = colour b G μ f d + f d.1 := by
        have : passed b μ (μ (mate d)).time = passed b μ (μ d).time := by
          refine filter_congr fun l h => ?_
          rw [mem_range] at h
          have a : d ∉ opened G μ (μ (leg l)).time := by simp [N.closed l h]
          have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, h⟩) hd) (by rintro rfl; simp [Chord] at hc)
          simp only [mem_opened, hd, hc, true_and] at a
          omega
        rw [colour, colour, this, N.chord d hd hc hl, sum_insert (by simp [mem_opened])]; ring
      rw [h1 _ (T.mate_mem hd he)]
      obtain h | h := (T.time_mate hd he).lt_or_gt
      · have := key _ (T.mate_mem hd he) (chord_mate.2 ⟨he, hb⟩) (by simpa)
        simp only [mate_mate, mate_fst] at this
        rw [this, CharTwo.add_cancel_right]
      · exact key d hd ⟨he, hb⟩ h
    · obtain ⟨l, hl, rfl⟩ := T.eq_leg hd he
      exact h2 l
  have h4 (d) (hd : d ∈ allPorts G) : φ (nx G d) = φ (mate d) := by
    rw [h1 _ (after_cross (μ := μ) ▸ T.after_mem (T.cross_mem hd)), T.planarityCertificate_lemma1 hg hd]
    split_ifs with hb
    · rw [h1 _ (T.mate_mem hd hb.1)]
    · rw [h3 d hd hb, h1 d hd]
  have h5 := T.acyclic (fun d => f d.1 + (φ d + φ (mate d)))
    (fun d hd hb => by rw [h3 d hd hb, CharTwo.add_cancel_left, CharTwo.add_self_eq_zero])
    (fun d _ => by simp [add_comm]) fun v hv => by
      rw [List.sum_map_add, hf.even v (Multiset.mem_cons_of_mem hv), zero_add, ← T.sum_nx hv φ]
      exact congrArg _ (List.map_congr_left fun d hd => by rw [h4 d (mem_ports hv hd)])
  simp only [CharTwo.add_eq_zero] at h5
  refine ⟨φ, fun d hd => ?_, Multiset.forall_mem_cons.2 ⟨⟨0, ?_⟩,
    fun v hv => (T.turns_iff hv).2 fun d hd => h4 d (mem_ports hv hd)⟩⟩
  · rw [allPorts_cons, Multiset.mem_add] at hd
    obtain hd | hd := hd
    · obtain ⟨l, hl, rfl⟩ := mem_outerVertex.1 hd
      rw [add_comm]; exact h5 (leg l) (T.leg_mem.2 ⟨rfl, by simpa using hl⟩)
    · exact h5 d hd
  · suffices ∀ n ≤ b, Turns φ (∑ l ∈ range n, f (.inl l)) (outerVertex (List.range n)) 0 by simpa [hg] using this b le_rfl
    intro n hn
    induction n with
    | zero => exact rfl
    | succ n ih =>
      have e : colour b G μ f (leg n) = ∑ l ∈ range n, f (.inl l) := by simp [colour, N.closed n hn, N.order n hn]
      rw [planarityCertificate_lemma2]
      refine ⟨by rw [h2, e, sum_range_succ], ?_⟩
      change Turns φ (φ (leg n)) _ _
      rw [h1 _ (T.leg_mem.2 ⟨rfl, hn⟩), e]; exact ih (by omega)

lemma colour_of_plane (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f → IsBoundary (outerVertex (List.range b) ::ₘ G) f)
    (g : ℕ ⊕ E → ZMod 2) (hg : ∑ l ∈ range b, g (.inl l) = 0) :
    (∀ d ∈ allPorts G, Chord μ d → colour b G μ g (mate d) = colour b G μ g d + g d.1) ∧
      ∀ l < b, colour b G μ g (leg l) = ∑ k ∈ range l, g (.inl k) := by
  have tr (d) (hd : d ∈ allPorts G) : (d.1, true) ∈ allPorts G := by
    obtain ⟨l | e, _ | _⟩ := d
    exacts [by simp [T.leg_mem] at hd, hd, T.mate_mem hd (edged_inr _ _), hd]
  obtain ⟨f, f0, f1⟩ : ∃ f : ℕ ⊕ E → ZMod 2, (∀ e, (e, true) ∉ allPorts G → f e = 0) ∧ ∀ d ∈ allPorts G,
      f d.1 = if Branch μ d then colour b G μ g d + colour b G μ g (mate d) else g d.1 := by
    refine ⟨fun e => if (e, true) ∈ allPorts G then
      if Branch μ (e, true) then colour b G μ g (e, true) + colour b G μ g (e, false) else g e else 0,
      fun e h => ite_eq_right h, fun d hd => (ite_eq_left (tr d hd)).trans ?_⟩
    obtain ⟨e, _ | _⟩ := d
    · exact if_congr (branch_mate (d := (e, false))) (add_comm ..) rfl
    · rfl
  have f2 (l) (hl : l < b) : f (.inl l) = g (.inl l) := by simpa [Branch] using f1 (leg l) (T.leg_mem.2 ⟨rfl, hl⟩)
  have hf : IsCycle (outerVertex (List.range b) ::ₘ G) f := by
    refine ⟨Multiset.forall_mem_cons.2 ⟨?_, fun v hv => ?_⟩, fun d hd => f0 _ fun h => hd ?_⟩
    · rw [planarityCertificate_lemma3, ← hg]; exact sum_congr rfl fun l hl => f2 l (mem_range.1 hl)
    · rw [← T.sum_nx hv (colour b G μ g)]
      refine congrArg _ (List.map_congr_left fun d hd => ?_)
      rw [f1 d (mem_ports hv hd), T.planarityCertificate_lemma1 hg (mem_ports hv hd)]
      split_ifs
      exacts [rfl, (CharTwo.add_cancel_left ..).symm]
    · rw [allPorts_cons, Multiset.mem_add]
      obtain ⟨l | e, _ | _⟩ := d
      exacts [.inl (mem_outerVertex.2 ⟨l, List.mem_range.2 (T.leg_mem.1 h).2, rfl⟩), .inr h, .inr (T.mate_mem h (edged_inr _ _)), .inr h]
  obtain ⟨φ, h1, h2⟩ := hp f hf
  obtain ⟨⟨a, h3⟩, h2⟩ := Multiset.forall_mem_cons.1 h2
  have h1 (d) (hd : d ∈ allPorts G) (hb : ¬ Branch μ d) : φ (mate d) = φ d + g d.1 := by
    have := h1 d (by simp [hd])
    rw [f1 d hd, ite_eq_right hb] at this
    rw [this, CharTwo.add_cancel_left]
  have h4 : ∀ d ∈ allPorts G, colour b G μ g d = φ d - φ (leg 0) := by
    refine T.walk (by simp [colour, T.time_root]) fun d hd _ ih => ?_
    obtain ⟨v, hv, hc⟩ := mem_allPorts.1 (T.cross_mem (μ := μ) hd)
    rw [T.colour_after hg hd, ih, after, (T.turns_iff hv).1 (h2 v hv) _ hc, cross]
    split_ifs with hb
    · simp
    · rw [h1 d hd hb]; ring
  have h5 (n) : ∀ a c, Turns φ a (outerVertex (List.range n)) c → ∀ l, l + 1 < n → φ (leg (l + 1)) = φ (mate (leg l)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      intro a c h l hl
      rw [planarityCertificate_lemma2] at h
      obtain hl | rfl := Nat.lt_succ_iff_lt_or_eq.1 hl
      · exact ih _ _ h.2 l hl
      · rw [planarityCertificate_lemma2] at h; exact h.2.1.symm
  refine ⟨fun d hd hc => ?_, fun l hl => ?_⟩
  · rw [h4 d hd, h4 _ (T.mate_mem hd hc.1), h1 d hd hc.2]; ring
  · rw [h4 (leg l) (T.leg_mem.2 ⟨rfl, hl⟩)]
    induction l with
    | zero => simp
    | succ l ih =>
      rw [h5 b _ _ h3 l hl, h1 (leg l) (T.leg_mem.2 ⟨rfl, by omega⟩) (by simp [Branch]), sum_range_succ, ← ih (by omega)]
      ring

theorem nested_of_plane (hp : ∀ f, IsCycle (outerVertex (List.range b) ::ₘ G) f → IsBoundary (outerVertex (List.range b) ::ₘ G) f) :
    Nested b G μ := by
  have one (c t) (hc : c ∈ opened G μ t) :
      (∀ d ∈ allPorts G, Chord μ d → d.1 ≠ c.1 → (c ∈ opened G μ (μ (mate d)).time ↔ c ∈ opened G μ (μ d).time)) ∧
      ∀ l < b, c ∉ opened G μ (μ (leg l)).time := by
    rw [mem_opened] at hc
    have hl (l) : Sum.inl l ≠ c.1 := fun e => by simpa [Edged, ← e] using hc.2.1.1
    have e (d) : colour b G μ (fun e => if e = c.1 then 1 else 0) d = if c ∈ opened G μ (μ d).time then 1 else 0 := by
      simp only [colour, hl, ite_false, sum_const_zero, add_zero]
      rw [← sum_ite_eq' _ c fun _ => (1 : ZMod 2)]
      refine sum_congr rfl fun a ha => if_congr ⟨fun h => (eq_or_mate h).resolve_right ?_, fun h => h ▸ rfl⟩ rfl rfl
      rintro rfl
      rw [mem_opened, mate_mate] at ha; omega
    obtain ⟨h1, h2⟩ := T.colour_of_plane hp (fun e => if e = c.1 then 1 else 0) (by simp [hl])
    simp only [e] at h1 h2
    refine ⟨fun d hd hh hne => ?_, fun l h => by simpa [hl] using h2 l h⟩
    have := h1 d hd hh
    rw [ite_eq_right hne, add_zero] at this
    by_cases p : c ∈ opened G μ (μ d).time <;> simpa [p] using this
  have closed (l) (hl : l < b) : opened G μ (μ (leg l)).time = ∅ :=
    eq_empty_of_forall_notMem fun c hc => (one c _ hc).2 l hl hc
  refine ⟨fun d hd hh hl => ext fun c => ?_, closed, fun l hl => ext fun k => ?_⟩
  · by_cases h : c = d
    · simp [h, mem_opened, hd, hh, hl]
    have (t) (hc : c ∈ opened G μ t) := (one c t hc).1 d hd hh fun e => by
      obtain rfl := (eq_or_mate e.symm).resolve_left h
      rw [mem_opened, mate_mate] at hc; omega
    simp only [mem_insert, h, false_or]
    exact ⟨fun h => (this _ h).1 h, fun h => (this _ h).2 h⟩
  obtain rfl | l0 := eq_or_ne l 0
  · simp [T.time_root]
  have z : 0 ∈ passed b μ (μ (leg l)).time := by
    have := mt (T.time_inj (d := leg l) (T.leg_mem.2 ⟨rfl, hl⟩) T.root_mem) (by simpa)
    rw [mem_passed]; rw [T.time_root] at *; omega
  obtain rfl | k0 := eq_or_ne k 0
  · simp [z]; omega
  by_cases hk : k < b
  · have := (T.colour_of_plane hp (fun e => (if e = .inl k then 1 else 0) - if e = .inl 0 then 1 else 0)
      (by simp [hk, T.pos])).2 l hl
    simp [colour, closed l hl, z, Nat.pos_of_ne_zero l0] at this
    by_cases p : k < l <;> simpa [p] using this
  · simp [mem_passed, hk]; omega

end Tour

end GaussianFoundations.Seed.PlanarityCertificateLabels

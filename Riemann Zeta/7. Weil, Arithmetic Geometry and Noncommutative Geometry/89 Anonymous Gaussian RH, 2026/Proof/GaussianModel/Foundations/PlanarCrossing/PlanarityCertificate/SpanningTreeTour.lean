-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlanarityCertificate.Basic

open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

/-- Structure for spanning tree tour with fields including `depth`, `up`, `time`, `height`. See `Seed.PlanarityCertificateLabels.map_cross`. -/
@[ext] structure Mark where
  /-- Field of `Mark` used by `Seed.PlanarityCertificateLabels.Tree.of_up`, `Seed.PlanarityCertificateLabels.Tree.depth_le`. -/
  depth : ℕ
  /-- Field of `Mark` used by `Seed.PlanarityCertificateLabels.Tree.of_up`, `Seed.PlanarityCertificateLabels.Tree.descend`. -/
  up : Bool
  /-- Field of `Mark` used by `Seed.PlanarityCertificateLabels.Tour.time_inj`, `Seed.PlanarityCertificateLabels.Tour.time_last`. -/
  time : ℕ
  /-- Field of `Mark` used by `Seed.PlanarityCertificateLabels.Simple.at_leg`, `Seed.PlanarityCertificateLabels.Mark.Small`. -/
  height : ℕ
  /-- Field of `Mark` used by `Seed.PlanarityCertificateLabels.Simple.at_leg`, `Seed.PlanarityCertificateLabels.Mark.Small`. -/
  seen : ℕ

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' : Port (ℕ ⊕ E)} {v : List (Port (ℕ ⊕ E))}
variable {μ : Port (ℕ ⊕ E) → Mark}

/-- Conditions for spanning tree tour with fields including `same`, `root`, `near`, `up`. -/
structure TreeAt (μ : Port (ℕ ⊕ E) → Mark) (v : List (Port (ℕ ⊕ E))) : Prop where
  same : ∀ d ∈ v, ∀ d' ∈ v, (μ d).depth = (μ d').depth
  root : leg 0 ∈ v → (μ (leg 0)).depth = 0
  near : ∀ d ∈ v, Edged d → (μ d).depth ≤ (μ (mate d)).depth + 1
  up : ∀ d ∈ v, (μ d).up ↔ v.find? (fun d => decide (Edged d ∧ (μ (mate d)).depth < (μ d).depth)) = some d
  ex : leg 0 ∈ v ∨ ∃ d ∈ v, (μ d).up

/-- `Edged d ∧ ((μ d).up ∨ (μ (mate d)).up)`, as used in `Seed.PlanarityCertificateLabels.branch_mate`, `Seed.PlanarityCertificateLabels.Tree.acyclic`. -/
def Branch (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ((μ d).up ∨ (μ (mate d)).up)

/-- `Edged d ∧ ¬ Branch μ d`, as used in `Seed.PlanarityCertificateLabels.chord_mate`, `Seed.PlanarityCertificateLabels.mem_opened`. -/
def Chord (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Prop := Edged d ∧ ¬ Branch μ d

/-- `if Branch μ d then mate d else d`, as used in `Seed.PlanarityCertificateLabels.map_cross`, `Seed.PlanarityCertificateLabels.cross_cross`. -/
def cross (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := if Branch μ d then mate d else d

/-- `nx G (cross μ d)`, as used in `Seed.PlanarityCertificateLabels.after_cross`, `Seed.PlanarityCertificateLabels.Simple.map_after`. -/
def after (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := nx G (cross μ d)

@[simp] lemma branch_mate : Branch μ (mate d) ↔ Branch μ d := by simp [Branch, or_comm]
@[simp] lemma chord_mate : Chord μ (mate d) ↔ Chord μ d := by simp [Chord]
@[simp] lemma cross_cross : cross μ (cross μ d) = d := by by_cases h : Branch μ d <;> simp [cross, h]
lemma after_cross : after G μ (cross μ d) = nx G d := by simp [after]

lemma map_cross (h : ∀ d, Edged d → (allPorts G).count (mate d) = (allPorts G).count d) :
    (allPorts G).map (cross μ) = allPorts G := by
  ext d
  conv_lhs => rw [← cross_cross (μ := μ) (d := d)]
  rw [Multiset.count_map_eq_count' _ _ (Function.Involutive.injective fun _ => cross_cross), cross]
  split_ifs with hb
  exacts [h d hb.1, rfl]

namespace Simple

variable (S : Simple b G)
include S

lemma map_after (μ) : (allPorts G).map (after G μ) = allPorts G := by
  rw [show after G μ = nx G ∘ cross μ from rfl, ← Multiset.map_map, map_cross, S.map_nx]
  intro d he
  have : mate d ∈ allPorts G ↔ d ∈ allPorts G := ⟨fun h => by simpa using S.mate_mem h he, (S.mate_mem · he)⟩
  simp only [Multiset.count_eq_of_nodup S.nodup, this]

lemma cross_mem (hd : d ∈ allPorts G) : cross μ d ∈ allPorts G := by
  unfold cross; split_ifs with h
  exacts [S.mate_mem hd h.1, hd]

lemma after_mem (hd : d ∈ allPorts G) : after G μ d ∈ allPorts G := by
  rw [← S.map_after μ]; exact Multiset.mem_map_of_mem _ hd

lemma after_surj (μ) (hd : d ∈ allPorts G) : ∃ d' ∈ allPorts G, after G μ d' = d := by
  rwa [← S.map_after μ, Multiset.mem_map] at hd

lemma after_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) (h : after G μ d = after G μ d') : d = d' :=
  Multiset.inj_on_of_nodup_map (by rw [S.map_after μ]; exact S.nodup) _ hd _ hd' h

end Simple

/-- Structure for spanning tree tour with fields `test`. See `Seed.PlanarityCertificateLabels.Tour.toTree`. -/
structure Tree (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop extends Simple b G where
  test : ∀ v ∈ G, TreeAt μ v

namespace Tree

variable (T : Tree b G μ)
include T

lemma of_up (hd : d ∈ allPorts G) (h : (μ d).up) : Edged d ∧ (μ (mate d)).depth < (μ d).depth := by
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  simpa using List.find?_some (((T.test v hv).up d hd).1 h)

lemma descend {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0)) (h1 : ∀ v ∈ G, ∀ d ∈ v, ∀ d' ∈ v, p d → p d')
    (h2 : ∀ d ∈ allPorts G, (μ d).up → p (mate d) → p d) : ∀ d ∈ allPorts G, p d := by
  intro d
  induction hn : (μ d).depth using Nat.strong_induction_on generalizing d with | _ n ih =>
  intro hd
  obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
  obtain h | ⟨c, hc, hu⟩ := (T.test v hv).ex
  · exact h1 v hv _ h _ hd h0
  · have hc' := mem_ports hv hc
    obtain ⟨he, hl⟩ := T.of_up hc' hu
    rw [(T.test v hv).same c hc d hd, hn] at hl
    exact h1 v hv _ hc _ hd (h2 c hc' hu (ih _ hl _ rfl (T.mate_mem hc' he)))

lemma linked : Linked G := by
  refine ⟨fun v hv h => by simpa [h] using (T.test v hv).ex, fun c hc d hd d' hd' h => ?_⟩
  have := T.descend (p := fun d => c d.1 ↔ c (.inl 0)) Iff.rfl
    (fun v hv d hd d' hd' h => Iff.trans ⟨hc v hv d' hd' d hd, hc v hv d hd d' hd'⟩ h) fun _ _ _ h => h
  exact (this d' hd').2 ((this d hd).1 h)

lemma acyclic (g : Port (ℕ ⊕ E) → ZMod 2) (h0 : ∀ d ∈ allPorts G, ¬ Branch μ d → g d = 0)
    (h1 : ∀ d, Branch μ d → g (mate d) = g d) (h2 : ∀ v ∈ G, (v.map g).sum = 0) : ∀ d ∈ allPorts G, g d = 0 := by
  by_contra! hne
  obtain ⟨d, hd, hmax⟩ := ((allPorts G).toFinset.filter (g · ≠ 0)).exists_max_image (fun d => (μ d).depth)
    (by obtain ⟨d, h⟩ := hne; exact ⟨d, by simpa using h⟩)
  simp only [Finset.mem_filter, Multiset.mem_toFinset] at hd hmax
  obtain ⟨v, hv, hdv⟩ := mem_allPorts.1 hd.1
  have up (c) (hc : c ∈ v) (hg : g c ≠ 0) : (μ c).up := by
    have hc' := mem_ports hv hc
    have hb : Branch μ c := by_contra fun h => hg (h0 c hc' h)
    refine hb.2.resolve_right fun hu => ?_
    have a := (T.of_up (T.mate_mem hc' hb.1) hu).2
    have := hmax _ ⟨T.mate_mem hc' hb.1, by rwa [h1 c hb]⟩
    rw [mate_mate, (T.test v hv).same c hc d hdv] at a
    omega
  refine hd.2 ?_
  rw [← h2 v hv, ← List.sum_toFinset _ (T.vertex_nodup hv), Finset.sum_eq_single_of_mem d (by simpa)]
  intro c hc hne
  by_contra hg
  rw [List.mem_toFinset] at hc
  exact hne (Option.some.inj ((((T.test v hv).up c hc).1 (up c hc hg)).symm.trans
    (((T.test v hv).up d hdv).1 (up d hdv hd.2))))

lemma reach : ∀ d ∈ allPorts G, ∃ k, (after G μ)^[k] (leg 0) = d := by
  let O := (allPorts G).toFinset.filter fun d => ∃ k, (after G μ)^[k] (leg 0) = d
  have hO (d) : d ∈ O ↔ d ∈ allPorts G ∧ ∃ k, (after G μ)^[k] (leg 0) = d := by simp [O]
  clear_value O
  have fwd (d) (h : d ∈ O) : after G μ d ∈ O := by
    obtain ⟨h, k, rfl⟩ := (hO _).1 h
    exact (hO _).2 ⟨T.after_mem h, k + 1, Function.iterate_succ_apply' ..⟩
  have inv (d) (hd : d ∈ allPorts G) : nx G d ∈ O ↔ cross μ d ∈ O := by
    rw [← after_cross (μ := μ)]
    refine ⟨fun h => ?_, fwd _⟩
    obtain ⟨c, hc, e⟩ := Finset.surjOn_of_injOn_of_card_le (s := O) (t := O) (after G μ) fwd
      (fun a ha c hc => T.after_inj ((hO _).1 ha).1 ((hO _).1 hc).1) le_rfl h
    rwa [← T.after_inj ((hO _).1 hc).1 (T.cross_mem hd) e]
  let χ (d) : ZMod 2 := if d ∈ O then 1 else 0
  have hχ := T.acyclic (fun d => χ d + χ (cross μ d)) (fun d _ h => by simp [cross, h, CharTwo.add_self_eq_zero])
    (fun d h => by simp [cross, h, add_comm]) fun v hv => by
      rw [← T.sum_nx hv χ]
      exact congrArg _ (List.map_congr_left fun d hd => by simp only [χ, inv d (mem_ports hv hd)])
  have same (d) (hd : d ∈ allPorts G) : cross μ d ∈ O ↔ d ∈ O := by
    have := hχ d hd
    by_cases h : d ∈ O <;> by_cases h' : cross μ d ∈ O <;> simp [χ, h, h'] at this ⊢
  refine fun d hd => ((hO d).1 (T.descend (p := (· ∈ O)) ((hO _).2 ⟨T.root_mem, 0, rfl⟩) ?_ ?_ d hd)).2
  · exact fun v hv d hd d' hd' => T.around (p := (· ∈ O)) hv
      (fun d hd h => (inv d (mem_ports hv hd)).2 ((same d (mem_ports hv hd)).2 h)) hd hd'
  · intro d hd hu h
    rwa [← same d hd, cross, ite_eq_left ⟨(T.of_up hd hu).1, .inl hu⟩]

end Tree

/-- Structure for spanning tree tour with fields `time_root`, `time_after`. See `Seed.PlanarityCertificateLabels.Tour.walk`. -/
structure Tour (b : ℕ) (G : Net (ℕ ⊕ E)) (μ : Port (ℕ ⊕ E) → Mark) : Prop extends Tree b G μ where
  time_root : (μ (leg 0)).time = 0
  time_after : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → (μ (after G μ d)).time = (μ d).time + 1

namespace Tour

variable (T : Tour b G μ)
include T

lemma walk {p : Port (ℕ ⊕ E) → Prop} (h0 : p (leg 0))
    (h1 : ∀ d ∈ allPorts G, after G μ d ≠ leg 0 → p d → p (after G μ d)) : ∀ d ∈ allPorts G, p d := by
  intro d
  induction hn : (μ d).time using Nat.strong_induction_on generalizing d with | _ n ih =>
  intro hd
  by_cases h : d = leg 0
  · rwa [h]
  obtain ⟨c, hc, rfl⟩ := T.after_surj μ hd
  exact h1 c hc h (ih _ (by rw [← hn, T.time_after c hc h]; omega) _ rfl hc)

lemma time_inj (hd : d ∈ allPorts G) (hd' : d' ∈ allPorts G) (h : (μ d).time = (μ d').time) : d = d' := by
  have := T.walk (p := fun d => (after G μ)^[(μ d).time] (leg 0) = d) (by simp [T.time_root])
    fun d hd h ih => by rw [T.time_after d hd h, Function.iterate_succ_apply', ih]
  rw [← this d hd, h, this d' hd']

lemma time_last (hd : d ∈ allPorts G) (h : after G μ d = leg 0) : ∀ c ∈ allPorts G, (μ c).time ≤ (μ d).time := by
  refine T.walk (by simp [T.time_root]) fun c hc hn ih => ?_
  rw [T.time_after c hc hn]
  exact lt_of_le_of_ne ih fun e => hn (by rwa [T.time_inj hc hd e])

lemma time_mate (hd : d ∈ allPorts G) (he : Edged d) : (μ (mate d)).time ≠ (μ d).time :=
  fun h => mate_ne d (T.time_inj (T.mate_mem hd he) hd h)

end Tour

end GaussianFoundations.Seed.PlanarityCertificateLabels

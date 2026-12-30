-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.PlaneGraphs

open Classical

noncomputable section

namespace GaussianFoundations.Seed.PlanarityCertificateLabels

variable {E : Type} {b : ℕ} {G : Net (ℕ ⊕ E)} {d d' : Port (ℕ ⊕ E)} {v v' : List (Port (ℕ ⊕ E))} {ls : List ℕ}

/-- `d.1.isRight`, as used in `Seed.PlanarityCertificateLabels.edged_inl`, `Seed.PlanarityCertificateLabels.edged_inr`. -/
def Edged (d : Port (ℕ ⊕ E)) : Prop := d.1.isRight

/-- `(.inl l, true)`, as used in `Seed.PlanarityCertificateLabels.count_leg`, `Seed.PlanarityCertificateLabels.Simple.root_mem`. -/
abbrev leg (l : ℕ) : Port (ℕ ⊕ E) := (.inl l, true)

@[simp] lemma edged_mate : Edged (mate d) ↔ Edged d := Iff.rfl
@[simp] lemma edged_inl (l s) : ¬ Edged ((.inl l, s) : Port (ℕ ⊕ E)) := by simp [Edged]
lemma edged_inr (e s) : Edged ((.inr e, s) : Port (ℕ ⊕ E)) := rfl

lemma mem_ports (hv : v ∈ G) (hd : d ∈ v) : d ∈ allPorts G := mem_allPorts.2 ⟨v, hv, hd⟩

lemma eq_or_mate (h : d'.1 = d.1) : d' = d ∨ d' = mate d := by
  obtain ⟨e, _ | _⟩ := d <;> obtain ⟨e', _ | _⟩ := d' <;> simp_all

lemma mem_outerVertex : d ∈ outerVertex ls ↔ ∃ l ∈ ls, d = (.inl l, false) := by simp [outerVertex, eq_comm]

lemma count_mate_of_paired (h : Paired G) (d : Port (ℕ ⊕ E)) : (allPorts G).count (mate d) = (allPorts G).count d := by
  conv_lhs => rw [← h]
  exact Multiset.count_map_eq_count' _ _ mate_injective _

lemma count_mate (h : Paired (outerVertex ls ::ₘ G)) (hd : Edged d) : (allPorts G).count (mate d) = (allPorts G).count d := by
  have z (d : Port (ℕ ⊕ E)) (hd : Edged d) : Multiset.count d (outerVertex ls : List (Port (ℕ ⊕ E))) = 0 :=
    Multiset.count_eq_zero.2 fun h => by obtain ⟨l, -, rfl⟩ := mem_outerVertex.1 h; simp at hd
  have := count_mate_of_paired h d
  rwa [allPorts_cons, Multiset.count_add, Multiset.count_add, z d hd, z (mate d) hd, zero_add, zero_add] at this

lemma count_leg (h : Paired (outerVertex ls ::ₘ G)) (hl : ∀ l, (.inl l, false) ∉ allPorts G) (l : ℕ) :
    (allPorts G).count (leg l) = ls.count l := by
  have z : (Multiset.ofList (outerVertex (E := E) ls)).count (leg l) = 0 := Multiset.count_eq_zero.2 (by simp [mem_outerVertex])
  have := count_mate_of_paired h (leg l)
  rw [allPorts_cons, Multiset.count_add, Multiset.count_add, z, mate_mk, Bool.not_true,
    Multiset.count_eq_zero.2 (hl l), zero_add, add_zero] at this
  rw [← this, outerVertex, ← Multiset.map_coe,
    Multiset.count_map_eq_count' (fun l => ((.inl l, false) : Port (ℕ ⊕ E))) _ (fun _ _ => by simp)]
  simp

lemma vertex_unique (h : (allPorts G).count d ≤ 1) (hv : v ∈ G) (hv' : v' ∈ G) (hd : d ∈ v) (hd' : d ∈ v') :
    v' = v := by
  obtain ⟨G, rfl⟩ := Multiset.exists_cons_of_mem hv
  refine (Multiset.mem_cons.1 hv').resolve_right fun hv' => ?_
  have h1 := Multiset.count_pos.2 (mem_ports hv' hd')
  have h2 := Multiset.count_pos.2 (Multiset.mem_coe.2 hd)
  rw [allPorts_cons, Multiset.count_add] at h
  omega

/-- Conditions for planarity certificate with fields `pos`, `nodup`, `mate_mem`, `leg_mem`. See `Seed.PlanarityCertificateLabels.Simple.map_nx`. -/
structure Simple (b : ℕ) (G : Net (ℕ ⊕ E)) : Prop where
  pos : 0 < b
  nodup : (allPorts G).Nodup
  mate_mem : ∀ {d}, d ∈ allPorts G → Edged d → mate d ∈ allPorts G
  leg_mem : ∀ {l s}, (.inl l, s) ∈ allPorts G ↔ s = true ∧ l < b

lemma Simple.of_paired (hb : 0 < b) (h : Paired (outerVertex (List.range b) ::ₘ G)) (hn : (allPorts G).Nodup)
    (hl : ∀ l, (.inl l, false) ∉ allPorts G) : Simple b G := by
  refine ⟨hb, hn, fun hd he => ?_, @fun l s => ?_⟩
  · rwa [← Multiset.count_pos, count_mate h he, Multiset.count_pos]
  · cases s
    · simp [hl]
    · rw [← Multiset.count_pos, count_leg h hl, List.count_pos_iff]; simp

/-- Construction for planarity certificate used in `Seed.PlanarityCertificateLabels.vx_mem_and_mem_vx`, `Seed.PlanarityCertificateLabels.Simple.vertexOf_eq₂`. -/
def vx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : List (Port (ℕ ⊕ E)) := epsilon fun v => v ∈ G ∧ d ∈ v

/-- `(vx G d).formPerm d`, as used in `Seed.PlanarityCertificateLabels.Simple.map_nx`, `Seed.PlanarityCertificateLabels.Simple.sum_nx`. -/
def nx (G : Net (ℕ ⊕ E)) (d : Port (ℕ ⊕ E)) : Port (ℕ ⊕ E) := (vx G d).formPerm d

lemma vx_mem_and_mem_vx (h : d ∈ allPorts G) : vx G d ∈ G ∧ d ∈ vx G d := epsilon_spec (mem_allPorts.1 h)

/-- `v.zip (v.rotate 1)`, as used in `Seed.PlanarityCertificateLabels.Simple.forall_corners`, `Seed.PlanarityCertificateLabels.mem_of_corner`. -/
def corners {α : Type} (v : List α) : List (α × α) := v.zip (v.rotate 1)

lemma mem_of_corner {α : Type} {v : List α} {p : α × α} (h : p ∈ corners v) : p.1 ∈ v ∧ p.2 ∈ v := by
  simpa using List.of_mem_zip h

lemma turns_iff_list {φ : Port (ℕ ⊕ E) → ZMod 2} {a c : ZMod 2} :
    Turns φ a v c ↔ v.map φ ++ [c] = a :: v.map fun d => φ (mate d) := by
  induction v generalizing a with
  | nil => simp [Turns, eq_comm]
  | cons d v ih => simp [Turns, ih]

namespace Simple

variable (S : Simple b G)
include S

lemma root_mem : leg 0 ∈ allPorts G := S.leg_mem.2 ⟨rfl, S.pos⟩

lemma eq_leg (hd : d ∈ allPorts G) (he : ¬ Edged d) : ∃ l < b, d = leg l := by
  obtain ⟨l | e, s⟩ := d
  · obtain ⟨rfl, h⟩ := S.leg_mem.1 hd; exact ⟨l, h, rfl⟩
  · exact (he (edged_inr e s)).elim

lemma edged_of_mate (hd : d ∈ allPorts G) (hm : mate d ∈ allPorts G) : Edged d := by
  by_contra he
  obtain ⟨l, -, rfl⟩ := S.eq_leg hd he
  simp [S.leg_mem] at hm

lemma vertexOf_eq₂ (hv : v ∈ G) (hd : d ∈ v) : vx G d = v :=
  have h := vx_mem_and_mem_vx (mem_ports hv hd)
  vertex_unique (Multiset.nodup_iff_count_le_one.1 S.nodup d) hv h.1 hd h.2

lemma vertex_nodup (hv : v ∈ G) : v.Nodup := (Multiset.nodup_bind.1 S.nodup).1 v hv

lemma rotate_eq (hv : v ∈ G) : v.rotate 1 = v.map (nx G) := by
  refine List.ext_getElem (by simp) fun i h h' => ?_
  rw [List.getElem_map, nx, S.vertexOf_eq₂ hv (List.getElem_mem _), List.formPerm_apply_getElem _ (S.vertex_nodup hv),
    List.getElem_rotate]

lemma map_nx : (allPorts G).map (nx G) = allPorts G := by
  rw [allPorts, Multiset.map_bind]
  exact Multiset.bind_congr fun v hv => by simpa [← S.rotate_eq hv] using v.rotate_perm 1

lemma sum_nx (hv : v ∈ G) (φ : Port (ℕ ⊕ E) → ZMod 2) : (v.map fun d => φ d + φ (nx G d)).sum = 0 := by
  have := ((v.rotate_perm 1).map φ).sum_eq
  rw [S.rotate_eq hv, List.map_map] at this
  rw [List.sum_map_add, CharTwo.add_eq_zero]; exact this.symm

lemma forall_corners (hv : v ∈ G) {R : Port (ℕ ⊕ E) × Port (ℕ ⊕ E) → Prop} :
    (∀ p ∈ corners v, R p) ↔ ∀ d ∈ v, R (d, nx G d) := by
  rw [corners, S.rotate_eq hv, ← List.map_prod_left_eq_zip, List.forall_mem_map]

lemma turns_iff (hv : v ∈ G) {φ : Port (ℕ ⊕ E) → ZMod 2} :
    (∃ a, Turns φ a v a) ↔ ∀ d ∈ v, φ (nx G d) = φ (mate d) := by
  rw [← List.map_inj_left, ← Function.comp_def φ (nx G), ← List.map_map, ← S.rotate_eq hv]
  cases v with
  | nil => simp [Turns]
  | cons d v => simp [Turns, turns_iff_list (v := v)]

lemma around {p : Port (ℕ ⊕ E) → Prop} (hv : v ∈ G) (h : ∀ d ∈ v, p d → p (nx G d)) (hd : d ∈ v) (hd' : d' ∈ v)
    (hp : p d) : p d' := by
  obtain ⟨n, rfl⟩ := (S.vertex_nodup hv).isCycleOn_formPerm.exists_pow_eq' v.finite_toSet hd hd'
  clear hd'
  suffices (v.formPerm ^ n) d ∈ v ∧ p ((v.formPerm ^ n) d) from this.2
  induction n with
  | zero => exact ⟨hd, hp⟩
  | succ n ih =>
    have := h _ ih.1 ih.2
    rw [nx, S.vertexOf_eq₂ hv ih.1] at this
    rw [pow_succ']
    exact ⟨List.formPerm_apply_mem_of_mem ih.1, this⟩

end Simple

end GaussianFoundations.Seed.PlanarityCertificateLabels

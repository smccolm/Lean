-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Defs

open Finset

namespace GaussianFoundations.Seed.Division

variable {L E W : Type} {ports : ℕ → List (Port (L ⊕ E))} {G : Finset ℕ} {ls : List L} {γ : ℕ}

lemma mem_ports {f : ℕ → List (Port W)} {d : Port W} : d ∈ allPorts (G.val.map f) ↔ ∃ v ∈ G, d ∈ f v := by
  simp [mem_allPorts]

lemma mate_mem {N : Net W} (h : Paired N) {d : Port W} (hd : d ∈ allPorts N) : mate d ∈ allPorts N :=
  h ▸ Multiset.mem_map_of_mem _ hd

lemma edge_mem {N : Net (L ⊕ E)} (h : Paired (outerVertex ls ::ₘ N)) {e : E} {b : Bool} (hd : (.inr e, b) ∈ allPorts N) :
    (.inr e, !b) ∈ allPorts N := by
  simpa [outerVertex] using mate_mem h (d := (.inr e, b)) (by simp [hd])

lemma OnSurface.nodup_ports (h : OnSurface ports G ls γ) {v : ℕ} (hv : v ∈ G) : (ports v).Nodup :=
  (Multiset.nodup_bind.1 h.nodup).1 _ (Multiset.mem_map_of_mem _ hv)

lemma OnSurface.owner (h : OnSurface ports G ls γ) {u v : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d} (du : d ∈ ports u)
    (dv : d ∈ ports v) : u = v := by
  by_contra ne
  have := h.nodup
  rw [← Multiset.cons_erase (s := G.val) hv, Multiset.map_cons, allPorts_cons, Multiset.nodup_add] at this
  exact Multiset.disjoint_left.1 this.2.2 (Multiset.mem_coe.2 dv)
    ((mem_ports (G := G.erase v)).2 ⟨u, mem_erase.2 ⟨ne, hu⟩, du⟩)

lemma OnSurface.place (h : OnSurface ports G ls γ) {u v i j : ℕ} (hu : u ∈ G) (hv : v ∈ G) {d}
    (du : (ports u)[i]? = some d) (dv : (ports v)[j]? = some d) : u = v ∧ i = j := by
  obtain rfl := h.owner hu hv (List.mem_of_getElem? du) (List.mem_of_getElem? dv)
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 du
  obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.1 dv
  exact ⟨rfl, (h.nodup_ports hu).getElem_inj_iff.1 e.symm⟩

lemma OnSurface.lt (h : OnSurface ports G ls γ) {v j : ℕ} (hv : v ∈ G) {d} (dv : (ports v)[j]? = some d) : j < 3 :=
  (List.getElem?_eq_some_iff.1 dv).1.trans_le (h.deg v hv)

/-- Conditions for edge incidence wire with fields `mem`, `symm`, `edge`, `idle`. See `Seed.Division.IsEdgeNumberingWire.cases`. -/
structure IsEdgeNumberingWire (ports : ℕ → List (Port (L ⊕ E))) (G : Finset ℕ) (n : ℕ → ℕ → ℕ) : Prop where
  mem : ∀ v ∈ G, ∀ j < 3, n v j ∈ G
  symm : ∀ F : ℕ → ℕ → ℕ, ∑ v ∈ G, ∑ j ∈ range 3, F v (n v j) = ∑ v ∈ G, ∑ j ∈ range 3, F (n v j) v
  edge : ∀ v ∈ G, ∀ j e b, (ports v)[j]? = some (.inr e, b) → (.inr e, !b) ∈ ports (n v j)
  idle : ∀ v ∈ G, ∀ j, (∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → n v j = v

lemma OnSurface.exists_isEdgeNumberingWire (h : OnSurface ports G ls γ) : ∃ n, IsEdgeNumberingWire ports G n := by
  have (v) (hv : v ∈ G) (j : ℕ) : ∃ u ∈ G, ∃ i : ℕ,
      (∀ e b, (ports v)[j]? = some (.inr e, b) → (ports u)[i]? = some (.inr e, !b)) ∧
      ((∀ e b, (ports v)[j]? ≠ some (.inr e, b)) → u = v ∧ i = j) := by
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      obtain ⟨u, hu, m⟩ := mem_ports.1 (edge_mem h.paired (mem_ports.2 ⟨v, hv, List.mem_of_getElem? he⟩))
      obtain ⟨i, hi⟩ := List.getElem?_of_mem m
      exact ⟨u, hu, i, fun _ _ e => by cases he.symm.trans e; exact hi, fun no => (no _ _ he).elim⟩
    · exact ⟨v, hv, j, fun e b he => (ex e b he).elim, fun _ => ⟨rfl, rfl⟩⟩
  choose! n mem m edge idle using this
  have inv (x : ℕ × ℕ) (hx : x ∈ G ×ˢ range 3) : (n x.1 x.2, m x.1 x.2) ∈ G ×ˢ range 3 ∧
      (n (n x.1 x.2) (m x.1 x.2), m (n x.1 x.2) (m x.1 x.2)) = x := by
    obtain ⟨v, j⟩ := x
    simp only [mem_product, mem_range, Prod.mk.injEq] at hx ⊢
    have hn := mem v hx.1 j
    by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
    · obtain ⟨e, b, he⟩ := ex
      have e1 := edge v hx.1 j e b he
      exact ⟨⟨hn, h.lt hn e1⟩, h.place (mem _ hn _) hx.1 (edge _ hn _ _ _ e1) (by simpa using he)⟩
    · simp [idle v hx.1 j ex, hx]
  refine ⟨n, fun v hv j _ => mem v hv j, fun F => ?_, fun v hv j e b he => List.mem_of_getElem? (edge v hv j e b he),
    fun v hv j no => (idle v hv j no).1⟩
  rw [← sum_product', ← sum_product']
  exact sum_nbij' (fun x => (n x.1 x.2, m x.1 x.2)) (fun x => (n x.1 x.2, m x.1 x.2)) (fun x hx => (inv x hx).1)
    (fun x hx => (inv x hx).1) (fun x hx => (inv x hx).2) (fun x hx => (inv x hx).2)
    fun x hx => congrArg (fun y : ℕ × ℕ => F y.1 (n x.1 x.2)) (inv x hx).2.symm

lemma IsEdgeNumberingWire.cases {n} (h : IsEdgeNumberingWire ports G n) {v : ℕ} (hv : v ∈ G) (j : ℕ) :
    n v j = v ∨ ∃ e b, (ports v)[j]? = some (.inr e, b) ∧ (.inr e, !b) ∈ ports (n v j) := by
  by_cases! ex : ∃ e b, (ports v)[j]? = some (.inr e, b)
  · obtain ⟨e, b, he⟩ := ex; exact .inr ⟨e, b, he, h.edge v hv j e b he⟩
  · exact .inl (h.idle v hv j ex)

end GaussianFoundations.Seed.Division

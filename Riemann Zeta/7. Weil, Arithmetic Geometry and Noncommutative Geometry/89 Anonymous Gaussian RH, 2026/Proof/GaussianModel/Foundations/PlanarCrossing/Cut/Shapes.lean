-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Cut.UncountedShapes
import GaussianModel.Foundations.PlanarCrossing.Cut.Tilings

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {Λ T : Type} {b M g Q m : ℕ}

/-- Construction for shapes used in `Seed.Cut.word_eq_iff`, `Seed.Cut.word_both`. -/
def word (y : ℕ ⊕ Λ → ℕ) (w : ℕ ⊕ Λ) : (ℕ × ℕ) ⊕ ℕ := w.map (·, y w) fun _ => y w

/-- `w.map (·, y w) (·, y w)`, as used in `Seed.Cut.tag_inj`, `Seed.Cut.expand_ports`. -/
def tag (y : ℕ ⊕ Λ → ℕ) (w : ℕ ⊕ Λ) : (ℕ × ℕ) ⊕ Λ × ℕ := w.map (·, y w) (·, y w)

lemma word_eq_iff {y y' : ℕ ⊕ Λ → ℕ} {w} : word y w = word y' w ↔ y' w = y w := by
  cases w <;> simp [word, eq_comm]

lemma tag_inj {y y' : ℕ ⊕ Λ → ℕ} {w w'} (h : tag y w = tag y' w') : w = w' ∧ y w = y' w' := by
  cases w <;> cases w' <;> simp [tag] at h ⊢ <;> assumption

/-- `d.2.1.map Fin.val`, as used in `Seed.Cut.expand_ext`, `Seed.Cut.expand_ports`. -/
def idx {S : Box ℕ} (d : (S.expand m).Tile) : List ℕ := d.2.1.map Fin.val

lemma expand_ext {S : Box ℕ} {d d' : (S.expand m).Tile} (h : d.1 = d'.1) (h' : idx d = idx d') : d = d' := by
  obtain ⟨s, v⟩ := d
  obtain ⟨s', v'⟩ := d'
  obtain rfl : s = s' := h
  obtain rfl : v = v' := Subtype.ext (List.map_injective_iff.2 Fin.val_injective h')
  rfl

lemma expand_exists {S : Box ℕ} (s : S.Tile) {ys} (h : Below m (S.ports s).length ys) :
    ∃ d : (S.expand m).Tile, d.1 = s ∧ idx d = ys :=
  ⟨⟨s, ys.pmap Fin.mk h.2, by simpa using h.1⟩, rfl, by simp [idx, List.map_pmap]⟩

lemma expand_ports {S : Box ℕ} {d : (S.expand m).Tile} {y : ℕ ⊕ S.Edge → ℕ}
    (h : idx d = (S.ports d.1).map fun d => y d.1) : (S.expand m).ports d = relabel (tag y) (S.ports d.1) := by
  change List.zipWith addIndex _ (idx d) = _
  rw [h, List.zipWith_map_right, List.zipWith_self]
  rfl

lemma expand_diagram {S : Box ℕ} {x D} (h : D ∈ (S.expand m).diagrams (legWords b x)) :
    Paired (outerVertex (List.range b) ::ₘ D.map fun d => S.ports d.1) := by
  have e (d : (S.expand m).Tile) :
      relabel (Sum.map Prod.fst Prod.fst) (List.zipWith addIndex (S.ports d.1) (idx d)) = S.ports d.1 := by
    refine List.ext_getElem (by simp [relabel, idx]) fun i h1 h2 => ?_
    simp only [relabel, List.getElem_map, List.getElem_zipWith]
    obtain ⟨l | e, s⟩ := (S.ports d.1)[i] <;> rfl
  convert paired_rim_map_relabel (E := S.Edge × ℕ) Prod.fst Prod.fst h using 2
  · simp [legWords, Function.comp_def]
  · exact (Multiset.map_congr rfl fun d _ => (e d).symm).trans (Multiset.map_map ..).symm

namespace PlaneGluingFamily

variable (A : PlaneGluingFamily b M g Q) (Z : Finset Counter)

lemma mem_bd {p d} : d ∈ A.bd p ↔ d ∈ allPorts p ∧ mate d ∉ allPorts p := by
  rw [← Multiset.mem_coe, A.bd_eq, loose]; simp only [Multiset.mem_filter]

lemma no_leg {p} (h : p ∈ A.Ps) (l) : (.inl l, false) ∉ allPorts p := fun hl => by
  obtain ⟨v, hv, hl⟩ := mem_allPorts.1 hl
  exact (A.vertex p h v hv).2.2 l hl

lemma piece_nodup {p} (h : p ∈ A.Ps) : p.Nodup := nodup_of_ports (A.nodup p h) fun v hv => (A.vertex p h v hv).1

/-- Construction for shapes used in `Seed.Cut.PlaneGluingFamily.mem_shapes`, `Seed.Cut.PlaneGluingFamily.card_shapes`. -/
def shapes : Finset (Multiset (List (Port (ℕ ⊕ A.Λ)) × Counter)) :=
  A.Ps.attach.biUnion fun p => (card_lifts (A.piece_nodup p.2) fun _ => Z.finite_toSet).1.toFinset

variable {A Z} in
lemma mem_shapes {s} : s ∈ A.shapes Z ↔ s.map Prod.fst ∈ A.Ps ∧ ∀ a ∈ s, a.2 ∈ Z := by
  simp only [shapes, Finset.mem_biUnion, Set.Finite.mem_toFinset]
  exact ⟨fun ⟨p, _, h, h'⟩ => ⟨h ▸ p.2, h'⟩, fun h => ⟨⟨_, h.1⟩, Finset.mem_attach .., rfl, h.2⟩⟩

lemma card_shapes : (A.shapes Z).card ≤ (M + b + 1) ^ Q * (Z.card + 1) ^ Q := by
  refine (Finset.card_biUnion_le_card_mul _ _ _ fun p _ => ?_).trans (Nat.mul_le_mul_right _ (by simpa using A.card))
  rw [← Set.ncard_eq_toFinset_card _ _, (card_lifts (A.piece_nodup p.2) fun _ => Z.finite_toSet).2]
  simp only [Set.ncard_coe_finset, Multiset.map_const', Multiset.prod_replicate]
  exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (A.size _ p.2).2.1)

/-- Construction for shapes used in `Seed.Cut.PlaneGluingFamily.total_eq`, `Seed.Cut.PlaneGluingFamily.Over.tile`. -/
abbrev box : Box ℕ where
  Edge := A.Λ
  Tile := A.shapes Z
  ports s := A.bd (s.1.map Prod.fst)
  legs s l h := A.no_leg (mem_shapes.1 s.2).1 l (A.mem_bd.1 h).1

variable (ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))) (count : T → Counter)

/-- Construction for shapes used in `Seed.Cut.PlaneGluingFamily.fills_finite`, `Seed.Cut.PlaneGluingFamily.isPatch_fills`. -/
def fills (s : Multiset (List (Port (ℕ ⊕ A.Λ)) × Counter)) (ys : List ℕ) :
    Set (Multiset ((List (Port (ℕ ⊕ A.Λ)) × Counter) × T)) :=
  {q | q.map Prod.fst = s ∧ ∃ y : ℕ ⊕ A.Λ → ℕ, ys = (A.bd (s.map Prod.fst)).map (fun d => y d.1) ∧
    ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1}

variable {Z} [Fintype T]

lemma fills_finite (s : A.shapes Z) (ys) : (A.fills ports count s ys).Finite :=
  (card_lifts (A.piece_nodup (mem_shapes.1 s.2).1).of_map fun _ => Set.finite_univ).1.subset
    fun _ h => ⟨h.1, fun _ _ => trivial⟩

lemma isPatch_fills (hm : Fintype.card T ≤ m) (s : A.shapes Z) :
    IsPatch m (4 * Q) (A.bd (s.1.map Prod.fst)).length fun ys => (A.fills ports count s ys).ncard := by
  obtain ⟨s, hs⟩ := s
  have hp := (mem_shapes.1 hs).1
  obtain ⟨n, e, he, es⟩ := exists_enum (A.piece_nodup hp).of_map
  have ep : s.map Prod.fst = Finset.univ.val.map fun i => (e i).1 := by rw [es, Multiset.map_map]; rfl
  have := isPatch_count (Q := 4 * Q) (fun i => (e i).1) (B := A.bd (s.map Prod.fst)) (by rw [A.bd_eq, ep])
    (ep ▸ A.nodup _ hp) (fun i => (A.vertex _ hp _ (by simp [ep])).2.1)
    (fun i t y => count t = (e i).2 ∧ ports t = relabel (word y) (e i).1)
    (fun i t y y' h => by simp only [h.1, h.2, true_and, relabel_eq_iff, word_eq_iff]) hm
    (by simpa [ep] using (A.size _ hp).2.1)
  convert this using 2 with ys
  obtain ⟨E⟩ := graph_equiv he fun q => ∃ y : ℕ ⊕ A.Λ → ℕ, ys = (A.bd (s.map Prod.fst)).map (fun d => y d.1) ∧
    ∀ c ∈ q, count c.2 = c.1.2 ∧ ports c.2 = relabel (word y) c.1.1
  have := Nat.card_congr E.symm
  simp only [Multiset.forall_mem_map_iff, Finset.mem_univ_val, forall_const, ← es] at this
  exact this

end PlaneGluingFamily

end GaussianFoundations.Seed.Cut

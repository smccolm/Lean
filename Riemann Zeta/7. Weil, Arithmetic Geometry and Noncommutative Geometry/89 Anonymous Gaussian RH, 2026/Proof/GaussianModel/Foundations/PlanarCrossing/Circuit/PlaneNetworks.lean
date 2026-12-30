-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements
import GaussianModel.Foundations.PlanarCrossing.Compression.FrameSums

open Classical

namespace GaussianFoundations.Seed.Circ

variable {L E : Type} {b : ℕ}

/-- Construction for plane networks used in `Seed.Circ.paired_legOnlyVertex`, `Seed.Circ.isDisc_legOnlyVertex`. -/
def legOnlyVertex (ls : List L) : List (Port (L ⊕ E)) := ls.map fun l => (.inl l, true)

lemma paired_legOnlyVertex {ls ls' : List L} {n : ℕ} :
    Paired (outerVertex (E := E) ls' ::ₘ .replicate n (legOnlyVertex ls)) ↔ (ls' : Multiset L) = n • (ls : Multiset L) := by
  have e : allPorts (.replicate n (legOnlyVertex (E := E) ls)) = (n • (ls : Multiset L)).map fun l => (.inl l, true) := by
    induction n with
    | zero => simp
    | succ n ih => rw [Multiset.replicate_succ, allPorts_cons, ih, succ_nsmul', Multiset.map_add]; rfl
  have e' : (outerVertex (E := E) ls' : Multiset (Port (L ⊕ E))) = (ls' : Multiset L).map fun l => (.inl l, false) := by simp [outerVertex]
  rw [Paired, allPorts_cons, e, e']
  generalize n • (ls : Multiset L) = A
  generalize (ls' : Multiset L) = B
  refine ⟨fun h => ?_, by rintro rfl; simp [add_comm, Function.comp_def]⟩
  have := congrArg (Multiset.filter fun d => d.2 = true) h
  refine Multiset.map_injective (f := fun l => ((.inl l, true) : Port (L ⊕ E))) (fun _ _ h => by simpa using h) ?_
  simpa [Multiset.filter_map, Function.comp_def] using this

lemma eq_one_of_paired {ls : List L} {n : ℕ} (h : Paired (outerVertex (E := E) ls ::ₘ .replicate n (legOnlyVertex ls))) (hl : ls ≠ []) :
    n = 1 := by
  simpa [hl] using congrArg Multiset.card (paired_legOnlyVertex.1 h)

lemma turns_append {W : Type} {φ : Port W → ZMod 2} {u v : List (Port W)} {a b c} (h : Turns φ a u b)
    (h' : Turns φ b v c) : Turns φ a (u ++ v) c := by
  induction u generalizing a with
  | nil => cases h; exact h'
  | cons d u ih => exact ⟨h.1, ih h.2⟩

/-- Construction for plane networks used in `Seed.Circ.single_map`, `Seed.Circ.single_good`. -/
def single (b : ℕ) : Box ℕ where
  Edge := Empty
  Tile := Unit
  ports _ := legOnlyVertex (List.range b)
  legs := by simp [legOnlyVertex]

lemma single_map (R : Multiset (single b).Tile) : R.map (single b).ports = .replicate R.card (legOnlyVertex (List.range b)) :=
  Multiset.map_const' ..

lemma isDisc_legOnlyVertex (hb : 1 ≤ b) : IsDisc (E := E) (List.range b) (.replicate 1 (legOnlyVertex (List.range b))) := by
  refine ⟨paired_legOnlyVertex.2 (by simp), ?_, by simp [mem_allPorts, legOnlyVertex], ⟨by simp [legOnlyVertex]; omega, fun c h => ?_⟩, ?_⟩
  · simpa [allPorts, legOnlyVertex] using List.nodup_range.map (f := fun l : ℕ => ((.inl l, true) : Port (ℕ ⊕ E)))
      fun _ _ h => by simpa using h
  · simpa only [mem_allPorts, Multiset.replicate_one, Multiset.mem_singleton, exists_eq_left, forall_eq] using h
  intro f hf
  let S (k : ℕ) := ∑ j ∈ Finset.range k, f (.inl j)
  let φ (d : Port (ℕ ⊕ E)) := d.1.elim (fun k => if d.2 then S k else S (k + 1)) 0
  have h0 : S b = 0 := by rw [← hf.even (legOnlyVertex (List.range b)) (by simp), legOnlyVertex, List.map_map]; rfl
  have key (k) : Turns φ 0 (legOnlyVertex (List.range k)) (S k) ∧ Turns φ (S k) (outerVertex (List.range k)) 0 := by
    induction k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      simp only [List.range_succ, legOnlyVertex, outerVertex, List.map_append, List.reverse_append]
      exact ⟨turns_append ih.1 ⟨rfl, rfl⟩, rfl, ih.2⟩
  refine ⟨φ, fun d hd => ?_, fun v hv => ⟨0, ?_⟩⟩
  · obtain ⟨k, -, rfl⟩ | ⟨k, -, rfl⟩ : (∃ k < b, (Sum.inl k, false) = d) ∨ ∃ k < b, (Sum.inl k, true) = d := by
      simpa [mem_allPorts, legOnlyVertex, outerVertex] using hd
    all_goals simp [φ, S, Finset.sum_range_succ]; grind
  · have := h0 ▸ key b
    rcases (by simpa using hv : v = _ ∨ v = _) with rfl | rfl <;> tauto

lemma single_good (hb : 1 ≤ b) : (single b).Good (List.range b) 1 := fun R hR => by
  have := eq_one_of_paired (single_map R ▸ show Paired _ from hR) (by simp; omega)
  rw [single_map, this]; exact ⟨le_rfl, isDisc_legOnlyVertex hb⟩

lemma single_tight : (single b).Tight id b := fun ls R hR h => by
  have e := paired_legOnlyVertex.1 (single_map R ▸ show Paired _ from hR)
  rw [List.map_id] at h ⊢
  have := congrArg (Multiset.count 0) e
  rw [Multiset.count_nsmul, Multiset.coe_count, h] at this
  rw [Nat.eq_one_of_mul_eq_one_right this.symm] at e
  simpa using e

lemma single_contraction {A : Type} [CommSemiring A] (hb : 1 ≤ b) (F : (single b).Tile → List ℕ → A) (x : ℕ → Bool) :
    (single b).contraction 2 F b x = F () ((List.range b).map fun k => (x k).toNat) := by
  have len (s) : ((single b).ports s).length = b := (List.length_map _).trans List.length_range
  let t₀ : ((single b).expand 2).Tile :=
    ⟨(), (List.range b).map fun k => ⟨(x k).toNat, Bool.toNat_lt _⟩, (List.length_map _).trans (List.length_range.trans (len _).symm)⟩
  have hp (t : ((single b).expand 2).Tile) : ((single b).expand 2).ports t =
      legOnlyVertex (E := Empty × ℕ) ((List.range b).zip (t.2.1.map Fin.val)) := by
    change List.zipWith addIndex (legOnlyVertex (E := Empty) (List.range b)) _ = _
    rw [legOnlyVertex, legOnlyVertex, List.zipWith_map_left, List.zip, List.map_zipWith]; rfl
  have h0 : ((single b).expand 2).ports t₀ = legOnlyVertex (legWords b x) :=
    (hp t₀).trans (congrArg legOnlyVertex (List.ext_getElem (by simp [t₀, legWords]) (by simp [t₀, legWords])))
  have : ((single b).expand 2).diagrams (legWords b x) = {.replicate 1 t₀} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨?_, fun R (hR : Paired _) => ?_⟩
    · change Paired _
      rw [Multiset.map_replicate, h0, paired_legOnlyVertex, one_smul]
    have e : R = .replicate R.card t₀ := Multiset.eq_replicate_card.2 fun t ht => by
      have key (l) (hl : l ∈ (List.range b).zip (t.2.1.map Fin.val)) : l ∈ legWords b x := by
        have : (.inl l, false) ∈ allPorts (outerVertex (legWords b x) ::ₘ R.map ((single b).expand 2).ports) := by
          rw [← hR]
          exact Multiset.mem_map.2 ⟨(.inl l, true), mem_allPorts.2 ⟨_, Multiset.mem_cons_of_mem
            (Multiset.mem_map_of_mem _ ht), hp t ▸ List.mem_map_of_mem hl⟩, rfl⟩
        simpa [mem_allPorts, outerVertex, Box.legs] using this
      obtain ⟨⟨⟩, v, hv⟩ := t
      have hv' := hv.trans (len _)
      refine congrArg (Sigma.mk _) (Subtype.ext (List.ext_getElem (by simpa using hv') fun k h1 _ => Fin.ext ?_))
      have hk : k < b := hv' ▸ h1
      have := key (k, (v[k]'h1).1) (List.mem_iff_getElem.2 ⟨k, by simp [hv', hk], by simp⟩)
      simpa [legWords, hk, eq_comm] using this
    generalize R.card = n at e
    rw [e, Multiset.map_replicate, h0] at hR
    rw [e, eq_one_of_paired hR (by simp [legWords]; omega)]
  rw [Box.contraction, Box.total, this, finsum_mem_singleton, Multiset.replicate_one, Multiset.map_singleton,
    Multiset.prod_singleton]
  exact congrArg (F ()) (List.map_map ..)

lemma weight_sum {ι : Type} (s : Finset ι) {c : ι → Counter} (h : ∀ i, 0 ≤ c i) :
    weight (∑ i ∈ s, c i) = ∏ i ∈ s, weight (c i) := by
  induction s using Finset.cons_induction with
  | empty => simp [weight]
  | cons a s ha ih =>
    have := Finset.sum_nonneg (s := s) fun i _ => h i
    rw [Finset.sum_cons, Finset.prod_cons, ← ih, weight, weight, weight, ite_eq_left (h a), ite_eq_left this,
      ite_eq_left (add_nonneg (h a) this), Pi.add_apply, Pi.add_apply, neg_add, zpow_add₀ (by simp), zpow_add₀ (by simp)]
    ring

lemma kit_of_planes (hD : DrawClaim) {Tag : Type} [Fintype Tag] (cnt : Tag → Counter) {N : Tag → List ℕ → ℕ}
    {h w r n m k : ℕ} (hb : 1 ≤ numLegs h w) (hm : 2 ≤ m) (hN : ∀ τ, Plane m k (numLegs h w) (N τ)) (hk : k ≤ 2 ^ r)
    (hn : Fintype.card Tag * k * m ^ 3 ≤ 2 ^ n) (h0 : ∀ τ, 0 ≤ cnt τ) (h1 : ∀ τ j, cnt τ j ≤ 2 ^ r)
    (h2 : ∀ τ j, r ≤ j → cnt τ j = 0) : ∃ P : CountedTileSet, P.Fits (numLegs h w) r n ∧ ∀ x, P.value h w x =
      ∑ y : Setting h w, ∏ i, ∑ τ,
        N τ ((List.range (numLegs h w)).map fun k => (nodeBits x y i k).toNat) * weight (cnt τ) := by
  have len (s) : ((single (numLegs h w)).ports s).length = numLegs h w := (List.length_map _).trans List.length_range
  obtain ⟨P, c, hg, ht, hc, hd, -, hv⟩ := hD (single (numLegs h w)) _ 1 2 m k Tag (fun _ => ()) cnt (fun _ => k) N hb le_rfl
    hm (single_good hb) single_tight fun τ => ⟨le_rfl, (len _).symm ▸ hN τ⟩
  refine ⟨⟨P, c, 0⟩, ⟨fun x R hR => ⟨(hg x R hR).1.trans (by simpa), (hg x R hR).2⟩, ht, fun t => (hd t).1, hc.trans hn,
    fun t j => ?_, by simp, fun t j hj => ?_, by simp⟩, fun x => ?_⟩
  · rcases (hd t).2 with e | ⟨τ, e⟩
    · simp [e]
    · simpa only [e, abs_of_nonneg (h0 τ j)] using h1 τ j
  · rcases (hd t).2 with e | ⟨τ, e⟩ <;> simp [e, h2 _ j hj]
  rw [Round.value_eq (P := ⟨P, c, 0⟩) hg, Round.frameSum, map_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hv (x) : P.total (legWords (numLegs h w) x) (fun t => mono (c t)) =
      ∑ τ, N τ ((List.range (numLegs h w)).map fun k => (x k).toNat) • mono (cnt τ) :=
    (hv x).trans ((single_contraction hb _ x).trans (Finset.sum_congr rfl fun _ _ => ite_eq_left rfl))
  simp only [hv, Fintype.prod_sum, map_sum, Finset.prod_smul, Round.prod_mono, map_nsmul,
    Round.eval_mono, smul_zero, zero_add, weight_sum _ fun _ => h0 _]
  simp [Finset.prod_mul_distrib]

end GaussianFoundations.Seed.Circ

import GaussianModel.Foundations.PlanarCrossing.Cut.Count

open Classical

noncomputable section

namespace GaussianFoundations.Seed.Cut

variable {T : Type} [Fintype T] {b M g Q m : ℕ}

lemma prod_mono {α : Type} (s : Multiset α) (c : α → Counter) : (s.map fun a => mono (c a)).prod = mono (s.map c).sum := by
  induction s using Multiset.induction with
  | empty => rfl
  | cons a s ih => rw [Multiset.map_cons, Multiset.prod_cons, ih]; simp [mono]

theorem PlaneGluingFamily.total_eq (A : PlaneGluingFamily b M g Q) {Z : Finset Counter} {ports : T → List (Port ((ℕ × ℕ) ⊕ ℕ))}
    {count : T → Counter} {x} (h2 : 2 ≤ m) (hm : ∀ t e s, (.inr e, s) ∈ ports t → e < m) (hZ : ∀ t, count t ∈ Z)
    (h3 : ∀ t, (ports t).length ≤ 3) (good : ∀ R : Multiset T, Paired (outerVertex (legWords b x) ::ₘ R.map ports) →
      R.card ≤ M ∧ IsDisc (legWords b x) (R.map ports)) :
    ∑ᶠ R ∈ {R : Multiset T | Paired (outerVertex (legWords b x) ::ₘ R.map ports)}, (R.map fun t => mono (count t)).prod =
      (A.box Z).contraction m (fun s ys => (A.fills ports count s.1 ys).ncard • mono (s.1.map Prod.snd).sum) b x := by
  let F (d : ((A.box Z).expand m).Tile) := A.fills ports count d.1.1 (idx d)
  have fin (d) : (F d).Finite := A.fills_finite ports count _ _
  have nd : ∀ D ∈ ((A.box Z).expand m).diagrams (legWords b x), D.Nodup := fun D hD => by
    have disc := (A.sound (D.map fun d => d.1.1.map Prod.fst)
      (Multiset.forall_mem_map_iff.2 fun d _ => (mem_shapes.1 d.1.2).1)
      (by rw [Multiset.map_map]; exact expand_diagram hD)).2.1
    exact (nodup_of_ports disc.nodup disc.linked.ne).of_map.of_map
  have e : {K : Multiset (A.Filled Z m T) | ∃ u, Over ports count (both x u) K} =
      ⋃ D ∈ ((A.box Z).expand m).diagrams (legWords b x), lifts D F := by
    ext K
    rw [Set.mem_iUnion₂]
    refine ⟨fun ⟨u, h⟩ => ⟨_, h.diagram, rfl, fun a ha => ⟨(h.loc a ha).1, _, (h.loc a ha).2, (h.loc a ha).3⟩⟩, ?_⟩
    rintro ⟨D, hD, rfl, hK⟩
    exact exists_over hD hK
  rw [← finsum_mem_eq_of_bijOn _ (bijOn_tiles (A := A) h2 hm hZ h3 good) fun _ _ => rfl, e,
    finsum_mem_biUnion (fun D _ D' _ ne => Set.disjoint_left.2 fun K h h' => ne (h.1.symm.trans h'.1))
      ((Set.finite_range Finset.val).subset fun D hD => ⟨⟨D, nd D hD⟩, rfl⟩) fun D hD => (card_lifts (nd D hD) fin).1]
  refine finsum_mem_congr rfl fun D hD => ?_
  obtain ⟨f, c⟩ := card_lifts (nd D hD) fin
  have : ∀ K ∈ lifts D F, ((tiles K).map fun t => mono (count t)).prod =
      (D.map fun d => mono (d.1.1.map Prod.snd).sum).prod := by
    rintro K ⟨rfl, hK⟩
    rw [tiles, Multiset.map_map, Multiset.map_bind, Multiset.prod_bind, Multiset.map_map]
    refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
    obtain ⟨h1, y, -, h2⟩ := hK a ha
    simp only [Function.comp_apply, prod_mono, ← h1, Multiset.map_map]
    rw [Multiset.map_congr rfl fun c hc => (h2 c hc).1]
  rw [finsum_mem_congr rfl this, finsum_mem_eq_finite_toFinset_sum _ f, Finset.sum_const,
    ← Set.ncard_eq_toFinset_card _ f, c]
  simp only [nsmul_eq_mul, Multiset.prod_map_mul, Nat.cast_multiset_prod, Multiset.map_map]
  rfl

lemma exists_code (P : Box (ℕ × ℕ)) (h3 : ∀ t, (P.ports t).length ≤ 3) : ∃ code : P.Edge → ℕ,
    (∀ e, code e ≤ 3 * Fintype.card P.Tile) ∧ ∀ ls (R : Multiset P.Tile),
      (Paired (outerVertex ls ::ₘ R.map fun t => rename code (P.ports t)) ↔ R ∈ P.diagrams ls) ∧
      (IsDisc ls (R.map P.ports) → IsDisc ls (R.map fun t => rename code (P.ports t))) := by
  let l := (Finset.univ.biUnion fun t => ((P.ports t).map Prod.fst).toFinset).toList
  have len : l.length ≤ 3 * Fintype.card P.Tile := by
    rw [Finset.length_toList, mul_comm]
    exact Finset.card_biUnion_le_card_mul _ _ _ fun t _ => (List.toFinset_card_le _).trans (by simpa using h3 t)
  have (e : P.Edge) : ∃ i ≤ l.length, .inr e ∈ l → l.getD i (.inl 0) = .inr e := by
    by_cases h : .inr e ∈ l
    · obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.1 h
      exact ⟨i, hi.le, fun _ => by simp [hi, h]⟩
    · exact ⟨0, Nat.zero_le _, fun h' => (h h').elim⟩
  choose code hc hl using this
  let σ : (ℕ × ℕ) ⊕ ℕ → (ℕ × ℕ) ⊕ P.Edge := Sum.elim .inl fun i => l.getD i (.inl 0)
  have hσ (t) : ∀ d ∈ P.ports t, σ (Sum.map id code d.1) = d.1 := by
    rintro ⟨k | e, s⟩ hd
    · rfl
    exact hl e (Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _,
      List.mem_toFinset.2 (List.mem_map.2 ⟨_, hd, rfl⟩)⟩))
  refine ⟨code, fun e => (hc e).trans len, fun ls R => ?_⟩
  have e : R.map (fun t => rename code (P.ports t)) = (R.map P.ports).map (rename code) := by simp
  refine ⟨⟨fun h => ?_, fun h => e ▸ paired_rename code h⟩, fun h => ?_⟩
  · have := paired_relabel σ h
    simp only [Multiset.map_cons, Multiset.map_map, Function.comp_apply, rename_eq, relabel_relabel,
      fun t => relabel_eq_self (f := fun w => σ (Sum.map id code w)) (hσ t)] at this
    rwa [show relabel σ (outerVertex ls) = outerVertex ls by simp [relabel, outerVertex, σ]] at this
  rw [e]
  refine disc_relabel h _ σ (fun d hd => ?_) (by simp [relabel_rim_eq_rim_map]) fun k hk => ?_
  · obtain ⟨v, hv, hd⟩ := mem_allPorts.1 hd
    obtain ⟨t, -, rfl⟩ := Multiset.mem_map.1 hv
    exact hσ t d hd
  rw [allPorts_relabel] at hk
  obtain ⟨⟨k | e, s⟩, hd, ⟨⟩⟩ := Multiset.mem_map.1 hk
  exact h.legs _ hd

theorem cutClaim (names : LabelledPlaneGraphStatement) (division : DivisionClaim) (contract : ContractClaim) : CutClaim := by
  intro g
  obtain ⟨Q, hQ⟩ := exists_planeGluingFamily names division contract g
  refine ⟨4 * Q, fun P b M m Z hb good h3 hZ hm => ?_⟩
  obtain ⟨A⟩ := hQ b M hb
  obtain ⟨code, hc, hR⟩ := exists_code P.toBox h3
  have mem (G : Multiset (A.shapes Z)) : ∀ p ∈ G.map fun s => s.1.map Prod.fst, p ∈ A.Ps :=
    Multiset.forall_mem_map_iff.2 fun s _ => (PlaneGluingFamily.mem_shapes.1 s.2).1
  have sound {G} (hG : G ∈ (A.box Z).diagrams (List.range b)) := A.sound _ (mem G) (by rw [Multiset.map_map]; exact hG)
  simp only [Multiset.map_map, Multiset.card_join, Function.comp_apply, Multiset.card_map] at sound
  refine ⟨A.box Z, fun s => s.1.map Prod.snd,
    fun s ys => (A.fills (fun t => rename code (P.ports t)) P.count s.1 ys).ncard,
    fun G hG => ⟨(sound hG).1.trans (Nat.mul_le_mul_right _ (by omega)), (sound hG).2.1⟩, fun ls G hG => ?_, ?_,
    fun s => ?_, fun G hG => by simpa only [Multiset.card_map] using (sound hG).2.2.2, fun x => ?_⟩
  · rw [List.map_id]
    exact A.tight ls _ (mem G) (by rw [Multiset.map_map]; exact hG)
  · calc _ = (A.shapes Z).card := Fintype.card_coe _
      _ ≤ (M + b + Z.card + 1) ^ Q * (M + b + Z.card + 1) ^ Q := (A.card_shapes Z).trans
        (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _))
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨hp, hs⟩ := PlaneGluingFamily.mem_shapes.1 s.2
    obtain ⟨h1, h2, h3⟩ := A.size _ hp
    rw [Multiset.card_map] at h2
    exact ⟨by simpa using h1, by rw [Multiset.card_map]; omega, Multiset.forall_mem_map_iff.2 hs,
      List.length_pos_iff.2 h3, A.isPatch_fills _ _ (by omega) s⟩
  refine Eq.trans (finsum_mem_congr (Set.ext fun R => (hR _ R).1.symm) fun _ _ => rfl)
    (A.total_eq (by omega) (fun t e s h => ?_) hZ (by simpa [rename] using h3) fun R h =>
      (good x R ((hR _ R).1.1 h)).imp_right (hR _ R).2)
  obtain ⟨⟨k | e, s⟩, -, ⟨⟩⟩ := List.mem_map.1 h
  have := hc e
  omega

end GaussianFoundations.Seed.Cut

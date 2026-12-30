import GaussianModel.Foundations.PlanarCrossing.Surface.Fillings

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Surface

variable {W W' L E : Type}

lemma turns_map {φ : Port W → ZMod 2} {ψ : Port W' → ZMod 2} (g : Port W → Port W') (c : ZMod 2) {v a b}
    (H : ∀ d ∈ v, ψ (g d) = φ d + c ∧ ψ (mate (g d)) = φ (mate d) + c) (hv : Turns φ a v b) :
    Turns ψ (a + c) (v.map g) (b + c) := by
  induction v generalizing a with
  | nil => exact congrArg (· + c) hv
  | cons d v ih =>
    rw [List.forall_mem_cons] at H
    exact ⟨by rw [H.1.1, hv.1], H.1.2 ▸ ih H.2 hv.2⟩

lemma sum_paired {G : Net W} (hG : Paired G) (f : W → ZMod 2) : ((allPorts G).map fun d => f d.1).sum = 0 := by
  let g : Port W → ZMod 2 := fun d => if d.2 then f d.1 else 0
  have : (fun d : Port W => f d.1) = fun d => g d + (g ∘ mate) d := by
    ext ⟨e, s⟩; cases s <;> simp [g]
  rw [this, Multiset.sum_map_add, ← Multiset.map_map, hG, CharTwo.add_self_eq_zero]

lemma exists_colours {b : ℕ} {leg : ℕ → L} {G : Net (L ⊕ E)} (hG : IsDisc ((List.range b).map leg) G)
    (f : L ⊕ E → ZMod 2) (hf : ∀ v ∈ G, (v.map fun d => f d.1).sum = 0) :
    ∃ φ : Port (L ⊕ E) → ZMod 2, (∀ d ∈ allPorts G, f d.1 = φ d + φ (mate d)) ∧ (∀ v ∈ G, ∃ a, Turns φ a v a) ∧
      ∀ k < b, φ (.inl (leg k), true) = ∑ j ∈ range k, f (.inl (leg j)) ∧
        φ (.inl (leg k), false) = ∑ j ∈ range (k + 1), f (.inl (leg j)) := by
  set G' := outerVertex ((List.range b).map leg) ::ₘ G with hG'
  have hm {d} (hd : d ∈ allPorts G') (s) : (d.1, s) ∈ allPorts G' := by
    have : mate d ∈ allPorts G' := hG.paired ▸ Multiset.mem_map_of_mem _ hd
    obtain ⟨e, s'⟩ := d
    cases s <;> cases s' <;> assumption
  let f' (e) := if (e, true) ∈ allPorts G' then f e else 0
  have hf' {d} (hd : d ∈ allPorts G') : f' d.1 = f d.1 := ite_eq_left (hm hd _)
  obtain ⟨φ, h1, h2⟩ := hG.plane f' ⟨fun v hv => by
    rw [List.map_congr_left fun d hd => hf' (mem_allPorts.2 ⟨v, hv, hd⟩)]
    rcases Multiset.mem_cons.1 hv with rfl | hv
    · have := sum_paired hG.paired f
      rw [allPorts_cons, Multiset.map_add, Multiset.sum_add, allPorts, Multiset.map_bind, Multiset.sum_bind] at this
      simp only [Multiset.map_coe, Multiset.sum_coe] at this
      rwa [Multiset.sum_eq_zero (s := G.map _) (Multiset.forall_mem_map_iff.2 hf), add_zero] at this
    · exact hf v hv, fun d hd => ite_eq_right fun e => hd (hm (d := (d.1, true)) e d.2)⟩
  replace h1 (d hd) := (hf' hd).symm.trans (h1 d hd)
  have hleg (k) (hk : k < b) : φ (.inl (leg k), false) = φ (.inl (leg k), true) + f (.inl (leg k)) := by
    have := h1 (.inl (leg k), false) (by rw [hG']; simp [outerVertex]; exact .inl ⟨k, hk, rfl⟩)
    simp only [mate_mk, Bool.not_false] at this
    grind
  obtain ⟨c, hc⟩ := h2 _ (Multiset.mem_cons_self _ _)
  have key (n) (hn : n ≤ b) (a) (ha : Turns φ a (outerVertex ((List.range n).map leg)) c) :
      a + c = ∑ j ∈ range n, f (.inl (leg j)) ∧
        ∀ k < n, φ (.inl (leg k), true) + c = ∑ j ∈ range k, f (.inl (leg j)) := by
    induction n generalizing a with
    | zero => obtain rfl : a = c := ha; simp [CharTwo.add_self_eq_zero]
    | succ n ih =>
      rw [show outerVertex ((List.range (n + 1)).map leg) = (.inl (leg n), false) :: outerVertex (E := E) ((List.range n).map leg) by
        simp [outerVertex, List.range_succ]] at ha
      obtain ⟨e, ih⟩ := ih (by omega) _ ha.2
      refine ⟨?_, Nat.forall_lt_succ_right.2 ⟨ih, e⟩⟩
      rw [← ha.1, hleg n hn, sum_range_succ, ← e]; exact add_right_comm ..
  refine ⟨fun d => φ d + c, fun d hd => ?_, fun v hv => ?_, fun k hk => ?_⟩
  · rw [h1 d (by simp [hG', hd]), add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  · obtain ⟨a, ha⟩ := h2 v (Multiset.mem_cons_of_mem hv)
    exact ⟨a + c, by simpa using turns_map (ψ := fun d => φ d + c) id c (by simp) ha⟩
  · have := (key b le_rfl c hc).2 k hk
    exact ⟨this, by rw [sum_range_succ, ← this]; simp only [hleg k hk]; exact add_right_comm ..⟩

variable {P : CountedTileSet} {h w M : ℕ} {x : ℕ → ℕ} {R : Multiset (P.Placed h w)}

theorem handles (hP : ∀ y, P.Good (legWords (numLegs h w) y) M) {y} (hy : (y, part R) ∈ P.fillings h w x) :
    Handles (2 ^ h * h) (R.map CountedTileSet.Placed.ports) := by
  let word (i : Fin (2 ^ h)) (k) := (gp (E := P.Edge) h w i (.inl (k, (nodeBits x y i k).toNat), true)).1
  let S (i k) : (_ → ZMod 2) →ₗ[ZMod 2] ZMod 2 := ∑ j ∈ range k, LinearMap.proj (word i j)
  have hS (i k f) : S i k f = ∑ j ∈ range k, f (word i j) := by simp [S]
  let Λ (q : Fin (2 ^ h) × Fin h) := S (neighbour q.1 q.2) (pos h w q.2 0) - S q.1 (pos h w q.2 (2 * w))
  refine ⟨LinearMap.pi fun n => Λ (finProdFinEquiv.symm n), fun f hf h0 => ?_⟩
  have hrib (i) {r} (hr : r < h) (p) (hp : p ≤ w) :
      S (neighbour i r) (pos h w r p) f = S i (pos h w r (2 * w - p)) f := by
    induction p with
    | zero =>
      have := congrFun h0 (finProdFinEquiv (i, ⟨r, hr⟩))
      rw [LinearMap.pi_apply, Equiv.symm_apply_apply] at this
      exact sub_eq_zero.1 this
    | succ p ih =>
      have e : word (neighbour i r) (pos h w r p) = word i (pos h w r (2 * w - 1 - p)) := by
        simp only [word, gp_same_node hp, gp_other_node hp, nodeBits_pos_eq_setting hr hp, nodeBits_other hr hp]
      specialize ih (by omega)
      rw [hS, hS] at ih ⊢
      rw [show pos h w r (p + 1) = pos h w r p + 1 from rfl, sum_range_succ, ih, e,
        show pos h w r (2 * w - p) = pos h w r (2 * w - 1 - p) + 1 by unfold pos; omega, sum_range_succ,
        CharTwo.add_cancel_right, show 2 * w - (p + 1) = 2 * w - 1 - p by omega]
  have side (i) (d : Port ((ℕ × ℕ) ⊕ P.Edge)) : (gp h w i (d.1, true)).1 = (gp h w i d).1 := by
    obtain ⟨_ | _, _⟩ := d <;> rfl
  have (i : Fin (2 ^ h)) := exists_colours (hP _ _ (hy i)).2 (fun e => f (gp h w i (e, true)).1) <| by
    simp only [part, Multiset.forall_mem_map_iff, Multiset.mem_filter, side]
    rintro t ⟨ht, rfl⟩
    have := hf.even _ (Multiset.mem_map_of_mem _ ht)
    rwa [CountedTileSet.Placed.ports, globalPorts_eq, List.map_map] at this
  choose φ h1 h2 h3 using this
  replace h3 (i k) (hk : k < numLegs h w) : φ i (.inl (k, (nodeBits x y i k).toNat), true) = S i k f ∧
      φ i (.inl (k, (nodeBits x y i k).toNat), false) = S i (k + 1) f := by rw [hS, hS]; exact h3 i k hk
  let ψ : Port ((ℕ × ℕ × ℕ) ⊕ ((ℕ × ℕ × ℕ) ⊕ ℕ × P.Edge)) → ZMod 2 := fun d =>
    d.1.elim (fun l => φ (Fin.ofNat _ l.1) (.inl l.2, d.2))
      (Sum.elim (fun l => φ (Fin.ofNat _ l.1) (.inl l.2, d.2)) fun l => φ (Fin.ofNat _ l.1) (.inr l.2, d.2))
  have hψ {t} (ht : t ∈ R) {d} (hd : d ∈ P.ports t.2.1) :
      ψ (gp h w t.1 d) = φ t.1 d ∧ ψ (mate (gp h w t.1 d)) = φ t.1 (mate d) := by
    rcases ok_of_mem_ports t hd with ⟨e, s⟩ | ⟨k, β, hk⟩ | ⟨r, p, β, hr, hp⟩ | ⟨r, p, β, hr, hp⟩
    · simp [ψ]
    · simp [ψ, gp_input_leg hk]
    · simp [ψ, gp_same_node hp]
    obtain ⟨-, hk, rfl⟩ := (leg_mem (hy t.1)).1 (mem_near.2 ⟨t, ht, rfl, hd⟩)
    have a := h3 t.1 _ hk
    have b := h3 (neighbour t.1 r) _ (pos_lt hr (by omega : p < 2 * w))
    rw [nodeBits_other hr hp] at a
    rw [nodeBits_pos_eq_setting hr hp] at b
    simp [ψ, gp_other_node hp, nodeBits_other hr hp, a, b]
    refine ⟨(hrib _ hr (p + 1) hp).trans ?_, (hrib _ hr p hp.le).trans ?_⟩ <;>
      exact congrArg (S t.1 · f) (by unfold pos; omega)
  refine ⟨ψ, fun d hd => ?_, Multiset.forall_mem_map_iff.2 fun t ht => ?_⟩
  · obtain ⟨_, hv, hd⟩ := mem_allPorts.1 hd
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hv
    rw [CountedTileSet.Placed.ports, globalPorts_eq] at hd
    obtain ⟨d, hd', rfl⟩ := List.mem_map.1 hd
    rw [(hψ ht hd').1, (hψ ht hd').2, ← side]
    exact h1 _ _ (mem_near.2 ⟨t, ht, rfl, hd'⟩)
  · obtain ⟨a, ha⟩ := h2 t.1 (P.ports t.2.1)
      (Multiset.mem_map_of_mem _ (Multiset.mem_map.2 ⟨t, Multiset.mem_filter.2 ⟨ht, rfl⟩, rfl⟩))
    exact ⟨_, turns_map (gp h w t.1) 0 (fun d hd => by simpa only [add_zero] using hψ ht hd) ha⟩

end Surface

open Surface in
theorem surfaceClaim : SurfaceClaim := by
  intro P h w M x hh hP hT
  refine ⟨value_eq hh hT, fun R hR => ?_⟩
  obtain ⟨y, hy⟩ := exists_setting hh hT hR
  refine ⟨Multiset.nodup_iff_count_le_one.2 fun d => ?_, handles hP hy, fun R' _ hR' => ?_, fun V hV h0 => ?_⟩
  · by_cases hd : d ∈ whole R
    · obtain ⟨i, d, ok, rfl⟩ := mem_whole hd
      rw [count_gp R i ok]
      exact Multiset.nodup_iff_count_le_one.1 (hP _ _ (hy i)).2.nodup d
    · rw [Multiset.count_eq_zero_of_notMem hd]; omega
  ·
    have (n : ℕ) : R + n • R' ∈ P.surfaces h w x := by
      induction n with
      | zero => simpa using hR
      | succ n ih =>
        rw [succ_nsmul, ← add_assoc]
        show Paired _
        rw [Multiset.map_add, ← Multiset.cons_add, Paired, allPorts_add, Multiset.map_add, ih, hR']
    obtain ⟨y, hy⟩ := exists_setting hh hT (this (2 ^ h * M + 1))
    have := sum_le_sum (s := univ) fun i _ => (hP _ _ (hy i)).1
    simp only [sum_card_part, Multiset.card_add, Multiset.card_nsmul, sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul] at this
    by_contra e
    nlinarith [Nat.mul_le_mul_left (2 ^ h * M + 1) (Multiset.card_pos.2 e)]
  · rw [← sum_card_part]; exact hV x _ hy (by rwa [sum_tally])

end GaussianFoundations.Seed

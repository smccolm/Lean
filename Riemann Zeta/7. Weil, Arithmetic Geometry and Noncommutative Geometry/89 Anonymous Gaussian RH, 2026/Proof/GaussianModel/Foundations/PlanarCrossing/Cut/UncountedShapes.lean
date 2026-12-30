-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Cut.Relabelling

open Classical

namespace GaussianFoundations.Seed.Cut

/-- Structure for uncounted shapes with fields including `Λ`, `Ps`, `bd`, `bd_eq`. See `Seed.Cut.exists_planeGluingFamily`. -/
structure PlaneGluingFamily (b M g Q : ℕ) where
  /-- Field of `PlaneGluingFamily` used by `Seed.Cut.PlaneGluingFamily.mem_bd`, `Seed.Cut.PlaneGluingFamily.no_leg`. -/
  Λ : Type
  /-- Field of `PlaneGluingFamily` used by `Seed.Cut.PlaneGluingFamily.no_leg`, `Seed.Cut.PlaneGluingFamily.piece_mem`. -/
  Ps : Finset (Net (ℕ ⊕ Λ))
  /-- Field of `PlaneGluingFamily` used by `Seed.Cut.PlaneGluingFamily.mem_bd`, `Seed.Cut.PlaneGluingFamily.isPatch_fills`. -/
  bd : Net (ℕ ⊕ Λ) → List (Port (ℕ ⊕ Λ))
  bd_eq : ∀ p, (bd p : Multiset _) = loose p
  card : Ps.card ≤ (M + b + 1) ^ Q
  size : ∀ p ∈ Ps, p ≠ 0 ∧ p.card ≤ Q ∧ bd p ≠ []
  nodup : ∀ p ∈ Ps, (allPorts p).Nodup
  vertex : ∀ p ∈ Ps, ∀ v ∈ p, v ≠ [] ∧ v.length ≤ 3 ∧ ∀ l, (.inl l, false) ∉ v
  sound : ∀ H : Multiset _, (∀ p ∈ H, p ∈ Ps) → Paired (outerVertex (List.range b) ::ₘ H.map bd) →
    H.card ≤ Q * M ∧ IsDisc (List.range b) (H.map bd) ∧ IsDisc (List.range b) H.join ∧
      g * (H.map fun p => (bd p).length).sum ≤ H.join.card + g * b
  tight : ∀ ls (H : Multiset _), (∀ p ∈ H, p ∈ Ps) → Paired (outerVertex ls ::ₘ H.map bd) → ls.count 0 = 1 →
    ls.Perm (List.range b)
  exist : ∀ G : Net (ℕ ⊕ ℕ), IsDisc (List.range b) G → G.card ≤ M → (∀ v ∈ G, v.length ≤ 3) →
    ∃ (H : Multiset _) (u : Λ → ℕ), (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.map bd) ∧
      H.join.map (rename u) = G ∧ ∀ (H' : Multiset _) (u' : Λ → ℕ), (∀ p ∈ H', p ∈ Ps) →
        Paired (outerVertex (List.range b) ::ₘ H'.map bd) → H'.join.map (rename u') = G →
        H' = H ∧ ∀ v ∈ H.join, rename u' v = rename u v

lemma card_le_join {α : Type} {H : Multiset (Multiset α)} (h : ∀ p ∈ H, p ≠ 0) : H.card ≤ H.join.card := by
  simpa using Multiset.card_nsmul_le_sum (s := H.map Multiset.card) (a := 1)
    (Multiset.forall_mem_map_iff.2 fun p hp => Multiset.card_pos.2 (h p hp))

theorem exists_planeGluingFamily (names : LabelledPlaneGraphStatement) (division : DivisionClaim) (contract : ContractClaim) (g : ℕ) :
    ∃ Q, ∀ b M, 1 ≤ b → Nonempty (PlaneGluingFamily b M g Q) := by
  obtain ⟨C, names⟩ := names
  obtain ⟨Q, division⟩ := division g
  refine ⟨(C + 2) * Q + C + Q, fun b M hb => ?_⟩
  obtain ⟨Λ₁, N, cardN, degN, soundN, tightN, existN⟩ := names b M hb
  obtain ⟨Λ₂, Ps, cardP, pieceP, existP⟩ := division Λ₁ N fun v hv => (degN v hv).1
  choose bd hbd hcon using contract (Λ₁ × Λ₂)
  have inN {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) : ∀ v ∈ H.join.map (rename Prod.fst), v ∈ N :=
    Multiset.forall_mem_map_iff.2 fun v hv => by
      obtain ⟨p, hp, hv⟩ := Multiset.mem_join.1 hv
      exact (pieceP p (hH p hp)).2.2.2 v hv
  have snd {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :=
    soundN _ (inN hH) (paired_rename _ hp)
  have disc {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :=
    disc_of_rename hp (snd hH hp).2
  have disc' {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Ps) (hp : Paired (outerVertex (List.range b) ::ₘ H.join)) :
      IsDisc (List.range b) (H.map bd) := by
    have := replace_all (Pr := IsDisc (List.range b)) (bd := bd) (H := H) (r := fun a b => a → b) (fun _ => id)
      (fun _ _ _ f g => g ∘ f) (fun p hp G => hcon p _ G (by simp; omega) (pieceP p (hH p hp)).1
        (pieceP p (hH p hp)).2.2.1) 0
    simp only [zero_add] at this
    exact this (disc hH hp)
  obtain ⟨Us, hU⟩ : ∃ Us : Finset _, ∀ p, p ∈ Us ↔
      ∃ H : Multiset _, (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.join) ∧ p ∈ H :=
    ⟨Ps.filter fun p => ∃ H : Multiset _, (∀ p ∈ H, p ∈ Ps) ∧ Paired (outerVertex (List.range b) ::ₘ H.join) ∧ p ∈ H,
      fun p => Finset.mem_filter.trans (and_iff_right_of_imp fun ⟨_, h, _, hp⟩ => h p hp)⟩
  have sub : Us ⊆ Ps := fun p h => by obtain ⟨_, h, _, hp⟩ := (hU p).1 h; exact h p hp
  have nodup : ∀ p ∈ Us, (allPorts p).Nodup := fun p h => by
    obtain ⟨H, hH, hp, h⟩ := (hU p).1 h
    obtain ⟨H, rfl⟩ := Multiset.exists_cons_of_mem h
    have := (disc hH hp).nodup
    rw [Multiset.join_cons, allPorts_add, Multiset.nodup_add] at this
    exact this.1
  have back {H : Multiset _} (hH : ∀ p ∈ H, p ∈ Us) {v} (hp : Paired (v ::ₘ H.map bd)) :
      (∀ p ∈ H, p ∈ Ps) ∧ Paired (v ::ₘ H.join) :=
    ⟨fun p h => sub (hH p h), (paired_join hbd (fun p h => nodup p (hH p h)) v).2 hp⟩
  refine ⟨⟨Λ₁ × Λ₂, Us, bd, hbd, ?_, fun p h => ?_, nodup, fun p h v hv => ?_, fun H hH hp => ?_,
    fun ls H hH hp => tightN ls _ (inN (back hH hp).1) (paired_rename _ (back hH hp).2), fun G hG hM h3 => ?_⟩⟩
  · have h1 : 1 ≤ (M + b + 1) ^ C := Nat.one_le_pow _ _ (by omega)
    have h2 : 2 ^ 2 ≤ (M + b + 1) ^ 2 := by gcongr; omega
    calc _ ≤ (N.card + 2) ^ Q := (Finset.card_le_card sub).trans cardP
      _ ≤ ((M + b + 1) ^ (C + 2)) ^ Q := by gcongr; rw [pow_add]; nlinarith
      _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  · obtain ⟨h1, h2, -⟩ := pieceP p (sub h)
    obtain ⟨H, hH, hp, h⟩ := (hU p).1 h
    exact ⟨h1, by omega, (disc' hH hp).linked.ne _ (Multiset.mem_map_of_mem _ h)⟩
  · obtain ⟨-, -, h1, h2⟩ := pieceP p (sub h)
    obtain ⟨h2, h3⟩ := degN _ (h2 v hv)
    exact ⟨h1.ne v hv, by simpa [rename] using h2, fun l hl => h3 l (List.mem_map.2 ⟨_, hl, rfl⟩)⟩
  · obtain ⟨hH, hp⟩ := back hH hp
    obtain ⟨h1, h2⟩ := snd hH hp
    obtain ⟨H₀, h3, h4⟩ := existP _ _ h2 (inN hH)
    obtain rfl := (h4 H).1 ⟨hH, rfl, hp⟩
    simp only [Multiset.card_map, ← hbd, Multiset.coe_card, List.length_range] at h1 h3
    exact ⟨(card_le_join fun p h => (pieceP p (hH p h)).1).trans (h1.trans (Nat.mul_le_mul_right _ (by omega))),
      disc' hH hp, disc hH hp, h3⟩
  obtain ⟨f, hf, uniq⟩ := existN ℕ G hG hM h3
  have : Nonempty Λ₁ := ⟨f 0⟩
  have hf := (Multiset.forall_mem_map_iff (p := (· ∈ N))).2 hf
  have hG₁ := (soundN _ hf (paired_rename f hG.paired)).2
  obtain ⟨σ, hσ⟩ := exists_factor hG.paired hG₁.nodup id
  simp only [rename_id] at hσ
  obtain ⟨H, -, h4⟩ := existP _ _ hG₁ hf
  obtain ⟨hH, e, hp⟩ := (h4 H).2 rfl
  have hH' : ∀ p ∈ H, p ∈ Us := fun p h => (hU p).2 ⟨H, hH, hp, h⟩
  have comp : rename (L := ℕ) (σ ∘ Prod.fst (β := Λ₂)) = rename σ ∘ rename Prod.fst := by ext1 v; simp [rename]
  refine ⟨H, σ ∘ Prod.fst, hH', (paired_join hbd (fun p h => nodup p (hH' p h)) _).1 hp, ?_, fun K u hK hq eK => ?_⟩
  · rw [comp, ← Multiset.map_map, e, Multiset.map_map]
    exact (Multiset.map_congr rfl hσ).trans G.map_id
  obtain ⟨hK, hq⟩ := back hK hq
  subst eK
  obtain ⟨f', hf'⟩ := exists_factor hq hG.nodup Prod.fst
  have key : ∀ v ∈ K.join, rename Prod.fst v = rename f (rename u v) := fun v hv => by
    rw [← hf' v hv]
    refine uniq f' (Multiset.forall_mem_map_iff.2 fun v hv => ?_) _ (Multiset.mem_map_of_mem _ hv)
    rw [hf' v hv]
    exact inN hK _ (Multiset.mem_map_of_mem _ hv)
  obtain rfl := (h4 K).1 ⟨hK, by rw [Multiset.map_map]; exact Multiset.map_congr rfl key, hq⟩
  exact ⟨rfl, fun v hv => by rw [comp, Function.comp_apply, key v hv, hσ _ (Multiset.mem_map_of_mem _ hv)]⟩

end GaussianFoundations.Seed.Cut

import GaussianModel.Foundations.PlanarCrossing.Machines
import GaussianModel.Foundations.PlanarCrossing.PlaneNetworks

open Classical

namespace GaussianFoundations.Seed.Circ

variable {Ω ι : Type} {n : ℕ} {inp : Set (Ω → Bool)} {l : List (Ω → Bool)}

lemma circuit_scopes (h : Circuit n inp l) : ∃ Ss : Finset (Finset (Ω → Bool)), Ss.card ≤ l.length ∧
    (∀ S ∈ Ss, S.card ≤ n + 1 ∧ ∀ g ∈ S, g ∈ l) ∧ ∀ (z : (Ω → Bool) → Bool) ω, (∀ S ∈ Ss, ∃ ω', ∀ g ∈ S, z g = g ω') →
      (∀ g ∈ inp, ∀ ω', z g = g ω' → z g = g ω) → ∀ g ∈ l, z g = g ω := by
  induction h with
  | nil => exact ⟨∅, by simp⟩
  | @input f l hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert {f} Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_, fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨by simp, fun S hS => ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨hi f hf ω' (e f (by simp)), h3 z ω hS hi⟩
  | @gate f l args ha hn hf _ ih =>
    obtain ⟨Ss, h1, h2, h3⟩ := ih
    refine ⟨insert (f :: args).toFinset Ss, (Finset.card_insert_le _ _).trans (by simpa), ?_, fun z ω hS hi => ?_⟩
    · exact (Finset.forall_mem_insert _ _ _).2 ⟨⟨(List.toFinset_card_le _).trans (by simpa),
        fun g hg => List.cons_subset_cons f ha (List.mem_toFinset.1 hg)⟩,
        fun S hS => ⟨(h2 S hS).1, fun g hg => .tail _ ((h2 S hS).2 g hg)⟩⟩
    · obtain ⟨⟨ω', e⟩, hS⟩ := (Finset.forall_mem_insert _ _ _).1 hS
      exact List.forall_mem_cons.2 ⟨(e f (by simp)).trans (hf _ _ fun g hg =>
        (e g (by simp [hg])).symm.trans (h3 z ω hS hi g (ha hg))), h3 z ω hS hi⟩

lemma circuit_plane [Fintype ι] (h : Circuit n inp l) {f} (hf : f ∈ l) (bt : ι → Ω → Bool)
    (hb : Function.Bijective fun ω i => bt i ω) (hi : ∀ g ∈ inp, (∃ i, g = bt i) ∨ ∀ ω, g ω = false) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (leg : Fin ℓ → ι) : ∃ F, Plane (2 ^ (n + 3)) (4 * (ℓ + Fintype.card ι + l.length + 2) ^ 2) ℓ F ∧ ∀ x : ℕ → Bool,
      F ((List.range ℓ).map fun k => (x k).toNat) = Nat.card {ω // f ω = true ∧ ∀ k, bt (leg k) ω = x k} := by
  obtain ⟨Ss, h1, h2, h3⟩ := circuit_scopes h
  let V := Finset.univ.image bt ∪ l.toFinset
  have hV : V.card ≤ Fintype.card ι + l.length :=
    (Finset.card_union_le _ _).trans (add_le_add Finset.card_image_le (List.toFinset_card_le _))
  have mem (g) : g ∈ V ↔ (∃ i, bt i = g) ∨ g ∈ l := by simp [V]
  obtain ⟨nm, idx, n1, n2, n3⟩ : ∃ (nm : Fin V.card → Ω → Bool) (idx : (Ω → Bool) → Fin V.card), (∀ i, nm i ∈ V) ∧
      (∀ i, idx (nm i) = i) ∧ ∀ g ∈ V, nm (idx g) = g :=
    ⟨fun i => (V.equivFin.symm i).1, fun g => V.equivFin (if h : g ∈ V then ⟨g, h⟩ else ⟨f, (mem f).2 (.inr hf)⟩),
      by simp, by simp, by simp +contextual⟩
  have nl (g) (hg : g ∈ l) := n3 g ((mem g).2 (.inr hg))
  have nb (i) := n3 (bt i) ((mem _).2 (.inl ⟨i, rfl⟩))
  let test (c : Option (Ss ⊕ Fin ℓ)) (a : Fin ℓ ⊕ Fin V.card → ℕ) : Prop := match c with
    | none => a (.inr (idx f)) = 1
    | some (.inl S) => ∃ ω, ∀ g ∈ S.1, a (.inr (idx g)) = (g ω).toNat
    | some (.inr k) => a (.inr (idx (bt (leg k)))) = a (.inl k)
  have dep : ∀ c, ∃ S : Finset (Fin ℓ ⊕ Fin V.card), S.card ≤ n + 1 + 1 ∧ DependsOn (test c) S := by
    rintro (_ | S | k)
    · exact ⟨{.inr (idx f)}, by simp, fun a b e => by simp only [test, e (.inr (idx f)) (by simp)]⟩
    · refine ⟨S.1.image fun g => .inr (idx g), Finset.card_image_le.trans ((h2 _ S.2).1.trans (by simp)), fun a b e => ?_⟩
      exact propext (exists_congr fun ω => forall₂_congr fun g hg => by rw [e _ (Finset.mem_image_of_mem _ hg)])
    · exact ⟨{.inr (idx (bt (leg k))), .inl k}, by simp, fun a b e => by
        simp only [test, e (.inl k) (by simp), e (.inr (idx (bt (leg k)))) (by simp)]⟩
  obtain ⟨F, hF, e⟩ := gridClaim 2 ℓ V.card _ (n + 1 + 1) (fun c => test ((Fintype.equivFin _).symm c)) (by simp) hℓ
    fun c => dep _
  refine ⟨F, hF.mono ?_, fun x => ?_⟩
  · rw [sq, ← mul_assoc]
    exact Nat.mul_le_mul (by omega) (by simp; omega)
  rw [e _ ⟨by simp, List.forall_mem_map.2 fun k _ => Bool.toNat_lt _⟩]
  have fa (a) : (∀ c, test ((Fintype.equivFin _).symm c) a) ↔ ∀ c, test c a :=
    (Fintype.equivFin _).symm.forall_congr_right (q := (test · a))
  simp only [fa]
  symm
  refine Nat.card_eq_of_bijective (fun ω => ⟨fun i => ⟨(nm i ω.1).toNat, Bool.toNat_lt _⟩, ?_⟩) ⟨?_, ?_⟩
  · rintro (_ | S | k)
    · simp [test, assign, nl f hf, ω.2.1]
    · exact ⟨ω.1, fun g hg => by simp [assign, nl g ((h2 _ S.2).2 g hg)]⟩
    · simp [test, assign, nb, ω.2.2]
  · refine fun ω ω' e => Subtype.ext (hb.1 (funext fun i => ?_))
    simpa [nb] using congrArg (fun z => decide ((z.1 (idx (bt i))).1 = 1)) e
  · rintro ⟨z, hz⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : (Ω → Bool) → Bool, ∀ g b, (z (idx g)).1 = Bool.toNat b ↔ Z g = b :=
      ⟨fun g => z (idx g) = 1, fun g => by dsimp only; generalize z (idx g) = u; revert u; decide⟩
    obtain ⟨ω, hω⟩ := hb.2 fun i => Z (bt i)
    have hω (i) : Z (bt i) = bt i ω := (congrFun hω i).symm
    have key := h3 Z ω (fun S hS => (hz (some (.inl ⟨S, hS⟩))).imp fun ω' e g hg => (hZ _ _).1 (e g hg))
      fun g hg ω' e => by
        rcases hi g hg with ⟨i, rfl⟩ | h
        · exact hω i
        · rw [e, h, h]
    refine ⟨⟨ω, (key f hf).symm.trans ((hZ f true).1 (hz none)), fun k => (hω _).symm.trans ((hZ _ _).1 ?_)⟩,
      Subtype.ext (funext fun i => Fin.ext ?_)⟩
    · simpa [test, assign] using hz (some (.inr k))
    · have : Z (nm i) = nm i ω := by
        rcases (mem _).1 (n1 i) with ⟨j, e⟩ | h
        · rw [← e, hω]
        · exact key _ h
      simpa only [n2] using ((hZ _ _).2 this).symm

end GaussianFoundations.Seed.Circ

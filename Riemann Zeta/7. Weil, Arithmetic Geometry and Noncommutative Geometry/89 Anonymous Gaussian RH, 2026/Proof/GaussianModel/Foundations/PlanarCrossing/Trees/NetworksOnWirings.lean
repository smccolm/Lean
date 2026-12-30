-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Defs

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

section Few

variable {M M' ι : Type} [AddCommMonoid M] [AddCommMonoid M'] {S S₁ : Set M} {S' : Set M'} {s s' : ℕ} {T T' : M}

/-- `∃ l : Multiset M, l.card ≤ s ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = T`, as used in `Seed.Trees.IsSumOfAtMost.le`, `Seed.Trees.IsSumOfAtMost.add`. -/
def IsSumOfAtMost (S : Set M) (s : ℕ) (T : M) : Prop := ∃ l : Multiset M, l.card ≤ s ∧ (∀ a ∈ l, a ∈ S) ∧ l.sum = T

lemma IsSumOfAtMost.zero : IsSumOfAtMost S s 0 := ⟨0, by simp⟩

lemma IsSumOfAtMost.of_mem (h : T ∈ S) : IsSumOfAtMost S 1 T := ⟨{T}, by simpa⟩

lemma IsSumOfAtMost.le (h : IsSumOfAtMost S s T) (hs : s ≤ s') : IsSumOfAtMost S s' T := h.imp fun _ h => ⟨h.1.trans hs, h.2⟩

lemma IsSumOfAtMost.subset (h : IsSumOfAtMost S s T) (hS : S ⊆ S₁) : IsSumOfAtMost S₁ s T := h.imp fun _ h => ⟨h.1, fun a ha => hS (h.2.1 a ha), h.2.2⟩

lemma IsSumOfAtMost.add (h : IsSumOfAtMost S s T) (h' : IsSumOfAtMost S s' T') : IsSumOfAtMost S (s + s') (T + T') := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  obtain ⟨l', h1', h2', rfl⟩ := h'
  exact ⟨l + l', by simp; omega, fun a ha => (Multiset.mem_add.1 ha).elim (h2 a) (h2' a), by simp⟩

lemma IsSumOfAtMost.sum {u : Finset ι} {f : ι → M} (h : ∀ i ∈ u, IsSumOfAtMost S s (f i)) : IsSumOfAtMost S (u.card * s) (∑ i ∈ u, f i) := by
  induction u using Finset.cons_induction with
  | empty => exact .zero
  | cons a u ha ih =>
    rw [forall_mem_cons] at h
    rw [sum_cons, card_cons]
    exact (h.1.add (ih h.2)).le (by linarith)

lemma IsSumOfAtMost.of_sum [Fintype ι] {f : ι → M} (h : ∀ i, f i ∈ S) (hs : Fintype.card ι ≤ s) (hT : T = ∑ i, f i) : IsSumOfAtMost S s T :=
  hT ▸ (IsSumOfAtMost.sum fun i _ => .of_mem (h i)).le (by simpa)

lemma IsSumOfAtMost.bind (h : IsSumOfAtMost S s T) (f : M →+ M') (hf : ∀ a ∈ S, IsSumOfAtMost S' s' (f a)) : IsSumOfAtMost S' (s * s') (f T) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine IsSumOfAtMost.le ?_ (Nat.mul_le_mul_right _ h1)
  clear h1
  induction l using Multiset.induction with
  | empty => simpa using IsSumOfAtMost.zero
  | cons a l ih =>
    rw [Multiset.forall_mem_cons] at h2
    rw [Multiset.sum_cons, map_add, Multiset.card_cons]
    exact ((hf a h2.1).add (ih h2.2)).le (by linarith)

lemma IsSumOfAtMost.trans (h : IsSumOfAtMost S s T) (hf : ∀ a ∈ S, IsSumOfAtMost S₁ s' a) : IsSumOfAtMost S₁ (s * s') T := h.bind (.id M) hf

lemma IsSumOfAtMost.map (h : IsSumOfAtMost S s T) (f : M →+ M') (hf : ∀ a ∈ S, f a ∈ S') : IsSumOfAtMost S' s (f T) := by
  simpa using h.bind f fun a ha => .of_mem (hf a ha)

lemma IsSumOfAtMost.abs_le {S : Set (ι → ℤ)} {T : ι → ℤ} {E : ℕ} (h : IsSumOfAtMost S s T) (i : ι) (hS : ∀ a ∈ S, |a i| ≤ E) :
    |T i| ≤ s * E := by
  obtain ⟨l, h1, h2, e⟩ := h.map (S' := {a : ℤ | |a| ≤ E}) (Pi.evalAddMonoidHom _ i) hS
  rw [show T i = l.sum from e.symm]
  refine Multiset.abs_sum_le_sum_abs.trans ((Multiset.sum_le_card_nsmul _ (E : ℤ) (by simpa using h2)).trans ?_)
  simp only [Multiset.card_map, nsmul_eq_mul]; gcongr

lemma IsSumOfAtMost.strip {G : AddSubmonoid M} (h : IsSumOfAtMost (S ∪ G) s T) : ∃ R, IsSumOfAtMost S s R ∧ ∃ Z ∈ G, T = R + Z := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  refine ⟨_, ⟨l.filter (· ∈ S), (Multiset.card_le_card (Multiset.filter_le _ _)).trans h1, by simp, rfl⟩, _, ?_,
    (Multiset.sum_filter_add_sum_filter_not _).symm⟩
  refine G.multiset_sum_mem _ fun a ha => ?_
  rw [Multiset.mem_filter] at ha
  exact (h2 a ha.1).resolve_left ha.2

end Few

variable {P X I J : Type} [Fintype P] [Fintype I] [Fintype J] {b b' : ℕ} {W W' : Multiset (Sym2 P)} {T : (P → X) → ℤ}

/-- `univ.val.map ends`, as used in `Seed.Trees.exists_wiringEdgeMultiset_eq`, `Seed.Trees.Tabled.wired`. -/
def wiringEdgeMultiset (ends : I → Sym2 P) : Multiset (Sym2 P) := univ.val.map ends

omit [Fintype P] in
@[simp] lemma wires_sumElim (e : I → Sym2 P) (e' : J → Sym2 P) : wiringEdgeMultiset (Sum.elim e e') = wiringEdgeMultiset e + wiringEdgeMultiset e' := by
  simp [wiringEdgeMultiset, ← univ_disjSum_univ, Multiset.disjSum]

omit [Fintype P] in
@[simp] lemma wires_const_eq_replicate (k : ℕ) (e : Sym2 P) : wiringEdgeMultiset (fun _ : Fin k => e) = Multiset.replicate k e := by
  rw [wiringEdgeMultiset, Multiset.map_const']; simp

omit [Fintype P] in
lemma card_wires_eq_card (e : I → Sym2 P) : (wiringEdgeMultiset e).card = Fintype.card I := by simp [wiringEdgeMultiset]

omit [Fintype P] in
lemma exists_wiringEdgeMultiset_eq (W : Multiset (Sym2 P)) : ∃ (I : Type) (_ : Fintype I) (e : I → Sym2 P), wiringEdgeMultiset e = W :=
  ⟨W, inferInstance, fun i => i, Multiset.map_univ_coe W⟩

/-- Predicate for networks on wirings used in `Seed.Trees.tabled_card`, `Seed.Trees.Tabled.wired`. -/
def Tabled [DecidableEq I] (b : ℕ) (ends : I → Sym2 P) (T : (P → X) → ℤ) : Prop :=
  ∃ t : P → X → (I → Bool) → ℕ, (∀ p x z, t p x z ≤ 2 ^ b) ∧
    (∀ p x z z', (∀ i, p ∈ ends i → z i = z' i) → t p x z = t p x z') ∧ ∀ x, T x = ∑ z, ∏ p, (t p (x p) z : ℤ)

/-- Predicate for networks on wirings used in `Seed.Trees.Tabled.wired`, `Seed.Trees.IsNetworkOnWiring.le`. -/
def IsNetworkOnWiring (b : ℕ) (W : Multiset (Sym2 P)) (T : (P → X) → ℤ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (ends : I → Sym2 P), wiringEdgeMultiset ends = W ∧ Tabled b ends T

lemma Tabled.wired [DecidableEq I] {ends : I → Sym2 P} (e : wiringEdgeMultiset ends = W) (h : Tabled b ends T) : IsNetworkOnWiring b W T :=
  ⟨I, _, _, ends, e, h⟩

lemma IsNetworkOnWiring.tabled [DecidableEq I] (h : IsNetworkOnWiring b W T) (ends : I → Sym2 P) (e : wiringEdgeMultiset ends = W) : Tabled b ends T := by
  obtain ⟨J, _, _, ends', rfl, t, hb, hd, hT⟩ := h
  have (c : Sym2 P) : {j // ends' j = c} ≃ {i // ends i = c} := Fintype.equivOfCardEq <| by
    have := congrArg (Multiset.count c) e
    simp only [wiringEdgeMultiset, Multiset.count_map, eq_comm (a := c)] at this
    simp only [Fintype.card_subtype]; exact this.symm
  let σ := Equiv.ofFiberEquiv this
  refine ⟨fun p x z => t p x (z ∘ σ), fun _ _ _ => hb .., fun p x z z' h => hd _ _ _ _ fun j hj => h _ ?_, fun x => ?_⟩
  · rwa [Equiv.ofFiberEquiv_map this]
  · rw [hT]; exact (Fintype.sum_equiv (σ.symm.arrowCongr (.refl _)) _ _ fun z => rfl).symm

lemma IsNetworkOnWiring.le (h : IsNetworkOnWiring b W T) (hb : b ≤ b') : IsNetworkOnWiring b' W T := by
  obtain ⟨J, _, _, ends, e, t, h, h'⟩ := h
  exact Tabled.wired e ⟨t, fun p x z => (h p x z).trans (Nat.pow_le_pow_right two_pos hb), h'⟩

lemma tabled_card [DecidableEq I] {κ : Type} {ends : I → Sym2 P} (e : κ → P) (test : κ → X → (I → Bool) → Prop)
    (h : ∀ c x z z', (∀ i, e c ∈ ends i → z i = z' i) → test c x z → test c x z') :
    Tabled b ends fun x => Nat.card {z // ∀ c, test c (x (e c)) z} := by
  refine ⟨fun p x z => if ∀ c, e c = p → test c x z then 1 else 0, fun p x z => ?_, fun p x z z' hz => ?_, fun x => ?_⟩
  · dsimp only; split_ifs <;> simp [Nat.one_le_two_pow]
  · refine if_congr (forall₂_congr ?_) rfl rfl
    rintro c rfl
    exact ⟨h c x z z' hz, h c x z' z fun i hi => (hz i hi).symm⟩
  · simp only [Nat.card_eq_fintype_card, Fintype.card_subtype, card_filter]
    push_cast
    refine sum_congr rfl fun z _ => ?_
    rw [Fintype.prod_boole]
    exact if_congr ⟨by rintro h _ c rfl; exact h c, fun h c => h _ c rfl⟩ rfl rfl

lemma IsNetworkOnWiring.abs_le (h : IsNetworkOnWiring 0 W T) (x) : |T x| ≤ 2 ^ W.card := by
  obtain ⟨J, _, _, ends, rfl, t, hb, -, hT⟩ := h
  rw [hT, card_wires_eq_card]
  norm_cast
  refine (sum_le_card_nsmul _ _ 1 fun z _ => prod_le_one fun p _ => hb ..).trans (by simp)

lemma IsNetworkOnWiring.remove (h : IsNetworkOnWiring b (W + W') T) : IsSumOfAtMost {N | IsNetworkOnWiring b W N} (2 ^ W'.card) T := by
  obtain ⟨I, _, e, rfl⟩ := exists_wiringEdgeMultiset_eq W
  obtain ⟨J, _, e', rfl⟩ := exists_wiringEdgeMultiset_eq W'
  obtain ⟨t, hb, hd, hT⟩ := h.tabled (Sum.elim e e') (by simp)
  refine .of_sum (f := fun (ρ : J → Bool) x => ∑ z : I → Bool, ∏ p, (t p (x p) (Sum.elim z ρ) : ℤ)) (fun ρ => ?_)
    (by simp [card_wires_eq_card]) ?_
  · refine Tabled.wired rfl ⟨fun p x z => t p x (Sum.elim z ρ), fun _ _ _ => hb .., fun p x z z' h => hd _ _ _ _ ?_,
      fun _ => rfl⟩
    simpa using h
  · ext x
    rw [hT, Finset.sum_apply, ← (Equiv.sumArrowEquivProdArrow I J Bool).symm.sum_comp, Fintype.sum_prod_type_right]
    rfl

end GaussianFoundations.Seed.Trees

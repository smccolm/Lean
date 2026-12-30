-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Drawing.Arrays
import GaussianModel.Foundations.PlanarCrossing.Drawing.VertexSplitting

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Draw

variable {E : Type} {bd : ℕ ⊕ E → ℕ} {X X' : Set (ℕ ⊕ E)} {k m : ℕ} {F G : List ℕ → ℕ}

/-- Structure for drawn networks gadget with fields including `n`, `v`, `table`, `lt`. See `Seed.Draw.PlaneDrawingGadget.step`. -/
structure PlaneDrawingGadget (bd : ℕ ⊕ E → ℕ) (X : Set (ℕ ⊕ E)) (l : List (Port (ℕ ⊕ E))) (F : List ℕ → ℕ) (k : ℕ) where
  /-- Field of `PlaneDrawingGadget` used by `Seed.Draw.count_blow`, `Seed.Draw.count_inner`. -/
  n : ℕ
  /-- Field of `PlaneDrawingGadget` used by `Seed.Draw.map_blow_cons`, `Seed.Draw.vertexPorts`. -/
  v : Fin (n + 1) → List (Port (ℕ ⊕ E))
  /-- Field of `PlaneDrawingGadget` used by `Seed.Draw.close_blow`. -/
  table : Fin (n + 1) → List ℕ → Bool
  lt : n < k
  deg : ∀ j, (v j).length ≤ 3
  ports : ∃ I, Bal I ∧ I.Nodup ∧ (∀ d ∈ I, d.1 ∈ X) ∧ ∑ j, (v j : Multiset (Port (ℕ ⊕ E))) = (l : Multiset _) + I
  const : ∀ μ : Fin (n + 1) → ℕ, (∀ j j', ∀ d ∈ v j, d.1 ∈ X → mate d ∈ v j' → μ j = μ j') → ∀ j, μ j = μ 0
  disc : ∀ ls G, (∀ d ∈ allPorts G, d.1 ∉ X) → IsDisc ls (l ::ₘ G) → IsDisc ls (∑ j, {v j} + G)
  eqv : Eqv (up X) (∏ j, arr bd (v j) fun ys => (table j ys).toNat) (arr bd l F)

lemma PlaneDrawingGadget.step {u A v B : List (Port (ℕ ⊕ E))} (g : PlaneDrawingGadget bd X' (u ++ (B ++ v)) G k) (T : List ℕ → Bool)
    (sub : X' ⊆ X) (hr : ∀ l, .inl l ∉ X) (ne : B ≠ []) (len : A.length + B.length ≤ 3) (nd : (B.map Prod.fst).Nodup)
    (hB : ∀ d ∈ B, d.1 ∈ X ∧ d.1 ∉ X') (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ X)
    (h : ∀ us ∈ words bd u, ∀ as ∈ words bd A, ∀ vs ∈ words bd v,
      F (us ++ (as ++ vs)) = ∑ zs ∈ words bd B, if T (as ++ zs.reverse) then G (us ++ (zs ++ vs)) else 0) :
    Nonempty (PlaneDrawingGadget bd X (u ++ (A ++ v)) F (k + 1)) := by
  obtain ⟨I, bI, nI, xI, eI⟩ := g.ports
  have hB' : ∀ e ∈ B.map Prod.fst, e ∈ X ∧ e ∉ X' := List.forall_mem_map.2 hB
  have off : ∀ d ∈ A ++ (B.map mate).reverse, d.1 ∉ X' := by
    simp only [List.forall_mem_append, List.mem_reverse, List.forall_mem_map]
    exact ⟨fun d hd h => hl d (by simp [hd]) (sub h), fun d hd => (hB d hd).2⟩
  refine ⟨g.n + 1, Fin.cons (A ++ (B.map mate).reverse) g.v, Fin.cons T g.table, Nat.succ_lt_succ g.lt,
    Fin.cases (by simpa using len) g.deg, ?_, fun μ hμ => ?_, fun ls H hH hd => ?_, ?_⟩
  · refine ⟨_, bI.add_iff.2 (balanced_both (B : Multiset _)), Multiset.nodup_add.2 ⟨nodup_both nd, nI,
      Multiset.disjoint_left.2 fun hd hd' => (hB' _ (mem_both.1 hd)).2 (xI _ hd')⟩,
      fun d hd => (Multiset.mem_add.1 hd).elim (fun hd => (hB' _ (mem_both.1 hd)).1) fun hd => sub (xI d hd), ?_⟩
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, eI, ← Multiset.coe_add, Multiset.coe_reverse, Multiset.map_coe]; abel
  · have c := g.const (fun j => μ j.succ) fun j j' d hd hX hd' => hμ j.succ j'.succ d hd (sub hX) hd'
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨j, -, hj⟩ := Multiset.mem_sum.1 (show b ∈ ∑ j, (g.v j : Multiset (Port (ℕ ⊕ E))) by rw [eI]; simp [hb])
    have := hμ j.succ 0 b hj (hB b hb).1 (List.mem_append_right _ (List.mem_reverse.2 (List.mem_map_of_mem hb)))
    exact Fin.cases rfl fun j' => ((c j').trans (c j).symm).trans this
  · have := g.disc ls ((A ++ (B.map mate).reverse) ::ₘ H) (fun d hd => by
        rw [allPorts_cons] at hd
        exact (Multiset.mem_add.1 hd).elim (off d) fun hd h => hH d hd (sub h))
      (isDisc_peel ne nd (fun l h => hr l (hB' _ h).1) (fun d hd h => by
        rw [allPorts_cons] at hd
        exact (Multiset.mem_add.1 hd).elim (hl d) (hH d) (hB' _ h).1) hd)
    rw [Fin.sum_univ_succ]
    simpa only [Fin.cons_zero, Fin.cons_succ, Multiset.singleton_add, Multiset.cons_add, Multiset.add_cons] using this
  · rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    refine ((g.eqv.mul (arr_mem_off_up off _)).mono (Set.preimage_mono sub)).trans
      (eqv_peel nd (fun d hd => (hB d hd).1) hl fun us hu as ha vs hv => (h us hu as ha vs hv).trans ?_)
    exact sum_congr rfl fun zs _ => by cases T _ <;> simp

lemma split_list {α : Type} {l : List α} {i j p : ℕ} (h : l.length = i + j + p) :
    ∃ u A v, l = u ++ (A ++ v) ∧ u.length = i ∧ A.length = p ∧ v.length = j :=
  ⟨l.take i, (l.drop i).take p, (l.drop i).drop p, by rw [List.take_append_drop, List.take_append_drop], by simp; omega⟩

/-- `{w | ∃ j, n ≤ j ∧ .inr (fresh j) = w}`, as used in `Seed.Draw.nonempty_planeDrawingGadget`. -/
def freshEdgesFrom (fresh : ℕ → E) (n : ℕ) : Set (ℕ ⊕ E) := {w | ∃ j, n ≤ j ∧ .inr (fresh j) = w}

theorem nonempty_planeDrawingGadget {fresh : ℕ → E} (inj : fresh.Injective) (hb : ∀ e, bd e ≤ m) (hf : ∀ j, bd (.inr (fresh j)) = m)
    {ℓ : ℕ} (h : Plane m k ℓ F) (n : ℕ) (l : List (Port (ℕ ⊕ E))) (len : l.length = ℓ)
    (hl : ∀ d ∈ l, d.1 ∉ freshEdgesFrom fresh n) : Nonempty (PlaneDrawingGadget bd (freshEdgesFrom fresh n) l F k) := by
  have sub (n) : freshEdgesFrom fresh (n + 2) ⊆ freshEdgesFrom fresh n := fun w ⟨j, h, e⟩ => ⟨j, by omega, e⟩
  have hr (n l) : .inl l ∉ freshEdgesFrom fresh n := by simp [freshEdgesFrom]
  have mem (n j) : .inr (fresh j) ∈ freshEdgesFrom fresh n ↔ n ≤ j := by simp [freshEdgesFrom, inj.eq_iff]
  have next {n} {u A v B : List (Port (ℕ ⊕ E))} (hl : ∀ d ∈ u ++ (A ++ v), d.1 ∉ freshEdgesFrom fresh n)
      (hB : ∀ d ∈ B, d.1 ∉ freshEdgesFrom fresh (n + 2)) : ∀ d ∈ u ++ (B ++ v), d.1 ∉ freshEdgesFrom fresh (n + 2) := by
    simp only [List.forall_mem_append] at hl ⊢
    exact ⟨fun d hd h => hl.1 d hd (sub n h), hB, fun d hd h => hl.2.2 d hd (sub n h)⟩
  induction h generalizing n l with
  | @cap k F hF =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.1 len
    refine ⟨0, fun _ => [d], fun _ ys => F ys = 1, by omega, by simp, ⟨0, rfl, by simp⟩,
      fun μ _ j => congrArg μ (Fin.eq_zero j), fun ls G _ h => by simpa using h, fun r _ => ?_⟩
    congr 2
    rw [prod_const, card_univ, Fintype.card_fin, pow_one]
    simp only [arr, sum_words_cons, sum_words_nil]
    refine sum_congr rfl fun a ha => ?_
    obtain e | e := Nat.le_one_iff_eq_zero_or_eq_one.1 (hF a ((mem_range.1 ha).trans_le (hb _))) <;> simp [e]
  | @merge k i j F G t _ hF ih =>
    obtain ⟨u, A, v, rfl, rfl, hA, rfl⟩ := split_list len
    obtain ⟨g⟩ := ih (n + 2) (u ++ ([(.inr (fresh n), true)] ++ v)) (by simp; omega) (next hl (by simp [mem]))
    refine g.step (fun ys => t (ys.getD 0 0) (ys.getD 1 0) (ys.getD 2 0)) (sub n) (hr n) (by simp) (by simp [hA])
      (by simp) (by simp [mem]) hl fun us hu as ha vs hv => ?_
    have ha := below_of_mem hb ha
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 (ha.1.trans hA)
    simp only [sum_words_cons, sum_words_nil, hf]
    exact hF us vs (below_of_mem hb hu) (below_of_mem hb hv) a (ha.2 a (by simp)) b (ha.2 b (by simp))
  | @split k i j F G t _ hF ih =>
    obtain ⟨u, A, v, rfl, rfl, hA, rfl⟩ := split_list len
    obtain ⟨g⟩ := ih (n + 2) (u ++ ([(.inr (fresh n), true), (.inr (fresh (n + 1)), true)] ++ v)) (by simp; omega)
      (next hl (by simp [mem]))
    refine g.step (fun ys => t (ys.getD 0 0) (ys.getD 2 0) (ys.getD 1 0)) (sub n) (hr n) (by simp) (by simp [hA])
      (by simp [inj.eq_iff]) (by simp [mem]) hl fun us hu as ha vs hv => ?_
    have ha := below_of_mem hb ha
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 (ha.1.trans hA)
    simp only [sum_words_cons, sum_words_nil, hf]
    exact hF us vs (below_of_mem hb hu) (below_of_mem hb hv) a (ha.2 a (by simp))

end GaussianFoundations.Seed.Draw

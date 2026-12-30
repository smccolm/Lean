-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Surface.FillingIncidence

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

variable {W W' α : Type}

/-- Construction for lookup chain used in `Seed.Universal.flux_nil`, `Seed.Universal.flux_cons`. -/
def flux (f : W → ℤ) (v : List (Port W)) : ℤ := (v.map fun d => if d.2 then f d.1 else -f d.1).sum

@[simp] lemma flux_nil (f : W → ℤ) : flux f [] = 0 := rfl

@[simp] lemma flux_cons (f : W → ℤ) (d v) : flux f (d :: v) = (if d.2 then f d.1 else -f d.1) + flux f v := rfl

@[simp] lemma flux_zero_eq_zero (v : List (Port W)) : flux (fun _ => 0) v = 0 := by simp [flux]

lemma flux_map_eq_flux_comp (f : W' → ℤ) (g : W → W') (v : List (Port W)) :
    flux f (v.map (Prod.map g id)) = flux (fun e => f (g e)) v := by rw [flux, List.map_map]; rfl

lemma paired_iff_sum_flux_eq_zero {G : Net W} : Paired G ↔ ∀ f, (G.map (flux f)).sum = 0 := by
  have e (f : W → ℤ) : (G.map (flux f)).sum = ((allPorts G).map fun d => if d.2 then f d.1 else -f d.1).sum := by
    rw [allPorts, Multiset.map_bind, Multiset.sum_bind]; rfl
  simp only [e]
  refine ⟨fun hG f => ?_, fun H => Surface.paired_iff.2 fun ⟨e, s⟩ => ?_⟩
  · let g : Port W → ℤ := fun d => if d.2 then f d.1 else 0
    have : (fun d : Port W => if d.2 then f d.1 else -f d.1) = fun d => g d - (g ∘ mate) d := by
      ext ⟨e, s⟩; cases s <;> simp [g]
    rw [this, Multiset.sum_map_sub, ← Multiset.map_map, hG, sub_self]
  · have k (A : Multiset (Port W)) : (A.map fun d => if d.2 then (if e = d.1 then (1 : ℤ) else 0) else
        -if e = d.1 then 1 else 0).sum = A.count (e, true) - A.count (e, false) := by
      induction A using Multiset.induction with
      | empty => simp
      | cons d A ih => obtain ⟨e', _ | _⟩ := d <;> simp [ih, Multiset.count_cons] <;> ring
    have := (k _).symm.trans (H fun e' => if e = e' then 1 else 0)
    cases s <;> simp only [mate_mk, Bool.not_false, Bool.not_true] <;> omega

/-- Construction for lookup chain used in `Seed.Universal.prev_le`, `Seed.Universal.telescope`. -/
def prev (X : Finset (ℕ × ℕ)) (u : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (u, n) ∈ X then n + 1 else prev X u n

lemma prev_le (X u n) : prev X u n ≤ n := by induction n <;> grind [prev]

lemma telescope {X : Finset (ℕ × ℕ)} {T : Finset ℕ} {J : ℕ} (hX : ∀ e ∈ X, e.1 ∈ T ∧ e.2 ≤ J)
    (hJ : ∀ u ∈ T, (u, J) ∈ X) (g : ℕ → ℕ → ℤ) :
    ∑ e ∈ X, (g e.1 (e.2 + 1) - g e.1 (prev X e.1 e.2)) = ∑ u ∈ T, (g u (J + 1) - g u 0) := by
  have key (u n) : ∑ i ∈ range n, (if (u, i) ∈ X then g u (i + 1) - g u (prev X u i) else 0) =
      g u (prev X u n) - g u 0 := by
    induction n with
    | zero => simp [prev]
    | succ n ih => rw [sum_range_succ, ih, prev]; split_ifs <;> ring
  have : X = (T ×ˢ range (J + 1)).filter (· ∈ X) := by
    ext e; simpa [Nat.lt_succ_iff] using hX e
  rw [sum_congr this fun _ _ => rfl, sum_filter, sum_product]
  exact sum_congr rfl fun u hu => by rw [key, prev, ite_eq_left (hJ u hu)]

lemma chain_unique {R : Finset α} {T : Finset ℕ} {J : ℕ} (U P I : α → ℕ) (hR : ∀ a ∈ R, P a ≤ I a)
    (H : ∀ g : ℕ → ℕ → ℤ, ∑ a ∈ R, (g (U a) (I a + 1) - g (U a) (P a)) = ∑ u ∈ T, (g u (J + 1) - g u 0)) :
    (∀ a ∈ R, U a ∈ T ∧ P a = prev (R.image fun a => (U a, I a)) (U a) (I a)) ∧
      ∀ u ∈ T, ∃ a ∈ R, U a = u ∧ J ≤ I a := by
  have key (u n) : #{a ∈ R | U a = u ∧ P a ≤ n ∧ n ≤ I a} = if u ∈ T ∧ n ≤ J then 1 else 0 := by
    rw [card_filter]; zify
    convert H fun v m => if v = u ∧ n < m then 1 else 0 using 1
    · exact sum_congr rfl fun a ha => by have := hR a ha; split_ifs <;> omega
    · simp [ite_and]
  have ex {u n} (hu : u ∈ T) (hn : n ≤ J) : ∃ a ∈ R, U a = u ∧ P a ≤ n ∧ n ≤ I a := by
    rw [← filter_nonempty_iff, ← card_pos, key]; simp [hu, hn]
  have mem {a} (ha : a ∈ R) : U a ∈ T ∧ I a ≤ J := by
    by_contra e
    exact filter_eq_empty_iff.1 (card_eq_zero.1 ((key (U a) (I a)).trans (ite_eq_right e))) ha ⟨rfl, hR a ha, le_rfl⟩
  have uniq {a b} (n) (ha : a ∈ R) (hb : b ∈ R) (e : U b = U a) (a1 : P a ≤ n) (a2 : n ≤ I a) (b1 : P b ≤ n)
      (b2 : n ≤ I b) : a = b :=
    card_le_one.1 ((key (U a) n).le.trans (by split_ifs <;> omega)) a (mem_filter.2 ⟨ha, rfl, a1, a2⟩) b
      (mem_filter.2 ⟨hb, e, b1, b2⟩)
  refine ⟨fun a ha => ⟨(mem ha).1, ?_⟩, fun u hu => ?_⟩
  · suffices ∀ n, P a ≤ n → n ≤ I a → P a = prev (R.image fun a => (U a, I a)) (U a) n from this _ (hR a ha) le_rfl
    intro n
    induction n with
    | zero => simp +contextual [prev]
    | succ n ih =>
      intro h1 h2
      simp only [prev, mem_image, Prod.mk.injEq]
      split_ifs with e
      · obtain ⟨b, hb, e, rfl⟩ := e
        by_contra
        obtain rfl := uniq (I b) ha hb e (by omega) (by omega) (hR b hb) le_rfl
        omega
      · obtain ⟨b, hb, e', b1, b2⟩ := ex (n := n) (mem ha).1 (by have := (mem ha).2; omega)
        have : I b ≠ n := fun h => e ⟨b, hb, e', h⟩
        obtain rfl := uniq (n + 1) ha hb e' h1 h2 (by omega) (by omega)
        exact ih b1 b2
  · obtain ⟨a, ha, e, -, h⟩ := ex hu le_rfl
    exact ⟨a, ha, e, h⟩

end GaussianFoundations.Seed.Universal

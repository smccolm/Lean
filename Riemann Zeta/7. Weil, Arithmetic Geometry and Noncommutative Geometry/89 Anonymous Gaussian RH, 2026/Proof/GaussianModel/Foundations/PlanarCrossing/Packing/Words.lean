-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Packing.Line

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

/-- `if p < R.deg a ∧ R.side a p = σ then R.word a p + 1 else 0`, as used in `Seed.Pack.count_emit`, `Seed.Pack.bag_slot`. -/
def emit (R : Report) (σ : Bool) (a p : ℕ) : ℕ := if p < R.deg a ∧ R.side a p = σ then R.word a p + 1 else 0

/-- Construction for words used in `Seed.Pack.count_spread`, `Seed.Pack.bag_slot`. -/
def spread (R : Report) (V : ℕ) (σ : Bool) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  ∑ j ∈ range V, if f j ≠ 0 ∧ j ≤ p then emit R σ (f j - 1) (p - j) else 0

/-- Construction for words used in `Seed.Pack.bag_slot`, `Seed.Pack.delivered_iff`. -/
def slot (S : System) (h V : ℕ) (σ : Bool) (i : ℕ) (s : ℕ → ℕ) (u : ℕ) (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j < 6 then 2 * (j + 6 * (i + 2 ^ h * s j)) + 1
  else 2 * if j - 6 < V then emit S.node σ u (j - 6) else spread S.item V σ f (j - 6 - V)

/-- `∑ j ∈ range n, {g j}`, as used in `Seed.Pack.mem_bag`, `Seed.Pack.map_bag`. -/
def bag (n : ℕ) (g : ℕ → ℕ) : Multiset ℕ := ∑ j ∈ range n, {g j}

variable {R : Report} {σ : Bool} {a M V w h : ℕ} {f : ℕ → ℕ} {S : System}

lemma count_bag (n z : ℕ) (g : ℕ → ℕ) : (bag n g).count z = ∑ j ∈ range n, if z = g j then 1 else 0 := by
  simp only [bag, Multiset.count_sum', Multiset.count_singleton]

lemma mem_bag {n z : ℕ} {g : ℕ → ℕ} : z ∈ bag n g ↔ ∃ j < n, z = g j := by simp [bag, Multiset.mem_sum]

lemma map_bag (n : ℕ) (g φ : ℕ → ℕ) : (bag n g).map φ = bag n fun j => φ (g j) :=
  map_sum (Multiset.mapAddMonoidHom φ) _ _

lemma card_bag (n : ℕ) (g : ℕ → ℕ) : (bag n g).card = n := by simp [bag]

/-- `(R.ports a : Multiset (Port ℕ)).count (w, σ)`, as used in `Seed.Pack.count_emit`, `Seed.Pack.count_spread`. -/
def numPorts (R : Report) (w : ℕ) (σ : Bool) (a : ℕ) : ℕ := (R.ports a : Multiset (Port ℕ)).count (w, σ)

lemma count_emit (hM : R.deg a ≤ M) : (bag M (emit R σ a)).count (w + 1) = numPorts R w σ a := by
  have : (R.ports a : Multiset (Port ℕ)) = (range (R.deg a)).val.map fun j => (R.word a j, R.side a j) := rfl
  rw [numPorts, this, Multiset.count_map, count_bag, ← card_filter, ← filter_val, card_val]
  congr 1; ext p
  simp only [mem_filter, mem_range, emit, Prod.mk.injEq]
  grind

lemma count_spread (hd : ∀ j < V, f j ≠ 0 → j + R.deg (f j - 1) ≤ M)
    (hf : ∀ j < V, ∀ k < j, f j ≠ 0 → f k ≠ 0 → k + R.deg (f k - 1) ≤ j) :
    (bag M (spread R V σ f)).count (w + 1) = ∑ j ∈ range V, opt (numPorts R w σ) (f j) := by
  let g j p := if f j ≠ 0 ∧ j ≤ p then emit R σ (f j - 1) (p - j) else 0
  have key (p) : (if w + 1 = spread R V σ f p then 1 else 0) = ∑ j ∈ range V, if w + 1 = g j p then 1 else 0 := by
    change (if w + 1 = ∑ j ∈ range V, g j p then 1 else 0) = _
    by_cases h : ∃ j ∈ range V, g j p ≠ 0
    · obtain ⟨j, hj, h⟩ := h
      have : ∀ k ∈ range V, k ≠ j → g k p = 0 := fun k hk ne => by
        have := hf j (mem_range.1 hj) k
        have := hf k (mem_range.1 hk) j
        simp only [g, emit] at h ⊢
        grind
      rw [sum_eq_single_of_mem j hj this, sum_eq_single_of_mem j hj fun k hk ne => by simp [this k hk ne]]
    · push Not at h
      rw [sum_eq_zero h, sum_eq_zero fun j hj => by simp [h j hj]]; simp
  simp only [count_bag, key]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  by_cases fj : f j = 0
  · simp [g, opt, fj]
  have := hd j (mem_range.1 hj) fj
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ M by omega)
  rw [opt, ite_eq_right fj, ← count_emit (M := M) (by omega), count_bag, sum_range_add, sum_eq_zero, zero_add]
  · exact sum_congr rfl fun p _ => by simp [g, fj]
  · intro p hp; simp [g, (mem_range.1 hp).not_ge]

lemma bag_slot (i u : ℕ) (s : ℕ → ℕ) : bag (6 + (V + M)) (slot S h V σ i s u f) =
    (bag 6 fun j => j + 6 * (i + 2 ^ h * s j)).map (2 * · + 1) +
      (bag V (emit S.node σ u) + bag M (spread S.item V σ f)).map (2 * ·) := by
  rw [Multiset.map_add, map_bag, map_bag, map_bag, bag, sum_range_add, sum_range_add]
  refine congrArg₂ _ ?_ (congrArg₂ _ ?_ ?_) <;> refine sum_congr rfl fun j hj => ?_ <;> simp [slot, mem_range.1 hj]

lemma odd_even_iff (A B A' B' : Multiset ℕ) :
    A.map (2 * · + 1) + B.map (2 * ·) = A'.map (2 * · + 1) + B'.map (2 * ·) ↔ A = A' ∧ B = B' := by
  refine ⟨fun e => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have key (A B : Multiset ℕ) (z : ℕ) : (A.map (2 * · + 1) + B.map (2 * ·)).count (2 * z) = B.count z := by
    rw [Multiset.count_add, Multiset.count_map_eq_count' (2 * ·) _ (fun _ _ => by simp), Multiset.count_eq_zero.2,
      zero_add]
    simp only [Multiset.mem_map]; omega
  obtain rfl : B = B' := Multiset.ext.2 fun z => by rw [← key A, e, key]
  exact ⟨Multiset.map_injective (fun _ _ => by simp) (add_right_cancel e), rfl⟩

lemma ext_succ {A B : Multiset ℕ} (hc : A.card = B.card) : A = B ↔ ∀ w, A.count (w + 1) = B.count (w + 1) := by
  refine ⟨by rintro rfl; simp, fun h => ?_⟩
  rcases le_total (A.count 0) (B.count 0) with h0 | h0
  · exact Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun | 0 => h0 | w + 1 => (h w).le) hc.ge
  · exact (Multiset.eq_of_le_of_card_le (Multiset.le_iff_count.2 fun | 0 => h0 | w + 1 => (h w).ge) hc.le).symm

lemma chain_iff {J : ℕ} (s s' : ℕ → ℕ → ℕ) :
    ∑ i ∈ range J, bag 6 (fun j => j + 6 * ((i + 1) % J + J * s' i j)) =
      ∑ i ∈ range J, bag 6 (fun j => j + 6 * (i + J * s i j)) ↔ ∀ i < J, ∀ c < 6, s ((i + 1) % J) c = s' i c := by
  constructor
  · intro e i hi c hc
    have : c + 6 * ((i + 1) % J + J * s' i c) ∈ ∑ i ∈ range J, bag 6 (fun j => j + 6 * (i + J * s i j)) :=
      e ▸ Multiset.mem_sum.2 ⟨i, mem_range.2 hi, mem_bag.2 ⟨c, hc, rfl⟩⟩
    obtain ⟨k, hk, h⟩ := Multiset.mem_sum.1 this
    obtain ⟨d, hd, h⟩ := mem_bag.1 h
    obtain rfl : c = d := by omega
    have h : (i + 1) % J + J * s' i c = k + J * s k c := by omega
    have hk : (i + 1) % J = k := by simpa [Nat.mod_eq_of_lt (mem_range.1 hk)] using congrArg (· % J) h
    rw [hk] at h ⊢
    exact Nat.eq_of_mul_eq_mul_left (n := J) (by omega) (by omega)
  · intro h
    let F i := bag 6 fun j => j + 6 * (i + J * s i j)
    trans ∑ i ∈ range J, F ((i + 1) % J)
    · exact sum_congr rfl fun i hi => sum_congr rfl fun c hc => by simp only [h i (mem_range.1 hi) c (mem_range.1 hc)]
    cases J with
    | zero => rfl
    | succ J =>
      rw [sum_range_succ, sum_range_succ' _ J, Nat.mod_self]
      exact congrArg (· + F 0) (sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (by simpa using hi)])

lemma delivered_iff (s s' f : ℕ → ℕ → ℕ) (u : ℕ → ℕ) (hu : ∀ i, S.node.deg (u i) ≤ V)
    (hd : ∀ i < 2 ^ h, ∀ j < V, f i j ≠ 0 → j + S.item.deg (f i j - 1) ≤ M)
    (hf : ∀ i < 2 ^ h, ∀ j < V, ∀ k < j, f i j ≠ 0 → f i k ≠ 0 → k + S.item.deg (f i k - 1) ≤ j) :
    ∑ i ∈ range (2 ^ h), bag (6 + (V + M)) (slot S h V true ((i + 1) % 2 ^ h) (s' i) (u i) (f i)) =
      ∑ i ∈ range (2 ^ h), bag (6 + (V + M)) (slot S h V false i (s i) (u i) (f i)) ↔
    (∀ i < 2 ^ h, ∀ c < 6, s ((i + 1) % 2 ^ h) c = s' i c) ∧ ∀ w,
      ∑ i ∈ range (2 ^ h), (numPorts S.node w true (u i) + ∑ j ∈ range V, opt (numPorts S.item w true) (f i j)) =
      ∑ i ∈ range (2 ^ h), (numPorts S.node w false (u i) + ∑ j ∈ range V, opt (numPorts S.item w false) (f i j)) := by
  have m (φ : ℕ → ℕ) (F : ℕ → Multiset ℕ) : ∑ i ∈ range (2 ^ h), (F i).map φ = (∑ i ∈ range (2 ^ h), F i).map φ :=
    (map_sum (Multiset.mapAddMonoidHom φ) _ _).symm
  have c (σ w) : (∑ i ∈ range (2 ^ h), (bag V (emit S.node σ (u i)) + bag M (spread S.item V σ (f i)))).count (w + 1) =
      ∑ i ∈ range (2 ^ h), (numPorts S.node w σ (u i) + ∑ j ∈ range V, opt (numPorts S.item w σ) (f i j)) := by
    rw [Multiset.count_sum']
    refine sum_congr rfl fun i hi => ?_
    rw [Multiset.count_add, count_emit (hu i), count_spread (hd i (mem_range.1 hi)) (hf i (mem_range.1 hi))]
  simp only [bag_slot]
  rw [sum_add_distrib, sum_add_distrib, m, m, m, m, odd_even_iff, chain_iff, ext_succ (by simp [card_bag])]
  simp only [c]

lemma paired_iff (G : Net ℕ) : Paired G ↔ ∀ w, (allPorts G).count (w, true) = (allPorts G).count (w, false) := by
  have (d : Port ℕ) : ((allPorts G).map mate).count d = (allPorts G).count (mate d) := by
    simpa using Multiset.count_map_eq_count' mate (allPorts G) mate_injective (mate d)
  simp only [Paired, Multiset.ext, this]
  exact ⟨fun h w => h (w, false), fun h => fun | (w, false) => h w | (w, true) => (h w).symm⟩

lemma count_allPorts (s : Finset ℕ) (F : ℕ → List (Port ℕ)) (d : Port ℕ) :
    (allPorts (s.val.map F)).count d = ∑ a ∈ s, (F a : Multiset (Port ℕ)).count d := by
  rw [allPorts, Multiset.count_bind, Multiset.map_map]; rfl

end GaussianFoundations.Seed.Pack

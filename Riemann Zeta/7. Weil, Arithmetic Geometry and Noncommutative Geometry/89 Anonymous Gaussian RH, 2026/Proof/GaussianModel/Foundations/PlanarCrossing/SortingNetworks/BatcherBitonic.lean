-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

namespace GaussianFoundations.Seed.Sorting

open Finset

/-- `if d then max x y else min x y`, as used in `Seed.Sorting.layer_low`, `Seed.Sorting.layer_high`. -/
def pick (d : Bool) (x y : ℕ) : ℕ := if d then max x y else min x y

/-- Construction for batcher bitonic used in `Seed.Sorting.layer_lt`, `Seed.Sorting.layer_low`. -/
def layer (j k : ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p.testBit j then pick (!(p - 2 ^ j).testBit k) (f (p - 2 ^ j)) (f p) else pick (p.testBit k) (f p) (f (p + 2 ^ j))

variable {H j k p : ℕ} {f g : ℕ → ℕ}

lemma testBit_up : (p + 2 ^ j).testBit j = !p.testBit j := by rw [add_comm, Nat.testBit_two_pow_add_eq]

lemma exists_down (h : p.testBit j = true) : ∃ q, q.testBit j = false ∧ p = q + 2 ^ j := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.ge_two_pow_of_testBit h)
  exact ⟨q, by simpa [testBit_up] using h, rfl⟩

lemma up_lt (hj : j < H) (hp : p < 2 ^ H) (h : p.testBit j = false) : p + 2 ^ j < 2 ^ H := by
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hj
  rw [show 2 ^ (j + e + 1) = 2 * 2 ^ e * 2 ^ j by ring, ← Nat.div_lt_iff_lt_mul (by positivity)] at hp ⊢
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not] at h
  rw [Nat.add_div_right _ (by positivity)]
  omega

lemma layer_low (h : p.testBit j = false) : layer j k f p = pick (p.testBit k) (f p) (f (p + 2 ^ j)) := by
  simp [layer, h]

lemma layer_high (h : p.testBit j = false) : layer j k f (p + 2 ^ j) = pick (!p.testBit k) (f p) (f (p + 2 ^ j)) := by
  simp [layer, testBit_up, h]

lemma layer_lt {m : ℕ} (h : ∀ p, f p < m) : layer j k f p < m := by
  unfold layer pick; split_ifs <;> simp [h]

/-- Predicate for batcher bitonic used in `Seed.Sorting.step_iff`. -/
def Step (H j k : ℕ) (f g : ℕ → ℕ) : Prop :=
  ∀ p < 2 ^ H, p.testBit j = false →
    g p = pick (p.testBit k) (f p) (f (p + 2 ^ j)) ∧ g (p + 2 ^ j) = pick (!p.testBit k) (f p) (f (p + 2 ^ j))

lemma step_iff (hj : j < H) {f' : ℕ → ℕ} (hf : ∀ p < 2 ^ H, f p = f' p) :
    Step H j k f g ↔ ∀ p < 2 ^ H, g p = layer j k f' p := by
  constructor
  · intro h p hp
    cases hb : p.testBit j
    · rw [layer_low hb, (h p hp hb).1, hf p hp, hf _ (up_lt hj hp hb)]
    · obtain ⟨q, hq, rfl⟩ := exists_down hb
      have := Nat.lt_of_add_right_lt hp
      rw [layer_high hq, (h q this hq).2, hf q this, hf _ hp]
  · intro h p hp hb
    have := up_lt hj hp hb
    rw [h p hp, h _ this, hf p hp, hf _ this]
    exact ⟨layer_low hb, layer_high hb⟩

/-- `∑ p ∈ range N, {f p}`, as used in `Seed.Sorting.bag_run`, `Seed.Sorting.bag_layer`. -/
def bag (N : ℕ) (f : ℕ → ℕ) : Multiset ℕ := ∑ p ∈ range N, {f p}

lemma bag_eq_pairs (hj : j < H) (f : ℕ → ℕ) :
    bag (2 ^ H) f = ∑ p ∈ range (2 ^ H) with p.testBit j = false, ({f p} + {f (p + 2 ^ j)}) := by
  rw [bag, ← sum_filter_add_sum_filter_not _ fun p => p.testBit j = false, sum_add_distrib]
  congr 1
  symm
  refine sum_bij (fun p _ => p + 2 ^ j) ?_ (by simp) ?_ (by simp)
  · simp only [mem_filter, mem_range]
    exact fun p hp => ⟨up_lt hj hp.1 hp.2, by simp [testBit_up, hp.2]⟩
  · simp only [mem_filter, mem_range, Bool.not_eq_false]
    intro p hp
    obtain ⟨q, hq, rfl⟩ := exists_down hp.2
    exact ⟨q, ⟨Nat.lt_of_add_right_lt hp.1, hq⟩, rfl⟩

lemma bag_layer (hj : j < H) : bag (2 ^ H) (layer j k f) = bag (2 ^ H) f := by
  rw [bag_eq_pairs hj, bag_eq_pairs hj]
  refine sum_congr rfl fun p hp => ?_
  have hb := (mem_filter.1 hp).2
  rw [layer_low hb, layer_high hb]
  rcases le_total (f p) (f (p + 2 ^ j)) with h | h <;> cases p.testBit k <;>
    simp [pick, h, -Multiset.singleton_add] <;> exact add_comm _ _

/-- Predicate for batcher bitonic used in `Seed.Sorting.run_merger`, `Seed.Sorting.Bitonic.halve`. -/
def Bitonic (n : ℕ) (S : ℕ → Prop) : Prop :=
  ∃ l r, (∀ i < n, S i ↔ l ≤ i ∧ i < r) ∨ ∀ i < n, S i ↔ i < l ∨ r ≤ i

lemma Bitonic.halve {n : ℕ} {S A B : ℕ → Prop} (h : Bitonic (n * 2) S) (hA : ∀ i < n, A i ↔ S i ∧ S (i + n))
    (hB : ∀ i < n, B i ↔ S i ∨ S (i + n)) : Bitonic n A ∧ Bitonic n B ∧ ∀ i < n, ∀ i' < n, A i → B i' := by
  obtain ⟨l, r, h | h⟩ := h
  all_goals
    replace hA := fun i hi => (hA i hi).trans (and_congr (h i (by omega)) (h (i + n) (by omega)))
    replace hB := fun i hi => (hB i hi).trans (or_congr (h i (by omega)) (h (i + n) (by omega)))
    refine ⟨?_, ?_, fun i hi i' hi' => by rw [hA i hi, hB i' hi']; omega⟩
  · exact ⟨l, r - n, .inl fun i hi => by rw [hA i hi]; omega⟩
  · by_cases r ≤ n
    · exact ⟨l, r, .inl fun i hi => by rw [hB i hi]; omega⟩
    by_cases n ≤ l
    · exact ⟨l - n, r - n, .inl fun i hi => by rw [hB i hi]; omega⟩
    · exact ⟨r - n, l, .inr fun i hi => by rw [hB i hi]; omega⟩
  · by_cases r ≤ n
    · exact ⟨l, r, .inr fun i hi => by rw [hA i hi]; omega⟩
    by_cases n ≤ l
    · exact ⟨l - n, r - n, .inr fun i hi => by rw [hA i hi]; omega⟩
    · exact ⟨r - n, l, .inl fun i hi => by rw [hA i hi]; omega⟩
  · exact ⟨l, r - n, .inr fun i hi => by rw [hB i hi]; omega⟩

/-- `∀ i i', i ≤ i' → i' < n → S i → S i'`, as used in `Seed.Sorting.run_merger`, `Seed.Sorting.run_sorter`. -/
def Rising (n : ℕ) (S : ℕ → Prop) : Prop := ∀ i i', i ≤ i' → i' < n → S i → S i'

lemma Rising.exists {n : ℕ} {S : ℕ → Prop} (h : Rising n S) : ∃ m ≤ n, ∀ i < n, S i ↔ m ≤ i := by
  classical
  have e : ∃ m, m = n ∨ S m := ⟨n, .inl rfl⟩
  refine ⟨Nat.find e, Nat.find_le (.inl rfl), fun i hi => ⟨fun hS => Nat.find_le (.inr hS), fun hm => ?_⟩⟩
  exact h _ _ hm hi ((Nat.find_spec e).resolve_left (by omega))

/-- `if d then x < c else c ≤ x`, as used in `Seed.Sorting.run_merger`, `Seed.Sorting.run_sorter`. -/
def Beyond (c : ℕ) (d : Bool) (x : ℕ) : Prop := if d then x < c else c ≤ x

/-- Construction for batcher bitonic used in `Seed.Sorting.bag_run`, `Seed.Sorting.run_merger`. -/
def run (l : List (ℕ × ℕ)) (f : ℕ → ℕ) : ℕ → ℕ := l.foldl (fun f q => layer q.1 q.2 f) f

/-- Construction for batcher bitonic used in `Seed.Sorting.run_merger`, `Seed.Sorting.mem_merger`. -/
def merger (k : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => (j, k) :: merger k j

lemma testBit_block {i u : ℕ} (hi : i < 2 ^ j) : (2 ^ j * u + i).testBit j = decide (u % 2 = 1) := by
  simp [Nat.testBit_two_pow_mul_add _ hi]

lemma run_merger (c : ℕ) (d : Bool) (u : ℕ) (hd : ∀ i < 2 ^ j, (2 ^ j * u + i).testBit k = d)
    (h : Bitonic (2 ^ j) fun i => Beyond c d (f (2 ^ j * u + i))) :
    (Rising (2 ^ j) fun i => Beyond c d (run (merger k j) f (2 ^ j * u + i))) ∧
      ∀ i < 2 ^ j, ∃ i' < 2 ^ j, Beyond c d (run (merger k j) f (2 ^ j * u + i)) ↔ Beyond c d (f (2 ^ j * u + i')) := by
  induction j generalizing f u with
  | zero => exact ⟨fun i i' _ _ h => by rwa [show i' = i by omega], fun i hi => ⟨i, hi, .rfl⟩⟩
  | succ j ih =>
    have e0 (i) : 2 ^ (j + 1) * u + i = 2 ^ j * (2 * u) + i := by ring
    have e1 (i) : 2 ^ j * (2 * u + 1) + i = 2 ^ j * (2 * u) + (i + 2 ^ j) := by ring
    simp only [e0] at hd h ⊢
    rw [pow_succ] at hd h ⊢
    have hb (i) (hi : i < 2 ^ j) : (2 ^ j * (2 * u) + i).testBit j = false := by simp [testBit_block hi]
    set a := 2 ^ j * (2 * u)
    have hA : ∀ i < 2 ^ j, Beyond c d (layer j k f (a + i)) ↔
        Beyond c d (f (a + i)) ∧ Beyond c d (f (a + (i + 2 ^ j))) := fun i hi => by
      rw [layer_low (hb i hi), hd i (by omega), add_assoc]; cases d <;> simp [Beyond, pick]
    have hB : ∀ i < 2 ^ j, Beyond c d (layer j k f (a + (i + 2 ^ j))) ↔
        Beyond c d (f (a + i)) ∨ Beyond c d (f (a + (i + 2 ^ j))) := fun i hi => by
      rw [← add_assoc, layer_high (hb i hi), hd i (by omega)]; cases d <;> simp [Beyond, pick]
    obtain ⟨bA, bB, hAB⟩ := h.halve hA hB
    obtain ⟨rA, vA⟩ := ih (f := layer j k f) (2 * u) (fun i hi => hd i (by omega)) bA
    have := ih (f := layer j k f) (2 * u + 1)
    simp only [e1] at this
    obtain ⟨rB, vB⟩ := this (fun i hi => hd _ (by omega)) bB
    have cs (i) (hi : i < 2 ^ j * 2) : i < 2 ^ j ∨ ∃ q < 2 ^ j, i = q + 2 ^ j :=
      (lt_or_ge _ _).imp_right fun _ => ⟨i - 2 ^ j, by omega, by omega⟩
    rw [show run (merger k (j + 1)) f = run (merger k j) (layer j k f) from rfl]
    constructor
    · intro i i' le lt hi
      obtain lt' | ⟨q', hq', rfl⟩ := cs i' lt
      · exact rA i i' le lt' hi
      obtain lt' | ⟨q, hq, rfl⟩ := cs i (by omega)
      · obtain ⟨x, hx, ex⟩ := vA i lt'
        obtain ⟨y, hy, ey⟩ := vB q' hq'
        exact ey.2 (hAB x hx y hy (ex.1 hi))
      · exact rB q q' (by omega) hq' hi
    · intro i lt
      obtain lt' | ⟨q, hq, rfl⟩ := cs i lt
      · obtain ⟨x, hx, ex⟩ := vA i lt'
        by_cases hc : Beyond c d (f (a + x))
        · exact ⟨x + 2 ^ j, by omega, ex.trans ((hA x hx).trans (by simp [hc]))⟩
        · exact ⟨x, by omega, ex.trans ((hA x hx).trans (by simp [hc]))⟩
      · obtain ⟨x, hx, ex⟩ := vB q hq
        by_cases hc : Beyond c d (f (a + x))
        · exact ⟨x, by omega, ex.trans ((hB x hx).trans (by simp [hc]))⟩
        · exact ⟨x + 2 ^ j, by omega, ex.trans ((hB x hx).trans (by simp [hc]))⟩

/-- Construction for batcher bitonic used in `Seed.Sorting.run_sorter`, `Seed.Sorting.mem_sorter`. -/
def sorter : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 => sorter k ++ merger (k + 1) (k + 1)

lemma run_sorter (c k u : ℕ) (f : ℕ → ℕ) :
    Rising (2 ^ k) fun i => Beyond c (u % 2 = 1) (run (sorter k) f (2 ^ k * u + i)) := by
  induction k generalizing u with
  | zero => exact fun i i' _ _ h => by rwa [show i' = i by omega]
  | succ k ih =>
    rw [show run (sorter (k + 1)) f = run (merger (k + 1) (k + 1)) (run (sorter k) f) from List.foldl_append]
    refine (run_merger c _ u (fun i hi => testBit_block hi) ?_).1
    obtain ⟨l, hl, h0⟩ := (ih (2 * u)).exists
    obtain ⟨r, hr, h1⟩ := (ih (2 * u + 1)).exists
    simp [Beyond] at h0 h1
    have key : ∀ i < 2 ^ (k + 1), c ≤ run (sorter k) f (2 ^ (k + 1) * u + i) ↔ l ≤ i ∧ i < 2 ^ k + r := by
      intro i hi
      obtain lt | le := lt_or_ge i (2 ^ k)
      · rw [pow_succ, mul_assoc, h0 i lt]; omega
      · obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le le
        rw [show 2 ^ (k + 1) * u + (2 ^ k + q) = 2 ^ k * (2 * u + 1) + q by ring, ← not_lt, h1 q (by omega)]; omega
    refine ⟨l, 2 ^ k + r, ?_⟩
    by_cases hu : u % 2 = 1
    · exact .inr fun i hi => by have := key i hi; simp [Beyond, hu]; omega
    · exact .inl fun i hi => by simpa only [Beyond, hu, decide_false, Bool.false_eq_true, ite_false] using key i hi

lemma sorter_mono {q : ℕ} (le : p ≤ q) (lt : q < 2 ^ H) : run (sorter H) f p ≤ run (sorter H) f q := by
  simpa [Beyond] using run_sorter (run (sorter H) f p) H 0 f p q le lt

lemma mem_merger {q : ℕ × ℕ} (h : q ∈ merger k j) : q.1 < j ∧ q.2 = k := by
  induction j <;> grind [merger]

lemma mem_sorter {q : ℕ × ℕ} (h : q ∈ sorter H) : q.1 < H ∧ q.2 ≤ H := by
  induction H with
  | zero => cases h
  | succ H ih => rcases List.mem_append.1 h with h | h <;> [have := ih h; have := mem_merger h] <;> omega

lemma length_merger : (merger k j).length = j := by induction j <;> simp [merger, *]

lemma length_sorter : (sorter H).length ≤ H ^ 2 := by
  induction H with
  | zero => rfl
  | succ H ih => rw [sorter, List.length_append, length_merger]; nlinarith

lemma bag_run {l : List (ℕ × ℕ)} (h : ∀ q ∈ l, q.1 < H) : bag (2 ^ H) (run l f) = bag (2 ^ H) f := by
  induction l generalizing f with
  | nil => rfl
  | cons q l ih => rw [List.forall_mem_cons] at h; exact (ih h.2).trans (bag_layer h.1)

lemma bag_eq_list (N : ℕ) (f : ℕ → ℕ) : bag N f = ((List.range N).map f : List ℕ) := by
  induction N with
  | zero => rfl
  | succ N ih => rw [bag, sum_range_succ, ← bag, ih, List.range_succ, List.map_append]; rfl

theorem bag_eq_iff : bag (2 ^ H) f = bag (2 ^ H) g ↔ ∀ p < 2 ^ H, run (sorter H) f p = run (sorter H) g p := by
  rw [← bag_run (f := f) fun _ h => (mem_sorter h).1, ← bag_run (f := g) fun _ h => (mem_sorter h).1]
  refine ⟨fun h => ?_, fun h => sum_congr rfl fun p hp => by rw [h p (mem_range.1 hp)]⟩
  rw [bag_eq_list, bag_eq_list, Multiset.coe_eq_coe] at h
  have s (f) : ((List.range (2 ^ H)).map (run (sorter H) f)).Pairwise (· ≤ ·) :=
    List.pairwise_map.2 (List.pairwise_le_range.imp_of_mem fun _ hq le => sorter_mono le (List.mem_range.1 hq))
  simpa using h.eq_of_pairwise' (s f) (s g)

end GaussianFoundations.Seed.Sorting

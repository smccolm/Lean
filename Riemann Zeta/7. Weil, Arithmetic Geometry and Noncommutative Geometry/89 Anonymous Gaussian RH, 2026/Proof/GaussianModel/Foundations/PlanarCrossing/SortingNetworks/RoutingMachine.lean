-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Machines
import GaussianModel.Foundations.PlanarCrossing.SortingNetworks.BatcherBitonic

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Sorting

/-- `x / 2 ^ (s * e) % 2 ^ s`, as used in `Seed.Sorting.testBit_digit`, `Seed.Sorting.digit_mod_two_pow`. -/
def dig (s x e : ℕ) : ℕ := x / 2 ^ (s * e) % 2 ^ s

lemma testBit_digit (s x e k : ℕ) : (dig s x e).testBit k = (decide (k < s) && x.testBit (k + s * e)) := by
  simp [dig, Nat.testBit_div_two_pow]

lemma digit_mod_two_pow {s x e n : ℕ} (h : e < n) : dig s (x % 2 ^ (s * n)) e = dig s x e := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < s <;> simp [testBit_digit, hk]
  intro _; nlinarith

lemma mod_eq_of_digit_eq {s x y n : ℕ} (h : ∀ e < n, dig s x e = dig s y e) : x % 2 ^ (s * n) = y % 2 ^ (s * n) := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    rw [mul_add_one, pow_add, Nat.mod_mul, Nat.mod_mul, ih fun e he => h e (by omega)]
    exact congrArg (_ + _ * ·) (h n (by omega))

lemma sum_lt {s n : ℕ} {f : ℕ → ℕ} (h : ∀ e, f e < 2 ^ s) : ∑ e ∈ range n, f e * 2 ^ (s * e) < 2 ^ (s * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, mul_add_one, pow_add]; nlinarith [Nat.mul_le_mul_right (2 ^ (s * n)) (h n)]

lemma digit_sum_mul_two_pow {s n e : ℕ} {f : ℕ → ℕ} (h : ∀ e, f e < 2 ^ s) (he : e < n) :
    dig s (∑ e ∈ range n, f e * 2 ^ (s * e)) e = f e := by
  induction n, he using Nat.le_induction with
  | base =>
    rw [sum_range_succ, dig, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (sum_lt h), zero_add,
      Nat.mod_eq_of_lt (h e)]
  | succ n hn ih => rw [← digit_mod_two_pow hn, sum_range_succ, Nat.add_mul_mod_self_right, digit_mod_two_pow hn, ih]

/-- `((sorter H).getD (m / 2) (0, 0)).1`, as used in `Seed.Sorting.axis_sense`, `Seed.Sorting.short_axis`. -/
def axis (H m : ℕ) : ℕ := ((sorter H).getD (m / 2) (0, 0)).1

/-- `((sorter H).getD (m / 2) (0, 0)).2`, as used in `Seed.Sorting.axis_sense`, `Seed.Sorting.short_sense`. -/
def sense (H m : ℕ) : ℕ := ((sorter H).getD (m / 2) (0, 0)).2

lemma axis_sense {H : ℕ} (hH : 0 < H) (m : ℕ) : axis H m < H ∧ sense H m ≤ H := by
  unfold axis sense
  obtain h | h := lt_or_ge (m / 2) (sorter H).length
  · rw [List.getD_eq_getElem _ _ h]; exact mem_sorter (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; exact ⟨hH, hH.le⟩

/-- Construction for routing machine used in `Seed.Sorting.rows_lt`, `Seed.Sorting.rows_eq`. -/
def rows (H : ℕ) (f g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | 1 => g
  | m + 2 => layer (axis H m) (sense H m) (rows H f g m)

lemma rows_lt {H b : ℕ} {f g : ℕ → ℕ} (hf : ∀ p, f p < b) (hg : ∀ p, g p < b) : ∀ m p, rows H f g m p < b
  | 0, p => hf p
  | 1, p => hg p
  | m + 2, _ => layer_lt (rows_lt hf hg m)

lemma rows_eq {H D : ℕ} (f g : ℕ → ℕ) (hD : D ≤ (sorter H).length) :
    rows H f g (2 * D) = run ((sorter H).take D) f ∧ rows H f g (2 * D + 1) = run ((sorter H).take D) g := by
  induction D with
  | zero => exact ⟨rfl, rfl⟩
  | succ D ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hD : D < _ := hD
    rw [List.take_succ_eq_append_getElem hD]
    change rows H f g (2 * D + 2) = _ ∧ rows H f g (2 * D + 1 + 2) = _
    simp only [rows, h0, h1, run, List.foldl_append]
    simp [axis, sense, show (2 * D + 1) / 2 = D by omega, hD]

/-- Conditions for routing machine with fields `ends`, `step`. See `Seed.Sorting.passes_iff`. -/
structure Passes (H R : ℕ) (f g : ℕ → ℕ) (F : ℕ → ℕ → ℕ) : Prop where
  ends : ∀ p < 2 ^ H, F 0 p = f p ∧ F 1 p = g p ∧ F (2 * (sorter H).length) p = F (2 * (sorter H).length + 1) p
  step : ∀ m < R - 2, Step H (axis H m) (sense H m) (F m) (F (m + 2))

lemma passes_iff {H R : ℕ} {f g : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hH : 0 < H) (hR : 2 * H ^ 2 + 2 ≤ R) :
    Passes H R f g F ↔ bag (2 ^ H) f = bag (2 ^ H) g ∧ ∀ m < R, ∀ p < 2 ^ H, F m p = rows H f g m p := by
  have hl := length_sorter (H := H)
  have e := rows_eq f g (le_refl (sorter H).length)
  rw [List.take_length] at e
  rw [bag_eq_iff, ← e.1, ← e.2]
  constructor
  · intro h
    have key (m) : m < R → ∀ p < 2 ^ H, F m p = rows H f g m p := by
      induction m using Nat.twoStepInduction with
      | zero => exact fun _ p hp => (h.ends p hp).1
      | one => exact fun _ p hp => (h.ends p hp).2.1
      | more m ih _ => exact fun hm => (step_iff (axis_sense hH m).1 (ih (by omega))).1 (h.step m (by omega))
    exact ⟨fun p hp => by rw [← key _ (by omega) p hp, ← key _ (by omega) p hp, (h.ends p hp).2.2], key⟩
  · rintro ⟨h, key⟩
    refine ⟨fun p hp => ⟨key 0 (by omega) p hp, key 1 (by omega) p hp, ?_⟩, fun m hm => ?_⟩
    · rw [key _ (by omega) p hp, key _ (by omega) p hp, h p hp]
    · exact (step_iff (axis_sense hH m).1 (key m (by omega))).2 (key (m + 2) (by omega))

variable (M : Post) (h β s R : ℕ)

/-- Predicate for routing machine used in `Seed.Sorting.deliver`. -/
def Check (u a z q : ℕ) : Prop :=
  (dig s a q = M.send u (a / 2 ^ (s * (2 ^ β * R))) q ∧ dig s a (q + 2 ^ β) = M.recv u (a / 2 ^ (s * (2 ^ β * R))) q ∧
    dig s a (q + 2 ^ β * (2 * (sorter (h + β)).length)) = dig s a (q + 2 ^ β * (2 * (sorter (h + β)).length + 1))) ∧
  ∀ m < R - 2,
    let p := u % 2 ^ h + 2 ^ h * q
    let j := axis (h + β) m
    let d := p.testBit (sense (h + β) m)
    let a' := if j < h then dig (s * (2 ^ β * R)) z j else a
    let q' := (p + 2 ^ j) / 2 ^ h
    p.testBit j = false →
      dig s a (q + 2 ^ β * (m + 2)) = pick d (dig s a (q + 2 ^ β * m)) (dig s a' (q' + 2 ^ β * m)) ∧
      dig s a' (q' + 2 ^ β * (m + 2)) = pick (!d) (dig s a (q + 2 ^ β * m)) (dig s a' (q' + 2 ^ β * m))

/-- Construction for routing machine used in `Seed.Sorting.value_deliver`, `Seed.Sorting.valid_iff_sorting`. -/
def deliver : Machine where
  len := s * (2 ^ β * R) + M.len
  sign a := M.sign (a / 2 ^ (s * (2 ^ β * R)))
  share a := M.share (a / 2 ^ (s * (2 ^ β * R)))
  ok u a z := decide (M.ok u (a / 2 ^ (s * (2 ^ β * R))) ∧ ∀ q < 2 ^ β, Check M h β s R u a z q)

/-- Construction for routing machine used in `Seed.Sorting.spread`. -/
def home (p : ℕ) : Fin (2 ^ h) := ⟨p % 2 ^ h, Nat.mod_lt _ (by positivity)⟩

/-- `φ (home h p) (p / 2 ^ h)`, as used in `Seed.Sorting.bag_spread`, `Seed.Sorting.spread_place`. -/
def spread (φ : Fin (2 ^ h) → ℕ → ℕ) (p : ℕ) : ℕ := φ (home h p) (p / 2 ^ h)

variable {M h β s R}

lemma spread_place (φ : Fin (2 ^ h) → ℕ → ℕ) (i : Fin (2 ^ h)) (q : ℕ) : spread h φ (i + 2 ^ h * q) = φ i q := by
  unfold spread; congr 1
  · simp [home, Nat.mod_eq_of_lt i.2]
  · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt i.2, zero_add]

lemma forall_lt_mul {J V : ℕ} {P : ℕ → Prop} : (∀ p < J * V, P p) ↔ ∀ i < J, ∀ q < V, P (i + J * q) := by
  refine ⟨fun H i hi q hq => H _ (by nlinarith), fun H p hp => ?_⟩
  rw [← Nat.mod_add_div p J]
  exact H _ (Nat.mod_lt _ (Nat.pos_of_lt_mul_right hp)) _ (Nat.div_lt_of_lt_mul hp)

lemma forall_place {P : ℕ → Prop} : (∀ p < 2 ^ (h + β), P p) ↔ ∀ i : Fin (2 ^ h), ∀ q < 2 ^ β, P (i + 2 ^ h * q) := by
  rw [pow_add, forall_lt_mul, Fin.forall_iff]

lemma bag_spread (φ : Fin (2 ^ h) → ℕ → ℕ) :
    bag (2 ^ (h + β)) (spread h φ) = ∑ i, ∑ q ∈ range (2 ^ β), ({φ i q} : Multiset ℕ) := by
  rw [sum_comm, bag, pow_add]
  induction 2 ^ β with
  | zero => rfl
  | succ V ih =>
    rw [mul_add_one, sum_range_add, ih, sum_range_succ, sum_range (n := 2 ^ h)]
    simp only [add_comm (2 ^ h * V), spread_place]

lemma view_eq (a : Fin (2 ^ h) → ℕ) (i : Fin (2 ^ h)) {j q m : ℕ} (hm : m < R)
    (hp : i + 2 ^ h * q + 2 ^ j < 2 ^ (h + β)) :
    dig s (if j < h then dig (s * (2 ^ β * R))
      (∑ r ∈ range h, a (neighbour i r) % 2 ^ (s * (2 ^ β * R)) * 2 ^ (s * (2 ^ β * R) * r)) j else a i)
      ((i + 2 ^ h * q + 2 ^ j) / 2 ^ h + 2 ^ β * m) =
    spread h (fun i q => dig s (a i) (q + 2 ^ β * m)) (i + 2 ^ h * q + 2 ^ j) := by
  have e : home h (i + 2 ^ h * q + 2 ^ j) = neighbour i j := by simp [home, neighbour, add_right_comm _ (2 ^ h * q)]
  rw [pow_add] at hp
  have := Nat.div_lt_of_lt_mul hp
  rw [spread, e]
  split_ifs with hj
  · rw [digit_sum_mul_two_pow (fun _ => Nat.mod_lt _ (by positivity)) hj, digit_mod_two_pow]
    linarith [Nat.mul_le_mul_left (2 ^ β) (show m + 1 ≤ R from hm)]
  · obtain ⟨c, hc⟩ := pow_dvd_pow 2 (not_lt.1 hj)
    simp [neighbour, hc, Nat.mod_eq_of_lt i.2]

lemma input_mod (x : ℕ → ℕ) (i : Fin (2 ^ h)) : input h x i % 2 ^ h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by norm_num) h))]
  simp [Nat.mod_eq_of_lt i.2]

lemma valid_iff_sorting (hh : 0 < h) (x : ℕ → ℕ) (a : Fin (2 ^ h) → ℕ) :
    (∀ i : Fin (2 ^ h), (deliver M h β s R).ok (input h x i) (a i)
      (∑ r ∈ range h, a (neighbour i r) % 2 ^ (s * (2 ^ β * R)) * 2 ^ (s * (2 ^ β * R) * r))) ↔
    (∀ i : Fin (2 ^ h), M.ok (input h x i) (a i / 2 ^ (s * (2 ^ β * R)))) ∧
    Passes (h + β) R (spread h fun i => M.send (input h x i) (a i / 2 ^ (s * (2 ^ β * R))))
      (spread h fun i => M.recv (input h x i) (a i / 2 ^ (s * (2 ^ β * R))))
      fun m => spread h fun i q => dig s (a i) (q + 2 ^ β * m) := by
  have up (m) (i : Fin (2 ^ h)) {q} (hq : q < 2 ^ β) :=
    up_lt (axis_sense (H := h + β) (by omega) m).1 (forall_place.1 (fun _ => id) i q hq)
  simp only [deliver, decide_eq_true_eq, Check, input_mod]
  refine forall_and.trans (and_congr_right' ⟨?_, ?_⟩)
  · refine fun H => ⟨forall_place.2 fun i q hq => ?_, fun m hm => forall_place.2 fun i q hq hb => ?_⟩
    · simpa only [spread_place, mul_zero, add_zero, mul_one] using (H i q hq).1
    · have := (H i q hq).2 m hm hb
      rw [view_eq a i (by omega) (up m i hq hb), view_eq a i (by omega) (up m i hq hb)] at this
      simpa only [spread_place] using this
  · refine fun H i q hq => ⟨?_, fun m hm hb => ?_⟩
    · simpa only [spread_place, mul_zero, add_zero, mul_one] using forall_place.1 H.ends i q hq
    · rw [view_eq a i (by omega) (up m i hq hb), view_eq a i (by omega) (up m i hq hb)]
      simpa only [spread_place] using forall_place.1 (H.step m hm) i q hq hb

theorem value_deliver (hh : 0 < h) (hR : 2 * (h + β) ^ 2 + 2 ≤ R) (hs : ∀ u a j, M.send u a j < 2 ^ s)
    (hr : ∀ u a j, M.recv u a j < 2 ^ s) (x : ℕ → ℕ) :
    (deliver M h β s R).value h (s * (2 ^ β * R)) x = M.value h (2 ^ β) x := by
  have key (a) := (valid_iff_sorting (M := M) (s := s) hh x a).trans (and_congr_right' (passes_iff (by omega) hR))
  simp only [bag_spread, forall_place, spread_place] at key
  rw [Machine.value, Post.value, ← sum_filter, ← sum_filter]
  have hl : 2 ^ (deliver M h β s R).len = 2 ^ (s * (2 ^ β * R)) * 2 ^ M.len := pow_add ..
  refine sum_bij (fun a _ i => ⟨a i / 2 ^ (s * (2 ^ β * R)), Nat.div_lt_of_lt_mul (hl ▸ (a i).2)⟩) ?_ ?_ ?_ fun _ _ => rfl
  · exact fun a ha => mem_filter.2 ⟨mem_univ _, (key _).1 (mem_filter.1 ha).2 |>.imp_right And.left⟩
  · intro a ha b hb e
    replace e (i) : (a i : ℕ) / 2 ^ (s * (2 ^ β * R)) = b i / 2 ^ (s * (2 ^ β * R)) := congrArg Fin.val (congrFun e i)
    have ha := ((key _).1 (mem_filter.1 ha).2).2.2
    have hb := ((key _).1 (mem_filter.1 hb).2).2.2
    simp only [e] at ha
    refine funext fun i => Fin.ext (Nat.ext_div_mod (e i) (mod_eq_of_digit_eq (forall_lt_mul.2 fun q hq m hm => ?_)))
    rw [ha m hm i q hq, hb m hm i q hq]
  · intro a ha
    let F := rows (h + β) (spread h fun i => M.send (input h x i) (a i)) (spread h fun i => M.recv (input h x i) (a i))
    have hF (i : Fin (2 ^ h)) (e) : F (e / 2 ^ β) (i + 2 ^ h * (e % 2 ^ β)) < 2 ^ s :=
      rows_lt (fun _ => hs ..) (fun _ => hr ..) ..
    have (i : Fin (2 ^ h)) : ∃ b : Fin (2 ^ (deliver M h β s R).len), (b : ℕ) / 2 ^ (s * (2 ^ β * R)) = a i ∧
        ∀ q < 2 ^ β, ∀ m < R, dig s b (q + 2 ^ β * m) = F m (i + 2 ^ h * q) := by
      have lt := sum_lt (n := 2 ^ β * R) (hF i)
      have eq := forall_lt_mul.1 fun e => digit_sum_mul_two_pow (n := 2 ^ β * R) (e := e) (hF i)
      generalize ∑ e ∈ range (2 ^ β * R), F (e / 2 ^ β) (i + 2 ^ h * (e % 2 ^ β)) * 2 ^ (s * e) = c at lt eq
      refine ⟨⟨c + 2 ^ (s * (2 ^ β * R)) * a i, hl ▸ forall_lt_mul.1 (fun _ => id) c lt _ (a i).2⟩, ?_, fun q hq m hm => ?_⟩
      · rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt lt, zero_add]
      · rw [← digit_mod_two_pow (forall_lt_mul.1 (fun _ => id) q hq m hm), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt,
          eq q hq m hm, Nat.add_mul_div_left _ _ (by positivity)]
        simp [Nat.div_eq_of_lt hq, Nat.mod_eq_of_lt hq]
    choose b e hb using this
    refine ⟨b, mem_filter.2 ⟨mem_univ _, (key _).2 ?_⟩, funext fun i => Fin.ext (e i)⟩
    simp only [e]
    exact (mem_filter.1 ha).2.imp_right (⟨·, fun m hm i q hq => hb i q hq m hm⟩)

end GaussianFoundations.Seed.Sorting

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.UniversalSystem.LookupChain

open Finset

noncomputable section

namespace GaussianFoundations.Seed.Universal

variable (h : ℕ)

/-- `u / 2 ^ (h + 3 * h * (8 * j + c)) % 2 ^ (3 * h)`, as used in `Seed.Universal.valid_iff`, `Seed.Universal.field_lt`. -/
def field (u c j : ℕ) : ℕ := u / 2 ^ (h + 3 * h * (8 * j + c)) % 2 ^ (3 * h)

/-- `a % 2 ^ (3 * h)`, as used in `Seed.Universal.item_rowOf_prevOf_nodeOf`, `Seed.Universal.rowOf_prevOf_nodeOf_item`. -/
def nodeOf (a : ℕ) : ℕ := a % 2 ^ (3 * h)
/-- `a / 2 ^ (3 * h) % 2 ^ (3 * h)`, as used in `Seed.Universal.item_rowOf_prevOf_nodeOf`, `Seed.Universal.rowOf_prevOf_nodeOf_item`. -/
def prevOf (a : ℕ) : ℕ := a / 2 ^ (3 * h) % 2 ^ (3 * h)
/-- `a / 2 ^ (3 * h) / 2 ^ (3 * h)`, as used in `Seed.Universal.item_rowOf_prevOf_nodeOf`, `Seed.Universal.rowOf_prevOf_nodeOf_item`. -/
def rowOf (a : ℕ) : ℕ := a / 2 ^ (3 * h) / 2 ^ (3 * h)
/-- `i + 2 ^ (3 * h) * (p + 2 ^ (3 * h) * u)`, as used in `Seed.Universal.item_rowOf_prevOf_nodeOf`, `Seed.Universal.rowOf_prevOf_nodeOf_item`. -/
def item (u p i : ℕ) : ℕ := i + 2 ^ (3 * h) * (p + 2 ^ (3 * h) * u)

/-- `2 * (n + 2 ^ (3 * h) * u)`, as used in `Seed.Universal.node_ports`, `Seed.Universal.system_item_ports`. -/
def link (u n : ℕ) : ℕ := 2 * (n + 2 ^ (3 * h) * u)

/-- `(i + c) % 2 ^ h + 2 ^ h * (c / 2 ^ h)`, as used in `Seed.Universal.shift_enc_gp`, `Seed.Universal.exists_table`. -/
def shift (i c : ℕ) : ℕ := (i + c) % 2 ^ h + 2 ^ h * (c / 2 ^ h)

/-- `if i < 2 ^ h then min 3 (field h u 0 1) else 0`, as used in `Seed.Universal.system`, `Seed.Universal.tilePorts`. -/
def tileDeg (u i : ℕ) : ℕ := if i < 2 ^ h then min 3 (field h u 0 1) else 0

/-- `u % 2 ^ h + 2 ^ h * (3 * (2 * k + u / 2 ^ k % 2))`, as used in `Seed.Universal.system`, `Seed.Universal.nodePorts`. -/
def inputWord (u k : ℕ) : ℕ := u % 2 ^ h + 2 ^ h * (3 * (2 * k + u / 2 ^ k % 2))

/-- Construction for system used in `Seed.Universal.system_item_ports`, `Seed.Universal.system_item_count`. -/
def system : System where
  valid a := rowOf h a < 2 ^ h ^ 3 ∧ prevOf h a ≤ nodeOf h a ∧
    (nodeOf h a = 2 ^ h ∨ nodeOf h a < 2 ^ h ∧ field h (rowOf h a) 0 0 = 1)
  key a := a
  item :=
    { deg a := tileDeg h (rowOf h a) (nodeOf h a) + 2
      word a j := if j = 0 then link h (rowOf h a) (prevOf h a) else if j = 1 then link h (rowOf h a) (nodeOf h a + 1)
        else 2 * shift h (nodeOf h a) (field h (rowOf h a) 1 (j - 2)) + 1
      side a j := j = 1 ∨ 2 ≤ j ∧ field h (rowOf h a) 2 (j - 2) = 1
      plus a j := if nodeOf h a < 2 ^ h then field h (rowOf h a) 3 j else 0
      minus a j := if nodeOf h a < 2 ^ h then field h (rowOf h a) 4 j else 0 }
  node :=
    { deg _ := h ^ 3 + 2
      word u j := if j = 0 then link h u (2 ^ h + 1) else if j = 1 then link h u 0 else 2 * inputWord h u (j - 2) + 1
      side _ j := j = 1
      plus u j := field h u 5 j
      minus u j := field h u 6 j }

/-- Construction for system used in `Seed.Universal.paired_split`, `Seed.Universal.system_item_ports`. -/
def tilePorts (u i : ℕ) : List (Port ℕ) :=
  (List.range (tileDeg h u i)).map fun j => (shift h i (field h u 1 j), field h u 2 j = 1)

/-- Construction for system used in `Seed.Universal.node_ports`, `Seed.Universal.paired_split`. -/
def nodePorts (u : ℕ) : List (Port ℕ) := (List.range (h ^ 3)).map fun k => (inputWord h u k, false)

/-- Construction for system used in `Seed.Universal.system_item_count`, `Seed.Universal.exists_uses`. -/
def counters (u c : ℕ) : Counter := fun j => if j < h then field h u c j - field h u (c + 1) j else 0

/-- `(range (2 ^ h)).image (input h x)`, as used in `Seed.Universal.sum_table`, `Seed.Universal.paired_split`. -/
def table (x : ℕ → ℕ) : Finset ℕ := (range (2 ^ h)).image (input h x)

lemma system_item_ports (a) : (system h).item.ports a =
    (link h (rowOf h a) (prevOf h a), false) :: (link h (rowOf h a) (nodeOf h a + 1), true) ::
      (tilePorts h (rowOf h a) (nodeOf h a)).map (Prod.map (2 * · + 1) id) := by
  simp [Report.ports, system, tilePorts, List.range_succ_eq_map]

lemma node_ports (u) : (system h).node.ports u =
    (link h u (2 ^ h + 1), false) :: (link h u 0, true) :: (nodePorts h u).map (Prod.map (2 * · + 1) id) := by
  simp [Report.ports, system, nodePorts, List.range_succ_eq_map]

lemma system_item_count (a) : (system h).item.count h a = if nodeOf h a < 2 ^ h then counters h (rowOf h a) 3 else 0 := by
  ext j; split_ifs with e <;> simp [Report.count, system, counters, e]

lemma item_rowOf_prevOf_nodeOf (a) : item h (rowOf h a) (prevOf h a) (nodeOf h a) = a := by
  simp only [item, rowOf, prevOf, nodeOf, Nat.mod_add_div]

variable {h} {x : ℕ → ℕ}

lemma valid_iff {a} : (system h).valid a ↔ rowOf h a < 2 ^ h ^ 3 ∧ prevOf h a ≤ nodeOf h a ∧
    (nodeOf h a = 2 ^ h ∨ nodeOf h a < 2 ^ h ∧ field h (rowOf h a) 0 0 = 1) := decide_eq_true_iff

lemma room (hh : 1 ≤ h) : 2 ^ h + 1 < 2 ^ (3 * h) := by
  have : 2 ^ (h + 2) ≤ 2 ^ (3 * h) := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at this
  have := Nat.two_pow_pos h
  omega

lemma cons_mod {a q : ℕ} (b) (ha : a < q) : (a + q * b) % q = a := by simp [Nat.mod_eq_of_lt ha]

lemma cons_div {a q : ℕ} (b) (ha : a < q) : (a + q * b) / q = b := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add]

lemma rowOf_prevOf_nodeOf_item (hh : 1 ≤ h) (u) {p i} (hp : p ≤ i) (hi : i ≤ 2 ^ h) :
    rowOf h (item h u p i) = u ∧ prevOf h (item h u p i) = p ∧ nodeOf h (item h u p i) = i := by
  have a : i < 2 ^ (3 * h) := by have := room hh; omega
  simp only [rowOf, prevOf, nodeOf, item, cons_mod _ a, cons_div _ a, cons_mod _ (hp.trans_lt a),
    cons_div _ (hp.trans_lt a), and_self]

lemma input_mod {i} (hi : i < 2 ^ h) : input h x i % 2 ^ h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow three_ne_zero h)), cons_mod _ hi]

lemma sum_table {M : Type} [AddCommMonoid M] (f : ℕ → M) : ∑ u ∈ table h x, f u = ∑ i ∈ range (2 ^ h), f (input h x i) :=
  sum_image fun i hi j hj e => by rw [← input_mod (x := x) (mem_range.1 hi), e, input_mod (mem_range.1 hj)]

lemma paired_split (hh : 1 ≤ h) {R : Finset ℕ} (hR : ∀ a ∈ R, (system h).valid a) :
    Paired (((Multiset.range (2 ^ h)).map fun i => (system h).node.ports (input h x i)) +
      R.val.map (system h).item.ports) ↔
    (∀ g : ℕ → ℕ → ℤ, ∑ a ∈ R, (g (rowOf h a) (nodeOf h a + 1) - g (rowOf h a) (prevOf h a)) =
      ∑ u ∈ table h x, (g u (2 ^ h + 1) - g u 0)) ∧
    ∀ f, ∑ i ∈ range (2 ^ h), flux f (nodePorts h (input h x i)) +
      ∑ a ∈ R, flux f (tilePorts h (rowOf h a) (nodeOf h a)) = 0 := by
  simp only [paired_iff_sum_flux_eq_zero, Multiset.map_add, Multiset.sum_add, Multiset.map_map, ← range_val, sum_map_val,
    Function.comp_apply, system_item_ports, node_ports, flux_cons, flux_map_eq_flux_comp, sum_table, sum_add_distrib, sum_sub_distrib,
    Bool.false_eq_true, ite_true, ite_false, sum_neg_distrib]
  refine ⟨fun H => ⟨fun g => ?_, fun f => ?_⟩, fun ⟨H, H'⟩ f => ?_⟩
  · obtain ⟨f, f0, f1⟩ : ∃ f : ℕ → ℤ, (∀ z, f (2 * z + 1) = 0) ∧ ∀ u, ∀ n ≤ 2 ^ h + 1, f (link h u n) = g u n := by
      refine ⟨fun z => if z % 2 = 0 then g (z / 2 / 2 ^ (3 * h)) (z / 2 % 2 ^ (3 * h)) else 0, by simp, fun u n hn => ?_⟩
      have := hn.trans_lt (room hh)
      simp only [link, Nat.mul_mod_right, Nat.mul_div_cancel_left _ two_pos, ite_true, cons_mod _ this, cons_div _ this]
    have a := H f
    have b := sum_congr rfl fun a ha => f1 (rowOf h a) (prevOf h a) (by have := valid_iff.1 (hR a ha); omega)
    have c := sum_congr rfl fun a ha => f1 (rowOf h a) (nodeOf h a + 1) (by have := valid_iff.1 (hR a ha); omega)
    simp only [f0, flux_zero_eq_zero, sum_const_zero, f1 _ _ le_rfl, f1 _ _ (Nat.zero_le _)] at a
    linarith
  · simpa [link, Nat.mul_add_div] using H fun z => if z % 2 = 0 then 0 else f (z / 2)
  · linarith [H fun u n => f (link h u n), H' fun z => f (2 * z + 1)]

end GaussianFoundations.Seed.Universal

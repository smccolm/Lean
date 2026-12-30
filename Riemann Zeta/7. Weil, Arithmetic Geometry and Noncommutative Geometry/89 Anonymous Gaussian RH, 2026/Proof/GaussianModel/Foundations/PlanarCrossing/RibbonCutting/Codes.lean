-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Defs

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Narrow

open Division

variable {W Q a b : ℕ}

lemma fld_lt (W a i : ℕ) : fld W a i < 2 ^ W := Nat.mod_lt _ (by positivity)

lemma fld_zero (W a : ℕ) : fld W a 0 = a % 2 ^ W := by simp [fld]

lemma fld_succ (W a i : ℕ) : fld W a (i + 1) = fld W (a / 2 ^ W) i := by
  rw [fld, fld, Nat.div_div_eq_div_mul, mul_add_one, pow_add, mul_comm]

lemma fld_ext (ha : a < 2 ^ (W * Q)) (hb : b < 2 ^ (W * Q)) (h : ∀ i < Q, fld W a i = fld W b i) : a = b := by
  induction Q generalizing a b with
  | zero => simp_all
  | succ Q ih =>
    rw [mul_add_one, pow_add, ← Nat.div_lt_iff_lt_mul (by positivity)] at ha hb
    exact Nat.ext_div_mod (ih ha hb fun i hi => by simpa only [fld_succ] using h (i + 1) (by omega))
      (by simpa only [fld_zero] using h 0 (by omega))

lemma exists_fld (Q : ℕ) (f : ℕ → ℕ) (h : ∀ i < Q, f i < 2 ^ W) : ∃ a < 2 ^ (W * Q), ∀ i < Q, fld W a i = f i := by
  induction Q generalizing f with
  | zero => simp
  | succ Q ih =>
    obtain ⟨a, ha, e⟩ := ih (fun i => f (i + 1)) fun i hi => h _ (by omega)
    have h0 := h 0 (by omega)
    refine ⟨f 0 + 2 ^ W * a, by rw [mul_add_one, pow_add]; nlinarith, ?_⟩
    rintro (_ | i) hi
    · simp [fld_zero, Nat.mod_eq_of_lt h0]
    · rw [fld_succ, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h0, zero_add, e i (by omega)]

/-- Predicate for codes used in `Seed.Narrow.IsCode.val`, `Seed.Narrow.mem_decode`. -/
def IsCode (W Q a : ℕ) : Prop :=
  a < 2 ^ (W * (Q + 1)) ∧ fld W a 0 ≤ Q ∧
    (∀ i < Q, ∀ j < Q, j < i → i < fld W a 0 → fld W a (j + 1) < fld W a (i + 1)) ∧
    ∀ i < Q, fld W a 0 ≤ i → fld W a (i + 1) = 0

/-- Construction for codes used in `Seed.Narrow.IsCode.val`, `Seed.Narrow.IsCode.sorted`. -/
def members (W a : ℕ) : List ℕ := (List.range (fld W a 0)).map fun i => fld W a (i + 1)

/-- `if IsCode W Q a then (members W a).toFinset else ∅`, as used in `Seed.Narrow.mem_decode`, `Seed.Narrow.sum_decode`. -/
def decode (W Q a : ℕ) : Finset ℕ := if IsCode W Q a then (members W a).toFinset else ∅

lemma IsCode.sorted (h : IsCode W Q a) : (members W a).Pairwise (· < ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have := h.2.1
  simp [members] at hj ⊢
  exact h.2.2.1 j (by omega) i (by omega) hij hj

lemma IsCode.val (h : IsCode W Q a) : (decode W Q a).val = members W a := by
  rw [decode, ite_eq_left h, List.toFinset_val, List.Nodup.dedup (h.sorted.imp ne_of_lt)]

lemma IsCode.inj (ha : IsCode W Q a) (hb : IsCode W Q b) (h : decode W Q a = decode W Q b) : a = b := by
  have e : members W a = members W b := ha.sorted.eq_of_mem_iff hb.sorted fun x => by
    simpa [decode, ha, hb] using Finset.ext_iff.1 h x
  have e0 : fld W a 0 = fld W b 0 := by simpa [members] using congrArg List.length e
  refine fld_ext ha.1 hb.1 ?_
  rintro (_ | i) hi
  · exact e0
  by_cases c : i < fld W b 0
  · simp only [members, e0, List.map_inj_left, List.mem_range] at e; exact e i c
  · rw [ha.2.2.2 i (by omega) (by omega), hb.2.2.2 i (by omega) (by omega)]

lemma exists_code (hQ : Q < 2 ^ W) {X : Finset ℕ} (hX : X.card ≤ Q) (h : ∀ x ∈ X, x < 2 ^ W) :
    ∃ a, IsCode W Q a ∧ decode W Q a = X := by
  obtain ⟨l, hl, rfl⟩ : ∃ l : List ℕ, l.Pairwise (· < ·) ∧ l.toFinset = X :=
    ⟨X.sort, X.sortedLT_sort.pairwise, by simp⟩
  rw [List.toFinset_card_of_nodup (hl.imp ne_of_lt)] at hX
  obtain ⟨a, ha, e⟩ := exists_fld (W := W) (Q + 1) (fun i => (l.length :: l).getD i 0) (by
    rintro (_ | i) -
    · exact hX.trans_lt hQ
    by_cases c : i < l.length
    · simpa [c] using h l[i] (by simp)
    · simp [c])
  have e0 : fld W a 0 = l.length := e 0 (by omega)
  have e1 (i) (hi : i < l.length) : fld W a (i + 1) = l[i] := by simpa [hi] using e (i + 1) (by omega)
  have : IsCode W Q a := by
    refine ⟨ha, e0 ▸ hX, fun i _ j _ hj hi => ?_, fun i hi c => ?_⟩
    · rw [e1 i (by omega), e1 j (by omega)]; exact List.pairwise_iff_getElem.1 hl _ _ _ _ hj
    · rw [e0] at c; simpa [c] using e (i + 1) (by omega)
  refine ⟨a, this, ?_⟩
  rw [decode, ite_eq_left this]
  congr 1
  exact List.ext_getElem (by simp [members, e0]) fun i _ hi => by simp [members, e1 i hi]

lemma mem_decode {x : ℕ} : x ∈ decode W Q a ↔ ∃ i < Q, (IsCode W Q a ∧ i < fld W a 0) ∧ fld W a (i + 1) = x := by
  by_cases h : IsCode W Q a <;> simp [decode, h, members]
  exact exists_congr fun i => (and_iff_right_of_imp fun c => c.1.trans_le h.2.1).symm

lemma sum_decode (f : ℕ → ℕ) :
    ∑ x ∈ decode W Q a, f x = ∑ i ∈ range Q, if IsCode W Q a ∧ i < fld W a 0 then f (fld W a (i + 1)) else 0 := by
  by_cases h : IsCode W Q a
  · rw [← sum_filter, sum_eq_multiset_sum, h.val, show (range Q).filter _ = range (fld W a 0) by
      have := h.2.1; ext; simp [h]; omega]
    simp only [members, Multiset.map_coe, List.map_map]; rfl
  · simp [decode, h]

lemma forall_decode (P : ℕ → Prop) :
    (∀ x ∈ decode W Q a, P x) ↔ ∀ i < Q, IsCode W Q a ∧ i < fld W a 0 → P (fld W a (i + 1)) := by
  simp only [mem_decode]; grind

lemma exists_decode (P : ℕ → Prop) :
    (∃ x ∈ decode W Q a, P x) ↔ ∃ i < Q, (IsCode W Q a ∧ i < fld W a 0) ∧ P (fld W a (i + 1)) := by
  simp only [mem_decode]
  exact ⟨fun ⟨_, ⟨i, a, b, e⟩, c⟩ => ⟨i, a, b, e ▸ c⟩, fun ⟨i, a, b, c⟩ => ⟨_, ⟨i, a, b, rfl⟩, c⟩⟩

end GaussianFoundations.Seed.Narrow

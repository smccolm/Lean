-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Machines

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Circ

variable (M : Machine) (h w w' : ℕ) (half : Bool)

/-- Predicate for frame used in `Seed.Circ.nodeWeight`, `Seed.Circ.Accepts`. -/
def Says (X a f : ℕ) : Prop :=
  ∀ r < h, ∀ p < w', (X.testBit (h ^ 3 + 2 * w' * r + p) = true ↔ if p < w then a.testBit p = true else f = 1)

/-- Predicate for frame used in `Seed.Circ.nodeWeight`, `Seed.Circ.Accepts`. -/
def NodeAcceptsInput (X a f : ℕ) : Prop :=
  (X.testBit (h ^ 3 + 2 * w' * 0 + (2 * w' - 1 - w)) = true ↔ f = 1) ∧ if f = 1 then half = true ∧ a = 0 else
    M.ok (X % 2 ^ h ^ 3) a (∑ r ∈ range h,
      (∑ p ∈ range w, 2 ^ p * (X.testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r)) = true

/-- Construction for frame used in `Seed.Circ.nodeWeight`, `Seed.Circ.Accepts`. -/
def expo (X a f : ℕ) : ℕ := if f = 1 then if X % 2 ^ h ^ 3 % 2 ^ h = 0 then 1 else 0 else M.share a

/-- `if f = 1 then 0 else M.sign a % 2`, as used in `Seed.Circ.nodeWeight`, `Seed.Circ.Accepts`. -/
def parity (a f : ℕ) : ℕ := if f = 1 then 0 else M.sign a % 2

variable {M h w w' half} {x : ℕ → ℕ}

/-- Construction for frame used in `Seed.Circ.legNumber_mod`, `Seed.Circ.legNumber_other`. -/
def legNumber (x : ℕ → ℕ) (y : Setting h w') (i : Fin (2 ^ h)) : ℕ :=
  Nat.ofBits fun k : Fin (numLegs h w') => nodeBits x y i k

lemma legNumber_mod (y : Setting h w') (i) : legNumber x y i % 2 ^ h ^ 3 = input h x i := by
  rw [show input h x i = input h x i % 2 ^ h ^ 3 by simp [input]]
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < h ^ 3
  · simp [legNumber, nodeBits, hk, show k < numLegs h w' from hk.trans_le (Nat.le_add_right _ _)]
  · simp [hk]

lemma ribbon_place {r p : ℕ} (hr : r < h) (hp : p < 2 * w') : h ^ 3 + 2 * w' * r + p < numLegs h w' ∧
    ¬ h ^ 3 + 2 * w' * r + p < h ^ 3 ∧ (h ^ 3 + 2 * w' * r + p - h ^ 3) / (2 * w') = r ∧
    (h ^ 3 + 2 * w' * r + p - h ^ 3) % (2 * w') = p :=
  ⟨by unfold numLegs; nlinarith [Nat.mul_le_mul_left w' (Nat.succ_le_of_lt hr)], by omega,
    (Nat.div_mod_unique (by omega)).2 ⟨by omega, hp⟩⟩

lemma testBit_legNumber_eq_setting (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
    (legNumber x y i).testBit (h ^ 3 + 2 * w' * r + p) = y i ⟨r, hr⟩ ⟨p, hp⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := ribbon_place (w' := w') (p := p) hr (by omega)
  rw [legNumber, Nat.testBit_ofBits_lt _ _ h1]
  simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true]

lemma legNumber_other (y : Setting h w') (i) {r p : ℕ} (hr : r < h) (hp : p < w') :
    (legNumber x y i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p)) = y (neighbour i r) ⟨r, hr⟩ ⟨p, hp⟩ := by
  obtain ⟨h1, h2, h3, h4⟩ := ribbon_place (w' := w') (p := 2 * w' - 1 - p) hr (by omega)
  rw [legNumber, Nat.testBit_ofBits_lt _ _ h1]
  simp only [nodeBits, h2, h3, h4, hr, hp, ite_false, dite_true, dite_false, show ¬ 2 * w' - 1 - p < w' by omega,
    show 2 * w' - 1 - (2 * w' - 1 - p) = p by omega]

lemma sum_bits (a w : ℕ) : ∑ p ∈ range w, 2 ^ p * (a.testBit p).toNat = a % 2 ^ w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]

variable (M h w w' half) in
/-- Construction for frame used in `Seed.Circ.sum_nodeWeight`, `Seed.Circ.sum_settings`. -/
def nodeWeight (X a f : ℕ) : ℝ :=
  if Says h w w' X a f ∧ NodeAcceptsInput M h w w' half X a f then (-1) ^ parity M a f * 2⁻¹ ^ expo M h X a f else 0

lemma sum_settings (hh : 1 ≤ h) (hw : w < w') (a f : Fin (2 ^ h) → ℕ) :
    ∑ y : Setting h w', ∏ i, nodeWeight M h w w' half (legNumber x y i) (a i) (f i) =
    ∏ i : Fin (2 ^ h), if (f (neighbour i 0) = 1 ↔ f i = 1) then
      if f i = 1 then if half ∧ a i = 0 then if i = 0 then 2⁻¹ else 1 else 0 else
      if M.ok (input h x i) (a i) (∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r)) then M.wt (a i) else 0
    else 0 := by
  let y₀ : Setting h w' := fun i _ p => if p.1 < w then (a i).testBit p else decide (f i = 1)
  have hsays (y : Setting h w') (i) : Says h w w' (legNumber x y i) (a i) (f i) ↔ y i = y₀ i := by
    simp only [Says, funext_iff, Fin.forall_iff]
    refine forall₄_congr fun r hr p hp => ?_
    rw [testBit_legNumber_eq_setting y i hr hp, Bool.eq_iff_iff (b := y₀ i ⟨r, hr⟩ ⟨p, hp⟩)]
    simp only [y₀]; split <;> simp
  rw [Fintype.sum_eq_single y₀]
  swap
  · intro y hy
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
    exact prod_eq_zero (mem_univ i) (ite_eq_right fun e => hi ((hsays y i).1 e.1))
  refine prod_congr rfl fun i _ => ?_
  have e1 : ∑ r ∈ range h, (∑ p ∈ range w, 2 ^ p *
      ((legNumber x y₀ i).testBit (h ^ 3 + 2 * w' * r + (2 * w' - 1 - p))).toNat) * 2 ^ (w * r) =
      ∑ r ∈ range h, a (neighbour i r) % 2 ^ w * 2 ^ (w * r) := sum_congr rfl fun r hr => by
    rw [← sum_bits]; congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [legNumber_other y₀ i (mem_range.1 hr) ((mem_range.1 hp).trans hw)]; simp [y₀, mem_range.1 hp]
  have e2 : input h x i % 2 ^ h = i := by
    rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by simp) h)), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt i.2]
  simp only [nodeWeight, hsays, NodeAcceptsInput, expo, parity, e1, legNumber_mod, e2, legNumber_other y₀ i hh hw, true_and]
  by_cases h1 : f i = 1 <;> by_cases h2 : f (neighbour i 0) = 1 <;>
    simp [y₀, h1, h2, Guess.wt, ← neg_one_pow_eq_pow_mod_two]

lemma sum_nodeWeight (hh : 1 ≤ h) (hw : w < w') :
    ∑ y : Setting h w', ∏ i, ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half (legNumber x y i) a f =
      M.value h w x + half.toNat / 2 := by
  simp only [Fintype.prod_sum]
  rw [sum_comm]
  simp only [sum_comm (s := (univ : Finset (Setting h w'))), sum_settings hh hw]
  rw [Fintype.sum_eq_add 0 1 fun e => by simpa using congrFun e 0]
  · congr 1
    · simp [Machine.value, Fintype.prod_ite_zero]; congr!
    · rw [Fintype.sum_eq_single 0]
      · cases half <;> simp
      · intro a ha
        obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
        exact prod_eq_zero (mem_univ i) (by simp [show a i ≠ 0 from hi])
  intro f hf
  refine sum_eq_zero fun a _ => ?_
  obtain ⟨i, hi⟩ : ∃ i, f (neighbour i 0) ≠ f i := by
    by_contra! H
    have (k) (hk : k < 2 ^ h) : f ⟨k, hk⟩ = f 0 := by
      induction k with
      | zero => rfl
      | succ k ih => rw [← ih (by omega), ← H ⟨k, _⟩]; simp [neighbour, Nat.mod_eq_of_lt hk]
    rcases (by omega : f 0 = 0 ∨ f 0 = 1) with e | e
    exacts [hf.1 (funext fun i => (this i i.2).trans e), hf.2 (funext fun i => (this i i.2).trans e)]
  exact prod_eq_zero (mem_univ i) (ite_eq_right (by omega))

end GaussianFoundations.Seed.Circ

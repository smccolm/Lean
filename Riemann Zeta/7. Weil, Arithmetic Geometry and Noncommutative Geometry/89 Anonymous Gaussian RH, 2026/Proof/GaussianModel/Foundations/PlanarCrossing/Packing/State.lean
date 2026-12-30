-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Packing.Line

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack

/-- Structure for state with fields including `S`, `h`, `n`, `V`. See `Seed.Pack.Setup.next_eq`. -/
structure Setup (K : ℕ) where
  /-- Field of `Setup` used by `Seed.Pack.Setup.isOrderedState_iff`, `Seed.Pack.Setup.prefix_eq`. -/
  S : System
  /-- Field of `Setup` used by `Seed.Pack.Setup.next_eq`, `Seed.Pack.Setup.input_lt`. -/
  h : ℕ
  /-- Field of `Setup` used by `Seed.Pack.easy_rank`, `Seed.Pack.easy_next`. -/
  n : ℕ
  /-- Field of `Setup` used by `Seed.Pack.Setup.next_eq`, `Seed.Pack.Setup.gains_eq`. -/
  V : ℕ
  fits : S.Fits h n K V
  h_ge : 16 ≤ h
  n_ge : 16 ≤ n
  n_le : n ≤ h
  V_pos : 0 < V
  V_le : V ≤ h ^ K
  V_le' : V ≤ 2 ^ h

namespace Setup

variable {K : ℕ} (P : Setup K)

/-- `P.h ^ K + P.h ^ 4 + 1`, as used in `Seed.Pack.Setup.canon_lt`, `Seed.Pack.short_W`. -/
def W : ℕ := P.h ^ K + P.h ^ 4 + 1

/-- `P.V * (P.h ^ K + 1) + 4`, as used in `Seed.Pack.Setup.prod_state`, `Seed.Pack.Setup.final_iff_tally`. -/
def T : ℕ := P.V * (P.h ^ K + 1) + 4

/-- Construction for state used in `Seed.Pack.Setup.enc_raw_add_load`, `Seed.Pack.easy_load`. -/
def load (cn ci : ℕ → ℕ → ℕ) (u : ℕ) (g : ℕ → ℕ) : ℕ :=
  enc (P.h ^ 3) P.h fun j => cn u j + ∑ p ∈ range P.V, opt (ci · j) (g (6 + p))

/-- `g 2 + P.load P.S.node.plus P.S.item.plus u g`, as used in `Seed.Pack.Setup.gains_eq`, `Seed.Pack.Setup.final_iff`. -/
def gains (u : ℕ) (g : ℕ → ℕ) : ℕ := g 2 + P.load P.S.node.plus P.S.item.plus u g

/-- `g 3 + P.load P.S.node.minus P.S.item.minus u g`, as used in `Seed.Pack.Setup.gains_eq`, `Seed.Pack.Setup.final_iff`. -/
def losses (u : ℕ) (g : ℕ → ℕ) : ℕ := g 3 + P.load P.S.node.minus P.S.item.minus u g

/-- `fld (P.h ^ 3) a j - fld (P.h ^ 3) b j`, as used in `Seed.Pack.Setup.diff_eq`, `Seed.Pack.Setup.next`. -/
def diff (a b j : ℕ) : ℕ := fld (P.h ^ 3) a j - fld (P.h ^ 3) b j

/-- Predicate for state used in `Seed.Pack.Setup.final_iff`, `Seed.Pack.Setup.prod_state`. -/
def Final (a b : ℕ) : Prop := (∀ j < P.h, fld (P.h ^ 3) b j ≤ fld (P.h ^ 3) a j) ∧ P.diff a b 0 ≤ 2 ^ P.h * P.T

/-- Construction for state used in `Seed.Pack.Setup.next_eq`, `Seed.Pack.Setup.cycle_iff`. -/
def next (u : ℕ) (g : ℕ → ℕ) (c : ℕ) : ℕ :=
  if u % 2 ^ P.h + 1 = 2 ^ P.h then
    if c = 4 then P.diff (P.gains u g) (P.losses u g) 0 else if c = 5 then P.diff (P.gains u g) (P.losses u g) 1 else 0
  else if c = 0 then g 0 + ∑ p ∈ range P.V, size P.S (g (6 + p))
  else if c = 1 then max (g 1) ((range P.V).sup fun p => rank P.S (g (6 + p)))
  else if c = 2 then P.gains u g else if c = 3 then P.losses u g else if c = 4 then g 4 - P.T else 0

/-- Predicate for state used in `Seed.Pack.Setup.isOrderedState_iff`, `Seed.Pack.Setup.Ok`. -/
def IsOrderedState (u : ℕ) (g : ℕ → ℕ) : Prop :=
  ∀ j < P.V, g (6 + j) ≠ 0 → P.S.valid (g (6 + j) - 1) ∧
    g 0 + ∑ p ∈ range j, size P.S (g (6 + p)) = u % 2 ^ P.h * P.V + j ∧
    max (g 1) ((range j).sup fun p => rank P.S (g (6 + p))) ≤ P.S.key (g (6 + j) - 1)

variable (x f : ℕ → ℕ)

/-- Construction for state used in `Seed.Pack.Setup.enc_raw_add_load`, `Seed.Pack.Setup.raw_lt_two_pow`. -/
def raw (cn ci : ℕ → ℕ → ℕ) (i j : ℕ) : ℕ :=
  ∑ k ∈ range i, cn (input P.h x k) j + ∑ p ∈ range (i * P.V), opt (ci · j) (f p)

/-- `enc (P.h ^ 3) P.h (P.raw x f P.S.node.plus P.S.item.plus i)`, as used in `Seed.Pack.Setup.gains_eq`, `Seed.Pack.Setup.final_iff`. -/
def up (i : ℕ) : ℕ := enc (P.h ^ 3) P.h (P.raw x f P.S.node.plus P.S.item.plus i)

/-- `enc (P.h ^ 3) P.h (P.raw x f P.S.node.minus P.S.item.minus i)`, as used in `Seed.Pack.Setup.gains_eq`, `Seed.Pack.Setup.final_iff`. -/
def down (i : ℕ) : ℕ := enc (P.h ^ 3) P.h (P.raw x f P.S.node.minus P.S.item.minus i)

/-- Construction for state used in `Seed.Pack.Setup.state_zero`, `Seed.Pack.Setup.next_eq`. -/
def state (i c : ℕ) : ℕ :=
  if c = 0 then ∑ p ∈ range (i * P.V), size P.S (f p)
  else if c = 1 then (range (i * P.V)).sup fun p => rank P.S (f p)
  else if c = 2 then P.up x f i else if c = 3 then P.down x f i
  else if c = 4 then P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) 0 - i * P.T
  else if i = 0 then P.diff (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) 1 else 0

variable {P x f} {i c : ℕ} {g : ℕ → ℕ} {G : ℕ → ℕ → ℕ}

lemma input_mod (hi : i < 2 ^ P.h) : input P.h x i % 2 ^ P.h = i := by
  rw [input, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (Nat.le_self_pow (by omega) _)), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hi]

lemma input_lt (P : Setup K) (x i) : input P.h x i < 2 ^ P.h ^ 3 := Nat.mod_lt _ (by positivity)

lemma sup_range_add (g : ℕ → ℕ) (a b : ℕ) :
    (range (a + b)).sup g = max ((range a).sup g) ((range b).sup fun p => g (a + p)) := by
  rw [range_add, sup_union, sup_map]; rfl

lemma enc_raw_add_load (cn ci) (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) :
    enc (P.h ^ 3) P.h (P.raw x f cn ci i) + P.load cn ci (input P.h x i) g =
      enc (P.h ^ 3) P.h (P.raw x f cn ci (i + 1)) := by
  rw [load, encode_add]
  congr 1; ext j
  rw [raw, raw, sum_range_succ, Nat.succ_mul, sum_range_add,
    sum_congr rfl fun p hp => congrArg (opt (ci · j)) (hg p (mem_range.1 hp))]
  ring

lemma gains_eq (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) (hs : ∀ c < 4, g c = P.state x f i c) :
    P.gains (input P.h x i) g = P.up x f (i + 1) ∧ P.losses (input P.h x i) g = P.down x f (i + 1) := by
  rw [gains, losses, hs 2 (by omega), hs 3 (by omega)]
  exact ⟨enc_raw_add_load _ _ hg, enc_raw_add_load _ _ hg⟩

lemma prefix_eq (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j)) (hs : ∀ c < 4, g c = P.state x f i c) {j : ℕ}
    (hj : j ≤ P.V) : g 0 + ∑ p ∈ range j, size P.S (g (6 + p)) = ∑ p ∈ range (i * P.V + j), size P.S (f p) ∧
    max (g 1) ((range j).sup fun p => rank P.S (g (6 + p))) = (range (i * P.V + j)).sup fun p => rank P.S (f p) := by
  rw [sum_range_add, sup_range_add, hs 0 (by omega), hs 1 (by omega)]
  exact ⟨congrArg _ (sum_congr rfl fun p hp => by rw [hg p ((mem_range.1 hp).trans_le hj)]),
    congrArg _ (sup_congr rfl fun p hp => by rw [hg p ((mem_range.1 hp).trans_le hj)])⟩

lemma state_zero (hc : c < 4) : P.state x f 0 c = 0 := by
  interval_cases c <;> simp [state, up, down, raw, enc]

lemma next_eq (hi : i < 2 ^ P.h) (hc : c < 6) (hg : ∀ j < P.V, g (6 + j) = f (i * P.V + j))
    (hs : ∀ c < 4, g c = P.state x f i c) (h4 : c = 4 → i + 1 < 2 ^ P.h → g 4 = P.state x f i 4) :
    P.next (input P.h x i) g c = P.state x f ((i + 1) % 2 ^ P.h) c := by
  rw [next, input_mod hi, (gains_eq hg hs).1, (gains_eq hg hs).2, (prefix_eq hg hs le_rfl).1,
    (prefix_eq hg hs le_rfl).2]
  by_cases h : i + 1 = 2 ^ P.h
  · rw [h, Nat.mod_self]
    by_cases h : c < 4
    · rw [state_zero h]; grind
    · interval_cases c <;> first | omega | simp [state]
  · have h' : i + 1 < 2 ^ P.h := by omega
    rw [ite_eq_right h, Nat.mod_eq_of_lt h']
    by_cases e : c = 4
    · simp [e, h4 e h', state, Nat.succ_mul, Nat.sub_sub]
    · simp [e, state, Nat.succ_mul]

lemma cycle_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) :
    (∀ i < 2 ^ P.h, ∀ c < 6, G ((i + 1) % 2 ^ P.h) c = P.next (input P.h x i) (G i) c) ↔
      ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c := by
  have hJ : 0 < 2 ^ P.h := by positivity
  constructor
  · intro H
    obtain ⟨l, hl⟩ : ∃ l, l + 1 = 2 ^ P.h := ⟨2 ^ P.h - 1, by omega⟩
    have hl' : l < 2 ^ P.h := by omega
    have low : ∀ i < 2 ^ P.h, ∀ c < 4, G i c = P.state x f i c := by
      intro i
      induction i with
      | zero =>
        intro _ c hc
        have := H l hl' c (by omega)
        rw [next, input_mod hl', hl, Nat.mod_self] at this
        rw [this, state_zero hc, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_right (by omega)]
      | succ i ih =>
        intro hi c hc
        have hi' : i < 2 ^ P.h := by omega
        have := (H i hi' c (by omega)).trans (next_eq hi' (by omega) (hG i hi') (ih hi') (by omega))
        rwa [Nat.mod_eq_of_lt hi] at this
    intro i
    induction i with
    | zero =>
      intro _ c hc
      have := (H l hl' c hc).trans (next_eq hl' hc (hG l hl') (low l hl') (by omega))
      rwa [hl, Nat.mod_self] at this
    | succ i ih =>
      intro hi c hc
      have hi' : i < 2 ^ P.h := by omega
      have := (H i hi' c hc).trans (next_eq hi' hc (hG i hi') (low i hi') fun _ _ => ih hi' 4 (by omega))
      rwa [Nat.mod_eq_of_lt hi] at this
  · intro H i hi c hc
    rw [H _ (Nat.mod_lt _ hJ) c hc,
      next_eq hi hc (hG i hi) (fun c hc => H i hi c (by omega)) fun _ _ => H i hi 4 (by omega)]

lemma place_lt {j : ℕ} (hi : i < 2 ^ P.h) (hj : j < P.V) : i * P.V + j < 2 ^ P.h * P.V := by nlinarith

lemma isOrderedState_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j))
    (hs : ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) :
    (∀ i < 2 ^ P.h, P.IsOrderedState (input P.h x i) (G i)) ↔ Packed P.S (2 ^ P.h * P.V) f := by
  have key (Q : ℕ → Prop) : (∀ o < 2 ^ P.h * P.V, Q o) ↔ ∀ i < 2 ^ P.h, ∀ j < P.V, Q (i * P.V + j) :=
    ⟨fun h i hi j hj => h _ (place_lt hi hj), fun h o ho =>
      Nat.div_add_mod' o P.V ▸ h _ ((Nat.div_lt_iff_lt_mul P.V_pos).2 ho) _ (Nat.mod_lt _ P.V_pos)⟩
  rw [Packed, key]
  refine forall₄_congr fun i hi j hj => ?_
  have := prefix_eq (hG i hi) (fun c hc => hs i hi c (by omega)) hj.le
  rw [this.1, this.2, hG i hi j hj, input_mod hi]

lemma final_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j))
    (hs : ∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) :
    (∀ i < 2 ^ P.h, input P.h x i % 2 ^ P.h + 1 = 2 ^ P.h →
      P.Final (P.gains (input P.h x i) (G i)) (P.losses (input P.h x i) (G i))) ↔
    P.Final (P.up x f (2 ^ P.h)) (P.down x f (2 ^ P.h)) := by
  trans ∀ i < 2 ^ P.h, i + 1 = 2 ^ P.h → P.Final (P.up x f (i + 1)) (P.down x f (i + 1))
  · refine forall₂_congr fun i hi => ?_
    have := gains_eq (hG i hi) fun c hc => hs i hi c (by omega)
    rw [this.1, this.2, input_mod hi]
  obtain ⟨l, hl⟩ : ∃ l, l + 1 = 2 ^ P.h := ⟨2 ^ P.h - 1, Nat.sub_add_cancel Nat.one_le_two_pow⟩
  exact ⟨fun h => hl ▸ h l (by omega) hl, fun h i _ e => e ▸ h⟩

end Setup

end GaussianFoundations.Seed.Pack

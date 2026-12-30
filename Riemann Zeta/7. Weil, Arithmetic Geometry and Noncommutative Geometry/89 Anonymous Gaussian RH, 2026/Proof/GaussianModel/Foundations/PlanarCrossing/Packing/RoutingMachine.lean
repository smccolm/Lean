-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Packing.Bounds
import GaussianModel.Foundations.PlanarCrossing.Packing.Words

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Pack.Setup

variable {K : ℕ} (P : Setup K)

/-- Construction for routing machine used in `Seed.Pack.easy_sent`, `Seed.Pack.Setup.Accepts`. -/
def sent (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ :=
  slot P.S P.h P.V true ((u % 2 ^ P.h + 1) % 2 ^ P.h) (P.next u g) u fun j => g (6 + j)

/-- Construction for routing machine used in `Seed.Pack.easy_received`, `Seed.Pack.Setup.Accepts`. -/
def got (u : ℕ) (g : ℕ → ℕ) : ℕ → ℕ := slot P.S P.h P.V false (u % 2 ^ P.h) g u fun j => g (6 + j)

/-- Predicate for routing machine used in `Seed.Pack.test_accepts`, `Seed.Pack.Setup.Accepts`. -/
def Ok (u : ℕ) (g : ℕ → ℕ) : Prop :=
  P.IsOrderedState u g ∧ (u % 2 ^ P.h + 1 = 2 ^ P.h → P.Final (P.gains u g) (P.losses u g)) ∧
    ∀ c < 6, g c ≤ 2 ^ P.h ^ 4 ∧ P.next u g c ≤ 2 ^ P.h ^ 4

/-- Construction for routing machine used in `Seed.Pack.Setup.value_routingSystem`, `Seed.Pack.Setup.agree_routingSystem`. -/
def routingSystem : Post where
  len := P.W * (6 + P.V)
  sign a := fld P.W a 5
  share a := min P.T (fld P.W a 4)
  ok u a := P.Ok u (fld P.W a)
  send u a j := P.sent u (fld P.W a) j % 2 ^ P.h ^ 6
  recv u a j := P.got u (fld P.W a) j % 2 ^ P.h ^ 6

/-- Predicate for routing machine used in `Seed.Pack.Setup.accepts_iff`. -/
def Accepts (x : ℕ → ℕ) (G : ℕ → ℕ → ℕ) : Prop :=
  (∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) ∧
    ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.sent (input P.h x i) (G i) j % 2 ^ P.h ^ 6) =
    ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.got (input P.h x i) (G i) j % 2 ^ P.h ^ 6)

/-- `P.S.systemCounterSum P.h x R 0 ≤ (2 ^ P.h * P.T : ℕ)`, as used in `Seed.Pack.Setup.accepts_iff`, `Seed.Pack.Setup.value_routingSystem`. -/
def CounterWithinBound (x : ℕ → ℕ) (R : Finset ℕ) : Prop := P.S.systemCounterSum P.h x R 0 ≤ (2 ^ P.h * P.T : ℕ)

variable {P} {x f : ℕ → ℕ} {G : ℕ → ℕ → ℕ}

lemma slot_mod {σ i u} {s : ℕ → ℕ} (hi : i < 2 ^ P.h) (hu : u < 2 ^ P.h ^ 3) (hs : ∀ c < 6, s c ≤ 2 ^ P.h ^ 4)
    (hf : ∀ j < P.V, f j ≠ 0 → P.S.valid (f j - 1)) :
    (fun j => slot P.S P.h P.V σ i s u f j % 2 ^ P.h ^ 6) = slot P.S P.h P.V σ i s u f := by
  ext j
  have hh := P.h_ge
  have hV := P.V_le'
  have h1 : 1 ≤ 2 ^ P.h := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ P.h ^ 4 := Nat.one_le_two_pow
  refine Nat.mod_eq_of_lt (lt_of_le_of_lt (b := 64 * (2 ^ P.h * 2 ^ P.h ^ 4)) ?_ ?_)
  · unfold slot; split_ifs with h
    · nlinarith [hs j h]
    · have : emit P.S.node σ u (j - 6) ≤ 2 ^ P.h ^ 4 := by
        unfold emit; split_ifs with h
        · exact P.fits.node.word_lt u hu _ h.1
        · omega
      nlinarith
    · have : spread P.S.item P.V σ f (j - 6 - P.V) ≤ (range P.V).card • 2 ^ P.h ^ 4 := by
        refine sum_le_card_nsmul _ _ _ fun k hk => ?_
        unfold emit; split_ifs with h h'
        · exact P.fits.item.word_lt _ (hf k (mem_range.1 hk) h.1) _ h'.1
        all_goals omega
      rw [card_range, smul_eq_mul] at this
      nlinarith
  · calc _ = 2 ^ (P.h ^ 4 + P.h + 6) := by ring
      _ < _ := Nat.pow_lt_pow_right one_lt_two (by
        nlinarith [Nat.mul_le_mul_left (P.h ^ 4) (Nat.pow_le_pow_left hh 2), Nat.le_self_pow (n := 4) (by omega) P.h])

lemma paired_iff_places (H : Packed P.S (2 ^ P.h * P.V) f)
    (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) :
    Paired (((Multiset.range (2 ^ P.h)).map fun i => P.S.node.ports (input P.h x i)) +
      (items (2 ^ P.h * P.V) f).val.map P.S.item.ports) ↔ ∀ w,
    ∑ i ∈ range (2 ^ P.h), (numPorts P.S.node w true (input P.h x i) +
      ∑ j ∈ range P.V, opt (numPorts P.S.item w true) (G i (6 + j))) =
    ∑ i ∈ range (2 ^ P.h), (numPorts P.S.node w false (input P.h x i) +
      ∑ j ∈ range P.V, opt (numPorts P.S.item w false) (G i (6 + j))) := by
  have blocks (φ : ℕ → ℕ) (J) : ∑ o ∈ range (J * P.V), φ o = ∑ i ∈ range J, ∑ j ∈ range P.V, φ (i * P.V + j) := by
    induction J with
    | zero => simp
    | succ J ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
  rw [paired_iff]
  refine forall_congr' fun w => Eq.congr ?_ ?_ <;>
  · rw [allPorts_add, Multiset.count_add, ← range_val, count_allPorts, count_allPorts, H.sum_items_eq_sum_range, blocks,
      sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
      rw [hG i (mem_range.1 hi) j (mem_range.1 hj)]; rfl)

lemma accepts_iff (hG : ∀ i < 2 ^ P.h, ∀ j < P.V, G i (6 + j) = f (i * P.V + j)) : P.Accepts x G ↔
    (∀ i < 2 ^ P.h, ∀ c < 6, G i c = P.state x f i c) ∧ Packed P.S (2 ^ P.h * P.V) f ∧
      items (2 ^ P.h * P.V) f ∈ P.S.runs P.h x ∧ P.CounterWithinBound x (items (2 ^ P.h * P.V) f) := by
  have hJ : 0 < 2 ^ P.h := by positivity
  obtain ⟨M, hM, e⟩ : ∃ M, 2 * P.V ≤ M ∧ P.V * P.h = 6 + (P.V + M) := by
    have := Nat.mul_le_mul_left P.V P.h_ge
    have := P.V_pos
    exact ⟨P.V * P.h - 6 - P.V, by omega, by omega⟩
  have key (ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) :=
    delivered_iff (S := P.S) (h := P.h) (V := P.V) (M := M) G (fun i => P.next (input P.h x i) (G i))
      (fun i j => G i (6 + j)) (input P.h x) (fun i => P.fits.node.deg_le _ (input_lt P x i))
      (fun i hi j hj fj => by have := P.fits.item.deg_le _ ((ok i hi).1 j hj fj).1; omega)
      (fun i hi j hj k hk fj fk => by
        have h1 := ((ok i hi).1 j hj fj).2.1
        have h2 := ((ok i hi).1 k (by omega) fk).2.1
        have := sum_le_sum_of_subset (f := fun p => size P.S (G i (6 + p))) (range_mono (show k + 1 ≤ j from hk))
        have h3 : size P.S (G i (6 + k)) = P.S.item.deg (G i (6 + k) - 1) + 1 := ite_eq_right fk
        rw [sum_range_succ] at this
        omega)
  have mods (ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i)) :
      ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.sent (input P.h x i) (G i) j % 2 ^ P.h ^ 6) =
      ∑ i ∈ range (2 ^ P.h), bag (P.V * P.h) (fun j => P.got (input P.h x i) (G i) j % 2 ^ P.h ^ 6) ↔ _ :=
    Iff.trans (by
      refine Eq.congr (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_) <;> rw [mem_range] at hi
      · rw [sent, input_mod hi, e, slot_mod (Nat.mod_lt _ hJ) (input_lt P x i) (fun c hc => ((ok i hi).2.2 c hc).2)
          fun j hj fj => ((ok i hi).1 j hj fj).1]
      · rw [got, input_mod hi, e, slot_mod hi (input_lt P x i) (fun c hc => ((ok i hi).2.2 c hc).1)
          fun j hj fj => ((ok i hi).1 j hj fj).1]) (key ok)
  constructor
  · rintro ⟨ok, h⟩
    obtain ⟨hs, hp⟩ := (mods ok).1 h
    replace hs := (cycle_iff hG).1 hs
    have H := (isOrderedState_iff hG hs).1 fun i hi => (ok i hi).1
    have hF := (final_iff_tally H).1 ((final_iff hG hs).1 fun i hi => (ok i hi).2.1)
    exact ⟨hs, H, ⟨fun a => H.valid, hF.1, (paired_iff_places H hG).2 hp⟩, hF.2⟩
  · rintro ⟨hs, H, hR, hT⟩
    have hc := (cycle_iff hG).2 hs
    have ok : ∀ i < 2 ^ P.h, P.Ok (input P.h x i) (G i) := fun i hi =>
      ⟨(isOrderedState_iff hG hs).2 H i hi, (final_iff hG hs).2 ((final_iff_tally H).2 ⟨hR.2.1, hT⟩) i hi, fun c h => by
        rw [← hc i hi c h, hs i hi c h, hs _ (Nat.mod_lt _ hJ) c h]
        exact ⟨state_le H hi.le, state_le H (Nat.mod_lt _ hJ).le⟩⟩
    exact ⟨ok, (mods ok).2 ⟨hc, (paired_iff_places H hG).1 hR.2.2⟩⟩

end GaussianFoundations.Seed.Pack.Setup

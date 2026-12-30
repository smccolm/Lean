-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.UniversalSystem.Description
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01

open Filter Finset

namespace GaussianFoundations.Seed.Universal

open Circ

/-- Structure for universal system with fields `hn`. -/
structure Par where
  /-- Parameters of `Par` shared by the fields that follow. -/
  (h n : ℕ)
  hn : 2 ≤ n

variable {h : ℕ}

lemma field_lt (u c j) : field h u c j < 2 ^ (3 * h) := Nat.mod_lt _ (by positivity)

lemma cons_lt {a b m n : ℕ} (ha : a < 2 ^ m) (hb : b < 2 ^ n) : a + 2 ^ m * b < 2 ^ (m + n) := by
  rw [pow_add]; nlinarith

lemma word_lt (hh : 25 ≤ h) {z : ℕ} (hz : z < 2 ^ (3 * h + h ^ 3)) : 2 * z + 1 < 2 ^ h ^ 4 := by
  have : 2 ^ (3 * h + h ^ 3 + 1) ≤ 2 ^ h ^ 4 := Nat.pow_le_pow_right two_pos <| by
    linarith [Nat.mul_le_mul_left (h ^ 3) hh, Nat.le_self_pow three_ne_zero h]
  rw [pow_succ 2] at this; omega

lemma link_lt (hh : 25 ≤ h) {u n} (hu : u < 2 ^ h ^ 3) (hn : n ≤ 2 ^ h + 1) : link h u n < 2 ^ h ^ 4 :=
  Nat.lt_of_succ_lt (word_lt hh (cons_lt (hn.trans_lt (room (by omega))) hu))

theorem system_fits : ∀ᶠ K in atTop, ∀ h n V, 25 ≤ h → 2 ≤ n → h ^ 4 ≤ V → (system h).Fits h n K V := by
  let F (S : System) : Fin 12 → ℕ → ℕ → ℕ → ℕ :=
    ![fun a _ _ => (S.valid a).toNat, fun a _ _ => S.key a,
      fun a _ _ => S.item.deg a, fun a j _ => S.item.word a j, fun a j _ => (S.item.side a j).toNat,
      fun a j _ => S.item.plus a j, fun a j _ => S.item.minus a j,
      fun a _ _ => S.node.deg a, fun a j _ => S.node.word a j, fun a j _ => (S.node.side a j).toNat,
      fun a j _ => S.node.plus a j, fun a j _ => S.node.minus a j]
  have : ∀ i, ∀ (Ω : Type) [Ctx Ω] (P : Ω → Par) (a b c : Ω → ℕ), IsPar Par.h Par.n P → Easy a → Easy b → Easy c →
      Easy fun ω => F (system (P ω).h) i (a ω) (b ω) (c ω) := by
    simp only [F, Fin.forall_fin_succ, Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.forall_iff, and_true]
    and_intros <;> intro Ω _ P a b c hP ha hb hc <;>
      dsimp +instances only [system, field, nodeOf, prevOf, rowOf, link, shift, tileDeg, inputWord] <;> easy
  filter_upwards [eventually_ge_atTop 4,
    eventually_all.2 fun i => eventually_fast Par.h Par.n Par.hn (fun p => F (system p.h) i) (this i)]
    with K hK H h n V hh hn hV
  let p : Par := ⟨h, n, hn⟩
  have h4 : 25 * h ^ 3 ≤ h ^ 4 := by linarith [Nat.mul_le_mul_left (h ^ 3) hh]
  have h3 := Nat.le_self_pow three_ne_zero h
  have up {z a b : ℕ} (hz : z < 2 ^ a) (e : a ≤ b) : z < 2 ^ b := hz.trans_le (Nat.pow_le_pow_right two_pos e)
  have fl (u c j) : field h u c j < 2 ^ h ^ 2 := up (field_lt ..) (by linarith [Nat.mul_le_mul_left h hh])
  refine ⟨H 0 p, H 1 p, ⟨H 2 p, H 3 p, H 4 p, H 5 p, H 6 p, fun a _ => ?_, fun a ha j _ => ?_, fun a _ j _ => ?_⟩,
    ⟨H 7 p, H 8 p, H 9 p, H 10 p, H 11 p, fun _ _ => ?_, fun u hu j hj => ?_, fun _ _ _ _ => ⟨fl .., fl ..⟩⟩, fun a ha => ?_⟩ <;>
    dsimp only [system]
  · unfold tileDeg; split_ifs <;> omega
  · rw [valid_iff] at ha
    split_ifs
    iterate 2 exact link_lt hh ha.1 (by omega)
    exact word_lt hh (up (cons_lt (Nat.mod_lt _ (by positivity)) ((Nat.div_le_self ..).trans_lt (field_lt ..))) (by omega))
  · split_ifs <;> simp [fl]
  · omega
  · split_ifs
    iterate 2 exact link_lt hh hu (by simp)
    replace hj : j < h ^ 3 + 2 := hj
    refine word_lt hh (up (cons_lt (n := h ^ 3 + 3) (Nat.mod_lt _ (by positivity)) ?_) (by omega))
    have := (h ^ 3).lt_two_pow_self
    rw [pow_add]; omega
  · have : item h (rowOf h a) (prevOf h a) (nodeOf h a) < 2 ^ h ^ 4 :=
      up (cons_lt (Nat.mod_lt _ (by positivity)) (cons_lt (Nat.mod_lt _ (by positivity)) (valid_iff.1 ha).1)) (by omega)
    rw [item_rowOf_prevOf_nodeOf] at this
    exact ⟨up this (Nat.pow_le_pow_right (by omega) hK), this⟩

end Universal

open Universal in
theorem universalClaim : UniversalClaim := by
  obtain ⟨K, hK⟩ := system_fits.exists
  refine ⟨4, fun B => ⟨K, ?_⟩⟩
  have poly : ∀ᶠ h : ℕ in atTop, h ^ (B + 4) ≤ 2 ^ h := by
    filter_upwards [(isLittleO_pow_const_const_pow_of_one_lt (R := ℝ) (B + 4) one_lt_two).bound one_pos] with h e
    simp at e; exact_mod_cast e
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by omega : 1 < 16)).eventually (poly.and (eventually_ge_atTop 25)),
    eventually_ge_atTop 1] with t ⟨poly, hh⟩ ht h w e hw
  rw [← e] at poly hh; clear e
  have hB : 1 ≤ h ^ B := Nat.one_le_pow _ _ (by omega)
  have mono {a b : ℕ} (e : a < b) : 25 * h ^ a ≤ h ^ b :=
    (Nat.mul_le_mul_right _ hh).trans (pow_succ' h a ▸ Nat.pow_le_pow_right (by omega) e)
  refine ⟨system h, hK h _ _ hh (Nat.pow_le_pow_right two_pos ht) (Nat.pow_le_pow_right (by omega) (by omega)),
    fun P hP hV => ?_⟩
  obtain ⟨x, hx, e⟩ := exists_input hh (by
    unfold numLegs
    linarith [@mono 3 (B + 4) (by omega), @mono (B + 1) (B + 4) (by omega), Nat.mul_le_mul_left h hw, pow_succ h B,
      Nat.zero_le (2 ^ h)]) hP hV
  refine ⟨x, fun R hR => ⟨Set.injOn_id _, ?_⟩, e⟩
  calc _ ≤ #R • 6 := sum_le_card_nsmul _ _ _ fun a _ => by dsimp only [system, tileDeg]; split_ifs <;> omega
    _ ≤ 2 ^ h * (h ^ B + 1) * 6 := Nat.mul_le_mul_right _ (hx R hR)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (by have := @mono B (B + 4) (by omega); omega)

end GaussianFoundations.Seed

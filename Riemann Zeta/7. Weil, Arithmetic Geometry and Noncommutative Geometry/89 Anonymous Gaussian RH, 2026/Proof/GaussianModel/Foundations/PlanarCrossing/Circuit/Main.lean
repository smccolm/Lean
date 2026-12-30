-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Circuit.Part01
import GaussianModel.Foundations.PlanarCrossing.Circuit.Grid
import GaussianModel.Foundations.PlanarCrossing.Circuit.PlaneNetworks
import GaussianModel.Foundations.PlanarCrossing.Circuit.Frame

open Classical Finset Filter

noncomputable section

namespace GaussianFoundations.Seed.Circ

lemma fast_plane {h n K L b : ℕ} {ok : ℕ → ℕ → ℕ → Prop} (H : Fast h n K fun X a f => if ok X a f then 1 else 0)
    (hh : h ≤ L) (h2 : 2 ≤ L) (hb : 1 ≤ b) (hL : b ≤ L) (hX : ∀ X a f, ok X a f → X < 2 ^ b) :
    ∃ F, Plane (2 ^ (n + 3)) (4 * (4 * L + L ^ K + 2) ^ 2) b F ∧ ∀ x : ℕ → Bool,
      F ((List.range b).map fun k => (x k).toNat) =
        ∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if ok (Nat.ofBits fun k : Fin b => x k) a f then 1 else 0 := by
  obtain ⟨l, hl, hl', hm⟩ := (H L hh h2).2 0
  have hp {a j k : ℕ} (ha : a < 2 ^ j) (hk : j ≤ k) : a < 2 ^ k := ha.trans_le (Nat.pow_le_pow_right two_pos hk)
  obtain ⟨F, hF, e⟩ := circuit_plane hl hm (fun (i : Fin 3 × Fin L) v => (v i.1 : ℕ).testBit i.2)
    (Function.bijective_iff_has_inverse.2 ⟨fun z i => ⟨Nat.ofBits fun k => z (i, k), Nat.ofBits_lt_two_pow _⟩,
      fun v => funext fun i => Fin.ext ((Nat.ofBits_testBit _ _).trans (Nat.mod_eq_of_lt (v i).2)), fun z => by simp⟩)
    (by
      rintro _ ⟨i, k, rfl⟩
      exact (lt_or_ge k L).imp (fun hk => ⟨(i, ⟨k, hk⟩), rfl⟩) fun hk v => Nat.testBit_lt_two_pow (hp (v i).2 hk))
    hb fun k => (0, k.castLE hL)
  refine ⟨F, hF.mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simp; omega) _)), fun x => ?_⟩
  have key (v : Fin 3 → Fin (2 ^ L)) : ((if ok (v 0) (v 1) (v 2) then 1 else 0 : ℕ).testBit 0 = true ∧
      ∀ k : Fin b, (v 0 : ℕ).testBit k = x k) ↔ ok (v 0) (v 1) (v 2) ∧ (v 0 : ℕ) = Nat.ofBits fun k : Fin b => x k := by
    split <;> rename_i hv <;> simp only [hv, true_and, false_and, Nat.zero_testBit, Nat.testBit_one_zero, reduceCtorEq]
    exact ⟨fun e => by simp only [← e, Nat.ofBits_testBit, Nat.mod_eq_of_lt (hX _ _ _ hv)], fun e => by simp [e]⟩
  rw [e, ← sum_product', ← card_filter]
  simp only [Fin.val_castLE, key]
  have hlt := hp (Nat.ofBits_lt_two_pow fun k : Fin b => x k) hL
  generalize (Nat.ofBits fun k : Fin b => x k) = X at hlt
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun v _ => ((v 2).1, (v 1).1)) ?_ ?_ ?_ <;>
    simp only [mem_filter, mem_univ, true_and, mem_product, mem_range, Fin.is_lt]
  · exact fun v hv => hv.2 ▸ hv.1
  · intro v hv v' hv' e
    ext i; fin_cases i
    exacts [hv.2.trans hv'.2.symm, congrArg Prod.snd e, congrArg Prod.fst e]
  · exact fun p hp => ⟨![⟨X, hlt⟩, ⟨p.2, hp.1.2⟩, ⟨p.1, hp.1.1⟩], ⟨hp.2, rfl⟩, rfl⟩

/-- Predicate for circuit used in `Seed.Circ.sum_accepts`. -/
def Accepts (M : Machine) (h w w' : ℕ) (half : Bool) (e s X a f : ℕ) : Prop :=
  X < 2 ^ numLegs h w' ∧ expo M h X a f = e ∧ parity M a f = s ∧ f ∈ range 2 ∧ a ∈ range (2 ^ M.len) ∧
    Says h w w' X a f ∧ NodeAcceptsInput M h w w' half X a f

private structure Node (K : ℕ) where
  (h n w w' e s : ℕ)
  M : Machine
  half : Bool
  hn : 2 ≤ n
  hM : M.Fits h n K
  le : w ≤ h ^ K ∧ w' ≤ h ^ K ∧ e ≤ h ^ K ∧ s ≤ h ^ K

private lemma fast_accepts (K : ℕ) : ∀ᶠ K' in atTop, ∀ p : Node K,
    Fast p.h p.n K' fun X a f => if Accepts p.M p.h p.w p.w' p.half p.e p.s X a f then 1 else 0 :=
  eventually_fast Node.h Node.n Node.hn _ fun Ω _ P X a f hP hX ha hf => by
    have := hP.short Node.w K (·.le.1)
    have := hP.short Node.w' K (·.le.2.1)
    have := hP.short Node.e K (·.le.2.2.1)
    have := hP.short Node.s K (·.le.2.2.2)
    have := hP.short (·.M.len) K (·.hM.guess.len_le)
    have := hP.call₁ (·.M.sign) (·.hM.guess.sign) ha
    have := hP.call₁ (·.M.share) (·.hM.guess.share) ha
    have ok {u z : Ω → ℕ} (hu : Easy u) (hz : Easy z) : Test fun ω => (P ω).M.ok (u ω) (a ω) (z ω) = true :=
      .of_toNat (hP.call _ (·.hM.ok) hu ha hz)
    refine .ite ?_ (.const 1) (.const 0)
    simp only [Accepts, numLegs, expo, parity, Says, NodeAcceptsInput, mem_range]
    easy [ok]

/-- Construction for circuit used in `Seed.Circ.tagCounter_nonneg`, `Seed.Circ.sum_accepts`. -/
def tagCounter (e s : ℕ) : Counter := fun j => if j = 0 then e else if j = 1 then s else 0

lemma tagCounter_nonneg (e s : ℕ) : 0 ≤ tagCounter e s := fun j => by simp only [tagCounter, Pi.zero_apply]; omega

lemma sum_accepts {M : Machine} {h w w' T L X : ℕ} {half} (hT : 1 ≤ T) (hs : ∀ a, M.share a ≤ T) (h1 : 1 ≤ L)
    (hL : M.len ≤ L) (hX : X < 2 ^ numLegs h w') : ∑ τ : Fin (T + 1) × Fin 2,
      (∑ f ∈ range (2 ^ L), ∑ a ∈ range (2 ^ L), if Accepts M h w w' half τ.1 τ.2 X a f then 1 else 0 : ℕ) *
        weight (tagCounter τ.1 τ.2) = ∑ f : Fin 2, ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f := by
  have ext {A : ℕ} (hA : A ≤ 2 ^ L) (g : ℕ → ℝ) : ∑ a : Fin A, g a = ∑ a ∈ range (2 ^ L), if a ∈ range A then g a else 0 := by
    rw [sum_ite_mem, inter_eq_right.2 (range_mono hA), sum_range]
  rw [ext (A := 2) (Nat.pow_le_pow_right two_pos h1) fun f => ∑ a : Fin (2 ^ M.len), nodeWeight M h w w' half X a f]
  simp only [Nat.cast_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  split <;> rename_i hf
  swap; · simp [Accepts, -mem_range, hf]
  rw [ext (Nat.pow_le_pow_right two_pos hL) fun a => nodeWeight M h w w' half X a f, sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single ((⟨expo M h X a f, by have := hs a; unfold expo; split_ifs <;> omega⟩,
    ⟨parity M a f, by unfold parity; split <;> omega⟩) : Fin (T + 1) × Fin 2)]
  · rw [weight, ite_eq_left (tagCounter_nonneg _ _), nodeWeight, ← ite_and]
    simp [Accepts, hX, -mem_range, hf, tagCounter]
  · intro τ hτ
    rw [ite_eq_right fun e => hτ (Prod.ext (Fin.ext e.2.1.symm) (Fin.ext e.2.2.1.symm))]; simp

theorem machineClaim (hD : DrawClaim) : MachineClaim := fun K => by
  obtain ⟨A, hA, hA1⟩ := ((fast_accepts K).and (eventually_ge_atTop 1)).exists
  refine ⟨8 * (K + 4) * A + 4 * K + 22, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with t ht h n w w' M half eh hn _ hw hw' hM
  have h2 : 2 ≤ h := eh ▸ le_trans (by simp) (Nat.le_self_pow (by omega) 16)
  have htn : t < n := Nat.lt_two_pow_self.trans_le hn
  have hp {i j : ℕ} (e : i ≤ j) : h ^ i ≤ h ^ j := Nat.pow_le_pow_right (by omega) e
  have hT : 1 ≤ h ^ K := hp K.zero_le
  have hL : h ≤ h ^ (K + 4) := Nat.le_self_pow (by omega) _
  have hb : 1 ≤ numLegs h w' := (hp (Nat.zero_le 3)).trans (Nat.le_add_right _ _)
  have hbL : numLegs h w' ≤ h ^ (K + 4) := calc
    _ ≤ h ^ 3 + h * h * h ^ K := by unfold numLegs; gcongr
    _ ≤ h ^ (K + 3) + h ^ (K + 3) := add_le_add (hp (by omega)) (le_of_eq_of_le (by ring) (hp (K + 2).le_succ))
    _ ≤ _ := by rw [← mul_two, pow_succ h (K + 3)]; gcongr
  choose N hN e using fun τ : Fin (h ^ K + 1) × Fin 2 => fast_plane (ok := Accepts M h w w' half τ.1 τ.2)
    (hA ⟨h, n, w, w', τ.1, τ.2, M, half, by omega, hM, by omega⟩) hL (h2.trans hL) hb hbL fun _ _ _ e => e.1
  have eh : h = 2 ^ (4 * t) := by rw [eh, pow_mul]; rfl
  have hk : 4 * (4 * h ^ (K + 4) + (h ^ (K + 4)) ^ A + 2) ^ 2 ≤ 2 ^ (8 * (K + 4) * A * t + 8) := calc
    _ ≤ 4 * (8 * (h ^ (K + 4)) ^ A) ^ 2 := by have := Nat.le_self_pow (n := A) (by omega) (h ^ (K + 4)); gcongr; omega
    _ = _ := by rw [eh]; ring
  have hK : h ^ K = 2 ^ (4 * K * t) := by rw [eh]; ring
  generalize 8 * (K + 4) * A = C at hk ⊢
  obtain ⟨P, hP, hv⟩ := kit_of_planes (r := (C + 4 * K + 22) * t) (n := (C + 4 * K + 22) * n) hD
    (fun τ : Fin (h ^ K + 1) × Fin 2 => tagCounter τ.1 τ.2) hb (Nat.le_self_pow (by omega) 2) hN
    (hk.trans (Nat.pow_le_pow_right two_pos (by nlinarith [Nat.zero_le (K * t)])))
    (calc _ ≤ 4 * 2 ^ (4 * K * t) * 2 ^ (C * t + 8) * (2 ^ (n + 3)) ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (by simp; omega) hk)
      _ = 2 ^ ((C + 4 * K) * t + 3 * n + 19) := by ring
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by nlinarith [Nat.mul_le_mul_left (C + 4 * K) htn.le]))
    (fun _ => tagCounter_nonneg _ _) (fun τ j => by
      have : h ^ K ≤ 2 ^ ((C + 4 * K + 22) * t) := hK.trans_le (Nat.pow_le_pow_right two_pos (by gcongr; omega))
      refine le_trans (b := ((h ^ K : ℕ) : ℤ)) ?_ (by exact_mod_cast this)
      unfold tagCounter; split_ifs <;> omega)
    fun τ j hj => by
      have : 2 ≤ j := by nlinarith [Nat.zero_le ((C + 4 * K) * t)]
      unfold tagCounter; split_ifs <;> omega
  refine ⟨P, hP, fun x => ?_⟩
  rw [hv, ← sum_nodeWeight (by omega) hw]
  simp only [e]
  exact sum_congr rfl fun y _ => prod_congr rfl fun i _ => sum_accepts hT hM.guess.share_le (by omega)
    (hM.guess.len_le.trans (hp (by omega))) (Nat.ofBits_lt_two_pow _)

end GaussianFoundations.Seed.Circ

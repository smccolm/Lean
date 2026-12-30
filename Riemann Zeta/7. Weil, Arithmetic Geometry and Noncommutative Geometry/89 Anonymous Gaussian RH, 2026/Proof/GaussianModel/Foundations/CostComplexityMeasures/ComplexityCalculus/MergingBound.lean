-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LimitingComplexity

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Matrix (blockDiagonal)

variable {K A s : Type} [Field K] [CharZero K] [Ring A] (Φ : Coeffs K A) [Fintype s] [DecidableEq s]

lemma exists_gate_perm₂ (g : Equiv.Perm (s ⊕ s)) :
    ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 = Sum.elim x.1 x.2 ∘ g := by
  induction g using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, fun _ => rfl⟩
  | swap_mul g a b _ ih =>
    obtain ⟨γ, h⟩ := ih
    suffices ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 = Sum.elim x.1 x.2 ∘ Equiv.swap a b from
      let ⟨γ', h'⟩ := this
      ⟨γ * γ', fun x => (h _).trans (by rw [h']; rfl)⟩
    let e (a b : s) : Equiv.Perm (s → Bool) := (Equiv.swap a b).arrowCongr 1
    have cross (a b : s) : ∃ γ : Gam s, ∀ x, Sum.elim (γ.1 x).1 (γ.1 x).2 =
        Sum.elim x.1 x.2 ∘ Equiv.swap (.inl a) (.inr b) := by
      refine ⟨loc (e a b) 1 * swap {b} * loc (e a b) 1, fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, swap, swapPerm, e, Equiv.arrowCongr, Equiv.swap_apply_def] <;> grind
    rcases a with a | a <;> rcases b with b | b
    · refine ⟨loc (e a b) 1, fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, e, Equiv.swap_apply_def]; grind
    · exact cross a b
    · rw [Equiv.swap_comm]; exact cross b a
    · refine ⟨loc 1 (e a b), fun x => funext ?_⟩
      rintro (c | c) <;> simp [loc, e, Equiv.swap_apply_def]; grind

lemma Coeffs.le_merge {J : Type} [Fintype J] [DecidableEq J] (Z : Finset s) (a : J → ℝ) {b M : ℕ}
    (hM : b * Z.card = M) {ρ x : ℝ} :
    (MLe (Φ.base 1) (zero K) 1 ρ 0 x fun n => (blockDiagonal fun i => mergeRow A Z (a i)).map (Φ.rep b n)) ↔
      MLe (Φ.base 1) (zero K) 1 ρ 0 x fun _ =>
        blockDiagonal fun i => row (a i) (intCastMatrix₃ K (swapArray (Fin M → Bool))) := by
  obtain ⟨f⟩ : Nonempty (Fin M ≃ Fin b × Z) := Fintype.card_eq.1 (by simp [hM])
  let e : Reg s b ≃ (Fin M → Bool) × (Fin b → {i // i ∉ Z} → Bool) :=
    ⟨fun x => (fun k => x (f k).1 (f k).2, fun t i => x t i),
      fun y t i => if h : i ∈ Z then y.1 (f.symm (t, ⟨i, h⟩)) else y.2 t ⟨i, h⟩,
      fun x => by simp, fun y => Prod.ext (by simp) (funext₂ fun t i => by simp [i.2])⟩
  obtain ⟨L, h1, h2, h3⟩ := exists_lift (X := fun n => Φ.Ix n × Reg s b) (Φ.base 1) (zero K)
    (fun n => (Equiv.prodComm _ _).trans ((e.prodCongr (.refl _)).trans (Equiv.prodAssoc _ _ _))) e
  have eq_ite_iff' (p : Prop) [Decidable p] (a b c : Bool) :
      a = (if p then b else c) ↔ (p → a = b) ∧ (¬p → a = c) := by split_ifs with h <;> simp [h]
  rw [← h3]
  refine MLe.congr ((Φ.rep_term (s := s) b).mono fun n h => ?_)
  have : L n (intCastMatrix₃ K (swapArray _)) = Φ.gate b n (swap Z) := Matrix.ext fun i j => by
    simp only [h2, Coeffs.gate, swapArray, Matrix.map_apply, Matrix.of_apply, Int.cast_ite, Int.cast_one,
      Int.cast_zero, ← ite_and]
    congr 1
    simp [e, Takes, swap, swapPerm, Function.Involutive.toPerm, funext_iff, f.forall_congr_left,
      eq_ite_iff', forall_and]
    tauto
  simp only [Matrix.blockDiagonal_map, Coeffs.rep_zero, map_zero]
  refine congrArg _ (funext fun i => Matrix.ext fun _ c => ?_)
  cases c <;> simp [mergeRow, row, h.1, h.2, h1, this]

namespace Sizes
variable (z : Sizes)

theorem same {A' s' J : Type} [Ring A'] (Φ' : Coeffs K A') [Fintype s'] [DecidableEq s'] [Fintype J]
    [DecidableEq J] {j j' : ℕ} {Z : Finset s} {Z' : Finset s'} (a : J → ℝ) (hU : Φ.U = Φ'.U)
    (hN : Φ.N = Φ'.N) (h : Z.card * 4 ^ j' = Z'.card * 4 ^ j) :
    z.cost s Φ (zero K) 1 j (blockDiagonal fun i => mergeRow A Z (a i)) =
      z.cost s' Φ' (zero K) 1 j' (blockDiagonal fun i => mergeRow A' Z' (a i)) := by
  refine congrArg least <| funext fun x => propext <| eventually_congr ?_
  filter_upwards [eventually_ge_atTop (j + j')] with i hi
  rw [Φ'.le_merge Z' a rfl, Φ.le_merge Z a (M := z.bits i j' * Z'.card),
    show Φ.base 1 = Φ'.base 1 by simp [Coeffs.base, hU, hN]]
  rw [bits, bits, show i - j = i - j - j' + j' by omega, show i - j' = i - j - j' + j by omega]
  linear_combination 4 ^ (i - j - j') * z.q i * h

theorem complexity_mergeRow_le (j : ℕ) (a : ℝ) :
    z.cost Unit Φ (zero K) 1 j (mergeRow A {()} a) ≤ exp (1 / 2 ^ j * exp (1 - 2 ^ j * a)) := by
  refine least_le fun δ hδ => ?_
  filter_upwards [eventually_ge_atTop j, z.talk 2 hδ] with i hi t
  have t1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by simp)
  have t2 : (1 : ℝ) / 2 ^ j ≤ 1 := div_le_self zero_le_one t1
  have h := z.upper i _ t1
  rw [show 2 ^ j * z.ρ i = z.ρ i / (1 / 2 ^ j) by field_simp] at h
  have h := (h.le (Φ.base 1) (zero K) ⟨by positivity, t2⟩ (z.bits i j)).merge (by positivity) t2
    (z.ρ_pos i).le a
  refine MLe.le (((Φ.le_merge {()} (fun _ : Unit => a) (mul_one _)).2
    (h.pull ⊤ ⊤ Prod.fst Prod.fst (by simp [Matrix.blockDiagonal_apply]))).pull ⊤ ⊤ (·, ()) (·, ())
    (by simp)) (add_le_add (le_of_eq ?_) (by linarith)) fun _ => rfl
  obtain ⟨k, rfl⟩ := exists_add_of_le hi
  have := z.q_pos (j + k)
  congr 2
  simp only [bits, add_tsub_cancel_left, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
  field_simp

theorem exists_one_lt_complexity : ∃ (L n : ℕ) (γ : Fin n → Gam (Fin L)),
    1 < z.cost (Fin L) Φ (zero K) 1 0 (.of fun (_ : Unit) i => term 1 (γ i) 0) := by
  obtain ⟨L, δ, hδ, h⟩ := z.lower
  choose γ hγ using exists_gate_perm₂ (s := Fin L)
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Equiv.Perm (Fin L ⊕ Fin L))
  refine ⟨L, n, γ ∘ f.symm, (Real.one_lt_exp_iff.2 hδ).trans_le <|
    le_least (exists_within Φ.bounded_zero one_pos) fun x hx => Real.exp_le_exp.2 (not_lt.1 fun lt => ?_)⟩
  obtain ⟨i, h, hx⟩ := (h.and hx).exists
  let e : Reg (Fin L) (z.bits i 0) ≃ (Fin L → Fin (z.bits i 0) → Bool) := Equiv.piComm _
  obtain ⟨F, -, h2, h3⟩ := exists_lift (X := fun n => Φ.Ix n × Reg (Fin L) (z.bits i 0)) (Φ.base 1) (zero K)
    (fun n => (Equiv.prodComm _ _).trans (e.prodCongr (.refl _))) (e.trans (Equiv.prodPUnit _).symm)
  have key := (h3 (.of fun (_ : Unit) k => .of fun a c =>
    intCastMatrix₃ K (mergeArray _ L) a ((f.symm k, c.1), c.2))).1 ((MLe.congr
      ((Φ.rep_term (s := Fin L) (z.bits i 0)).mono fun n h => Matrix.ext fun _ k => Matrix.ext fun a c => ?_)).1 hx)
  · suffices Rough (z.ρ i) 0 (2 * L * (4 ^ i * z.q i * log 2) + δ) (mergeArray (Fin (z.bits i 0) → Bool) L)
      from h this
    refine HasComplexityLe.rough (K := K) (Q := Φ.base 1) Φ.U.neBot (HasComplexityLe.le (HasComplexityLe.pull key fun _ =>
      ⟨⊤, ⊤, .map f id, id, ((), ·), id, Matrix.ext fun _ _ => by simp [pull, flat]⟩) (fun _ => ?_) fun _ => rfl)
    simp [bits]; linarith
  have (x y : State (Fin L)) : x = y ↔ Sum.elim x.1 x.2 = Sum.elim y.1 y.2 := by
    simp [Prod.ext_iff, funext_iff]
  simp only [Matrix.map_apply, Matrix.of_apply, h.2, h2, ← AddMonoidAlgebra.one_def, one_smul, Coeffs.gate,
    mergeArray, Int.cast_ite, Int.cast_one, Int.cast_zero, ← ite_and]
  congr 1
  have sw (x y : Reg (Fin L) (z.bits i 0)) u t : Sum.elim (e x) (e y) u t = Sum.elim (x t) (y t) u := by
    cases u <;> rfl
  simp only [Takes, this, Function.comp_apply, hγ]
  simp [funext_iff, sw, -Sum.forall]
  tauto

end Sizes
end GaussianFoundations.Cost

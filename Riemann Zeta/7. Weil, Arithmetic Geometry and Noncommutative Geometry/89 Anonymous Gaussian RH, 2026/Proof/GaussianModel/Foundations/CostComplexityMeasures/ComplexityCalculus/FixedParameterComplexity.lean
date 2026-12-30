-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.AuxiliaryRegisters

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

section
variable {A B A' B' C D R : Type} [CommRing R]

lemma power_one [DecidableEq A] [DecidableEq B] (k : ℕ) : power k (1 : Arr A B A B R) = 1 := by
  ext i j
  simp [power, Matrix.one_apply, Finset.prod_ite_zero, Prod.ext_iff, funext_iff, forall_and]

lemma power_mul [Fintype A] [Fintype B] (k : ℕ) (T : Arr A B A' B' R) (S : Arr C D A B R) :
    power k (T * S) = power k T * power k S := by
  ext i j
  simp only [power, Matrix.of_apply, Matrix.mul_apply, Fintype.prod_sum, Finset.prod_mul_distrib]
  exact Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow _ _ _) _ _ fun _ => rfl

end

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} {x y z : ℕ → ℝ} {A B A' B' C D C' D' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [∀ n, Fintype (C n)] [∀ n, Fintype (D n)] [∀ n, Fintype (C' n)] [∀ n, Fintype (D' n)]
  {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)} {T' : ∀ n, Arr (C n) (D n) (C' n) (D' n) (Pol K)}

variable (Q v τ ρ ρ' x T) in
/-- Predicate for fixed parameter complexity used in `Cost.HasComplexityLe.le`, `Cost.HasComplexityLe.one`. -/
def HasComplexityLe : Prop := ∀ ⦃Ω : Type⦄ (S : Scale Q Ω) (j : Ω → ℕ), Linear S j →
  Built S v τ ρ ρ' (fun ω => x (S.n ω) * j ω) fun ω => power (j ω) (T (S.n ω))

namespace HasComplexityLe

omit [CharZero K] in
lemma weaken (h : HasComplexityLe Q v τ ρ ρ' x T) (hx : ∀ δ > 0, ∀ᶠ n in Q.U, x n ≤ y n + δ)
    (hT : ∀ᶠ n in Q.U, T n = T₁ n) (h1 : ρ₁' ≤ ρ') : HasComplexityLe Q v τ ρ ρ₁' y T₁ := fun Ω S j hj => by
  refine (h S j hj).weaken (fun δ hδ => ?_) ((S.base hT).mono fun _ h => by rw [h]) h1
  obtain ⟨c, hc⟩ := hj
  filter_upwards [hc, S.base (hx (δ / (c + 1)) (by positivity))] with ω a b
  calc _ ≤ (y (S.n ω) + δ / (c + 1)) * j ω := by gcongr
    _ ≤ y (S.n ω) * j ω + δ / (c + 1) * ((c + 1) * S.k ω) := by
      rw [add_mul]; gcongr; norm_cast; nlinarith
    _ = _ := by field_simp

omit [CharZero K] in
lemma le (h : HasComplexityLe Q v τ ρ ρ' x T) (hx : ∀ n, x n ≤ y n) (hT : ∀ n, T n = T₁ n) : HasComplexityLe Q v τ ρ ρ' y T₁ :=
  h.weaken (fun δ hδ => .of_forall fun n => by linarith [hx n]) (.of_forall hT) le_rfl

omit [CharZero K] in
lemma smul (h : HasComplexityLe Q v τ ρ ρ' x T) (a : ℝ) {c : K} (hc : v c = 1) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n - a) fun n => (single a c : Pol K) • T n := fun Ω S j hj =>
  ((h S j hj).smul (fun ω => j ω * a) 0 (fun ω => c ^ j ω) (by simp [HasLogSizeLe, hc])).le
    (.of_forall fun ω => by simp; linarith)
    fun ω => Matrix.ext fun _ _ => by simp [power, Finset.prod_mul_distrib]

variable [Low Q C] [Low Q D] [Low Q C'] [Low Q D']

omit [CharZero K] in
protected lemma pull (h : HasComplexityLe Q v τ ρ ρ' x T)
    (hT : ∀ n, ∃ P P' f g f' g', T' n = pull P P' f g f' g' (T n)) : HasComplexityLe Q v τ ρ ρ' x T' := by
  refine fun Ω S j hj => (h S j hj).pull (.of_forall fun ω => ⟨le_rfl, ?_⟩)
  obtain ⟨P, P', f, g, f', g', e⟩ := hT (S.n ω)
  refine ⟨fun a => ∀ t, P (a t), fun a => ∀ t, P' (a t), (f ∘ ·), (g ∘ ·), (f' ∘ ·), (g' ∘ ·),
    Matrix.ext fun _ _ => ?_⟩
  simp only [e, power, pull, Matrix.of_apply, Finset.prod_ite_zero]
  congr 1; simp [forall_and]

variable (C D) in
omit [CharZero K] in
lemma one [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (C n)]
    [∀ n, Nonempty (D n)] : HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (C n)) + log (card (D n))))
      fun n => (1 : Arr (C n) (D n) (C n) (D n) (Pol K)) := fun Ω S j hj =>
  (Built.one (fun ω => Fin (j ω) → C (S.n ω)) (fun ω => Fin (j ω) → D (S.n ω))
    (.of_forall fun _ => ⟨inferInstance, inferInstance⟩)).le
    (.of_forall fun _ => by simp; linarith) fun _ => (power_one _).symm

variable [Low Q A] [Low Q B] [Low Q A'] [Low Q B']

protected lemma tens (h : HasComplexityLe Q v τ ρ ρ' x T) (h' : HasComplexityLe Q v τ ρ ρ' y T') :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + y n) fun n => tens (T n) (T' n) := fun Ω S j hj => by
  have m (A C : ℕ → Type) [Low Q A] [Low Q C] := Moderate.pi S j fun n => A n × C n
  have := m A C; have := m B D; have := m A' C'; have := m B' D'
  refine ((h S j hj).tens (h' S j hj)).pull (.of_forall fun ω => ⟨by linarith, ⊤, ⊤,
    Equiv.arrowProdEquivProdArrow _ _ _, Equiv.arrowProdEquivProdArrow _ _ _,
    Equiv.arrowProdEquivProdArrow _ _ _, Equiv.arrowProdEquivProdArrow _ _ _, ?_⟩)
  simp [power, pull, tens, Finset.prod_mul_distrib]

omit [CharZero K] in
lemma cancel [∀ n, DecidableEq (C n)] [∀ n, DecidableEq (D n)] [∀ n, Nonempty (C n)]
    [∀ n, Nonempty (D n)]
    (h : HasComplexityLe Q v τ ρ ρ' y fun n => tens (T n) (1 : Arr (C n) (D n) (C n) (D n) (Pol K)))
    (hx : ∀ n, y n ≤ x n + τ * (log (card (C n)) + log (card (D n)))) : HasComplexityLe Q v τ ρ ρ' x T := by
  intro Ω S j hj
  refine Built.cancel (C := fun ω => Fin (j ω) → C (S.n ω)) (D := fun ω => Fin (j ω) → D (S.n ω))
    ((h.le hx (fun _ => rfl) S j hj).pull (.of_forall fun ω => ⟨by simp; linarith, ⊤, ⊤,
      fun a t => (a.1 t, a.2 t), fun a t => (a.1 t, a.2 t), fun a t => (a.1 t, a.2 t),
      fun a t => (a.1 t, a.2 t), ?_⟩)) (.of_forall fun _ => ⟨inferInstance, inferInstance⟩)
  rw [← power_one]
  simp [power, pull, tens, Finset.prod_mul_distrib]

lemma mul {T' : ∀ n, Arr (C n) (D n) (A n) (B n) (Pol K)} (h : HasComplexityLe Q v τ₁ ρ₁ ρ₁' x T)
    (h' : HasComplexityLe Q v τ₂ ρ₂ ρ₂' y T') (hj' : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hτ : τ = τ₁ + τ₂) :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + y n) fun n => T n * T' n := fun Ω S j hj =>
  ((h S j hj).mul (h' S j hj) hj' hτ).le (.of_forall fun _ => by linarith) fun _ => (power_mul ..).symm

omit [CharZero K] in
protected lemma power (h : HasComplexityLe Q v τ ρ ρ' x T) (m : ℕ) :
    HasComplexityLe Q v τ ρ ρ' (fun n => m * x n) fun n => power m (T n) := fun Ω S j hj => by
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi S j fun n => Fin m → A n
  have := i A; have := i B; have := i A'; have := i B'
  refine (h S (fun ω => j ω * m) (hj.of_le m (by simp [mul_comm]))).pull (.of_forall fun ω =>
    ⟨by push_cast; linarith, ⊤, ⊤, (·.uncurry ∘ finProdFinEquiv.symm),
      (·.uncurry ∘ finProdFinEquiv.symm), (·.uncurry ∘ finProdFinEquiv.symm),
      (·.uncurry ∘ finProdFinEquiv.symm), Matrix.ext fun _ _ => ?_⟩)
  simp only [power, pull, Matrix.of_apply, ← Fintype.prod_prod_type']
  exact (finProdFinEquiv.symm.prod_comp _).symm.trans (ite_eq_left (by simp)).symm

lemma le_of_le_power {m : ℕ} (h : HasComplexityLe Q v τ ρ ρ' (fun n => m * x n) fun n => power m (T n)) (hm : 0 < m)
    (h' : HasComplexityLe Q v τ ρ ρ' y T) : HasComplexityLe Q v τ ρ ρ' x T := fun Ω S j hj => by
  have l1 : Linear S fun ω => j ω / m := hj.of_le 1 (by simp [Nat.div_le_self])
  have l2 : Linear S fun ω => j ω % m := hj.of_le 1 (by simp [Nat.mod_le])
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi S (fun ω => j ω / m) fun n => Fin m → A n
  have := i A; have := i B; have := i A'; have := i B'
  refine (((h S _ l1).tens (h' S _ l2)).pull (.of_forall fun ω => ⟨le_rfl, ?_⟩)).weaken
    (fun δ hδ => ?_) (.of_forall fun _ => rfl) le_rfl
  · obtain ⟨e⟩ : Nonempty (Fin (j ω / m) × Fin m ⊕ Fin (j ω % m) ≃ Fin (j ω)) :=
      Fintype.card_eq.1 (by simp [Nat.div_add_mod'])
    let f {A : Type} (a : Fin (j ω) → A) := (fun s t => a (e (.inl (s, t))), fun t => a (e (.inr t)))
    refine ⟨⊤, ⊤, f, f, f, f, ?_⟩
    simp [power, pull, tens, f, ← e.prod_comp, Fintype.prod_prod_type]
  · filter_upwards [S.large (fun n => |y n - x n| * m) hδ] with ω h
    have e : (j ω : ℝ) = m * (j ω / m : ℕ) + (j ω % m : ℕ) := by exact_mod_cast (Nat.div_add_mod _ _).symm
    have : (y (S.n ω) - x (S.n ω)) * (j ω % m : ℕ) ≤ |y (S.n ω) - x (S.n ω)| * m := by
      gcongr; exacts [le_abs_self _, (Nat.mod_lt _ hm).le]
    rw [e]; linarith

lemma add {a b : ℝ} (h : HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log a) T)
    (h' : HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log b) T₁) (ha : 0 < a) (hb : 0 < b) (hτ : 0 ≤ τ)
    (hρ : 0 ≤ ρ + ρ') :
    HasComplexityLe Q v τ ρ ρ' (fun n => x n + τ * log (a + b) + (ρ + ρ') * log 2) fun n => T n + T₁ n := by
  intro Ω S j hj
  let s ω := Finset.range (j ω + 1)
  have hs : ∀ᶠ p in (S.over s).F, p.2 ≤ j p.1 := S.ev_over.2 (by simp [s])
  have l0 := hj.over s
  have l1 : Linear (S.over s) fun p => p.2 := l0.of_le 1 (by simpa using hs)
  have l2 : Linear (S.over s) fun p => j p.1 - p.2 := l0.of_le 1 (by simp)
  have i (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := i A; have := i B; have := i A'; have := i B'
  have : Moderate (S.over s) fun p => {P : Finset (Fin (j p.1)) // P.card = p.2} :=
    ⟨(i fun _ => Bool).out.mono (.of_forall fun p => by simp; exact_mod_cast Nat.choose_le_two_pow _ _)⟩
  have key := ((h _ _ l1).tens (h' _ _ l2)).sum_pull
    (J := fun p => {P : Finset (Fin (j p.1)) // P.card = p.2})
    (T' := fun p => (∑ P : {P : Finset (Fin (j p.1)) // P.card = p.2}, .of fun i k =>
      (∏ t ∈ P.1, T (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t)) *
        ∏ t ∈ P.1ᶜ, T₁ (S.n p.1) (i.1 t, i.2 t) (k.1 t, k.2 t) :
      Arr (Fin (j p.1) → A (S.n p.1)) (Fin (j p.1) → B (S.n p.1)) (Fin (j p.1) → A' (S.n p.1))
        (Fin (j p.1) → B' (S.n p.1)) _))
    (hs.mono fun p h => Fintype.card_pos_iff.1 (by simpa using Nat.choose_pos h))
    (.of_forall fun p => by
      let e (P : {P : Finset (Fin (j p.1)) // P.card = p.2}) := (P.1.equivFinOfCardEq P.2).symm
      let e' (P : {P : Finset (Fin (j p.1)) // P.card = p.2}) :=
        (P.1ᶜ.equivFinOfCardEq (n := j p.1 - p.2) (by simp [Finset.card_compl, P.2])).symm
      let f {A : Type} P (a : Fin (j p.1) → A) := (fun t => a (e P t), fun t => a (e' P t))
      refine ⟨⊤, ⊤, f, f, f, f, Finset.sum_congr rfl fun P _ => Matrix.ext fun _ _ => ?_⟩
      rw [Matrix.of_apply, ← P.1.prod_coe_sort, ← P.1ᶜ.prod_coe_sort, ← (e P).prod_comp,
        ← (e' P).prod_comp]
      simp [pull, tens, power, f])
  refine .sum s (key.le (hs.mono fun p hp => ?_) fun _ => rfl) (.of_le hj 1 (by simp [s]))
    fun ω _ _ => ?_
  · have c0 := Nat.choose_pos hp
    have bin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
        log (a ^ p.2 * b ^ (j p.1 - p.2) * (j p.1).choose p.2) ≤ log ((a + b) ^ j p.1) := by
      refine Real.log_le_log (by positivity) ?_
      rw [add_pow]
      exact Finset.single_le_sum (f := fun m => a ^ m * b ^ (j p.1 - m) * (j p.1).choose m)
        (fun _ _ => by positivity) (by simpa)
    have h1 := mul_le_mul_of_nonneg_left (bin ha hb) hτ
    have h2 := mul_le_mul_of_nonneg_left (bin one_pos one_pos) hρ
    simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_one, Nat.cast_sub hp,
      one_add_one_eq_two, Fintype.card_finset_len, Fintype.card_fin] at h1 h2 ⊢
    linarith
  · simp only [power, Matrix.of_apply, Matrix.add_apply, Matrix.sum_apply, Fintype.prod_add]
    rw [← Finset.sum_fiberwise_of_maps_to (t := s ω) (g := Finset.card)
      (fun P _ => by simpa [s] using card_finset_fin_le P)]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_subtype _ (by simp) _

end HasComplexityLe
end GaussianFoundations.Cost

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.FixedParameterComplexity

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}

/-- `∀ e, HasLogSizeLe v κ (θ * e + y) (a.coeff e)`, as used in `Cost.HasComplexityLe.any`, `Cost.HasComplexityLe.trivial`. -/
def HasCoefficientBound (v : AbsoluteValue K ℝ) (κ θ y : ℝ) (a : Pol K) : Prop := ∀ e, HasLogSizeLe v κ (θ * e + y) (a.coeff e)

lemma HasCoefficientBound.prod {κ θ : ℝ} (hκ : 0 ≤ κ) {E : Finset ℝ} {k : ℕ} {f : Fin k → Pol K} {y : Fin k → ℝ}
    (h : ∀ t, HasCoefficientBound v κ θ (y t) (f t)) (hE : ∀ t, (f t).coeff.support ⊆ E) :
    HasCoefficientBound v κ θ (∑ t, y t + k * (κ * E.card)) (∏ t, f t) := by
  induction k with
  | zero => intro e; by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, h, HasLogSizeLe]
  | succ k ih =>
    intro e
    rw [Fin.prod_univ_succ, AddMonoidAlgebra.coeff_mul_apply_left]
    refine (HasLogSizeLe.sum (r := θ * e + ∑ t, y t + k * (κ * E.card)) (c := E.card)
      (fun u _ => ((h 0 u).mul (ih (fun t => h t.succ) (fun t => hE _) _)).mono ?_) hκ ?_).mono ?_
    · rw [Fin.sum_univ_succ]; linarith
    · linarith [Real.add_one_le_exp E.card, Nat.cast_le (α := ℝ).2 (Finset.card_le_card (hE 0))]
    · push_cast; linarith

/-- Construction for large numbers used in `Cost.Linear.few_card_sums_of_linear`, `Cost.support_prod`. -/
def sums (E : Finset ℝ) (k : ℕ) : Finset ℝ := Finset.univ.image fun w : Fin k → E => ∑ t, (w t : ℝ)

lemma support_prod {E : Finset ℝ} {k : ℕ} {f : Fin k → Pol K} (hE : ∀ t, (f t).coeff.support ⊆ E) :
    (∏ t, f t).coeff.support ⊆ sums E k := by
  induction k with
  | zero => simp [sums, AddMonoidAlgebra.one_def]
  | succ k ih =>
    intro e he
    rw [Fin.prod_univ_succ, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_apply_left] at he
    obtain ⟨u, hu, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (ih (fun t => hE t.succ)
      (Finsupp.mem_support_iff.2 (right_ne_zero_of_mul h)))
    exact Finset.mem_image.2 ⟨Fin.cons ⟨u, hE 0 hu⟩ w, by simp, by simp [Fin.sum_univ_succ, hw]⟩

omit [CharZero K] in
lemma sum_single_coeff {E : Finset ℝ} {a : Pol K} (h : a.coeff.support ⊆ E) :
    ∑ e ∈ E, single e (a.coeff e) = a :=
  (Finsupp.sum_of_support_subset _ h single (by simp)).symm.trans a.sum_coeff_single

lemma Linear.few_card_sums_of_linear {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (hj : Linear S j) (E : Finset ℝ) :
    IsSubexponential S fun ω => (sums E (j ω)).card := .of_le hj (fun _ => card E) fun _ => card_sums_le _ _

lemma Linear.hasCoefficientBound_prod {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (E : Finset ℝ)
    (v : AbsoluteValue K ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ᶠ ω in S.F, ∀ (θ : ℝ) (y : Fin (j ω) → ℝ)
      (f : Fin (j ω) → Pol K), (∀ t, HasCoefficientBound v (Q.κ (S.n ω)) θ (y t + η) (f t)) →
      (∀ t, (f t).coeff.support ⊆ E) → HasCoefficientBound v (Q.κ (S.n ω)) θ (∑ t, y t + δ * j ω) (∏ t, f t) := by
  refine ⟨δ / 2, half_pos hδ, (S.base (Q.slight E.card (half_pos hδ))).mono ?_⟩
  refine fun ω h θ y f h1 h2 e => (HasCoefficientBound.prod (Q.nonneg _) h1 h2 e).mono ?_
  have : Q.κ (S.n ω) * E.card ≤ δ / 2 := le_trans
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by simp) (Q.one_le _)) (Q.nonneg _)) h
  simp only [Finset.sum_add_distrib, Fin.sum_const, nsmul_eq_mul]
  nlinarith [(j ω).cast_nonneg (α := ℝ)]

lemma HasComplexityLe.zero (h : ∀ n, T n = 0) : HasComplexityLe Q v τ ρ ρ' x T := by
  intro Ω S j hj
  have := (Built.one (S := S) (v := v) (τ := τ) (ρ := ρ) (ρ' := ρ') (fun _ => Unit) (fun _ => Unit)
    (.of_forall fun _ => ⟨⟨()⟩, ⟨()⟩⟩)).smul 0 (fun ω => x (S.n ω) * j ω) (fun ω => 0 ^ j ω)
    (.of_forall fun ω => by by_cases h : j ω = 0 <;> simp [h, HasLogSizeLe])
  refine this.pull (.of_forall fun ω => ⟨by simp, ⊤, ⊤, 0, 0, 0, 0, Matrix.ext fun _ _ => ?_⟩)
  by_cases h0 : j ω = 0 <;> simp [power, pull, h, h0, ← AddMonoidAlgebra.one_def]

open Classical in
omit [Low Q A] [Low Q B] in
lemma HasComplexityLe.trivial (G : ℕ → Type) [∀ n, Fintype (G n)] [∀ n, Nonempty (G n)] [Low Q G]
    [∀ n, Nonempty (A' n)] [∀ n, Nonempty (B' n)] (α : ∀ n, G n → A' n → A n → Pol K)
    (β : ∀ n, G n → B' n → B n → Prop) (E : Finset ℝ) (y : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hT : ∀ n i j, T n i j = ∑ g, if β n g i.2 j.2 then α n g i.1 j.1 else 0)
    (hE : ∀ n g i j, (α n g i j).coeff.support ⊆ E)
    (hα : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ g i j, HasCoefficientBound v (Q.κ n) 1 (y + δ) (α n g i j)) :
    HasComplexityLe Q v τ ρ ρ' (fun n => τ * (log (card (A' n)) + log (card (B' n))) + ρ * log (card (G n)) +
      (y + δ)) T := by
  intro Ω S j hj
  let V ω : Finset (Pol K) := Finset.univ.image
    fun w : Fin (j ω) → G (S.n ω) × A' (S.n ω) × A (S.n ω) => ∏ t, α _ (w t).1 (w t).2.1 (w t).2.2
  let s ω := V ω ×ˢ sums E (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [∀ n, Fintype (A n)] [Low Q A] :=
    (S.over s).poly _ (h := Moderate.pi (S.over s) (fun p => j p.1) A)
  let Z ω (a : Pol K) : Arr (Fin (j ω) → A (S.n ω)) (Fin (j ω) → B (S.n ω)) (Fin (j ω) → A' (S.n ω))
      (Fin (j ω) → B' (S.n ω)) ℤ := .of fun i k => ∑ g : Fin (j ω) → G (S.n ω),
    (if ∏ t, α _ (g t) (i.1 t) (k.1 t) = a then 1 else 0) *
      if ∀ t, β _ (g t) (i.2 t) (k.2 t) then 1 else 0
  have hZ ω a : HasTwoPartyFactorization 1 (card (Fin (j ω) → G (S.n ω))) (Z ω a) :=
    .intro (fun g i k => if ∏ t, α _ (g t) (i t) (k t) = a then 1 else 0)
      (fun g i k => if ∀ t, β _ (g t) (i t) (k t) then 1 else 0) rfl
      (by intros; split_ifs <;> simp) (by intros; split_ifs <;> simp) fun _ _ => rfl
  have h1 := Built.of_net (S := S.over s) (v := v) (τ := τ) (ρ := ρ) (ρ' := ρ')
    (Z := fun p => Z p.1 p.2.1) ((((m A').mul (m B')).mul (m G)).mul (.const 1))
    (.of_forall fun p => Net.ladder_of_rung (hZ p.1 p.2.1) le_rfl Fintype.card_pos)
  have h2 := h1.smul (fun p => p.2.2) (fun p => p.2.2 + (y + δ) * j p.1) (fun p => p.2.1.coeff p.2.2) <| by
    obtain ⟨η, hη, h⟩ := Linear.hasCoefficientBound_prod (S := S) (j := j) E v hδ
    rw [S.ev_over]
    filter_upwards [h, S.base (hα η hη)] with ω h h' u hu
    obtain ⟨w, -, hw⟩ := Finset.mem_image.1 (Finset.mem_product.1 hu).1
    rw [← hw]
    exact (h 1 (fun _ => y) _ (fun _ => h' _ _ _) (fun _ => hE _ _ _ _) _).mono (by simp; linarith)
  refine .sum s (h2.le (.of_forall fun p => by simp; linarith) fun _ => rfl)
    (.of_le hj (fun n => card (G n × A' n × A n) + card E) fun ω => ?_)
    fun ω i k => ?_
  · rw [Finset.card_product, pow_add]
    exact Nat.mul_le_mul (card_prods_le (fun w : G _ × A' _ × A _ => α _ w.1 w.2.1 w.2.2) _)
      (card_sums_le _ _)
  trans ∑ a ∈ V ω, a * (Z ω a i k : Pol K)
  · simp only [power, Z, Matrix.of_apply, hT, Fintype.prod_sum, Int.cast_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : ∏ t, α _ (g t) (i.1 t) (k.1 t) ∈ V ω :=
      Finset.mem_image.2 ⟨fun t => (g t, i.1 t, k.1 t), by simp, rfl⟩
    simp [Finset.prod_ite_zero, this]
  · rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 ha
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.sum_mul, Matrix.map_apply]
    rw [sum_single_coeff (support_prod fun _ => hE _ _ _ _)]

omit [Low Q A] in
lemma HasComplexityLe.any [∀ n, Nonempty (A' n)] [∀ n, Nonempty (B' n)] [∀ n, Nonempty (B n)] (E : Finset ℝ)
    (y : ℝ) {δ : ℝ} (hδ : 0 < δ) (hE : ∀ n i j, (T n i j).coeff.support ⊆ E)
    (h : ∀ δ > 0, ∀ᶠ n in Q.U, ∀ i j, HasCoefficientBound v (Q.κ n) 1 (y + δ) (T n i j)) :
    HasComplexityLe Q v 0 0 0 (fun _ => y + δ) T := by
  classical
  refine (HasComplexityLe.trivial (fun n => B' n × B n) (fun n g i j => T n (i, g.1) (j, g.2))
    (fun _ g i j => g = (i, j)) E y hδ (fun n i j => ?_) (fun _ _ _ _ => hE _ _ _)
    fun δ hδ => (h δ hδ).mono fun _ h _ _ _ => h _ _).le (by simp) fun _ => rfl
  rw [Finset.sum_eq_single (i.2, j.2)] <;> simp +contextual

end GaussianFoundations.Cost

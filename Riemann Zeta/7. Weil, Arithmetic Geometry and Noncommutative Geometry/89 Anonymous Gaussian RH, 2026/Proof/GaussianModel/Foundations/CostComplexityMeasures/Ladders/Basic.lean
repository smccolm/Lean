-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.Ladders.Defs

noncomputable section
namespace GaussianFoundations.Cost
open Fintype (card)
open Real (log)

variable {A B A' B' C D C' D' J : Type} {b b' c x y τ ρ ρ' : ℝ} {p q s s' p₁ q₁ s₁ s₁' : ℕ}

lemma abs_sum_le_card [Fintype J] {f : J → ℤ} (h : ∀ j, |(f j : ℝ)| ≤ b) (hb : 0 ≤ b)
    (hc : card J ≤ c) : |((∑ j, f j : ℤ) : ℝ)| ≤ b * c := by
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => h j).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; nlinarith

lemma abs_mul_le {m n : ℤ} (h : |(m : ℝ)| ≤ b) (h' : |(n : ℝ)| ≤ b') :
    |((m * n : ℤ) : ℝ)| ≤ b * b' := by
  push_cast; rw [abs_mul]; exact mul_le_mul h h' (abs_nonneg _) ((abs_nonneg _).trans h)

lemma Bdd.mono {T : Matrix A B ℤ} (h : Bdd b T) (hb : b ≤ b') : Bdd b' T :=
  fun i j => (h i j).trans hb

open Classical in
/-- Construction for ladders used in `Cost.Ladder.pull`, `Cost.Net.sum_pull`. -/
def pull {R : Type} [Zero R] (P : C → Prop) (P' : C' → Prop) (f : C → A) (g : D → B) (f' : C' → A')
    (g' : D' → B') (T : Arr A B A' B' R) : Arr C D C' D' R :=
  .of fun i j => if P' i.1 ∧ P j.1 then T (f' i.1, g' i.2) (f j.1, g j.2) else 0

namespace HasTwoPartyFactorization
variable {U : Arr A B A' B' ℤ}

lemma intro [Fintype J] (f : J → A' → A → ℤ) (g : J → B' → B → ℤ) (hs : card J = s)
    (hf : ∀ t i j, |(f t i j : ℝ)| ≤ b) (hg : ∀ t i j, |(g t i j : ℝ)| ≤ b)
    (h : ∀ i j, U i j = ∑ t, f t i.1 j.1 * g t i.2 j.2) : HasTwoPartyFactorization b s U := by
  let e := (Fintype.equivFinOfCardEq hs).symm
  exact ⟨fun t => f (e t), fun t => g (e t), fun t => hf _, fun t => hg _,
    fun i j => (h i j).trans (e.sum_comp _).symm⟩

lemma mono (h : HasTwoPartyFactorization b s U) (hb : b ≤ b') : HasTwoPartyFactorization b' s U :=
  let ⟨f, g, hf, hg, e⟩ := h
  ⟨f, g, fun t => (hf t).mono hb, fun t => (hg t).mono hb, e⟩

lemma bdd (h : HasTwoPartyFactorization b s U) (hs : s ≤ c) : Bdd (b * b * c) U := fun i j => by
  obtain ⟨f, g, hf, hg, e⟩ := h
  rw [e]
  exact abs_sum_le_card (fun t => abs_mul_le (hf _ _ _) (hg _ _ _)) (mul_self_nonneg _) (by simpa)

lemma one [DecidableEq A] [DecidableEq B] (hb : 1 ≤ b) : HasTwoPartyFactorization b 1 (1 : Arr A B A B ℤ) := by
  refine intro (J := Unit) (fun _ i j => if i = j then 1 else 0)
    (fun _ i j => if i = j then 1 else 0) rfl ?_ ?_ ?_
  · intros; split_ifs <;> simp <;> linarith
  · intros; split_ifs <;> simp <;> linarith
  · rintro ⟨a, b⟩ ⟨c, d⟩; by_cases h : a = c <;> simp [Matrix.one_apply, h]

protected lemma pull (h : HasTwoPartyFactorization b s U) (P : C → Prop) (P' : C' → Prop) (u : C → A) (v : D → B)
    (u' : C' → A') (v' : D' → B') : HasTwoPartyFactorization b s (pull P P' u v u' v' U) := by
  classical
  obtain ⟨f, g, hf, hg, e⟩ := h
  refine intro (fun t i j => if P' i ∧ P j then f t (u' i) (u j) else 0)
    (fun t i j => g t (v' i) (v j)) (by simp) (fun t i j => ?_) (fun t i j => hg _ _ _) fun i j => ?_
  · split_ifs
    · exact hf _ _ _
    · simpa using (abs_nonneg _).trans (hf t (u' i) (u j))
  · simp only [pull, Matrix.of_apply]; split_ifs <;> simp [e]

protected lemma tens {V : Arr C D C' D' ℤ} (h : HasTwoPartyFactorization b s U) (h' : HasTwoPartyFactorization b' s' V) :
    HasTwoPartyFactorization (b * b') (s * s') (tens U V) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  obtain ⟨f', g', hf', hg', e'⟩ := h'
  refine intro (J := Fin s × Fin s') (fun t i j => f t.1 i.1 j.1 * f' t.2 i.2 j.2)
    (fun t i j => g t.1 i.1 j.1 * g' t.2 i.2 j.2) (by simp)
    (fun _ _ _ => abs_mul_le (hf _ _ _) (hf' _ _ _))
    (fun _ _ _ => abs_mul_le (hg _ _ _) (hg' _ _ _)) fun i j => ?_
  simp only [tens, Matrix.of_apply, e, e', Finset.sum_mul_sum, Fintype.sum_prod_type]
  congr! 2; ring

lemma mul [Fintype A] [Fintype B] {V : Arr C D A B ℤ} (h : HasTwoPartyFactorization b s U) (h' : HasTwoPartyFactorization b' s' V)
    (hb : 0 ≤ b * b') (hA : card A ≤ c) (hB : card B ≤ c) : HasTwoPartyFactorization (b * b' * c) (s * s') (U * V) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  obtain ⟨f', g', hf', hg', e'⟩ := h'
  refine intro (J := Fin s × Fin s') (fun t i j => ∑ a, f t.1 i a * f' t.2 a j)
    (fun t i j => ∑ a, g t.1 i a * g' t.2 a j) (by simp)
    (fun _ _ _ => abs_sum_le_card (fun _ => abs_mul_le (hf _ _ _) (hf' _ _ _)) hb hA)
    (fun _ _ _ => abs_sum_le_card (fun _ => abs_mul_le (hg _ _ _) (hg' _ _ _)) hb hB) fun i j => ?_
  simp only [Matrix.mul_apply, e, e', Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => by simp; ring

end HasTwoPartyFactorization

namespace Ladder
variable {T : Arr A B A' B' ℤ}

lemma intro [Fintype C] [Fintype D] {U : Arr A B C D ℤ} {O : Arr C D A' B' ℤ} (hU : HasTwoPartyFactorization b s U)
    (hO : HasTwoPartyFactorization b s' O) (hp : card C = p) (hq : card D = q) (h : T = O * U) :
    Ladder b p q s s' T := by
  let e := (Fintype.equivFinOfCardEq hp).symm
  let e' := (Fintype.equivFinOfCardEq hq).symm
  refine ⟨_, _, hU.pull ⊤ ⊤ id id e e', hO.pull ⊤ ⊤ e e' id id, ?_⟩
  ext i j
  simpa [h, pull, Matrix.mul_apply, Prod.map] using
    ((e.prodCongr e').sum_comp fun k => O i k * U k j).symm

lemma mono (h : Ladder b p q s s' T) (hb : b ≤ b') : Ladder b' p q s s' T :=
  let ⟨U, O, hU, hO, e⟩ := h
  ⟨U, O, hU.mono hb, hO.mono hb, e⟩

protected lemma pull (h : Ladder b p q s s' T) (P : C → Prop) (P' : C' → Prop) (u : C → A)
    (v : D → B) (u' : C' → A') (v' : D' → B') : Ladder b p q s s' (pull P P' u v u' v' T) := by
  obtain ⟨U, O, hU, hO, rfl⟩ := h
  refine ⟨_, _, hU.pull P ⊤ u v id id, hO.pull ⊤ P' id id u' v', ?_⟩
  ext i j
  by_cases h : P' i.1 <;> by_cases h' : P j.1 <;> simp [pull, Matrix.mul_apply, h, h']

protected lemma tens {S : Arr C D C' D' ℤ} (h : Ladder b p q s s' T) (h' : Ladder b' p₁ q₁ s₁ s₁' S) :
    Ladder (b * b') (p * p₁) (q * q₁) (s * s₁) (s' * s₁') (tens T S) := by
  obtain ⟨U, O, hU, hO, rfl⟩ := h
  obtain ⟨U', O', hU', hO', rfl⟩ := h'
  refine intro (hU.tens hU') (hO.tens hO') (by simp) (by simp) ?_
  ext i j
  simp only [tens, Matrix.of_apply, Matrix.mul_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => by simp; ring

lemma sum [Fintype J] {T : J → Arr A B A' B' ℤ} (h : ∀ u, Ladder b p q s s' (T u)) (hb : 0 ≤ b) :
    Ladder b (card J * p) q (card J * s) (card J * s') (∑ u, T u) := by
  classical
  choose U O hU hO e using h
  choose f g hf hg eU using hU
  choose f' g' hf' hg' eO using hO
  refine intro (C := J × Fin p) (U := .of fun i j => U i.1.1 (i.1.2, i.2) j)
    (O := .of fun i j => O j.1.1 i (j.1.2, j.2)) ?_ ?_ (by simp) (by simp) ?_
  · refine .intro (J := J × Fin s) (fun t i j => if t.1 = i.1 then f t.1 t.2 i.2 j else 0)
      (fun t => g t.1 t.2) (by simp) (fun _ _ _ => ?_) (fun _ => hg _ _) ?_
    · split_ifs; exacts [hf _ _ _ _, by simpa]
    · simp [Fintype.sum_prod_type, eU]
  · refine .intro (J := J × Fin s') (fun t i j => if t.1 = j.1 then f' t.1 t.2 i j.2 else 0)
      (fun t => g' t.1 t.2) (by simp) (fun _ _ _ => ?_) (fun _ => hg' _ _) ?_
    · split_ifs; exacts [hf' _ _ _ _, by simpa]
    · simp [Fintype.sum_prod_type, eO]
  · ext i j; simp [Matrix.sum_apply, e, Matrix.mul_apply, Fintype.sum_prod_type]

end Ladder

namespace Net
variable {T : Arr A B A' B' ℤ}

lemma one_le (h : Net τ ρ ρ' b x T) : 1 ≤ b := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, -⟩ := h
  exact le_trans (by exact_mod_cast Nat.succ_le_of_lt (by positivity)) hb

lemma mono (h : Net τ ρ ρ' b x T) (hb : b ≤ b') (hx : x ≤ y) : Net τ ρ ρ' b' y T :=
  let ⟨p, q, s, s', hp, hq, hs, hs', h1, h2, h3⟩ := h
  ⟨p, q, s, s', hp, hq, hs, hs', h1.trans hb, h2.mono hb, h3.trans hx⟩

lemma scale {τ₁ ρ₁ ρ₁' : ℝ} (h : Net τ ρ ρ' b x T) (hc : 0 ≤ c) (h1 : τ₁ ≤ c * τ) (h2 : ρ₁ ≤ c * ρ)
    (h3 : ρ₁' ≤ c * ρ') : Net τ₁ ρ₁ ρ₁' b (c * x) T := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  refine ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, ?_⟩
  calc _ ≤ c * τ * (log p + log q) + c * ρ * log s + c * ρ' * log s' := by gcongr
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hx hc]

protected lemma tens {S : Arr C D C' D' ℤ} (h : Net τ ρ ρ' b x T) (h' : Net τ ρ ρ' b' y S) :
    Net τ ρ ρ' (b * b') (x + y) (tens T S) := by
  have := h.one_le
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  obtain ⟨p₁, q₁, s₁, s₁', hp₁, hq₁, hs₁, hs₁', hb₁, hL₁, hy⟩ := h'
  refine ⟨p * p₁, q * q₁, s * s₁, s' * s₁', by positivity, by positivity, by positivity,
    by positivity, ?_, hL.tens hL₁, ?_⟩
  · push_cast; linarith [mul_le_mul hb hb₁ (by positivity) (by linarith)]
  · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

lemma sum_pull [Fintype J] [Nonempty J] (h : Net τ ρ ρ' b x T) (P : J → C → Prop)
    (P' : J → C' → Prop) (f : J → C → A) (g : J → D → B) (f' : J → C' → A') (g' : J → D' → B') :
    Net τ ρ ρ' (card J ^ 3 * b) (x + (τ + ρ + ρ') * log (card J))
      (∑ u, pull (P u) (P' u) (f u) (g u) (f' u) (g' u) T) := by
  have := h.one_le
  have hJ : 0 < card J := Fintype.card_pos
  have hJ' : (1 : ℝ) ≤ card J ^ 3 := one_le_pow₀ (by exact_mod_cast hJ)
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  refine ⟨card J * p, q, card J * s, card J * s', by positivity, hq, by positivity, by positivity,
    ?_, (Ladder.sum (fun u => hL.pull ..) (by linarith)).mono (by nlinarith), ?_⟩
  · push_cast; linarith [mul_le_mul_of_nonneg_left hb (zero_le_one.trans hJ')]
  · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

lemma ladder_of_rung [Fintype A'] [Fintype B'] [Nonempty A'] [Nonempty B'] (h : HasTwoPartyFactorization b s T) (hb : 1 ≤ b)
    (hs : 0 < s) :
    Net τ ρ ρ' (card A' * card B' * s * b) (τ * (log (card A') + log (card B')) + ρ * log s) T := by
  classical
  have h1 : (1 : ℝ) ≤ card A' * card B' * s := by exact_mod_cast Nat.succ_le_of_lt (by positivity)
  exact ⟨card A', card B', s, 1, Fintype.card_pos, Fintype.card_pos, hs, one_pos,
    by push_cast; nlinarith, (Ladder.intro h (.one hb) rfl rfl (by simp)).mono (by nlinarith),
    by simp⟩

lemma one [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] [DecidableEq A] [DecidableEq B] :
    Net τ ρ ρ' (card A * card B) (τ * (log (card A) + log (card B))) (1 : Arr A B A B ℤ) := by
  simpa using ladder_of_rung (τ := τ) (ρ := ρ) (ρ' := ρ') (.one (A := A) (B := B) le_rfl) le_rfl one_pos

lemma rung (h : Net τ ρ ρ' b x T) : ∃ p q s s' : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ 0 < s' ∧
    (p * q * s * s' : ℝ) ≤ b ∧ (s' * s : ℝ) ≤ b ∧ Ladder b p q s s' T ∧ HasTwoPartyFactorization (b * b * b) (s' * s) T ∧
    τ * (log p + log q) + ρ * log s + ρ' * log s' ≤ x := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hL, hx⟩ := h
  have key (n : ℕ) (h : n ∣ p * q * s * s') : n ≤ b :=
    le_trans (by exact_mod_cast Nat.le_of_dvd (by positivity) h) hb
  refine ⟨p, q, s, s', hp, hq, hs, hs', hb, by exact_mod_cast key _ ⟨p * q, by ring⟩, hL, ?_, hx⟩
  obtain ⟨U, O, hU, hO, rfl⟩ := hL
  exact hO.mul hU (mul_self_nonneg _) (key _ ⟨q * s * s', by simp; ring⟩)
    (key _ ⟨p * s * s', by simp; ring⟩)

lemma bdd (h : Net τ ρ ρ' b x T) : Bdd (b ^ 7) T := by
  obtain ⟨p, q, s, s', -, -, -, -, -, h1, -, h2, -⟩ := h.rung
  exact (h2.bdd (c := b) (by simpa)).mono (le_of_eq (by ring))

end Net

/-- Predicate for ladders used in `Cost.Net.mul`, `Cost.MLe.mul`. -/
def Joins (τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ' : ℝ) : Prop :=
  ∀ w₁ s₁ s₁' w₂ s₂ s₂' : ℝ, 0 ≤ s₁ → 0 ≤ s₁' → 0 ≤ s₂ → 0 ≤ s₂' →
    min (τ * w₁ + ρ * (s₁ + s₂ + s₂') + ρ' * s₁') (τ * w₂ + ρ * s₂ + ρ' * (s₁ + s₁' + s₂')) ≤
      τ₁ * w₁ + ρ₁ * s₁ + ρ₁' * s₁' + (τ₂ * w₂ + ρ₂ * s₂ + ρ₂' * s₂')

lemma Net.mul [Fintype A] [Fintype B] {T : Arr A B A' B' ℤ} {S : Arr C D A B ℤ}
    {τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' : ℝ} (h : Net τ₁ ρ₁ ρ₁' b x T) (h' : Net τ₂ ρ₂ ρ₂' b y S)
    (hj : Joins τ₁ ρ₁ ρ₁' τ₂ ρ₂ ρ₂' τ ρ ρ') (hA : card A ≤ b) (hB : card B ≤ b) :
    Net τ ρ ρ' (b ^ 5) (x + y) (T * S) := by
  have b1 := h.one_le
  have b5 : b ≤ b ^ 5 := le_self_pow₀ b1 (by simp)
  have b2 : b ^ 2 ≤ b ^ 5 := pow_le_pow_right₀ b1 (by simp)
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hb, hc, ⟨U, O, hU, hO, e⟩, hR, hx⟩ := h.rung
  obtain ⟨p₁, q₁, s₁, s₁', hp₁, hq₁, hs₁, hs₁', hb₁, hc₁, ⟨U₁, O₁, hU₁, hO₁, e₁⟩, hR₁, hy⟩ := h'.rung
  have l := Real.log_natCast_nonneg
  rcases min_le_iff.1 (hj (log p + log q) _ _ (log p₁ + log q₁) _ _ (l s) (l s') (l s₁) (l s₁'))
    with h | h
  · refine ⟨p, q, s * (s₁' * s₁), s', hp, hq, by positivity, hs', ?_, ⟨_, _,
      (hU.mul hR₁ (by positivity) hA hB).mono (le_of_eq (by ring)), hO.mono b5,
      by rw [e, Matrix.mul_assoc]⟩, ?_⟩
    · push_cast; linarith [mul_le_mul hb hc₁ (by positivity) (by linarith)]
    · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith
  · refine ⟨p₁, q₁, s₁, s' * s * s₁', hp₁, hq₁, hs₁, by positivity, ?_, ⟨_, _, hU₁.mono b5,
      (hR.mul hO₁ (by positivity) hA hB).mono (le_of_eq (by ring)),
      by rw [e₁, Matrix.mul_assoc]⟩, ?_⟩
    · push_cast; linarith [mul_le_mul hb₁ hc (by positivity) (by linarith)]
    · simp (disch := positivity) only [Nat.cast_mul, Real.log_mul]; linarith

end GaussianFoundations.Cost

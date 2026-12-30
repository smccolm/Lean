-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.AuxiliaryRegisters.FunnelsWithGap

namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log exp)

variable {A B A' B' X Y X' Y' : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] {b c E H M ρ x y y' r d : ℝ} {s j k p q n : ℕ}
  {T : Arr A B A' B' ℤ} {Z : Arr X Y X' Y' ℤ}

/-- `tens (power j T) (1 : Arr (Fin p) (Fin q) (Fin p) (Fin q) ℤ)`, as used in `Cost.Batch.Sizes.bdd_stage`, `Cost.Batch.Sizes.insert`. -/
def stage (T : Arr A B A' B' ℤ) (j p q : ℕ) :=
  tens (power j T) (1 : Arr (Fin p) (Fin q) (Fin p) (Fin q) ℤ)

/-- Predicate for single step used in `Cost.Batch.Sizes.run`, `Cost.Batch.Sizes.insert`. -/
def Part (T : Arr A B A' B' ℤ) (ρ x : ℝ) (j : ℕ) (y : ℝ) (Z : Arr X Y X' Y' ℤ) : Prop :=
  ∃ p q s : ℕ, 0 < p ∧ 0 < q ∧ 0 < s ∧ Through 1 s (stage T j p q) Z ∧
    log p + log q + 2 * ρ * log s + x * j ≤ y

variable (X Y X' Y') in
/-- Conditions for single step with fields including `pos`, `one`, `cA`, `cB`. See `Cost.Batch.Sizes.up`. -/
structure Sizes (T : Arr A B A' B' ℤ) (ρ x c : ℝ) (k : ℕ) (y E : ℝ) : Prop where
  pos : 0 < ρ
  one : 1 ≤ c
  cA : card A ≤ c
  cB : card B ≤ c
  cA' : card A' ≤ c
  cB' : card B' ≤ c
  bdd : Bdd c T
  pow : c ^ k ≤ E
  cX : card X ≤ E
  cY : card Y ≤ E
  cX' : card X' ≤ E
  cY' : card Y' ≤ E
  long : y ≤ log E
  short : y ≤ 2 * ρ * log E
  plain : log (card A') + log (card B') ≤ x
  wideX : log ((c ^ k) ^ 4) + log (card X) ≤ y
  wideY : log ((c ^ k) ^ 4) + log (card Y) ≤ y

lemma card_prod_le {m n : ℕ} (h : card A ≤ E ^ m) (h' : card B ≤ E ^ n) :
    card (A × B) ≤ E ^ (m + n) := by
  rw [Fintype.card_prod, Nat.cast_mul, pow_add]
  exact mul_le_mul h h' (by simp) (le_trans (by simp) h)

namespace Sizes
variable (S : Sizes X Y X' Y' T ρ x c k y' E)
include S

lemma one_le : 1 ≤ E := (one_le_pow₀ S.one).trans S.pow

lemma up {m n : ℕ} (h : b ≤ E ^ m) (hm : m ≤ n := by norm_num) : b ≤ E ^ n :=
  h.trans (pow_le_pow_right₀ S.one_le hm)

lemma up' {n : ℕ} (h : b ≤ E) (hm : 1 ≤ n := by norm_num) : b ≤ E ^ n := S.up (by simpa) hm

lemma words {C : Type} [Fintype C] (h : card C ≤ c) (hj : j ≤ n) : card (Fin j → C) ≤ c ^ n := by
  refine le_trans ?_ (pow_le_pow_right₀ S.one hj)
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]; gcongr

lemma leg {C : Type} [Fintype C] (h : card C ≤ c) (hj : j ≤ k) (hp : p ≤ E) :
    card ((Fin j → C) × Fin p) ≤ E ^ 2 :=
  card_prod_le (m := 1) (n := 1) (S.up' ((S.words h hj).trans S.pow)) (by simpa)

lemma talk (hj : j ≤ n) : card ((Fin j → B') × (Fin j → B)) ≤ (c ^ n) ^ 2 :=
  card_prod_le (m := 1) (n := 1) (by rw [pow_one]; exact S.words S.cB' hj)
    (by rw [pow_one]; exact S.words S.cB hj)

lemma bdd_power (hj : j ≤ k) : Bdd E (power j T) := fun a b => by
  refine le_trans ?_ ((pow_le_pow_right₀ S.one hj).trans S.pow)
  simp only [power, Matrix.of_apply, Int.cast_prod, Finset.abs_prod]
  rw [← Fin.prod_const]; gcongr; exact S.bdd _ _

lemma bdd_stage (hj : j ≤ k) : Bdd E (stage T j p q) := fun _ _ =>
  (abs_mul_le (S.bdd_power hj _ _) (abs_ite_le le_rfl)).trans (by simp)

lemma wires_le_of_log_le (hp : 0 < p) (hq : 0 < q) (hs : 0 < s) (h : log p + log q + 2 * ρ * log s + x * j ≤ y') :
    p ≤ E ∧ q ≤ E ∧ s ≤ E := by
  have := S.pos; have := S.one_le; have := S.long; have := S.short
  have := Real.log_natCast_nonneg p; have := Real.log_natCast_nonneg q
  have : 0 ≤ 2 * ρ * log s := by positivity
  have : 0 ≤ x := le_trans (by positivity) S.plain
  have : 0 ≤ x * j := by positivity
  refine ⟨?_, ?_, ?_⟩ <;> rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  · linarith
  · linarith
  · exact le_of_mul_le_mul_left (a := 2 * ρ) (by linarith) (by positivity)

variable [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B'] [Nonempty X] [Nonempty Y] [Nonempty Y']

omit [Nonempty A] [Nonempty X] [Nonempty Y] in
lemma finish_plain (hj : j ≤ k) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (h : Through 1 s (stage T j p q) Z) (hr : 1 ≤ r)
    (hy : log p + log q + 2 * ρ * log s + x * j + ρ * log r ≤ y')
    (hc : card ((Fin j → B') × (Fin j → B)) ≤ s * r) : Net 1 ρ 0 ((E ^ 7) ^ 5) y' Z := by
  classical
  have hρ := S.pos; have hE := S.one_le; have := NeZero.of_pos hp; have := NeZero.of_pos hq
  obtain ⟨bp, bq, bs⟩ := S.wires_le_of_log_le (j := j) hp hq hs (by nlinarith [Real.log_nonneg hr])
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  have h1 : HasTwoPartyFactorization E _ (power j T) := .intro
    (fun (t : (Fin j → B') × (Fin j → B)) a b => power j T (a, t.1) (b, t.2))
    (fun t a b => if t = (a, b) then 1 else 0) rfl (fun _ _ _ => S.bdd_power hj _ _)
    (fun _ _ _ => abs_ite_le hE) (by simp)
  have h2 := (h1.tens (HasTwoPartyFactorization.one le_rfl)).mul hU (by positivity) (S.leg S.cA hj bp) (S.leg S.cB hj bq)
  have h3 := S.talk hj
  have h4 : 0 < card ((Fin j → B') × (Fin j → B)) := Fintype.card_pos
  generalize card ((Fin j → B') × (Fin j → B)) = t at *
  rw [Matrix.mul_assoc]
  refine net_of_funnel (hO.mono (S.up' hE)) (h2.mono (S.up (m := 3) (le_of_eq (by ring))))
    (by positivity) (S.up (S.leg S.cA' hj bp)) (S.up (S.leg S.cB' hj bq)) (S.up (m := 3) ?_)
    (S.up' S.cY') ?_
  · have := S.one; have := S.pow
    rw [mul_one, Nat.cast_mul, pow_succ]; gcongr; exact h3.trans (by gcongr)
  have h5 := Real.log_le_log (by positivity) hc
  have h6 := mul_le_mul_of_nonneg_right S.plain j.cast_nonneg
  rw [Real.log_mul (by positivity) (by positivity)] at h5
  simp [Real.log_mul, hp.ne', hq.ne', hs.ne', h4.ne']
  linarith [mul_le_mul_of_nonneg_left h5 hρ.le]

omit [Nonempty A'] [Nonempty B'] in
lemma finish_narrow (hj : j ≤ k) (hp : 0 < p) (hq : 0 < q) (hs : 0 < s)
    (h : Through 1 s (stage T j p q) Z) (bp : p ≤ E) (bq : q ≤ E) (bs : s ≤ E)
    (h1 : s ≤ (c ^ k) ^ 2) (h2 : p ≤ c ^ k ∨ q ≤ c ^ k) : Net 1 ρ 0 ((E ^ 7) ^ 5) y' Z := by
  have hE := S.one_le
  have := NeZero.of_pos hp; have := NeZero.of_pos hq; have := NeZero.of_pos hs
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  have hb := bdd_mul hO (S.bdd_stage hj) (by positivity)
    (card_prod_le (S.leg S.cA' hj bp) (S.leg S.cB' hj bq))
  have k1 {C : Type} [Fintype C] {p : ℕ} (h : card C ≤ c) (hp : p ≤ E) :
      card (((Fin j → C) × Fin p) × Fin s) ≤ E ^ 7 :=
    S.up (card_prod_le (n := 1) (S.leg h hj hp) (by simpa))
  have k2 {C : Type} [Fintype C] [Nonempty C] {p : ℕ} [NeZero p] (h : card C ≤ c) (hp : p ≤ c ^ k) :
      log (card (((Fin j → C) × Fin p) × Fin s)) ≤ log ((c ^ k) ^ 4) :=
    Real.log_le_log (Nat.cast_pos.2 Fintype.card_pos) (card_prod_le (n := 2)
      (card_prod_le (m := 1) (n := 1) (by rw [pow_one]; exact S.words h hj) (by simpa)) (by simpa))
  rcases h2 with h2 | h2
  · obtain ⟨O', U', hO', hU', e⟩ := narrow hb hU (by positivity) (S.leg S.cB hj bq)
    rw [e]
    refine net_of_funnel (hO'.mono (le_of_eq (by ring))) (hU'.mono (S.up' hE)) one_pos (k1 S.cA bp)
      (S.up' S.cY) (S.up' (by simpa)) (S.up' S.cY') ?_
    rw [Nat.cast_one, Real.log_one]; linarith [k2 S.cA h2, S.wideY]
  · obtain ⟨O', U', hO', hU', e⟩ := narrow' hb hU (by positivity) (S.leg S.cA hj bp)
    rw [e]
    refine net_of_funnel (hO'.mono (le_of_eq (by ring))) (hU'.mono (S.up' hE)) one_pos (S.up' S.cX)
      (k1 S.cB bq) (S.up' (by simpa)) (S.up' S.cY') ?_
    rw [Nat.cast_one, Real.log_one]; linarith [k2 S.cB h2, S.wideX]

omit S in
lemma exists_split (hn : 0 < n) (h : n ≤ p) :
    ∃ p' : ℕ, 0 < p' ∧ log p' + log n ≤ log 2 + log p ∧ Nonempty (Fin p ↪ Fin p' × Fin n) := by
  have h1 := Nat.div_add_mod p n
  have h2 := Nat.mod_lt p hn
  have hp := hn.trans_le h
  refine ⟨p / n + 1, by positivity, ?_, Function.Embedding.nonempty_of_card_le (by simp; nlinarith)⟩
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by norm_cast; nlinarith [Nat.zero_le (p % n)])

omit S in
lemma one_split {p' q' p₁ q₁ : ℕ} (e : Fin p ↪ Fin p' × Fin p₁) (e' : Fin q ↪ Fin q' × Fin q₁)
    (a b : Fin p × Fin q) : (1 : Matrix _ _ ℤ) a b =
    (1 : Matrix (Fin p' × Fin q') (Fin p' × Fin q') ℤ) ((e a.1).1, (e' a.2).1) ((e b.1).1, (e' b.2).1) *
    (1 : Matrix (Fin p₁ × Fin q₁) (Fin p₁ × Fin q₁) ℤ) ((e a.1).2, (e' a.2).2) ((e b.1).2, (e' b.2).2) := by
  simp only [Matrix.one_apply, ite_zero_mul_ite_zero, mul_one]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff, ← e.apply_eq_iff_eq, ← e'.apply_eq_iff_eq]
  simp only [Prod.ext_iff]
  exact and_and_and_comm

omit [Nonempty A] [Nonempty B] [Nonempty A'] [Nonempty B'] [Nonempty X] [Nonempty Y] [Nonempty Y'] in
lemma insert {κ D : ℕ} (hj : j + κ ≤ k) (hs : 0 < s) (h : Through 1 s (stage T (j + κ) p q) Z)
    (hy : log p + log q + 2 * ρ * log s + x * (j + κ : ℕ) ≤ y) (bp : p ≤ E) (bq : q ≤ E) (bs : s ≤ E)
    (hn : 0 < n) (hp : n ≤ p) (hq : n ≤ q) (hH : 0 ≤ H) (hD : E ^ 7 < 2 ^ D)
    (hG : Gen (H * E ^ 14) M (Net 1 (2 * ρ) 0 E (x * κ + 2 * log n + d)) (spare n (power κ T))) :
    Gen H (M * D ^ 3) (Part T ρ x j (y + (d + 2 * log 2))) Z := by
  have hE := S.one_le
  obtain ⟨p', hp', lp, ⟨e⟩⟩ := exists_split hn hp
  obtain ⟨q', hq', lq, ⟨e'⟩⟩ := exists_split hn hq
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  let u (C : Type) {p p' : ℕ} (e : Fin p ↪ Fin p' × Fin n) (a : (Fin (j + κ) → C) × Fin p) :=
    ((a.1 ∘ Fin.castAdd κ, (e a.2).1), (a.1 ∘ Fin.natAdd j, (e a.2).2))
  let Φ (g : Arr _ _ _ _ ℤ) := (tens (stage T j p' q') g).submatrix (Prod.map (u A' e) (u B' e'))
    (Prod.map (u A e) (u B e'))
  have eq : stage T (j + κ) p q = Φ (spare n (power κ T)) := by
    ext a b
    simp only [Φ, u, stage, spare, tens, power, Matrix.submatrix_apply, Matrix.of_apply, Prod.map_fst,
      Prod.map_snd, Fin.prod_univ_add, Function.comp]
    rw [mul_mul_mul_comm, one_split e e']; rfl
  have cO := card_prod_le (S.leg S.cA' hj bp) (S.leg S.cB' hj bq)
  have cA := S.leg S.cA hj bp
  have cB := S.leg S.cB hj bq
  rw [eq]
  refine .bind (hG.map (fun g => O * Φ g * U) (fun f g => ?_) (fun g hg => bdd_mul (bdd_mul hO
    (b' := E * 1) (fun _ _ => abs_mul_le (S.bdd_stage (by omega) _ _) (hg _ _)) (by positivity) cO)
    (hU.bdd bs) (by positivity) (card_prod_le cA cB)) (by positivity)
    (card_prod_le (card_prod_le (m := 1) (n := 1) (S.up' S.cX') (S.up' S.cY'))
      (card_prod_le (m := 1) (n := 1) (S.up' S.cX) (S.up' S.cY))) (le_of_eq (by ring)) ?_)
    (by positivity) fun _ h => h
  · rw [← Matrix.add_mul, ← Matrix.mul_add]; congr 2; ext; exact mul_add _ _ _
  rintro g ⟨p₁, q₁, s₁, s₂, hp₁, hq₁, hs₁, hs₂, hb, ⟨U', O', hU', hO', eg⟩, hc⟩
  have bs₂ : s₂ ≤ E := le_trans (by norm_cast; exact Nat.le_mul_of_pos_left _ (by positivity)) hb
  have t1 : Through (E ^ 3) s₁ (1 : Arr (Fin p₁) (Fin q₁) _ _ ℤ) g :=
    ⟨O', U', (hO'.bdd bs₂).mono (le_of_eq (by ring)), hU'.mono (S.up' le_rfl), by simpa⟩
  let w (C : Type) (p q : ℕ) : (Fin j → C) × Fin (p * q) ≃ ((Fin j → C) × Fin p) × Fin q :=
    ((Equiv.refl _).prodCongr finProdFinEquiv.symm).trans (Equiv.prodAssoc _ _ _).symm
  have t2 : Through (E ^ 3) s₁ (stage T j (p' * p₁) (q' * q₁)) (tens (stage T j p' q') g) := by
    refine Eq.subst (motive := fun W => Through (E ^ 3) s₁ W (tens (stage T j p' q') g)) ?_
      ((t1.tens (stage T j p' q')).equiv (w _ _ _) (w _ _ _) ((w _ _ _).prodCongr (w _ _ _)))
    ext a b
    exact (mul_assoc _ _ _).trans (congrArg _ (one_split finProdFinEquiv.symm.toEmbedding
      finProdFinEquiv.symm.toEmbedding (a.1.2, a.2.2) (b.1.2, b.2.2)).symm)
  refine ((Through.trans ⟨O, U, hO, hU, rfl⟩ (t2.comp _ _ _) (by positivity) (S.up cA) (S.up cB) cO).digits
    (H := H) (n := D) (lt_of_eq_of_lt (by ring) hD)).mono le_rfl le_rfl fun f hf =>
    ⟨_, _, _, by positivity, by positivity, by positivity, hf, ?_⟩
  push_cast at hy ⊢
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith

lemma run {κ D : ℕ} (hn : 0 < n) (bn : n ≤ c ^ k) (hH : 0 ≤ H) (hD : E ^ 7 < 2 ^ D)
    (hM : 1 ≤ M * D ^ 3) (hd : 0 ≤ d)
    (hG : Gen (H * E ^ 14) M (Net 1 (2 * ρ) 0 E (x * κ + 2 * log n + d)) (spare n (power κ T)))
    (hr : (c ^ j) ^ 2 ≤ r) (m : ℕ) (hj : j + m * κ ≤ k) (h : Part T ρ x (j + m * κ) y Z)
    (hy : y + m * (d + 2 * log 2) + ρ * log r ≤ y') :
    Gen H ((M * D ^ 3) ^ m) (Net 1 ρ 0 ((E ^ 7) ^ 5) y') Z := by
  have r1 : 1 ≤ r := (one_le_pow₀ (one_le_pow₀ S.one)).trans hr
  induction m generalizing y Z with
  | zero =>
    obtain ⟨p, q, s, hp, hq, hs, h, hc⟩ := h
    refine .self (S.finish_plain hj hp hq hs h r1 (by push_cast at hy; linarith) ?_) (by simp)
    exact ((S.talk (by simp)).trans hr).trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hs))
  | succ m ih =>
    rw [Nat.succ_mul, ← add_assoc] at hj h
    obtain ⟨p, q, s, hp, hq, hs, h, hc⟩ := h
    have h0 : 0 ≤ (m + 1 : ℕ) * (d + 2 * log 2) := by positivity
    obtain ⟨bp, bq, bs⟩ := S.wires_le_of_log_le hp hq hs (hc.trans (by
      linarith [mul_nonneg S.pos.le (Real.log_nonneg r1)]))
    rcases le_total ((c ^ k) ^ 2) s with h1 | h1
    · exact .self (S.finish_plain hj hp hq hs h r1 (by linarith)
        (((S.talk hj).trans h1).trans (le_mul_of_one_le_right (by positivity) r1))) (one_le_pow₀ hM)
    by_cases! h2 : p ≤ c ^ k ∨ q ≤ c ^ k
    · exact .self (S.finish_narrow hj hp hq hs h bp bq bs h1 h2) (one_le_pow₀ hM)
    rw [pow_succ']
    exact (S.insert hj hs h hc bp bq bs hn (Nat.cast_le.1 (bn.trans h2.1.le))
      (Nat.cast_le.1 (bn.trans h2.2.le)) hH hD hG).bind (pow_nonneg (by linarith) _) fun f hf =>
      ih (by omega) hf (by push_cast at hy; linarith)

end Sizes
end GaussianFoundations.Cost.Batch

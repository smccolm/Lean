-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.Ladders.Basic

namespace GaussianFoundations.Cost.Batch
open Fintype (card)
open Real (log)
open Matrix

variable {A B A' B' C D C' D' X Y X' Y' J : Type} [Fintype A] [Fintype B] [Fintype A'] [Fintype B']
  [Fintype C] [Fintype D] [Fintype C'] [Fintype D'] [Fintype X] [Fintype Y] [Fintype X']
  [Fintype Y'] [Fintype J] {b b' c H H' M M' ρ y : ℝ} {s s' : ℕ}

omit [Fintype A] [Fintype C] in
lemma bdd_mul {S : Matrix A B ℤ} {T : Matrix B C ℤ} (h : Bdd b S) (h' : Bdd b' T) (hb : 0 ≤ b * b')
    (hc : card B ≤ c) : Bdd (b * b' * c) (S * T) :=
  fun i j => abs_sum_le_card (fun k => abs_mul_le (h i k) (h' k j)) hb hc

lemma abs_ite_le {p : Prop} [Decidable p] (hb : 1 ≤ b) : |((if p then 1 else 0 : ℤ) : ℝ)| ≤ b := by
  split_ifs <;> simp <;> linarith

/-- `∃ F, Near H F Z ∧ F.card ≤ M ∧ ∀ f ∈ F, P f`, as used in `Cost.Batch.Gen.sum`, `Cost.Batch.Gen.map`. -/
def Gen (H M : ℝ) (P : Matrix A B ℤ → Prop) (Z : Matrix A B ℤ) : Prop :=
  ∃ F, Near H F Z ∧ F.card ≤ M ∧ ∀ f ∈ F, P f

namespace Gen
variable {P Q : Matrix A B ℤ → Prop} {Z : Matrix A B ℤ}

lemma self (h : P Z) (hM : 1 ≤ M) : Gen H M P Z := ⟨{Z}, by simp [Near], by simpa, by simpa⟩

lemma mono (h : Gen H M P Z) (hH : H' ≤ H) (hM : M ≤ M') (hP : ∀ f, P f → Q f) : Gen H' M' Q Z :=
  h.imp fun _ h => ⟨fun ℓ hℓ => h.1 ℓ (hℓ.mono hH), h.2.1.trans hM, fun f hf => hP f (h.2.2 f hf)⟩

lemma bind (h : Gen H M P Z) (hM : 0 ≤ M') (hP : ∀ f, P f → Gen H M' Q f) : Gen H (M * M') Q Z := by
  obtain ⟨F, h1, h2, h3⟩ := h
  choose! G g1 g2 g3 using fun f hf => hP f (h3 f hf)
  refine ⟨F.biUnion G, fun ℓ hℓ h => h1 ℓ hℓ fun f hf => g1 f hf ℓ hℓ fun g hg =>
    h g (Finset.mem_biUnion.2 ⟨f, hf, hg⟩), ?_, fun g hg => ?_⟩
  · refine (Nat.cast_le.2 Finset.card_biUnion_le).trans ?_
    push_cast
    refine (Finset.sum_le_card_nsmul _ _ _ g2).trans ?_
    rw [nsmul_eq_mul]; gcongr
  · obtain ⟨f, hf, hg⟩ := Finset.mem_biUnion.1 hg; exact g3 f hf g hg

/-- Construction for funnels with gap in terms of `Cost.pair`. -/
def pairHom (ℓ : Matrix A B ℤ) : Matrix A B ℤ →+ ℤ :=
  .mk' (pair ℓ) fun _ _ => by simp [pair, mul_add, Finset.sum_add_distrib]

lemma sum (a : J → ℤ) (f : J → Matrix A B ℤ) (h : ∀ j, P (f j)) :
    Gen H (card J) P (∑ j, a j • f j) := by
  refine ⟨Finset.univ.image f, fun ℓ _ hℓ => ?_, Nat.cast_le.2 Finset.card_image_le, by simpa⟩
  have h0 (j : J) : pairHom ℓ (f j) = 0 := hℓ _ (by simp)
  change pairHom ℓ _ = 0
  simp only [map_sum, map_zsmul, h0, smul_zero, Finset.sum_const_zero]

lemma map {Q : Matrix C D ℤ → Prop} (h : Gen H' M P Z) (Φ : Matrix A B ℤ → Matrix C D ℤ)
    (ha : ∀ f g, Φ (f + g) = Φ f + Φ g) (hb : ∀ g, Bdd 1 g → Bdd b (Φ g)) (h0 : 0 ≤ H * b)
    (hc : card (C × D) ≤ c) (hH : H * b * c ≤ H') (hP : ∀ f, P f → Q (Φ f)) : Gen H M Q (Φ Z) := by
  classical
  obtain ⟨F, h1, h2, h3⟩ := h
  refine ⟨F.image Φ, fun ℓ hℓ hF => ?_, (Nat.cast_le.2 Finset.card_image_le).trans h2,
    Finset.forall_mem_image.2 fun f hf => hP f (h3 f hf)⟩
  let L := (pairHom ℓ).comp (.mk' Φ ha)
  have e (f) : pair (.of fun i j => L (single i j 1)) f = L f := by
    conv_rhs => rw [matrix_eq_sum_single f]
    simp only [map_sum, pair]
    congr! 2 with i _ j
    rw [mul_comm, of_apply, Int.cast_id, ← smul_eq_mul, ← map_zsmul, smul_single, smul_eq_mul, mul_one]
  refine (e Z).symm.trans (h1 _ (fun i j => le_trans ?_ hH) fun f hf =>
    (e f).trans (hF _ (Finset.mem_image_of_mem _ hf)))
  change |((pair ℓ (Φ (single i j 1)) : ℤ) : ℝ)| ≤ _
  rw [pair, ← Fintype.sum_prod_type']
  exact abs_sum_le_card (fun k => abs_mul_le (hℓ _ _) (hb _ (fun _ _ => abs_ite_le le_rfl) _ _)) h0 hc

end Gen

lemma exists_digits (n : ℕ) (z : ℤ) (h : |(z : ℝ)| < 2 ^ n) :
    ∃ d : Fin n → ℤ, (∀ i, |(d i : ℝ)| ≤ 1) ∧ z = ∑ i, 2 ^ i.1 * d i := by
  replace h : |z| < 2 ^ n := by exact_mod_cast h
  induction n generalizing z with
  | zero => exact ⟨0, by simp, by simpa using h⟩
  | succ n ih =>
    obtain ⟨w, h1, h2⟩ : ∃ w : ℤ, |w| < 2 ^ n ∧ |z - 2 * w| ≤ 1 := by
      simp only [abs_lt, abs_le, pow_succ] at h ⊢
      rcases le_total 0 z with hz | hz
      exacts [⟨z / 2, by omega⟩, ⟨(z + 1) / 2, by omega⟩]
    obtain ⟨d, hd, e⟩ := ih w h1
    refine ⟨Fin.cons (z - 2 * w) d, Fin.cases (by rw [Fin.cons_zero]; exact_mod_cast h2) hd, ?_⟩
    simp [Fin.sum_univ_succ, pow_succ', mul_assoc, ← Finset.mul_sum, ← e]

/-- Predicate for funnels with gap used in `Cost.Batch.Through.mono`, `Cost.Batch.Through.comp`. -/
def Through (b : ℝ) (s : ℕ) (W : Arr A B A' B' ℤ) (Z : Arr X Y X' Y' ℤ) : Prop :=
  ∃ (O : Arr A' B' X' Y' ℤ) (U : Arr X Y A B ℤ), Bdd b O ∧ HasTwoPartyFactorization b s U ∧ Z = O * W * U

omit [Fintype A'] [Fintype B'] [Fintype C'] [Fintype D'] [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma tens_mul_tens (S : Arr A B A' B' ℤ) (T : Arr C D C' D' ℤ) (S' : Arr X Y A B ℤ)
    (T' : Arr X' Y' C D ℤ) : tens S T * tens S' T' = tens (S * S') (T * T') := by
  ext i j
  simp only [tens, mul_apply, of_apply, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.prodProdProdComm _ _ _ _) _ _ fun _ => mul_mul_mul_comm _ _ _ _

namespace Through
variable {W : Arr A B A' B' ℤ} {W' : Arr C D C' D' ℤ} {Z : Arr X Y X' Y' ℤ}

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma mono (h : Through b s W Z) (hb : b ≤ b') : Through b' s W Z := by
  obtain ⟨O, U, hO, hU, e⟩ := h
  exact ⟨O, U, hO.mono hb, hU.mono hb, e⟩

omit [Fintype X] [Fintype Y] in
omit [Fintype X'] [Fintype Y'] in
lemma trans (h : Through 1 s W Z) (h' : Through b s' W' W) (hb : 0 ≤ b) (hA : card A ≤ c)
    (hB : card B ≤ c) (hc : card (A' × B') ≤ c) : Through (b * c) (s' * s) W' Z := by
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  obtain ⟨O', U', hO', hU', rfl⟩ := h'
  exact ⟨O * O', U' * U, by simpa using bdd_mul hO hO' (by simpa) hc,
    by simpa using hU'.mul hU (by simpa) hA hB, by simp only [Matrix.mul_assoc]⟩

omit [Fintype C] [Fintype D] [Fintype C'] [Fintype D'] [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma comp (h : Through b s W Z) (f : C → X) (g : D → Y) (u : C' × D' → X' × Y') :
    Through b s W (Z.submatrix u (Prod.map f g)) := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  exact ⟨O.submatrix u id, U.submatrix id (Prod.map f g), fun _ _ => hO _ _,
    ⟨fun t => (α t).submatrix id f, fun t => (β t).submatrix id g, fun _ _ _ => h1 _ _ _,
      fun _ _ _ => h2 _ _ _, fun _ _ => h3 _ _⟩, rfl⟩

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
lemma equiv (h : Through b s W Z) (f : C ≃ A) (g : D ≃ B) (u : C' × D' ≃ A' × B') :
    Through b s (W.submatrix u (f.prodCongr g)) Z := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  exact ⟨O.submatrix id u, U.submatrix (f.prodCongr g) id, fun _ _ => hO _ _,
    ⟨fun t => (α t).submatrix f id, fun t => (β t).submatrix g id, fun _ _ _ => h1 _ _ _,
      fun _ _ _ => h2 _ _ _, fun _ _ => h3 _ _⟩, by rw [submatrix_mul_equiv, submatrix_mul_equiv]; rfl⟩

omit [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y'] in
protected lemma tens (h : Through b s W Z) (W' : Arr C D C' D' ℤ) :
    Through b s (tens W' W) (tens W' Z) := by
  classical
  obtain ⟨O, U, hO, hU, rfl⟩ := h
  exact ⟨tens 1 O, tens 1 U, fun _ _ => (abs_mul_le (abs_ite_le le_rfl) (hO _ _)).trans (by simp),
    by simpa using (HasTwoPartyFactorization.one (A := C) (B := D) le_rfl).tens hU, by simp [tens_mul_tens]⟩

lemma digits (h : Through b s W Z) {n : ℕ} (hn : b < 2 ^ n) : Gen H (n ^ 3) (Through 1 s W) Z := by
  obtain ⟨O, U, hO, ⟨α, β, h1, h2, h3⟩, rfl⟩ := h
  choose o o1 o2 using fun i j => exists_digits n _ ((hO i j).trans_lt hn)
  choose f f1 f2 using fun t i j => exists_digits n _ ((h1 t i j).trans_lt hn)
  choose g g1 g2 using fun t i j => exists_digits n _ ((h2 t i j).trans_lt hn)
  let O' (d : Fin n) : Arr A' B' X' Y' ℤ := .of fun i j => o i j d
  let U' (d : Fin n × Fin n) : Arr X Y A B ℤ := .of fun i j => ∑ t, f t i.1 j.1 d.1 * g t i.2 j.2 d.2
  have eO : O = ∑ d, (2 ^ d.1 : ℤ) • O' d := by ext i j; simp [O', Matrix.sum_apply, ← o2]
  have eU : U = ∑ d, (2 ^ d.1.1 * 2 ^ d.2.1 : ℤ) • U' d := by
    ext i j
    simp only [U', Matrix.sum_apply, h3, Matrix.smul_apply, of_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    congr! 1 with t
    simp only [f2, g2, Finset.sum_mul_sum, Fintype.sum_prod_type, mul_mul_mul_comm]
  convert Gen.sum (H := H) (P := Through 1 s W)
    (fun d : Fin n × Fin n × Fin n => 2 ^ d.1.1 * (2 ^ d.2.1.1 * 2 ^ d.2.2.1))
    (fun d => O' d.1 * W * U' d.2) fun d => ⟨O' d.1, U' d.2, fun _ _ => o1 _ _ _,
      .intro (fun t i j => f t i j d.2.1) (fun t i j => g t i j d.2.2) (by simp)
        (fun _ _ _ => f1 _ _ _ _) (fun _ _ _ => g1 _ _ _ _) fun _ _ => rfl, rfl⟩ using 1
  · simp; ring
  rw [eO, Matrix.sum_mul, Matrix.sum_mul, Fintype.sum_prod_type, eU]
  simp only [Matrix.smul_mul]
  simp only [Matrix.mul_sum, Matrix.mul_smul, Finset.smul_sum, smul_smul]

end Through

omit [Fintype X] [Fintype Y] [Fintype X'] in
lemma net_of_funnel [Nonempty A] [Nonempty B] [Nonempty Y'] {O : Arr A B X' Y' ℤ}
    {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization b s U) (h0 : 0 < s) (hA : card A ≤ b)
    (hB : card B ≤ b) (hs : s ≤ b) (hY : card Y' ≤ b)
    (hy : log (card A) + log (card B) + ρ * log s ≤ y) : Net 1 ρ 0 (b ^ 5) y (O * U) := by
  classical
  have hb : 1 ≤ b := le_trans (by exact_mod_cast h0) hs
  refine ⟨card A, card B, s, card (Y' × B), Fintype.card_pos, Fintype.card_pos, h0, Fintype.card_pos,
    ?_, .intro hU (.intro (fun (t : Y' × B) i j => O (i, t.1) (j, t.2))
      (fun t i j => if t = (i, j) then 1 else 0) rfl (fun _ _ _ => hO _ _)
      (fun _ _ _ => abs_ite_le hb) (U := O) (by simp)) rfl rfl rfl |> fun h =>
        Ladder.mono h (le_self_pow₀ hb (by simp)), by simpa using hy⟩
  rw [Fintype.card_prod, Nat.cast_mul, show b ^ 5 = b * b * b * (b * b) by ring]
  gcongr

omit [Fintype X] [Fintype J] in
lemma narrow {O : Matrix J (A × B) ℤ} {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization 1 s U)
    (hb : 0 ≤ b) (hB : card B ≤ c) : ∃ (O' : Matrix J ((A × Fin s) × Y) ℤ)
    (U' : Arr X Y (A × Fin s) Y ℤ),
    Bdd (b * c) O' ∧ HasTwoPartyFactorization 1 1 U' ∧ O * U = O' * U' := by
  classical
  obtain ⟨f, g, hf, hg, e⟩ := hU
  refine ⟨.of fun i j => ∑ z, O i (j.1.1, z) * g j.1.2 z j.2,
    .of fun i j => f i.1.2 i.1.1 j.1 * if i.2 = j.2 then 1 else 0,
    fun _ _ => abs_sum_le_card (fun _ => (abs_mul_le (hO _ _) (hg _ _ _)).trans (by simp)) hb hB,
    .intro (fun (_ : Unit) i j => f i.2 i.1 j) (fun _ i j => if i = j then 1 else 0) rfl
      (fun _ _ _ => hf _ _ _) (fun _ _ _ => abs_ite_le le_rfl) (by simp), ?_⟩
  ext i j
  simp only [mul_apply, of_apply, Fintype.sum_prod_type, e, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  simp only [Finset.mul_sum, Finset.sum_mul]
  congr! 1 with a
  rw [Finset.sum_comm]
  congr! 2; ring

omit [Fintype A] [Fintype B] [Fintype X] [Fintype Y] in
lemma rung_submatrix_swap {U : Arr X Y A B ℤ} (h : HasTwoPartyFactorization b s U) : HasTwoPartyFactorization b s (U.submatrix .swap .swap) := by
  obtain ⟨f, g, hf, hg, e⟩ := h
  exact ⟨g, f, hg, hf, fun _ _ => by simp [e, mul_comm]⟩

omit [Fintype Y] [Fintype J] in
lemma narrow' {O : Matrix J (A × B) ℤ} {U : Arr X Y A B ℤ} (hO : Bdd b O) (hU : HasTwoPartyFactorization 1 s U)
    (hb : 0 ≤ b) (hA : card A ≤ c) : ∃ (O' : Matrix J (X × B × Fin s) ℤ)
    (U' : Arr X Y X (B × Fin s) ℤ),
    Bdd (b * c) O' ∧ HasTwoPartyFactorization 1 1 U' ∧ O * U = O' * U' := by
  obtain ⟨O', U', h1, h2, e⟩ := narrow (O := O.submatrix id .swap) (fun _ _ => hO _ _) (rung_submatrix_swap hU) hb hA
  refine ⟨O'.submatrix id .swap, _, fun _ _ => h1 _ _, rung_submatrix_swap h2, ?_⟩
  refine .trans ?_ (submatrix_mul_equiv O' U' id (.prodComm _ _) Prod.swap).symm
  rw [← e]
  exact (congrArg (·.submatrix id Prod.swap) (submatrix_mul_equiv O U id (.prodComm _ _) Prod.swap)).symm

end GaussianFoundations.Cost.Batch

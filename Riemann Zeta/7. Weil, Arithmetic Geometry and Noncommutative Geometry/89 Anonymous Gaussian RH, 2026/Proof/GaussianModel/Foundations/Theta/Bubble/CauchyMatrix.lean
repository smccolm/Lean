-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Bubble.BlockMatrixSize

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub NumberField
open Ideles (Place IsRadius)
open scoped Classical Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {ι κ : Type} {T : Finset K} {m α N : ℕ}

theorem index_lt (i : Fin m × Fin N) : index i < m * N := by have := i.1.2; have := i.2.2; unfold index; nlinarith

theorem index_inj {i j : Fin m × Fin N} : index i = index j ↔ i = j := by
  rw [← finProdFinEquiv.apply_eq_iff_eq, Fin.ext_iff]; simp [index, mul_comm, add_comm]

theorem block_eq {a : Big K κ ι} {k i} (b : Large K) (h : ∀ n p q, a n (k, p) (i, q) = b.1 n p q) : block a k i = b := by
  have e : (fun n => (a n).submatrix (k, ·) (i, ·)) = b.1 := by ext; exact h ..
  simp [block, e]

theorem op_single [Fintype ι] {a : Big K κ ι} {k} (i) (h : ∀ j ≠ i, ∀ n p q, a n (k, p) (j, q) = 0) (x) :
    op 𝓜 a x k = 𝓜.act (block a k i) (x i) :=
  Fintype.sum_eq_single i fun j n => by rw [block_eq 0 (h j n), map_zero]; rfl

omit [NumberField K] in
theorem cauchy_cases {ρ : K} {n} (P : K → Prop) (zero : P 0) (one : P 1)
    (h : ∀ a b : T, a ≠ b → ∀ j t : ℕ, ∀ e ≤ m * n !, P ((-1) ^ j * (e - 1).choose t * (ρ / (a - b)) ^ e)) (a b) :
    P (cauchy T ρ m α n a b) := by
  simp only [cauchy, Matrix.of_apply]; split_ifs with e
  exacts [one, zero, zero, h _ _ e _ _ _ ((Nat.sub_le ..).trans (index_lt _).le)]

theorem admissible_of_cauchy (ρ : K) {c : Big K _ _} (h : ∀ n a b, c n a b = cauchy T ρ m α n a b ∨ c n a b = 0) : Admissible c := by
  refine admissible_of_terms (fun s : T × T => ρ / (s.1 - s.2)) m fun n a b => ?_
  let P (x : K) := ∃ s : T × T, ∃ j r t e : ℕ, x = (-1) ^ j * r.choose t * (ρ / (s.1 - s.2)) ^ e ∧ r ≤ m * n ! ∧ e ≤ m * n.factorial
  have z : P 0 := ⟨(a.1.1, b.1.1), 0, 0, 1, 0, by simp⟩
  obtain e | e := h n a b <;> rw [e]
  exacts [cauchy_cases P z ⟨(a.1.1, b.1.1), 0, 0, 0, 0, by simp⟩ (fun a b _ j t e l => ⟨(a, b), j, _, t, e, rfl, by omega, l⟩) .., z]

theorem admissible_cauchy (ρ : K) : Admissible (cauchy T ρ m α) := admissible_of_cauchy ρ fun _ _ _ => .inl rfl

theorem op_cauchy (ρ : K) (h : α ≤ m) (x) (a : T × Fin α) : op 𝓜 (cauchy T ρ m α) x (a.1, a.2.castLE h) = x a := by
  have e n p q b : cauchy T ρ m α n ((a.1, a.2.castLE h), p) (b, q) = if a = b ∧ p = q then 1 else 0 := by
    have : index (a.2.castLE h, p) = index (a.2, p) := rfl
    simp [cauchy, this, index_lt, index_inj, Prod.ext_iff, ite_and]
  rw [op_single 𝓜 a fun j n => by simp [e, n.symm], block_eq 1 (by simp [e, Matrix.one_apply]), _root_.map_one]; rfl

variable {ρ : Kˣ} {r : ℝ}

theorem valuation_cauchy (h : IsRadius T ρ r) (p : Place K) (n) : ∀ a b, p.valuation K (cauchy T ρ m α n a b) ≤ 1 :=
  cauchy_cases (p.valuation K · ≤ 1) (by simp) (by simp) fun a b n _ _ _ _ => (valuation_term ..).trans <|
    pow_le_one' (p.valuation_le_one (K := K) ⟨_, (h a a.2 b b.2 (mod_cast n)).1⟩) _

theorem bundle_fractions (ρ : K) : Bdl (fractions 𝓜 T ρ m α) := class_image 𝓜.bdl_graph (Class.top _)

theorem ht_fractions (h : IsRadius T ρ r) (p : 0 ≤ r) (l : α ≤ m) : ht (fractions 𝓜 T ρ m α) ≤ Module.finrank ℚ K * r * m ^ 2 * T.card := by
  refine (ht_image_le 𝓜 (b := r * m) (by positivity) (fun n => ?_) (valuation_cauchy h)).trans ?_
  · refine cauchy_cases (house · ≤ _) (by simp [house, Real.exp_nonneg]) (by simp [house]; positivity) fun a b ne j t e l => ?_
    have : house (ρ / (a - b) : K) ≤ Real.exp r / 2 :=
      (canonicalEmbedding.norm_le_iff ..).2 fun f => (h a a.2 b b.2 (mod_cast ne)).2 (.mk f)
    have := house_nonneg (ρ / (a - b) : K)
    calc _ ≤ 2 ^ e * (Real.exp r / 2) ^ e := (house_term ..).trans (by gcongr <;> simp)
      _ = Real.exp (r * e) := by rw [← mul_pow, mul_comm r, Real.exp_nat_mul]; congr; ring
      _ ≤ _ := by rw [mul_assoc]; gcongr; exact_mod_cast l
  · grw [Nat.card_prod, Nat.card_fin, l]; simp; linarith

/-- Construction for cauchy matrix used in `Theta.Bubble.op_rescale`, `Theta.Bubble.rescale_mem`. -/
def rescale (T : Finset K) (m : ℕ) (u : K) : Big K (T × Fin m) (T × Fin m) := fun _ => .diagonal fun a => u ^ index (a.1.2, a.2)

theorem admissible_rescale (u : K) : Admissible (rescale T m u) := admissible_of_terms (fun _ : Unit => u) m fun n a b => by
  obtain rfl | n := eq_or_ne a b
  exacts [⟨(), 0, 0, 0, index (a.1.2, a.2), by simp [rescale, (index_lt _).le]⟩, ⟨(), 0, 0, 1, 0, by simp [rescale, n]⟩]

theorem op_rescale (u : K) (x a) : op 𝓜 (rescale T m u) x a = 𝓜.act (block (rescale T m u) a a) (x a) :=
  op_single 𝓜 a (fun j n => by simp [rescale, n.symm]) x

theorem op_rescale_inv {u : K} (h : u ≠ 0) (x) : op 𝓜 (rescale T m u⁻¹) (op 𝓜 (rescale T m u) x) = x := by
  rw [← op_mul (admissible_rescale _) (admissible_rescale _)]; ext a
  rw [op_single 𝓜 a fun j n => by simp [rescale, n.symm], block_eq 1 (by simp +contextual [rescale, h, Matrix.one_apply, Matrix.diagonal_apply]), _root_.map_one]; rfl

theorem rescale_mem (u ρ : K) {x} (h : x ∈ fractions 𝓜 T ρ m α) : op 𝓜 (rescale T m u) x ∈ fractions 𝓜 T (u * ρ) m α := by
  obtain ⟨x, -, rfl⟩ := mem_image.1 h
  refine mem_image.2 ⟨op 𝓜 (rescale T α u) x, trivial, ?_⟩
  rw [← op_mul (admissible_cauchy _) (admissible_rescale _), ← op_mul (admissible_rescale _) (admissible_cauchy _)]
  congr 2; ext n a b
  simp only [rescale, Matrix.mul_diagonal, Matrix.diagonal_mul, cauchy, Matrix.of_apply]
  split_ifs with _ e l
  · simp [e]
  · simp
  · simp
  · rw [← pow_sub_mul_pow u ((index_lt (b.1.2, b.2)).le.trans (not_lt.1 l)), mul_div_assoc, mul_pow]; ring

end GaussianFoundations.Theta.Bubble

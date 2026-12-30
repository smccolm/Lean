import GaussianModel.Foundations.Theta.Bubble.CauchyMatrix
import GaussianModel.Foundations.Theta.Bubble.DirectSums

noncomputable section
namespace GaussianFoundations.Theta.Bubble
open Lin.Sub Reduction
open Finset hiding mem_image
open Ideles (Place pnorm IsRadius)
open scoped Classical Nat
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] (𝓜 : LargeMatrices K L) {p : Place K}

theorem binomial_tail {x : K} (h : p.valuation K x < 1) :
    ∀ r n : ℕ, p.valuation K ((1 - x)⁻¹ ^ r - ∑ i ∈ range n, r.multichoose i * x ^ i) ≤ p.valuation K x ^ n
  | r, 0 => by simp [Valuation.map_one_sub_of_lt _ h]
  | 0, n + 1 => by simp [sum_range_succ']
  | r + 1, n + 1 => by
    have z : 1 - x ≠ 0 := fun z => by simp [← sub_eq_zero.1 z] at h
    have := mul_le_mul_right (binomial_tail h (r + 1) n) (p.valuation K x)
    rw [← map_mul, ← pow_succ'] at this
    convert (p.valuation K).map_add_le (binomial_tail h r (n + 1)) this using 2
    simp only [sum_range_succ', Nat.multichoose_succ_succ, Nat.multichoose_zero_right, Nat.cast_add, add_mul, sum_add_distrib, pow_succ,
      ← mul_assoc, ← sum_mul]
    linear_combination (1 - x)⁻¹ ^ r * mul_inv_cancel₀ z

theorem multipole {ρ a b z : K} {θ : ℤ} (n0 : ρ ≠ 0) (hρ : p.valuation K ρ ≤ .exp θ) (hb : p.valuation K (b - z) ≤ .exp θ)
    (ha : .exp θ < p.valuation K (a - z)) (j s n : ℕ) :
    p.valuation K ((j + s).choose j * (ρ / (a - b)) ^ (j + s + 1) -
      ∑ t ∈ range n, (j + t).choose j * (ρ / (a - z)) ^ (j + t + 1) * (t.choose s * ((b - z) / ρ) ^ (t - s))) ≤ .exp (-n) := by
  have ne : a - z ≠ 0 := fun e => by simp [e] at ha
  have small {y} (h : p.valuation K y ≤ .exp θ) : p.valuation K (y / (a - z)) ≤ .exp (-1) := by
    rw [← WithZero.lt_mul_exp_iff_le (by simp), map_div₀, ← WithZero.exp_add]; exact (div_lt_one₀ (pos_of_gt ha)).2 (h.trans_lt ha)
  have e : ∑ t ∈ range n, (j + t).choose j * (ρ / (a - z)) ^ (j + t + 1) * (t.choose s * ((b - z) / ρ) ^ (t - s)) =
      (j + s).choose j * (ρ / (a - z)) ^ (j + s + 1) * ∑ i ∈ range (n - s), (j + s + 1).multichoose i * ((b - z) / (a - z)) ^ i := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih]
      obtain l | l := lt_or_ge n s
      · simp [Nat.choose_eq_zero_of_lt l, Nat.sub_eq_zero_of_le l.le, Nat.sub_eq_zero_of_le l]
      obtain ⟨i, rfl⟩ := exists_add_of_le l
      have c : ((j + (s + i)).choose j * (s + i).choose s : K) = (j + s + 1).multichoose i * (j + s).choose j := by
        norm_cast
        rw [Nat.multichoose_eq, show j + s + 1 + i - 1 = j + s + i by omega, ← Nat.choose_symm_add (a := j + s), Nat.choose_mul (by omega)]
        simp [add_assoc]
      rw [show s + i + 1 - s = i + 1 by omega, Nat.add_sub_cancel_left, sum_range_succ, ← div_mul_div_cancel₀ (a := b - z) (c := a - z) n0]
      generalize ρ / (a - z) = y, (b - z) / ρ = w
      linear_combination y ^ (j + s + i + 1) * w ^ i * c
  have e' : ρ / (a - b) = ρ / (a - z) * (1 - (b - z) / (a - z))⁻¹ := by
    rw [one_sub_div ne, inv_div, div_mul_div_cancel₀ ne, sub_sub_sub_cancel_right]
  rw [e, e', mul_pow, ← mul_assoc, ← mul_sub, map_mul, map_mul, map_pow]
  grw [valuation_natCast, binomial_tail ((small hb).trans_lt (by decide)), small hρ, small hb]
  rw [one_mul, ← pow_add, ← WithZero.exp_nsmul, WithZero.exp_le_exp, nsmul_eq_mul]; omega

variable {β : Type} [Fintype β] {T : Finset K} {F : β → Finset K} (h : Parts T F) {ρ : Kˣ} {θ : ℤ} (hρ : p.valuation K ρ ≤ .exp θ)
  (ball : ∀ B, ∃ z, ∀ a ∈ T, a ∈ F B ↔ p.valuation K (a - z) ≤ .exp θ)
include hρ ball

theorem exists_moments (m α e : ℕ) : ∃ (Q : Big K (β × Fin e) (T × Fin α)) (E : Big K (T × Fin m) (T × Fin α)), Admissible E ∧
    (∀ n a b, p.valuation K (E n a b) ≤ .exp (-(e * n !))) ∧
    ∀ x, op 𝓜 Q x = 0 → op 𝓜 (cauchy T ρ m α) x - op 𝓜 E x ∈ h.glue fun B => fractions 𝓜 (F B) ρ m α := by
  choose z ball using ball
  let C : Big K _ _ := fun n => .of fun a b => if ∃ B, a.1.1.1 ∈ F B ∧ b.1.1.1 ∈ F B then cauchy T ρ m α n a b else 0
  let P : Big K (T × Fin m) (β × Fin e) := fun n => .of fun a b =>
    let j := index (a.1.2, a.2) - α * n.factorial
    let t := index (b.1.2, b.2)
    if a.1.1.1 ∈ F b.1.1 ∨ index (a.1.2, a.2) < α * n ! then 0 else (-1) ^ j * (j + t).choose j * (ρ / (a.1.1 - z b.1.1)) ^ (j + t + 1)
  let Q : Big K (β × Fin e) (T × Fin α) := fun n => .of fun a b =>
    let t := index (a.1.2, a.2)
    let s := α * n.factorial - 1 - index (b.1.2, b.2)
    if b.1.1.1 ∈ F a.1.1 then t.choose s * ((b.1.1 - z a.1.1) / ρ) ^ (t - s) else 0
  have hC : Admissible C := admissible_of_cauchy (ρ : K) fun _ _ _ => ite_eq_or_eq ..
  have hP : Admissible P := admissible_of_terms (fun s : T × β => ρ / (s.1 - z s.2)) (m + e) fun n a b => by
    have := index_lt (a.1.2, a.2); have := index_lt (b.1.2, b.2)
    use (a.1.1, b.1.1); simp only [P, Matrix.of_apply, add_mul]; split
    exacts [⟨0, 0, 1, 0, by simp⟩, ⟨_, _, _, _, rfl, by omega⟩]
  have hQ : Admissible Q := admissible_of_terms (fun s : T × β => (s.1 - z s.2) / ρ) e fun n a b => by
    have := index_lt (a.1.2, a.2)
    use (b.1.1, a.1.1), 0; simp only [Q, Matrix.of_apply, pow_zero, one_mul]; split
    exacts [⟨_, _, _, rfl, by omega⟩, ⟨0, 1, 0, by simp⟩]
  have hS := hC.add (admissible_mul hP hQ)
  have hE := (admissible_cauchy (ρ : K)).add hS.neg
  refine ⟨Q, _, hE, fun n a b => ?_, fun x hx => ?_⟩
  · obtain ⟨B, hB, u⟩ := h.unique _ b.1.1.2
    replace u B' : b.1.1.1 ∈ F B' ↔ B' = B := ⟨u B', (· ▸ hB)⟩
    simp only [Pi.add_apply, Pi.neg_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single B fun B' n => by simp [Q, u, n]]
    by_cases ha : a.1.1.1 ∈ F B
    · simp [C, P, u, ha]
    have ne : a.1.1 ≠ b.1.1 := fun e => ha (e ▸ hB)
    by_cases l : index (a.1.2, a.2) < α * n.factorial
    · simp [C, P, cauchy, ne, l]
    have := index_lt (b.1.2, b.2)
    have M := multipole ρ.ne_zero hρ ((ball B _ b.1.1.2).1 hB) (not_le.1 (mt (ball B _ a.1.1.2).2 ha))
      (index (a.1.2, a.2) - α * n !) (α * n.factorial - 1 - index (b.1.2, b.2)) (e * n !)
    rw [show index (a.1.2, a.2) - α * n ! + (α * n.factorial - 1 - index (b.1.2, b.2)) = index (a.1.2, a.2) - index (b.1.2, b.2) - 1 by omega,
      Nat.sub_add_cancel (by omega), sum_range, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Nat.cast_mul] at M
    have i (t : Fin e × Fin n !) : finProdFinEquiv t = index t := by simp [index, mul_comm, add_comm]
    simp only [i, mul_assoc] at M
    simpa [C, P, Q, cauchy, ne, l, u, ha, mul_assoc, ← mul_sum, ← sub_eq_add_neg, ← mul_sub] using M
  · have := op_add (𝓜 := 𝓜) hE hS x
    rw [neg_add_cancel_right] at this
    rw [this, add_sub_cancel_left, op_add hC (admissible_mul hP hQ), op_mul hP hQ, hx, map_zero, add_zero, h.mem_glue]
    refine fun B => mem_image.2 ⟨fun b => x (h.incl B b), trivial, funext fun a => ?_⟩
    refine Fintype.sum_of_injective (h.incl B) (fun _ _ => by simp [Prod.ext_iff]) _ _ (fun b n => ?_) fun b => ?_
    · suffices ¬∃ B, a.1.1 ∈ F B ∧ b.1.1 ∈ F B by rw [block_eq (a := C) (k := h.incl B a) (i := b) 0 fun _ _ _ => ite_eq_right this, map_zero]; rfl
      rintro ⟨B', ha, hb⟩
      obtain rfl := (h.unique _ (h.subset _ a.1.2)).unique ha a.1.2
      exact n ⟨(⟨_, hb⟩, b.2), rfl⟩
    · congr 2
      refine block_eq _ fun n _ _ => ?_
      rw [block_val hC]; exact .symm ((ite_eq_left ⟨B, a.1.2, b.1.2⟩).trans (by simp [cauchy]))

theorem dist_fractions [Reductions L] {r Δ : ℝ} {m α e : ℕ} (R : IsRadius T ρ r) (l : α ≤ m) (hΔ : 0 < Δ) (he : Δ ≤ e * Real.log (pnorm p)) :
    dist (red (Δ • 𝓜.div p) (fractions 𝓜 T ρ m α)) (red (Δ • 𝓜.div p) (h.glue fun B => fractions 𝓜 (F B) ρ m α)) ≤
      2 * (Fintype.card β * e) := by
  obtain ⟨Q, E, hE, v, H⟩ := exists_moments 𝓜 h hρ ball m α e
  obtain ⟨u, r⟩ := reduces 𝓜 (admissible_cauchy (m := m) (α := α) _) (valuation_cauchy R p) hΔ
  let f : Mat (T × Fin m) (T × Fin α) := .pull fun a => (a.1, a.2.castLE l)
  have inv := Reduces.id.unique (by simpa [f, op_cauchy] using (Reduces.mat f).comp r : Reduces (red _) (fun x => x) fun x => f.app (u x))
  have le : red _ (preimage 𝓜 Q ⊥) ≤ (red _ (fractions 𝓜 T ρ m α) ⊓ red _ (h.glue fun B => fractions 𝓜 (F B) ρ m α)).map f := fun x hx =>
    ⟨u x, Lin.Sub.mem_inf.2 ⟨r.mapsTo (fun x _ => mem_image.2 ⟨x, mem_top, rfl⟩) x hx,
      by simpa only [sub_zero] using (r.sub (reduces_zero 𝓜 hE v hΔ he)).mapsTo (fun x hx => H x (Theta.mem_preimage.1 hx)) x hx⟩,
      (congrFun inv x).symm⟩
  replace le := (rk_mono le).trans (rk_map_le ..)
  have b (T : Finset K) : rk (fractions 𝓜 T ρ m α) ≤ ∑ _ ∈ T, (α : ℝ) :=
    (rk_map_le ..).trans (by simp [rk_graph (rel_plot 𝓜)])
  have k : #T * α ≤ rk (preimage 𝓜 Q ⊥) + Fintype.card β * e := by
    have := rk_exact .snd (plot 𝓜 Q)
    have := rk_le_card ((plot 𝓜 Q).map .snd)
    rw [Theta.preimage, rk_map_eq fun x _ _ => by ext (i | i) <;> simp_all [funext_iff]]
    simp_all [rk_graph (rel_plot 𝓜)]; linarith
  have b' := (sum_le_sum fun B _ => b (F B)).trans (h.sum _).ge
  specialize b T
  simp only [rk_inf_eq_dist, Spec.rk_eq, h.rk_glue, sum_const, nsmul_eq_mul] at le b b'
  linarith

end GaussianFoundations.Theta.Bubble

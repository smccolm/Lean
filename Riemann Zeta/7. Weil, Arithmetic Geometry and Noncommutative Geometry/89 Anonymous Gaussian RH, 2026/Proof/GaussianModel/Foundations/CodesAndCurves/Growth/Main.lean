import GaussianModel.Foundations.CodesAndCurves.Growth.Image
import GaussianModel.Foundations.CodesAndCurves.Defs

noncomputable section
namespace GaussianFoundations.Probe
open Finset Growth Real
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] {S : Set Site} {A : Z → L.Sub Unit} {C r : ℝ}

theorem Congruences.exists_neutral (h : Congruences S A) (oA : ∀ z, On S (A z)) (bA : ∀ z, Bdl (A z))
    (hA : ∀ z, ht (A z) ≤ C * Z.exp z) (rA : ∀ z, rk (A z) = r) (r1 : r < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' > 0, ∀ {κ : Type} (s : Finset κ) (g : κ → Equiv.Perm Site) (z : κ → Z) (ξ R : ℝ), Pairwise (fun k l => Disjoint (g k '' S) (g l '' S)) →
      0 < ξ → 1 ≤ R → (∀ k ∈ s, ξ ≤ Z.exp (z k) ∧ Z.exp (z k) ≤ R * ξ) → ∃ K : L.Sub Unit, Neutral K ∧ On (⋃ k ∈ s, g k '' S) K ∧
        1 - rk K ≤ C' * R * exp (δ * #s) * (1 - r) ^ #s ∧ exc K (s.sup fun k => perm (g k) (A (z k))) ≤ exp (-(#s / δ)) * (1 - r) ^ #s := by
  have γ0 := sub_pos.2 r1
  obtain ⟨x, θ, x0, x1, θ0, θ1, hx⟩ := exists_theta (mul_pos hδ γ0)
  obtain ⟨ε, ε0, ε1, hε⟩ := (exists_eps θ0 (mul_pos (exp_pos (-δ⁻¹)) γ0)).exists_gt
  obtain ⟨c, c0, h⟩ := h ε ε0
  refine ⟨|C| / (ε * c) + 1, by positivity, fun s g z ξ R hS ξ0 R1 hz => ?_⟩
  obtain ⟨n, n0, n1⟩ : ∃ n : ℕ, |C| / (ε * c) * R < n ∧ n ≤ (|C| / (ε * c) + 1) * R :=
    ⟨_, Nat.lt_succ_floor _, by push_cast; linarith [Nat.floor_le (show 0 ≤ |C| / (ε * c) * R by positivity)]⟩
  obtain ⟨V, Y, d, h⟩ := h n
  choose p hc nY oY rY con using h
  have o i k := On.image (oY i (z k)) (g k)
  have p' i : 0 ≤ ξ • V i := fun x => mul_nonneg ξ0.le (p i x)
  have big : ξ * (n * c) ≤ ∑ i, ddeg (ξ • V i) := by
    simpa [← mul_sum, ξ0] using sum_le_sum (s := univ) fun i _ => hc i
  refine ⟨tensors s (fun i k => perm (g k) (Y i (z k))) ⌈θ * #s⌉₊, mem_tensors _ (by simp [nY]) _,
    mem_tensors _ (fun i k m => On.mono (o i k) (Set.subset_iUnion₂_of_subset k m le_rfl)) _, ?_, ?_⟩
  · have two := exc_inf_tensors_le_card_mul_pow hS (X := fun _ => ⊤) (γ := 1 - r) (by simp) o s x0 x1 θ0.le (by simp [exc, rY, rA])
    have e : x ^ (-θ) * (1 - r + x) ≤ exp δ * (1 - r) := by
      nlinarith [hx (1 - r) (by simp [← rA 1]), add_one_le_exp δ]
    rw [inf_top, excess_of_ge₂ le_top, rk_top, Nat.card_unique, Nat.cast_one, Fintype.card_fin] at two
    grw [two, e, n1, mul_pow, ← exp_nat_mul, mul_comm δ, ← mul_assoc]
  have np : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) n0
  refine (exc_tensors_sup_le_pow hS s (fun k => On.image (oA _) _) (by simp [bA]) o (by simp [nY]) p' (fun i j e => ?_)
    (lt_of_lt_of_le (by positivity) big) θ0 θ1 ε0 ε1 (fun k m => ?_) fun k m => ?_).trans ?_
  · ext v; simpa [mul_min_of_nonneg _ _ ξ0.le] using congrArg (fun V : L.Div => ξ * V.1 v) (d e)
  · rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)] at n0
    have := Z.exp_pos (z k)
    grw [ht_perm _ (bA _), hA, le_abs_self C, (hz k m).2, ← big]; nlinarith
  · rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have := GaussianFoundations.divisor_degree_nonneg (p' i)
    grw [distAt_perm, distAt_smul_mono _ _ (p i) ξ0 (hz k m).1, con, mul_comm]
  · grw [hε, mul_pow, ← exp_nat_mul, mul_neg, div_eq_mul_inv]

end GaussianFoundations.Probe

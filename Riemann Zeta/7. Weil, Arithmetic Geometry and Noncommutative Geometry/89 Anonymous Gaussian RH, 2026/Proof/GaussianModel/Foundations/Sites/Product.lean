-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.LinearAlgebra.Lattice

namespace GaussianFoundations
variable {α β γ σ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [OrderBot γ] [RankLattice γ]

/-- Conditions for product with fields including `inf`, `rk_eq`, `left`, `right`. See `IsProduct.bot`. -/
structure IsProduct (I : α → β → Prop) (t : α → β → γ) : Prop where
  inf (a a' b b') : t a b ⊓ t a' b' = t (a ⊓ a') (b ⊓ b')
  rk_eq {a b} : I a b → rk (t a b) = rk a * rk b
  left {a a' b} : I a b → I a' b → I (a ⊔ a') b ∧ I (a ⊓ a') b
  right {a b b'} : I a b → I a b' → I a (b ⊔ b') ∧ I a (b ⊓ b')
  ends_left (b) : I ⊥ b ∧ I ⊤ b
  ends_right (a) : I a ⊥ ∧ I a ⊤

namespace IsProduct
variable {I : α → β → Prop} {t : α → β → γ} (p : IsProduct I t) {a a' c : α} {b b' : β}
include p

theorem flip : IsProduct (fun b a => I a b) fun b a => t a b :=
  ⟨fun _ _ _ _ => p.inf .., fun h => (p.rk_eq h).trans (mul_comm ..), p.right, p.left, p.ends_right, p.ends_left⟩

theorem mono (h : a ≤ a') (h' : b ≤ b') : t a b ≤ t a' b' := inf_eq_left.1 (by rw [p.inf, inf_eq_left.2 h, inf_eq_left.2 h'])

theorem bot (b : β) : t ⊥ b = ⊥ := rk_eq_zero.1 (by simp [p.rk_eq (p.ends_left b).1])

theorem sup (h : I a b) (h' : I a' b) : t (a ⊔ a') b = t a b ⊔ t a' b := by
  refine (eq_of_le_of_rk_le (sup_le (p.mono le_sup_left le_rfl) (p.mono le_sup_right le_rfl)) ?_).symm
  have := rk_sup_add_inf (t a b) (t a' b)
  rw [p.inf, inf_idem, p.rk_eq (p.left h h').2, p.rk_eq h, p.rk_eq h', ← add_mul, ← rk_sup_add_inf a] at this
  rw [p.rk_eq (p.left h h').1]; linarith

theorem indep_finsetSup {s : Finset σ} {a : σ → α} (h : ∀ i ∈ s, I (a i) b) : I (s.sup a) b :=
  Finset.sup_induction (p := (I · b)) (p.ends_left b).1 (fun _ h _ h' => (p.left h h').1) h

theorem finsetSup {s : Finset σ} {a : σ → α} (h : ∀ i ∈ s, I (a i) b) : t (s.sup a) b = s.sup fun i => t (a i) b := by
  induction s using Finset.cons_induction with
  | empty => exact p.bot b
  | cons i s _ ih =>
    rw [Finset.forall_mem_cons] at h
    rw [Finset.sup_cons, Finset.sup_cons, p.sup h.1 (p.indep_finsetSup h.2), ih h.2]

theorem excess_tensor_eq (h : I a b) (h' : I a' b) : exc (t a b) (t a' b) = exc a a' * rk b := by
  simp only [GaussianFoundations.excess_eq_rank_sub_rank_inf₂, p.inf, inf_idem, p.rk_eq h, p.rk_eq (p.left h h').2, sub_mul]

theorem dist_eq (h : I a b) (h' : I a' b) : dist (t a b) (t a' b) = dist a a' * rk b := by
  simp only [dist_eq_excess_add_excess, p.excess_tensor_eq, h, h', add_mul]

theorem le_iff (h : I a b) (h' : I a' b) (n : b ≠ ⊥) : t a b ≤ t a' b ↔ a ≤ a' := by
  rw [← excess_eq_zero₂, p.excess_tensor_eq h h']; simp [n]

theorem eq_iff (h : I a b) (h' : I a' b) (n : b ≠ ⊥) : t a b = t a' b ↔ a = a' := by
  simp only [le_antisymm_iff, p.le_iff h h' n, p.le_iff h' h n]

theorem rk_sup (h : I a b) (h' : I a b') (hc : I c b') (la : a ≤ c) (l : b' ≤ b) :
    rk (t c b' ⊔ t a b) = rk c * rk b' + rk a * (rk b - rk b') := by
  have := rk_sup_add_inf (t c b') (t a b)
  rw [p.inf, inf_eq_right.2 la, inf_eq_left.2 l, p.rk_eq h, p.rk_eq h', p.rk_eq hc] at this; linarith

theorem rk_layer (h : I a b) (h' : I a b') (l : b' ≤ b) : rk (t ⊤ b' ⊔ t a b) = rk (⊤ : α) * rk b' + rk a * (rk b - rk b') :=
  p.rk_sup h h' (p.ends_left _).2 le_top l

theorem layer_sup (h : I a b) (k : I a' b) : t ⊤ b' ⊔ t (a ⊔ a') b = (t ⊤ b' ⊔ t a b) ⊔ (t ⊤ b' ⊔ t a' b) := by
  rw [p.sup h k, sup_sup_distrib_left]

variable (h : I a b) (h' : I a b') (k : I a' b) (k' : I a' b') (l : b' ≤ b)
include h h' k k' l

theorem layer_inf : t ⊤ b' ⊔ t (a ⊓ a') b = (t ⊤ b' ⊔ t a b) ⊓ (t ⊤ b' ⊔ t a' b) := by
  refine eq_of_le_of_rk_le (le_inf (sup_le_sup_left (p.mono inf_le_left le_rfl) _) (sup_le_sup_left (p.mono inf_le_right le_rfl) _)) ?_
  have := rk_sup_add_inf (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b)
  rw [← p.layer_sup h k, p.rk_layer h h' l, p.rk_layer k k' l, p.rk_layer (p.left h k).1 (p.left h' k').1 l] at this
  rw [p.rk_layer (p.left h k).2 (p.left h' k').2 l]; linear_combination this - (rk b - rk b') * rk_sup_add_inf a a'

theorem excess_layer₂ : exc (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b) = exc a a' * (rk b - rk b') := by
  rw [exc, exc, ← p.layer_sup h k, p.rk_layer k k' l, p.rk_layer (p.left h k).1 (p.left h' k').1 l]; ring

theorem dist_layer : dist (t ⊤ b' ⊔ t a b) (t ⊤ b' ⊔ t a' b) = dist a a' * (rk b - rk b') := by
  simp only [dist_eq_excess_add_excess, p.excess_layer₂, h, h', k, k', l, add_mul]

end IsProduct
end GaussianFoundations

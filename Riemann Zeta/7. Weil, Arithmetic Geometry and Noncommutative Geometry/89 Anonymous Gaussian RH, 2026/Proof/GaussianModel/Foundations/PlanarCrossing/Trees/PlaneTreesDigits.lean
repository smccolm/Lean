-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.CompressionStatements

open Classical Finset

noncomputable section

namespace GaussianFoundations.Seed.Trees

variable {β : Type} [Fintype β] {B : ℕ}

/-- Tree in the construction of plane trees digits. See `Seed.Trees.Tree.digits`. -/
inductive Tree (B : ℕ) : ℕ → (List β → ℕ) → Prop
  | cap {F : List β → ℕ} : (∀ a, F [a] ≤ 2 ^ B) → Tree B 1 F
  | merge {i j : ℕ} {F G : List β → ℕ} (t : β → β → β → ℕ) : (∀ a b c, t a b c ≤ 2 ^ B) → Tree B (i + j + 1) G →
      (∀ u v : List β, u.length = i → v.length = j → ∀ a b, F (u ++ a :: b :: v) = ∑ c, t a b c * G (u ++ c :: v)) →
      Tree B (i + j + 2) F

lemma sum_digits {B a : ℕ} (h : a ≤ 2 ^ B) : ∑ i : Fin (B + 1), 2 ^ i.1 * (a.testBit i).toNat = a := by
  have key (n) : ∑ i ∈ range n, 2 ^ i * (a.testBit i).toNat = a % 2 ^ n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih => rw [sum_range_succ, ih, Nat.mod_pow_succ, Nat.toNat_testBit]
  rw [← sum_range fun i => 2 ^ i * (a.testBit i).toNat, key,
    Nat.mod_eq_of_lt (h.trans_lt (Nat.pow_lt_pow_succ one_lt_two))]

lemma Tree.digits {ℓ m : ℕ} {F : List β → ℕ} (h : Tree B ℓ F) (dec : ℕ → β)
    (hdec : ∀ g : β → ℕ, ∑ c ∈ range m, g (dec c) = ∑ c, g c) :
    ∃ (ι : Type) (_ : Fintype ι) (ν : ι → ℕ) (N : ι → List ℕ → ℕ), Fintype.card ι = (B + 1) ^ ℓ ∧
      (∀ i, ν i ≤ B * ℓ ∧ Plane m ℓ ℓ (N i)) ∧ ∀ ys : List ℕ, ys.length = ℓ → F (ys.map dec) = ∑ i, 2 ^ ν i * N i ys := by
  induction h with
  | @cap F h =>
    refine ⟨Fin (B + 1), inferInstance, Fin.val, fun i ys => ((F (ys.map dec)).testBit i).toNat, by simp,
      fun i => ⟨by omega, .cap fun _ _ => Bool.toNat_le _⟩, fun ys hy => ?_⟩
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hy
    exact (sum_digits (h _)).symm
  | @merge i j F G t ht _ hF ih =>
    obtain ⟨ι, _, ν, N, hc, hN, hG⟩ := ih
    let N' (r : ι × Fin (B + 1)) (ys : List ℕ) := ∑ c ∈ range m,
      if (t (dec (ys.getD i 0)) (dec (ys.getD (i + 1) 0)) (dec c)).testBit r.2 then N r.1 (ys.take i ++ c :: ys.drop (i + 2))
      else 0
    have hN' (r) (u v : List ℕ) (hu : u.length = i) (a b) : N' r (u ++ a :: b :: v) =
        ∑ c ∈ range m, if (t (dec a) (dec b) (dec c)).testBit r.2 then N r.1 (u ++ c :: v) else 0 := by
      simp [N', ← hu]
    refine ⟨ι × Fin (B + 1), inferInstance, fun r => ν r.1 + r.2, N', by simp [hc]; ring,
      fun r => ⟨by linarith [(hN r.1).1, r.2.2], .merge _ (hN r.1).2 fun u v hu _ a _ b _ => hN' r u v hu.1 a b⟩,
      fun ys hy => ?_⟩
    obtain ⟨u, a, b, v, rfl, hu⟩ : ∃ u a b v, ys = u ++ a :: b :: v ∧ u.length = i :=
      ⟨ys.take i, ys[i], ys[i + 1], ys.drop (i + 1 + 1), by simp, by simp; omega⟩
    have hv : v.length = j := by simp at hy; omega
    simp only [hN' _ u v hu, mul_sum, List.map_append, List.map_cons]
    rw [hF _ _ (by simpa) (by simpa), ← hdec, sum_comm]
    refine sum_congr rfl fun c _ => ?_
    have := hG (u ++ c :: v) (by simp; omega)
    simp only [List.map_append, List.map_cons] at this
    conv_lhs => rw [this, ← sum_digits (ht ..), sum_mul_sum]
    rw [Fintype.sum_prod_type_right]
    refine sum_congr rfl fun d _ => sum_congr rfl fun r _ => ?_
    cases (t (dec a) (dec b) (dec c)).testBit d <;> simp; ring

/-- Predicate for plane trees digits used in `Seed.Trees.Branch.leaf`, `Seed.Trees.Branch.node`. -/
def Branch (B ℓ : ℕ) (G : List β → β → ℕ) : Prop :=
  ∀ i j H, Tree B (i + j + 1) H → ∃ F, Tree B (i + j + ℓ) F ∧ ∀ u w v : List β, u.length = i → w.length = ℓ →
    v.length = j → F (u ++ (w ++ v)) = ∑ c, G w c * H (u ++ c :: v)

lemma Branch.leaf : Branch (β := β) B 1 fun w c => if w = [c] then 1 else 0 := fun i j H hH =>
  ⟨H, hH, fun u w v _ hw _ => by obtain ⟨a, rfl⟩ := List.length_eq_one_iff.1 hw; simp⟩

lemma Branch.node {ℓ ℓ' : ℕ} {G G' : List β → β → ℕ} (h : Branch B ℓ G) (h' : Branch B ℓ' G') (t : β → β → β → ℕ)
    (ht : ∀ a b c, t a b c ≤ 2 ^ B) :
    Branch B (ℓ + ℓ') fun w c => ∑ b, ∑ a, t a b c * G (w.take ℓ) a * G' (w.drop ℓ) b := by
  intro i j H hH
  let H₁ (ys : List β) := ∑ c, (ys[i]?.elim 0 fun a => ys[i + 1]?.elim 0 fun b => t a b c) *
    H (ys.take i ++ c :: ys.drop (i + 2))
  have e₁ (u v : List β) (hu : u.length = i) (a b) : H₁ (u ++ a :: b :: v) = ∑ c, t a b c * H (u ++ c :: v) := by
    simp [H₁, ← hu]
  obtain ⟨H₂, h₂, e₂⟩ := h i (j + 1) H₁ (.merge t ht hH fun u v hu _ => e₁ u v hu)
  obtain ⟨F, hF, e⟩ := h' (i + ℓ) j H₂ (by convert h₂ using 1; omega)
  refine ⟨F, by convert hF using 1; omega, fun u w v hu hw hv => ?_⟩
  have := e (u ++ w.take ℓ) (w.drop ℓ) v (by simp; omega) (by simp; omega) hv
  rw [List.append_assoc, ← List.append_assoc (w.take ℓ), List.take_append_drop] at this
  simp only [this, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [List.append_assoc, e₂ u _ _ hu (by simp; omega) (by simpa), sum_comm]
  simp only [e₁ u v hu, mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

/-- Predicate for plane trees digits used in `Seed.Trees.Bough.node`, `Seed.Trees.Bough.cap`. -/
def Bough (B b : ℕ) (vs : List ℕ) (G : (ℕ → β) → β → ℕ) : Prop :=
  (vs = [] ∧ ∃ g : β → ℕ, (∀ s, g s ≤ 2 ^ b) ∧ ∀ x s, G x s = g s) ∨
    ∃ (M : β → β → ℕ) (G₀ : _), (∀ s c, M s c ≤ 2 ^ b) ∧ Branch B vs.length G₀ ∧ ∀ x s, G x s = ∑ c, M s c * G₀ (vs.map x) c

lemma Bough.node {b b' n : ℕ} {vs vs' : List ℕ} {G G' : (ℕ → β) → β → ℕ} (h : Bough B b vs G) (h' : Bough B b' vs' G')
    (t : β → β → β → ℕ) (ht : ∀ a a' c, t a a' c ≤ 1) (hn : Fintype.card β ^ 2 ≤ 2 ^ n) (hB : n + b + b' ≤ B) :
    Bough B (n + b + b') (vs ++ vs') fun x s => ∑ a : β × β, t a.1 a.2 s * G x a.1 * G' x a.2 := by
  have bound {g g' : β → ℕ} (h : ∀ a, g a ≤ 2 ^ b) (h' : ∀ a, g' a ≤ 2 ^ b') (s) :
      ∑ a : β × β, t a.1 a.2 s * g a.1 * g' a.2 ≤ 2 ^ (n + b + b') := by
    refine (sum_le_card_nsmul _ _ _ fun a _ => Nat.mul_le_mul (Nat.mul_le_mul (ht ..) (h _)) (h' _)).trans ?_
    rw [card_univ, Fintype.card_prod, ← sq]
    simpa [pow_add, mul_assoc]
  rcases h with ⟨rfl, g, hg, e⟩ | ⟨M, G₀, hM, h, e⟩ <;> rcases h' with ⟨rfl, g', hg', e'⟩ | ⟨M', G₀', hM', h', e'⟩ <;>
    simp only [e, e', List.nil_append, List.append_nil]
  · exact .inl ⟨rfl, _, bound hg hg', fun _ _ => rfl⟩
  · refine .inr ⟨_, _, fun s c => bound hg (hM' · c) s, h', fun x s => ?_⟩
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · refine .inr ⟨_, _, fun s c => bound (hM · c) hg' s, h, fun x s => ?_⟩
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  · have := h.node h' _ fun c c' s => (bound (hM · c) (hM' · c') s).trans (Nat.pow_le_pow_right two_pos hB)
    rw [← List.length_append] at this
    refine .inr ⟨fun s c => if s = c then 1 else 0, _, fun s c => by dsimp; split <;> simp [Nat.one_le_two_pow], this,
      fun x s => ?_⟩
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, ← List.map_take, ← List.map_drop,
      List.take_left, List.drop_left]
    simp only [mul_sum, sum_mul]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring))

end GaussianFoundations.Seed.Trees

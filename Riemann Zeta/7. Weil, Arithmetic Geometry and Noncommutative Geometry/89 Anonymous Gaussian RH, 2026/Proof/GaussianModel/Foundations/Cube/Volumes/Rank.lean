-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Cube.Volumes.Basic

noncomputable section
namespace GaussianFoundations.Cube.CubeVolumes
open Filter Matrix GaussianFoundations.Cost

variable {Λ : Type} [Ring Λ] {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ']

variable (Λ) in
/-- Structure for rank with fields `m`. See `Cube.CubeVolumes.Cls.ind`. -/
structure Mx where
  /-- Row and column index types of the matrix. -/
  {ι κ : Type}
  [i : Fintype ι]
  [k : Fintype κ]
  /-- Field of `Mx` used by `Cube.CubeVolumes.Cls.ind`, `Cube.CubeVolumes.exists_above`. -/
  m : Matrix ι κ Λ

attribute [instance] Mx.i Mx.k

variable (Λ) in
/-- Construction for rank used in `Cube.CubeVolumes.cls_eq`, `Cube.CubeVolumes.Cls.ind`. -/
def Cls := Quot fun a b : Mx Λ => ∃ (e : a.ι ≃ b.ι) (f : a.κ ≃ b.κ), ∀ i k, a.m i k = b.m (e i) (f k)

/-- `Quot.mk _ ⟨m⟩`, as used in `Cube.CubeVolumes.cls_eq`, `Cube.CubeVolumes.cls_add`. -/
def cls (m : Matrix ι κ Λ) : Cls Λ := Quot.mk _ ⟨m⟩

omit [Ring Λ] in
theorem cls_eq {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι ≃ ι') (f : κ ≃ κ')
    (h : ∀ i k, m i k = m' (e i) (f k)) : cls m = cls m' := Quot.sound ⟨e, f, h⟩

omit [Ring Λ] in
@[induction_eliminator] theorem Cls.ind {p : Cls Λ → Prop} (h : ∀ a : Mx Λ, p (cls a.m)) (x) : p x :=
  Quot.ind h x

instance : Zero (Cls Λ) := ⟨cls (0 : Matrix Empty Empty Λ)⟩

instance : Add (Cls Λ) := ⟨Quot.lift₂ (fun a b => cls (fromBlocks a.m 0 0 b.m))
  (fun a b c ⟨e, f, h⟩ => cls_eq (.sumCongr (.refl _) e) (.sumCongr (.refl _) f) (by simp [h]))
  fun a b c ⟨e, f, h⟩ => cls_eq (.sumCongr e (.refl _)) (.sumCongr f (.refl _)) (by simp [h])⟩

theorem cls_add (m : Matrix ι κ Λ) (m' : Matrix ι' κ' Λ) : cls (fromBlocks m 0 0 m') = cls m + cls m' := rfl

instance : AddCommMonoid (Cls Λ) where
  add_assoc a b c := by
    induction a; induction b; induction c; simp only [← cls_add]
    exact cls_eq (.sumAssoc ..) (.sumAssoc ..) (by simp)
  add_comm a b := by
    induction a; induction b; simp only [← cls_add]
    exact cls_eq (.sumComm ..) (.sumComm ..) (by simp)
  zero_add a := by
    induction a; exact (cls_add _ _).symm.trans (cls_eq (.emptySum ..) (.emptySum ..) (by simp))
  add_zero a := by
    induction a; exact (cls_add _ _).symm.trans (cls_eq (.sumEmpty ..) (.sumEmpty ..) (by simp))
  nsmul := nsmulRec

theorem cls_sum [d : DecidableEq ι'] (m : ι' → Matrix ι κ Λ) : cls (blockDiagonal m) = ∑ i, cls (m i) := by
  revert d m
  refine Fintype.induction_empty_option (P := fun n _ => ∀ [DecidableEq n] (m : n → Matrix ι κ Λ),
    cls (blockDiagonal m) = ∑ i, cls (m i)) ?_ ?_ ?_ ι'
  · intro α β _ e h _ m
    classical
    let _ := Fintype.ofEquiv β e.symm
    rw [← e.sum_comp, ← h]
    exact (cls_eq (.prodCongr (.refl _) e) (.prodCongr (.refl _) e) (by simp [blockDiagonal_apply])).symm
  · intro _ m
    rw [Fintype.sum_empty]
    exact cls_eq (.equivOfIsEmpty ..) (.equivOfIsEmpty ..) (by simp)
  · intro α _ h _ m
    classical
    rw [Fintype.sum_option, ← h, ← cls_add]
    exact (cls_eq (((Equiv.refl _).sumCongr (.prodComm ..)).trans (optionProdEquiv.symm.trans (.prodComm ..)))
      (((Equiv.refl _).sumCongr (.prodComm ..)).trans (optionProdEquiv.symm.trans (.prodComm ..)))
      (by simp [blockDiagonal_apply])).symm

/-- Conditions for rank with fields `left`, `right`. See `Cube.CubeVolumes.IsRank.toMono`. -/
structure Mono (O O' : Subring Λ) (r : MatFun Λ) : Prop where
  left {ι ι' κ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] (f : Matrix ι' ι Λ) (m : Matrix ι κ Λ) :
    (∀ i j, f i j ∈ O) → r (f * m) ≤ r m
  right {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ'] (m : Matrix ι κ Λ) (a : Matrix κ κ' Λ) :
    (∀ i j, a i j ∈ O') → r (m * a) ≤ r m

omit [Fintype ι] in
@[simp] theorem one_apply_mem [DecidableEq ι] (O : Subring Λ) (i j : ι) : (1 : Matrix ι ι Λ) i j ∈ O := by
  rw [one_apply]; split_ifs <;> simp

namespace Mono
variable {O O' : Subring Λ} {r : MatFun Λ} (h : Mono O O' r)
include h

theorem le_of_cols {m : Matrix ι κ Λ} {m' : Matrix ι κ' Λ}
    (H : ∀ k, ∃ k', ∃ x ∈ O', ∀ i, m i k = m' i k' * x) : r m ≤ r m' := by
  classical
  choose f x hx e using H
  convert h.right m' (.of fun k' k => if k' = f k then x k else 0) fun _ _ => by simp [ite_mem, hx]
  exact Matrix.ext (by simp [Matrix.mul_apply, e])

theorem le {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι → ι') (f : κ → κ')
    (H : ∀ i k, m i k = m' (e i) (f k)) : r m ≤ r m' := by
  classical
  exact (h.le_of_cols fun k => ⟨f k, 1, one_mem _, by simp [Matrix.mul_apply, one_apply, H]⟩).trans
    (h.left ((1 : Matrix ι' ι' Λ).submatrix e id) m' (by simp))

theorem eq {m : Matrix ι κ Λ} {m' : Matrix ι' κ' Λ} (e : ι ≃ ι') (f : κ ≃ κ')
    (H : ∀ i k, m i k = m' (e i) (f k)) : r m = r m' :=
  (h.le e f H).antisymm (h.le e.symm f.symm (by simp [H]))

/-- Construction for rank used in `Cube.CubeVolumes.Mono.lift_cls`. -/
def lift : Cls Λ → ℝ := Quot.lift (fun a => r a.m) fun _ _ ⟨e, f, H⟩ => h.eq e f H

@[simp] theorem lift_cls (m : Matrix ι κ Λ) : h.lift (cls m) = r m := rfl

end Mono

variable {A s : Type} [Ring A] [DecidableEq s]

/-- Structure for rank with fields including `orders`, `one`, `nonneg`, `add`. See `Cube.CubeVolumes.IsRank.sum`. -/
structure IsRank (O O' : Subring (Lam A s)) (r : MatFun (Lam A s)) : Prop extends Mono O O' r where
  orders : Orders O O'
  one : r (1 : Matrix Unit Unit (Lam A s)) = 1
  nonneg {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix ι κ (Lam A s)) : 0 ≤ r m
  add {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (b : Matrix ι' κ' (Lam A s)) : r (fromBlocks a 0 0 b) = r a + r b
  tri {ι ι' κ κ' : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ']
    (a : Matrix ι κ (Lam A s)) (x : Matrix ι κ' (Lam A s)) (b : Matrix ι' κ' (Lam A s)) :
    r a + r b ≤ r (fromBlocks a x 0 b)
  smul {ι κ : Type} [Fintype ι] [Fintype κ] (e : ℝ) (m : Matrix ι κ (Lam A s)) :
    r (shift A s e • m) = Real.exp (-e) * r m

variable (A) in
/-- Construction for rank used in `Cube.CubeVolumes.IsRank.gates_mono`, `Cube.CubeVolumes.IsRank.gates_image`. -/
def gates (S : Finset (Gam s)) : Matrix Unit S (Lam A s) := .of fun _ γ => term 1 γ.1 0

namespace IsRank
variable {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} (h : IsRank O O' r)
include h

theorem sum [DecidableEq ι'] (m : ι' → Matrix ι κ (Lam A s)) : r (blockDiagonal m) = ∑ i, r (m i) := by
  let R : Cls (Lam A s) →+ ℝ := .mk' h.lift fun a b => by induction a; induction b; exact h.add ..
  exact (congrArg R (cls_sum m)).trans (map_sum ..)

theorem zero : r (0 : Matrix ι κ (Lam A s)) = 0 := by
  have := h.sum fun _ : Fin 2 => (0 : Matrix ι κ (Lam A s))
  have := this ▸ h.le (m' := (0 : Matrix ι κ (Lam A s))) Prod.fst Prod.fst (by simp [blockDiagonal_apply])
  simp at this; linarith [h.nonneg (0 : Matrix ι κ (Lam A s))]

theorem frobenius (f : Matrix ι' ι (Lam A s)) (m : Matrix ι κ (Lam A s)) (a : Matrix κ κ' (Lam A s))
    (hf : ∀ i j, f i j ∈ O) (ha : ∀ i j, a i j ∈ O') : r (m * a) - r (f * (m * a)) ≤ r m - r (f * m) := by
  classical
  have := (h.left (fromBlocks (1 : Matrix ι ι (Lam A s)) 0 f (-1 : Matrix ι' ι' (Lam A s))) _ (by simp [hf])).trans
    (h.right (fromBlocks m 0 0 (f * (m * a)))
      (fromBlocks a (1 : Matrix κ κ (Lam A s)) (1 : Matrix κ' κ' (Lam A s)) 0) (by simp [ha]))
  simp [fromBlocks_multiply, h.add] at this
  linarith [h.tri (m * a) m (f * m)]

theorem sum_shifts [DecidableEq ι] (w : Matrix Unit κ (Lam A s)) (d : ι → ℝ) (e : κ' ≃ κ × ι)
    {m : Matrix ι κ' (Lam A s)} (H : ∀ i k, m i k = if i = (e k).2 then shift A s (d i) * w () (e k).1 else 0) :
    r m = ∑ i, Real.exp (-d i) * r w := by
  simp only [← h.smul, ← h.sum]
  exact h.eq (Equiv.punitProd ι).symm e (by simp [H, blockDiagonal_apply])

theorem diagonal [DecidableEq ι] (d : ι → ℝ) : r (diagonal fun i => shift A s (d i)) = ∑ i, Real.exp (-d i) := by
  rw [h.sum_shifts (1 : Matrix Unit Unit (Lam A s)) d (Equiv.punitProd ι).symm (by simp [diagonal_apply])]
  simp [h.one]

theorem one_le_mergeRow (Z : Finset s) (a : ℝ) : 1 ≤ r (mergeRow A Z a) :=
  h.one ▸ h.le id (fun _ => false) (by simp [mergeRow])

theorem antitone_mergeRow (Z : Finset s) : Antitone fun a => r (mergeRow A Z a) := fun a b l =>
  h.le_of_cols <| Bool.forall_bool.2 ⟨⟨false, 1, one_mem _, by simp [mergeRow]⟩,
    true, _, h.orders.shift (sub_nonneg.2 l), by simp [mergeRow, shift]⟩

variable [Fintype s]

theorem bounds [DecidableEq ι] {e : ℝ} {m : Matrix ι κ (Lam A s)} (H : Between O' e m) {d : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    r m ∈ Set.Icc (Fintype.card ι * Real.exp (-e)) (Fintype.card ι * (Real.exp e * r (allGates A s))) ∧
    r m - r (.of fun i k => shift A s (d i) * m i k) ∈ Set.Icc (Real.exp (-e) * ∑ i, (1 - Real.exp (-d i)))
      (Real.exp e * r (allGates A s) * ∑ i, (1 - Real.exp (-d i))) := by
  obtain ⟨⟨a, ha, ea⟩, b, hb, eb⟩ := H
  let G : Matrix ι (Gam s × ι) (Lam A s) := .of fun i k => if i = k.2 then term 1 k.1 (-e) else 0
  let f := Matrix.diagonal fun i => shift A s (d i)
  have hf (i j) : f i j ∈ O := by simp [f, diagonal_apply, ite_mem, h.orders.le (h.orders.shift (hd i))]
  have eG : G * b = m := Matrix.ext (by simp [G, Matrix.mul_apply, Fintype.sum_prod_type, eb])
  have ef : (.of fun i k => shift A s (d i) * m i k) = f * m := Matrix.ext (by simp [f])
  have r1 : r G = _ := h.sum_shifts (allGates A s) (fun _ => -e) (.refl _) (by simp [G, allGates])
  have r2 : r (f * G) = _ := h.sum_shifts (allGates A s) (fun i => d i + -e) (.refl _) (by simp [G, f, allGates])
  have h1 := h.right m a ha
  have h2 := h.right G b hb
  have h3 := h.frobenius f m a hf ha
  have h4 := h.frobenius f G b hf hb
  rw [ea] at h1 h3; rw [eG, r1] at h2 h4
  rw [ef]
  refine ⟨⟨by simpa [h.diagonal] using h1, by simpa using h2⟩, le_of_eq_of_le ?_ h3, h4.trans_eq ?_⟩
  · simp only [f, diagonal_mul_diagonal, ← shift_add, h.diagonal]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_add, Real.exp_add]; ring
  · rw [r2, ← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [neg_add, Real.exp_add, neg_neg]; ring

omit [Fintype s] in
theorem gates_mono {S T : Finset (Gam s)} (H : S ⊆ T) : r (gates A S) ≤ r (gates A T) :=
  h.le id (fun γ => ⟨γ, H γ.2⟩) fun _ _ => rfl

theorem gates_image (γ : Gam s) (S : Finset (Gam s)) : r (gates A (S.image (γ * ·))) ≤ r (gates A S) := by
  refine (h.le_of_cols fun ⟨δ, hδ⟩ => ?_).trans
    (h.left (.of fun _ _ : Unit => term 1 γ 0) (gates A S) fun _ _ => h.orders.gate γ)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hδ
  exact ⟨⟨x, hx⟩, 1, one_mem _, by simp [gates, Matrix.mul_apply]⟩

omit [Fintype s] in
theorem one_le_rank_gate (γ : Gam s) : 1 ≤ r (.of fun _ _ : Unit => term 1 γ 0) :=
  le_trans (h.one ▸ h.le id id (by simp [Matrix.mul_apply]))
    (h.left (.of fun _ _ : Unit => term 1 γ⁻¹ 0) _ fun _ _ => h.orders.gate _)

omit [Fintype s] in
theorem row_union (w : Matrix Unit κ (Lam A s)) (w' : Matrix Unit κ' (Lam A s)) (x : Matrix Unit Unit (Lam A s))
    (k k') (H : w () k = x () ()) (H' : w' () k' = x () ()) : r (fromCols w w') + r x ≤ r w + r w' := by
  classical
  let f : Matrix Unit (Unit ⊕ Unit) (Lam A s) := .of fun _ _ => 1
  let a : Matrix (κ ⊕ κ') Unit (Lam A s) :=
    fromRows (.of fun l _ => if l = k then 1 else 0) (.of fun l _ => if l = k' then -1 else 0)
  have h1 := h.frobenius f (fromBlocks w 0 0 w') a (by simp [f]) (by simp [a, ite_mem])
  rw [show fromBlocks w 0 0 w' * a = fromRows x (-x) from Matrix.ext (by simp [a, Matrix.mul_apply, H, H']),
    show f * fromRows x (-x) = 0 from Matrix.ext (by simp [f, Matrix.mul_apply]),
    show f * fromBlocks w 0 0 w' = fromCols w w' from Matrix.ext (by simp [f, Matrix.mul_apply]), h.zero, h.add] at h1
  linarith [h.le (m := x) (m' := fromRows x (-x)) .inl id fun _ _ => rfl]

theorem gates_union {S T : Finset (Gam s)} (γ : Gam s) (hS : γ ∈ S) (hT : γ ∈ T) :
    r (gates A (S ∪ T)) + 1 ≤ r (gates A S) + r (gates A T) := by
  refine (add_le_add (h.le_of_cols fun ⟨δ, hδ⟩ => ?_) (h.one_le_rank_gate γ)).trans
    (h.row_union (gates A S) (gates A T) _ ⟨γ, hS⟩ ⟨γ, hT⟩ rfl rfl)
  rcases Finset.mem_union.1 hδ with H | H
  · exact ⟨.inl ⟨δ, H⟩, 1, one_mem _, by simp [gates]⟩
  · exact ⟨.inr ⟨δ, H⟩, 1, one_mem _, by simp [gates]⟩

end IsRank

variable (A s) in
theorem allGates_le [Fintype s] : ∃ n : ℝ, ∀ {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} {δ : ℝ},
    IsRank O O' r → (∀ x, r (mergeRow A {x} 0) ≤ 1 + δ) → r (allGates A s) ≤ 1 + n * δ := by
  let P (S : Finset (Gam s)) := ∃ n : ℝ, ∀ {O O' : Subring (Lam A s)} {r : MatFun (Lam A s)} {δ : ℝ},
    IsRank O O' r → (∀ x, r (mergeRow A {x} 0) ≤ 1 + δ) → r (gates A S) ≤ 1 + n * δ
  have union {S T U} (γ) (hS : γ ∈ S) (hT : γ ∈ T) (hU : U ⊆ S ∪ T) : P S → P T → P U :=
    fun ⟨n, a⟩ ⟨n', b⟩ => ⟨n + n', fun h H => by linarith [a h H, b h H, h.gates_union γ hS hT, h.gates_mono hU]⟩
  have image {S} (γ) : P S → P (S.image (γ * ·)) := fun ⟨n, a⟩ => ⟨n, fun h H => (h.gates_image γ S).trans (a h H)⟩
  have mul {γ δ} (a : P {γ, 1}) (b : P {δ, 1}) : P {γ * δ, 1} :=
    union (S := {γ, 1}) (T := {γ * δ, γ}) γ (by simp) (by simp) (by grind) a
      (by simpa only [Finset.image_insert, Finset.image_singleton, mul_one] using image γ b)
  have locs (g g') : P {loc g g', 1} := ⟨0, fun h _ => by
    rw [zero_mul, add_zero, ← h.one]
    refine h.le_of_cols fun ⟨γ, hγ⟩ => ⟨(), term 1 γ 0, ?_, by simp [gates]⟩
    obtain rfl | rfl : γ = loc g g' ∨ γ = 1 := by simpa using hγ
    exacts [h.orders.loc .., one_mem _]⟩
  have swaps (Z) : P {Cost.swap Z, 1} := by
    induction Z using Finset.induction with
    | empty => exact locs 1 1
    | insert x Z hx ih =>
      rw [show insert x Z = symmDiff {x} Z by ext; simp [Finset.mem_symmDiff]; grind, ← swap_mul]
      refine mul ⟨1, fun h H => le_trans (h.le_of_cols fun ⟨γ, hγ⟩ => ?_) (by simpa using H x)⟩ ih
      obtain rfl | rfl : γ = Cost.swap {x} ∨ γ = 1 := by simpa using hγ
      exacts [⟨true, 1, one_mem _, by simp [gates, mergeRow]⟩, ⟨false, 1, one_mem _, by simp [gates, mergeRow]⟩]
  have each (γ : Gam s) : P {γ, 1} := by
    obtain ⟨γ, hγ⟩ := γ
    induction hγ using Subgroup.closure_induction with
    | mem γ h => obtain ⟨g, g', rfl⟩ | ⟨Z, rfl⟩ := h; exacts [locs g g', swaps Z]
    | one => exact locs 1 1
    | mul γ δ h h' a b => exact mul (γ := ⟨γ, h⟩) (δ := ⟨δ, h'⟩) a b
    | inv γ h a =>
      have := image (⟨γ, h⟩ : Gam s)⁻¹ a
      rwa [Finset.image_insert, Finset.image_singleton, mul_one, inv_mul_cancel, Finset.pair_comm] at this
  have all (S) : P (insert 1 S) := by
    induction S using Finset.induction with
    | empty => simpa using each 1
    | insert γ S _ ih => exact union 1 (by simp) (by simp) (by grind) (each γ) ih
  exact (all .univ).imp fun n a _ _ r _ h H =>
    (h.le (m' := gates A (insert 1 .univ)) id (fun γ => ⟨γ, by simp⟩) fun _ _ => rfl).trans (a h H)

end GaussianFoundations.Cube.CubeVolumes

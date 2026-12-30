-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.RegisterMatrices
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.TriangularBlocks

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)
open Matrix (fromBlocks blockDiagonal)

lemma joins_left (ρ : ℝ) : Joins 0 0 0 1 ρ 0 1 ρ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ => min_le_of_right_le (by linarith)

lemma joins_right (ρ : ℝ) : Joins 1 ρ 0 0 ρ ρ 1 ρ 0 :=
  fun _ _ _ _ _ _ _ _ _ _ => min_le_of_left_le (by linarith)

section
variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {C D C' D' : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Fintype (D n)] [∀ n, Fintype (C' n)]
  [∀ n, Fintype (D' n)] [Low Q C] [Low Q D] [Low Q C'] [Low Q D'] [∀ n, Nonempty (C' n)]
  [∀ n, Nonempty (D' n)] [∀ n, Nonempty (A n)] [∀ n, Nonempty (B n)] [∀ n, Nonempty (B' n)]

lemma HasComplexityLe.sort {G : Type} [Fintype G] [Nonempty G] {T' : ∀ n, Arr (C n) (D n) (C' n) (D' n) (Pol K)}
    (h : HasComplexityLe Q v 1 ρ 0 x T) {δ : ℝ} (hδ : 0 < δ) (F : ∀ n, C' n × D' n → A' n × B' n) (c : ∀ n, C n → G)
    (f : ∀ n, C n → A n) (g : ∀ n, G → D n → B n)
    (hT : ∀ n i j, T' n i j = T n (F n i) (f n j.1, g n (c n j.1) j.2)) :
    HasComplexityLe Q v 1 ρ 0 (fun n => x n + ρ * log (card G) + δ) T' := by
  classical
  have s (p : Prop) [Decidable p] : (if p then 1 else 0 : Pol K).coeff.support ⊆ {0} := by
    split_ifs <;> simp [AddMonoidAlgebra.one_def]
  have b (p : Prop) [Decidable p] {κ δ : ℝ} (hδ : 0 < δ) : HasCoefficientBound v κ 1 (0 + δ) (if p then 1 else 0) :=
    fun e => by split_ifs <;> by_cases h : e = 0 <;> simp [AddMonoidAlgebra.one_def, HasLogSizeLe, h, hδ.le]
  have L := HasComplexityLe.any (Q := Q) (v := v) (T := fun n => .of fun i j => if j = F n i then 1 else 0) {0} 0
    (half_pos hδ) (fun _ _ _ => s _) fun _ h => .of_forall fun _ _ _ => b _ h
  have R := HasComplexityLe.trivial (Q := Q) (v := v) (τ := 0) (ρ := ρ) (ρ' := ρ)
    (T := fun n => .of fun i (j : C n × D n) => if i = (f n j.1, g n (c n j.1) j.2) then 1 else 0)
    (fun _ => G) (fun n u i j => if u = c n j ∧ i = f n j then 1 else 0) (fun n u i j => i = g n u j)
    {0} 0 (half_pos hδ) (fun n i j => by
      rw [Finset.sum_eq_single (c n j.1)] <;> simp +contextual [Prod.ext_iff, ← ite_and, and_comm])
    (fun _ _ _ _ => s _) fun _ h => .of_forall fun _ _ _ _ => b _ h
  exact (L.mul (h.mul R (joins_right ρ) (by simp)) (joins_left ρ) (by simp)).le (fun _ => by linarith)
    fun n => Matrix.ext fun i j => by simp [Matrix.mul_apply, hT]

end

variable {K ι κ μ ν Y : Type} [Field K] [CharZero K] [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] {Q : Base} {v : AbsoluteValue K ℝ} {τ ρ ρ' x y : ℝ}
  {X : ℕ → Type} [∀ n, Fintype (X n)] [Low Q X] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
  {a : ∀ n, Matrix ι κ (Op K (X n) Y)} {z : ∀ n, Matrix μ ν (Op K (X n) Y)}

omit [Nonempty Y] [∀ (n : ℕ), Nonempty (X n)] in
omit [DecidableEq Y] [(n : ℕ) → DecidableEq (X n)] in
lemma MLe.part (h : MLe Q v τ ρ ρ' x a) (f' : μ → Option ι) (f : ν → Option κ) :
    MLe Q v τ ρ ρ' x fun n => .of fun i j => (f' i).elim 0 fun i => (f j).elim 0 (a n i) := by
  rcases isEmpty_or_nonempty (ι × κ) with e | ⟨⟨i₀, j₀⟩⟩
  · refine HasComplexityLe.zero fun n => Matrix.ext fun i j => ?_
    simp only [flat, Matrix.of_apply]
    rcases f' i.1.1 with _ | i <;> rcases f j.1.1 with _ | j <;> first | rfl | exact e.elim (i, j)
  · refine h.pull (fun i => (f' i).isSome) (fun j => (f j).isSome) (fun i => (f' i).getD i₀)
      (fun j => (f j).getD j₀) fun n i j => ?_
    rcases h : f' i with _ | i <;> rcases h' : f j with _ | j <;> simp [h, h']

omit [DecidableEq Y] [Nonempty Y] [(n : ℕ) → DecidableEq (X n)] [∀ (n : ℕ), Nonempty (X n)] in
omit [CharZero K] in
lemma MLe.tri {b : ∀ n, Matrix ι ν (Op K (X n) Y)}
    (h : MLe Q v τ ρ ρ' x fun n => fromBlocks (a n) (b n) 0 (z n)) :
    MLe Q v τ ρ ρ' x fun n => fromBlocks (a n) 0 0 (z n) := by
  refine HasComplexityLe.graded h (Sum.elim 0 1) (fun _ => Prod.fst) (fun _ i => Sum.elim 0 1 i.1) ?_ ?_ <;>
    rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat]

omit [DecidableEq Y] [Nonempty Y] [(n : ℕ) → DecidableEq (X n)] [∀ (n : ℕ), Nonempty (X n)] in
lemma MLe.copies {r : ℕ} (hr : 0 < r) :
    (MLe Q v 1 ρ ρ' x fun n =>
      fromBlocks (blockDiagonal fun _ : Fin r => (single (log r) 1 : Pol K) • a n) 0 0 (z n)) ↔
    MLe Q v 1 ρ ρ' x fun n => fromBlocks (a n) 0 0 (z n) := by
  lift r to ℕ+ using hr
  constructor <;> intro h
  · refine HasComplexityLe.deflate h (fun b : Bool => if b then r else 1) (fun _ i => i.1.isLeft)
      (fun _ i => i.1.isLeft) (fun _ i c => (i.1.map (·, Fin.ofNat r c) id, i.2))
      (fun _ i c => (i.1.map (·, Fin.ofNat r c) id, i.2)) ?_ ?_ <;>
    rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp +contextual [flat, ← AddMonoidAlgebra.one_def]
    intro c' c h' h
    by_cases e : c' = c <;> simp [Matrix.blockDiagonal_apply, Fin.ext_iff, Nat.mod_eq_of_lt, h, h', e]
  · refine HasComplexityLe.inflate h (fun b : Bool => if b then r else 1) (fun _ i => i.1.isLeft)
      (fun _ i => i.1.isLeft) (fun _ i => (i.1.map Prod.fst id, i.2))
      (fun _ i => (i.1.map Prod.fst id, i.2)) (fun _ i => i.1.elim (·.2) 0) (fun _ i => i.1.elim (·.2) 0)
      ?_ ?_ ?_ ?_
    · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat]
    · rintro n ⟨i | i, _⟩ <;> simp
    · rintro n ⟨i | i, _⟩ <;> simp
    · rintro n ⟨⟨i | i, _⟩, _⟩ ⟨⟨j | j, _⟩, _⟩ <;> simp [flat, ← AddMonoidAlgebra.one_def]
      by_cases e : i.2 = j.2 <;> simp [Matrix.blockDiagonal_apply, Fin.val_inj, e]

lemma MLe.unit [Nonempty μ] (h : MLe Q v 1 ρ 0 x fun n => fromBlocks (1 : Matrix Unit Unit _) 0 0 (z n))
    (h' : MLe Q v 1 ρ 0 y z) {k r : ℕ} (hr : 0 < r) (hk : r ≤ k) {w : ℝ}
    (hw : k * x + ρ * log (k.choose r) < r * w + log (k.choose r)) : MLe Q v 1 ρ 0 w z := by
  let G := {P : Finset (Fin k) // P.card = r}
  have cG : card G = k.choose r := by simp [G]
  have c0 := Nat.choose_pos hk
  have : Nonempty G := Fintype.card_pos_iff.1 (cG ▸ c0)
  have (P : G) : ∃ e : Fin k ≃ Fin r ⊕ Fin (k - r), ∀ t, t ∈ P.1 ↔ (e t).isLeft :=
    ⟨(Equiv.sumCompl (· ∈ P.1)).symm.trans (.sumCongr (P.1.equivFinOfCardEq P.2)
      (Fintype.equivFinOfCardEq (by simp [P.2]))), fun t => by
        by_cases h : t ∈ P.1 <;> simp [h, Equiv.sumCompl]⟩
  choose e he using this
  let f {ι X : Type} (a : (Fin r → ι × X) × G × (Fin (k - r) → X)) (t : Fin k) : (Unit ⊕ ι) × X :=
    (e a.2.1 t).elim (fun u => (.inr (a.1 u).1, (a.1 u).2)) fun u => (.inl (), a.2.2 u)
  let g (P : G) (b : (Fin r → Y) × (Fin (k - r) → Y)) (t : Fin k) : Y := (e P t).elim b.1 b.2
  refine HasComplexityLe.le_of_le_power (HasComplexityLe.cancel (C := fun n => G × (Fin (k - r) → X n)) (D := fun _ => Fin (k - r) → Y)
    ((HasComplexityLe.power h k).sort (sub_pos.2 hw) (fun _ i => (f i.1, g i.1.2.1 i.2)) (fun _ a => a.2.1)
      (fun _ => f) (fun _ => g) ?_) fun n => ?_) hr h'
  · rintro n ⟨⟨a, P, b⟩, c, d⟩ ⟨⟨a', P', b'⟩, c', d'⟩
    by_cases hP : P = P'
    · subst hP
      simp only [tens, power, Matrix.of_apply, ← (e P).symm.prod_comp]
      simp [f, g, flat, Matrix.one_apply, Finset.prod_ite_zero, funext_iff, forall_and]
    · obtain ⟨t, ht⟩ := not_forall.1 (mt (fun h => Subtype.ext (Finset.ext h)) hP)
      rw [he, he] at ht
      simp only [tens, power, Matrix.of_apply]
      rw [Finset.prod_eq_zero (Finset.mem_univ t)]
      · simp [hP]
      · simp only [f]; revert ht
        rcases e P t with u | u <;> rcases e P' t with u' | u' <;> simp [flat]
  · simp [cG, Real.log_mul, c0.ne', Nat.cast_sub hk]; linarith

omit [Nonempty Y] [∀ (n : ℕ), Nonempty (X n)] in
lemma exists_lift {X₀ Y₀ D : Type} {C : ℕ → Type} [Fintype X₀] [Fintype Y₀] [Fintype D]
    [∀ n, Fintype (C n)] [DecidableEq X₀] [DecidableEq Y₀] [DecidableEq D] [∀ n, DecidableEq (C n)]
    [Nonempty X₀] [Nonempty Y₀] [Nonempty D] [∀ n, Nonempty (C n)] (Q : Base) [Low Q C] [Low Q X]
    (v : AbsoluteValue K ℝ) (e : ∀ n, X n ≃ X₀ × C n) (e' : Y ≃ Y₀ × D) :
    ∃ L : ∀ n, Op K X₀ Y₀ →ₗ[Pol K] Op K (X n) Y, (∀ n, L n 1 = 1) ∧
      (∀ n T i j, L n T i j = if (e n i.1).2 = (e n j.1).2 ∧ (e' i.2).2 = (e' j.2).2 then
        T ((e n i.1).1, (e' i.2).1) ((e n j.1).1, (e' j.2).1) else 0) ∧
      ∀ {ι κ : Type} [Fintype ι] [Fintype κ] {ρ x : ℝ} (m : Matrix ι κ (Op K X₀ Y₀)),
        (MLe Q v 1 ρ 0 x fun n => m.map (L n)) ↔ MLe Q v 1 ρ 0 x fun _ => m := by
  refine ⟨fun n => ⟨⟨fun T => .of fun i j => if (e n i.1).2 = (e n j.1).2 ∧ (e' i.2).2 = (e' j.2).2 then
    T ((e n i.1).1, (e' i.2).1) ((e n j.1).1, (e' j.2).1) else 0,
    fun _ _ => Matrix.ext fun _ _ => by simp [ite_add_ite]⟩, fun _ _ => Matrix.ext fun _ _ => by simp⟩,
    fun n => Matrix.ext fun i j => ?_, fun _ _ _ _ => rfl, fun m => ⟨fun h => ?_, fun h => ?_⟩⟩
  · simp only [LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply, ← ite_and,
      Prod.ext_iff, ← (e n).injective.eq_iff (a := i.1), ← e'.injective.eq_iff (a := i.2)]
    exact if_congr (by tauto) rfl rfl
  · refine HasComplexityLe.cancel (C := C) (D := fun _ => D) (HasComplexityLe.pull h fun n => ⟨⊤, ⊤,
      fun a => (a.1.1, (e n).symm (a.1.2, a.2)), e'.symm, fun a => (a.1.1, (e n).symm (a.1.2, a.2)),
      e'.symm, by simp [tens, pull, flat, Matrix.one_apply]⟩) fun n => ?_
    simp [Fintype.card_congr (e n), Fintype.card_congr e', Real.log_mul]; linarith
  · refine HasComplexityLe.le ((HasComplexityLe.tens h (HasComplexityLe.one C fun _ => D)).pull fun n => ⟨⊤, ⊤,
      fun a => ((a.1, (e n a.2).1), (e n a.2).2), e', fun a => ((a.1, (e n a.2).1), (e n a.2).2), e', ?_⟩)
      (fun n => ?_) fun _ => rfl
    · simp [tens, pull, flat, Matrix.one_apply]
    · simp [Fintype.card_congr (e n), Fintype.card_congr e', Real.log_mul]; linarith

end GaussianFoundations.Cost

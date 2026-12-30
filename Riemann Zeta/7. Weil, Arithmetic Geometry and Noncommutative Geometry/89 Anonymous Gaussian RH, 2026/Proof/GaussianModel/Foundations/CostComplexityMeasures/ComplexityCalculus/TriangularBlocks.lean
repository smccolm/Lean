-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.ComplexityCalculus.LargeNumbers

noncomputable section
namespace GaussianFoundations.Cost
open Filter
open Fintype (card)
open Real (log exp)
open AddMonoidAlgebra (single)

lemma exists_code {k : ℕ} (w : Fin k → ℕ) : ∃ (enc : (Fin k → ℕ) → ℕ) (dec : ℕ → Fin k → ℕ),
    (∀ c, (∀ t, c t < w t) → enc c < ∏ t, w t ∧ dec (enc c) = c) ∧
    ∀ m < ∏ t, w t, (∀ t, dec m t < w t) ∧ enc (dec m) = m := by
  refine ⟨fun c => if h : ∀ t, c t < w t then finPiFinEquiv fun t => ⟨c t, h t⟩ else 0,
    fun m t => if h : m < ∏ t, w t then finPiFinEquiv.symm ⟨m, h⟩ t else 0, fun c h => ?_,
    fun m h => ?_⟩ <;> simp [h]

variable {K : Type} [Field K] [CharZero K] {Q : Base} {v : AbsoluteValue K ℝ}
  {τ ρ ρ' : ℝ} {x : ℕ → ℝ} {A B A' B' : ℕ → Type}
  [∀ n, Fintype (A n)] [∀ n, Fintype (B n)] [∀ n, Fintype (A' n)] [∀ n, Fintype (B' n)]
  [Low Q A] [Low Q B] [Low Q A'] [Low Q B'] {T T₁ : ∀ n, Arr (A n) (B n) (A' n) (B' n) (Pol K)}
  {C C' : ℕ → Type} [∀ n, Fintype (C n)] [∀ n, Fintype (C' n)] [Low Q C] [Low Q C']
  {T' : ∀ n, Arr (C n) (B n) (C' n) (B' n) (Pol K)} {L : Type} [Fintype L]

omit [CharZero K] in
lemma HasComplexityLe.graded (h : HasComplexityLe Q v τ ρ ρ' x T) (w : L → ℕ) (d : ∀ n, A n → L) (d' : ∀ n, A' n → ℕ)
    (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 ≤ w (d n j.1))
    (hT : ∀ n i j, T₁ n i j = if d' n i.1 = w (d n j.1) then T n i j else 0) :
    HasComplexityLe Q v τ ρ ρ' x T₁ := by
  intro Ω S j hj
  let s ω := Finset.univ.image fun a : Fin (j ω) → L => ∑ t, w (a t)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'
  refine .sum s (V := fun p => pull (fun a => ∑ t, w (d _ (a t)) = p.2)
    (fun a => ∑ t, d' _ (a t) = p.2) id id id id (power (j p.1) (T (S.n p.1))))
    ((h _ _ l).pull (.of_forall fun p => ⟨le_rfl, _, _, _, _, _, _, rfl⟩))
    (.of_le hj (fun _ => card L) fun _ => card_sums_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∑ t, w (d _ (b.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp only [power, pull, Matrix.of_apply, hT, Finset.prod_ite_zero, id, and_true]
  by_cases h1 : ∏ t, T _ (a.1 t, a.2 t) (b.1 t, b.2 t) = 0
  · simp [h1]
  · simp only [Finset.sum_eq_sum_iff_of_le fun t ht => h0 _ _ _ (Finset.prod_ne_zero_iff.1 h1 t ht)]
    congr

/-- Construction for triangular blocks used in `Cost.moderate_prods`. -/
def prods (w : L → ℕ+) (k : ℕ) : Finset ℕ+ := Finset.univ.image fun a : Fin k → L => ∏ t, w (a t)

lemma moderate_prods {Ω : Type} {S : Scale Q Ω} {j : Ω → ℕ} (hj : Linear S j) (w : L → ℕ+) :
    Moderate (S.over fun ω => prods w (j ω)) fun p => Fin p.2 := by
  obtain ⟨M, hM⟩ := Finite.exists_le fun l => (w l : ℕ)
  have := hj.over fun ω => prods w (j ω)
  refine ⟨(Moderate.pi (S.over fun ω => prods w (j ω)) (fun p => j p.1) fun _ => Fin M).out.mono
    (S.ev_over.2 (.of_forall fun ω => Finset.forall_mem_image.2 fun a _ => ?_))⟩
  rw [Nat.abs_cast, Nat.cast_le]
  simpa using Finset.prod_le_pow_card .univ (fun t => (w (a t) : ℕ)) M fun _ _ => hM _

lemma HasComplexityLe.inflate (h : HasComplexityLe Q v 1 ρ ρ' x T) (w : L → ℕ+) (d : ∀ n, A n → L)
    (d' : ∀ n, A' n → L) (f : ∀ n, C n → A n) (f' : ∀ n, C' n → A' n) (c : ∀ n, C n → ℕ)
    (c' : ∀ n, C' n → ℕ) (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 = d n j.1)
    (hc : ∀ n a, c n a < w (d n (f n a))) (hc' : ∀ n a, c' n a < w (d' n (f' n a)))
    (hT : ∀ n i j, T' n i j = if c' n i.1 = c n j.1 then
      single (log (w (d n (f n j.1)) : ℕ)) 1 * T n (f' n i.1, i.2) (f n j.1, j.2) else 0) :
    HasComplexityLe Q v 1 ρ ρ' x T' := by
  intro Ω S j hj
  choose enc dec h1 _ using @exists_code
  let s ω := prods w (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'; have := m C; have := m C'
  have : Moderate (S.over s) fun p => Fin p.2 := moderate_prods hj w
  have key := ((h _ _ l).tens (.one (fun p => Fin p.2) (fun _ => Unit)
    (.of_forall fun _ => ⟨inferInstance, inferInstance⟩))).smul (fun p => log (p.2 : ℕ)) 0 1
    (by simp [HasLogSizeLe])
  refine .sum s (key.pull (.of_forall fun p => ⟨by simp,
      fun a => ∏ t, w (d _ (f _ (a t))) = p.2, ⊤,
      fun a => (f _ ∘ a, Fin.ofNat _ (enc (fun t => w (d _ (f _ (a t)))) (c _ ∘ a))), (·, ()),
      fun a => (f' _ ∘ a, Fin.ofNat _ (enc (fun t => w (d' _ (f' _ (a t)))) (c' _ ∘ a))), (·, ()),
      rfl⟩)) (.of_le hj (fun _ => card L) fun _ => card_prods_le _ _) fun ω a b => ?_
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∏ t, w (d _ (f _ (b.1 t))))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  simp only [power, pull, tens, Matrix.of_apply, hT, Finset.prod_ite_zero, Finset.prod_mul_distrib,
    Matrix.smul_apply, Function.comp_apply]
  by_cases h2 : ∏ t, T _ (f' _ (a.1 t), a.2 t) (f _ (b.1 t), b.2 t) = 0
  · simp [h2]
  have e t : d' _ (f' _ (a.1 t)) = d _ (f _ (b.1 t)) :=
    h0 _ _ _ (Finset.prod_ne_zero_iff.1 h2 t (by simp))
  obtain ⟨a1, a2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) fun t => e t ▸ hc' _ _
  obtain ⟨b1, b2⟩ := h1 (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) fun t => hc _ _
  have e' : enc (fun t => w (d _ (f _ (b.1 t)))) (c' _ ∘ a.1) =
      enc (fun t => w (d _ (f _ (b.1 t)))) (c _ ∘ b.1) ↔ ∀ t, c' _ (a.1 t) = c _ (b.1 t) :=
    ⟨fun h => congrFun (a2.symm.trans (h ▸ b2)), fun h => congrArg _ (funext h)⟩
  simp [Matrix.one_apply, e, Fin.ext_iff, Nat.mod_eq_of_lt a1, Nat.mod_eq_of_lt b1, e', Real.log_prod]

lemma HasComplexityLe.deflate (h : HasComplexityLe Q v 1 ρ ρ' x T') (w : L → ℕ+) (d : ∀ n, A n → L)
    (d' : ∀ n, A' n → L) (f : ∀ n, A n → ℕ → C n) (f' : ∀ n, A' n → ℕ → C' n)
    (h0 : ∀ n i j, T n i j ≠ 0 → d' n i.1 = d n j.1)
    (hT : ∀ n i j (c' c : ℕ), c' < w (d' n i.1) → c < w (d n j.1) →
      T' n (f' n i.1 c', i.2) (f n j.1 c, j.2) =
        if c' = c then single (log (w (d n j.1) : ℕ)) 1 * T n i j else 0) : HasComplexityLe Q v 1 ρ ρ' x T := by
  intro Ω S j hj
  choose enc dec _ h1 using @exists_code
  let s ω := prods w (j ω)
  have l := hj.over s
  have m (A : ℕ → Type) [Low Q A] := Moderate.pi (S.over s) (fun p => j p.1) A
  have := m A; have := m B; have := m A'; have := m B'; have := m C; have := m C'
  have : Moderate (S.over s) fun p => Fin p.2 := moderate_prods hj w
  have key := (h _ _ l).smul (fun p => -log (p.2 : ℕ)) 0 1 (by simp [HasLogSizeLe])
  refine .sum s (V := fun p => pull (fun a => ∏ t, w (d _ (a t)) = p.2)
    (fun a => ∏ t, w (d' _ (a t)) = p.2) id id id id (power (j p.1) (T (S.n p.1))))
    (.cancel (C := fun p => Fin p.2) (D := fun _ => Unit) (key.pull (.of_forall fun p => ⟨by simp, ?_⟩))
      (.of_forall fun _ => ⟨inferInstance, inferInstance⟩))
    (.of_le hj (fun _ => card L) fun _ => card_prods_le _ _) fun ω a b => ?_
  · refine ⟨fun a => ∏ t, w (d _ (a.1 t)) = p.2, fun a => ∏ t, w (d' _ (a.1 t)) = p.2,
      fun a t => f _ (a.1 t) (dec (fun t => w (d _ (a.1 t))) a.2 t), Prod.fst,
      fun a t => f' _ (a.1 t) (dec (fun t => w (d' _ (a.1 t))) a.2 t), Prod.fst, Matrix.ext ?_⟩
    rintro ⟨⟨a, m⟩, b, _⟩ ⟨⟨a', m'⟩, b', _⟩
    simp only [pull, tens, Matrix.of_apply]
    split_ifs with h2
    swap; · simp
    obtain ⟨a1, a2⟩ := h1 (fun t => w (d' _ (a t))) m (m.2.trans_eq (by simp [← h2.1]))
    obtain ⟨b1, b2⟩ := h1 (fun t => w (d _ (a' t))) m' (m'.2.trans_eq (by simp [← h2.2]))
    have hT t := hT _ (a t, b t) (a' t, b' t) _ _ (a1 t) (b1 t)
    simp only [power, Matrix.smul_apply, Matrix.of_apply, hT, Finset.prod_ite_zero,
      Finset.prod_mul_distrib, id]
    by_cases h3 : ∏ t, T _ (a t, b t) (a' t, b' t) = 0
    · simp [h3]
    have e t : d' _ (a t) = d _ (a' t) := h0 _ _ _ (Finset.prod_ne_zero_iff.1 h3 t (by simp))
    simp only [e] at a2 ⊢
    have e' : (∀ t, dec (fun t => w (d _ (a' t))) m t = dec (fun t => w (d _ (a' t))) m' t) ↔ m = m' :=
      ⟨fun h => Fin.ext (by rw [← a2, funext h, b2]), by simp +contextual⟩
    simp [Matrix.one_apply, e', ← mul_assoc, ← AddMonoidAlgebra.one_def,
      show log (p.2 : ℕ) = ∑ t, log (w (d _ (a' t)) : ℕ) by simp [← h2.2, Real.log_prod]]
  refine .trans ?_ (Finset.sum_eq_single_of_mem (s := s ω) (∏ t, w (d _ (b.1 t)))
    (Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩) fun u _ hu => by simp [pull, hu.symm]).symm
  by_cases h3 : ∏ t, T _ (a.1 t, a.2 t) (b.1 t, b.2 t) = 0
  · simp [pull, power, h3]
  have e t : d' _ (a.1 t) = d _ (b.1 t) := h0 _ _ _ (Finset.prod_ne_zero_iff.1 h3 t (by simp))
  simp [pull, e]

end GaussianFoundations.Cost

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.ArrayNetworks
import GaussianModel.Foundations.CostComplexityMeasures.Ladders.Defs

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Finset Fintype

variable (I J S S' : Type) [Fintype I] [Fintype J] [Fintype S] [Fintype S'] [Nonempty I] [Nonempty J]
  [Nonempty S] [Nonempty S'] {A B C D α : Type} {N : ℝ}

/-- Construction for cycle networks used in `Cost.MonotoneAdditiveFunctionalsPrice.cyc_le`, `Cost.MonotoneAdditiveFunctionalsPrice.Res.cyc`. -/
abbrev cycRel : Rel (Fin 4) :=
  (Rel.equalityWire 0 3 I).mul ((Rel.equalityWire 1 2 J).mul ((Rel.equalityWire 0 1 S).mul (.equalityWire 3 2 S')))

/-- Construction for cycle networks used in `Cost.MonotoneAdditiveFunctionalsPrice.cyc_le`, `Cost.MonotoneAdditiveFunctionalsPrice.cyc_mul`. -/
def cyc (a b s s' : ℕ) : Stock (Fin 4) :=
  bitWire 0 3 ^ a * (bitWire 1 2 ^ b * (bitWire 0 1 ^ s * bitWire 3 2 ^ s'))

lemma cyc_mul (a b s s' c d t t' : ℕ) :
    cyc a b s s' * cyc c d t t' = cyc (a + c) (b + d) (s + t) (s' + t') := by
  simp only [cyc, pow_add]; ac_rfl

lemma cyc_pow (a b s s' k : ℕ) : cyc a b s s' ^ k = cyc (a * k) (b * k) (s * k) (s' * k) := by
  simp only [cyc, mul_pow, pow_mul]

lemma cyc_le (a b s s' : ℕ) :
    cyc a b s s' ≤ (cycRel (Fin (2 ^ a)) (Fin (2 ^ b)) (Fin (2 ^ s)) (Fin (2 ^ s'))).st := by
  simp only [cyc, ← st_mul]
  gcongr <;> exact bitWire_pow_le_link _ _ _ (by simp)

/-- Predicate for cycle networks used in `Cost.MonotoneAdditiveFunctionalsPrice.Res.cyc`, `Cost.MonotoneAdditiveFunctionalsPrice.Cyc.res`. -/
def Cyc (N : ℝ) (f : A → B → C → D → ℤ) : Prop :=
  ∃ (m₀ : A → I × S → ℤ) (m₁ : B → J × S → ℤ) (m₂ : C → J × S' → ℤ) (m₃ : D → I × S' → ℤ),
    (∀ x y, |(m₀ x y : ℝ)| ≤ N) ∧ (∀ x y, |(m₁ x y : ℝ)| ≤ N) ∧ (∀ x y, |(m₂ x y : ℝ)| ≤ N) ∧
    (∀ x y, |(m₃ x y : ℝ)| ≤ N) ∧
    ∀ a b c d, f a b c d = ∑ i, ∑ s, m₀ a (i, s) * ∑ j, m₁ b (j, s) * ∑ t, m₂ c (j, t) * m₃ d (i, t)

variable {I J S S'}

lemma contr_succ [Fintype α] {n : ℕ} (m : Fin (n + 1) → α → ℤ) (G : (Fin (n + 1) → α) → ℤ) :
    contr m G = ∑ a, m 0 a * contr (fun p => m p.succ) fun y => G (Matrix.vecCons a y) := by
  unfold contr
  rw [← (Fin.consEquiv fun _ => α).sum_comp, sum_prod_type]
  simp only [mul_sum, Fin.prod_univ_succ, mul_assoc]; rfl

lemma contr_four [Fintype α] (m : Fin 4 → α → ℤ) (G : (Fin 4 → α) → ℤ) :
    contr m G = ∑ a, m 0 a * ∑ b, m 1 b * ∑ c, m 2 c * ∑ d, m 3 d * G ![a, b, c, d] := by
  simp only [contr_succ]
  simp [contr, Matrix.empty_eq]

lemma contr_cyc (m : Fin 4 → I × J × S × S' → ℤ) : contr m (cycRel I J S S').val =
    ∑ i, ∑ s, pushforwardWeight (fun x => (x.1, x.2.2.1)) (m 0) (i, s) *
      ∑ j, pushforwardWeight (fun x => (x.2.1, x.2.2.1)) (m 1) (j, s) *
      ∑ t, pushforwardWeight (fun x => (x.2.1, x.2.2.2)) (m 2) (j, t) * pushforwardWeight (fun x => (x.1, x.2.2.2)) (m 3) (i, t) := by
  classical
  have (m₀ : I × S → ℤ) (m₁ : J × S → ℤ) (m₂ : J × S' → ℤ) (m₃ : I × S' → ℤ) :
      ∑ i, ∑ s, m₀ (i, s) * ∑ j, m₁ (j, s) * ∑ t, m₂ (j, t) * m₃ (i, t) = ∑ a, m₀ a * ∑ b, m₁ b *
        ∑ c, m₂ c * ∑ d, m₃ d * ind (a.1 = d.1 ∧ b.1 = c.1 ∧ a.2 = b.2 ∧ d.2 = c.2) := by
    simp [sum_prod_type, ind_eq, ite_and]
  rw [this, contr_four]
  simp only [sum_pushforwardWeight_mul]; rfl

lemma Res.cyc {f : (Fin 4 → α) → ℤ} (h : Res N f (cycRel I J S S').val) :
    Cyc I J S S' N fun a b c d => f ![a, b, c, d] := by
  obtain ⟨M, hM, e⟩ := h
  have k {β : Type} [Fintype β] (u : I × J × S × S' → β) (p a y) : |(pushforwardWeight u (M p a) y : ℝ)| ≤ N :=
    (abs_le_mass (pushforwardWeight u (M p a)) y).trans ((mass_pushforwardWeight_le u (M p a)).trans (hM p a))
  refine ⟨_, _, _, _, k (fun x => (x.1, x.2.2.1)) 0, k (fun x => (x.2.1, x.2.2.1)) 1,
    k (fun x => (x.2.1, x.2.2.2)) 2, k (fun x => (x.1, x.2.2.2)) 3, fun a b c d => ?_⟩
  beta_reduce
  rw [e, contr_cyc]
  simp only [Matrix.cons_val]

lemma pushforwardWeight_pushforwardWeight_of_leftInverse {β : Type} [Fintype α] [Fintype β] {f : α → β} {g : β → α} (m : α → ℤ)
    (h : ∀ a, g (f a) = a) : pushforwardWeight g (pushforwardWeight f m) = m := by
  classical
  ext a
  rw [pushforwardWeight, sum_pushforwardWeight_mul]; simp [h, ind_eq]

lemma Cyc.res {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) (hI : card I ≤ N)
    (hJ : card J ≤ N) (hS : card S ≤ N) (hS' : card S' ≤ N) (a : α → A) (b : α → B) (c : α → C)
    (d : α → D) :
    Res (N ^ 3) (fun x : Fin 4 → α => f (a (x 0)) (b (x 1)) (c (x 2)) (d (x 3))) (cycRel I J S S').val := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  obtain ⟨i, j, s, t⟩ : I × J × S × S' := Classical.arbitrary _
  have hN : 0 ≤ N := le_trans (by positivity) hI
  have key {X Y : Type} [Fintype X] [Fintype Y] (hX : card X ≤ N) (hY : card Y ≤ N) {m : X × Y → ℤ}
      (h : ∀ y, |(m y : ℝ)| ≤ N) (u : X × Y → I × J × S × S') : mass (pushforwardWeight u m) ≤ N ^ 3 :=
    (mass_pushforwardWeight_le _ _).trans ((mass_le h).trans (by rw [card_prod, pow_three']; push_cast; gcongr))
  refine ⟨![fun z => pushforwardWeight (fun x => (x.1, j, x.2, t)) (m₀ (a z)),
    fun z => pushforwardWeight (fun x => (i, x.1, x.2, t)) (m₁ (b z)), fun z => pushforwardWeight (fun x => (i, x.1, s, x.2)) (m₂ (c z)),
    fun z => pushforwardWeight (fun x => (x.1, j, s, x.2)) (m₃ (d z))], fun p z => ?_, fun x => ?_⟩
  · fin_cases p <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val]
    exacts [key hI hS (h₀ _) _, key hJ hS (h₁ _) _, key hJ hS' (h₂ _) _, key hI hS' (h₃ _) _]
  · rw [contr_cyc]
    simp only [Matrix.cons_val]
    rw [pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, pushforwardWeight_pushforwardWeight_of_leftInverse, e] <;> exact fun _ => rfl

omit [Nonempty I] [Nonempty J] [Nonempty S] [Nonempty S'] in
lemma Cyc.flip {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) :
    Cyc J I S S' N fun b a d c => f a b c d := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  refine ⟨m₁, m₀, m₃, m₂, h₁, h₀, h₃, h₂, fun b a d c => ?_⟩
  simp only [e, mul_sum, ← sum_prod_type']
  exact Fintype.sum_equiv ⟨fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2), fun x => (x.2.2.1, x.2.1, x.1, x.2.2.2),
    fun _ => rfl, fun _ => rfl⟩ _ _ fun x => by simp only [Equiv.coe_fn_mk]; ring

omit [Nonempty J] [Nonempty S'] in
lemma Cyc.narrow [Fintype A] [Nonempty A] {f : A → B → C → D → ℤ} (h : Cyc I J S S' N f) (hI : card I ≤ N) :
    ∃ (I' : Type) (_ : Fintype I') (_ : Nonempty I'), card I' ≤ card I ∧ card I' ≤ card A * card S ∧
      Cyc I' J S S' (N ^ 3) f := by
  classical
  have h1 : 1 ≤ N := le_trans (Nat.one_le_cast.2 Fintype.card_pos) hI
  have h3 : N ≤ N ^ 3 := le_self_pow₀ h1 (by simp)
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  rcases le_total (card I) (card A * card S) with k | k
  · exact ⟨I, ‹_›, ‹_›, le_rfl, k, m₀, m₁, m₂, m₃, fun _ _ => (h₀ _ _).trans h3, fun _ _ => (h₁ _ _).trans h3,
      fun _ _ => (h₂ _ _).trans h3, fun _ _ => (h₃ _ _).trans h3, e⟩
  refine ⟨A × S, inferInstance, inferInstance, by simpa, by simp, fun a y => ind (y.1 = (a, y.2)), m₁, m₂,
    fun d y => ∑ i, m₀ y.1.1 (i, y.1.2) * m₃ d (i, y.2), fun _ _ => (abs_ind _).trans (h1.trans h3),
    fun _ _ => (h₁ _ _).trans h3, fun _ _ => (h₂ _ _).trans h3, fun d y => ?_, fun a b c d => ?_⟩
  · push_cast
    calc _ ≤ ∑ _i : I, N * N := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => by
          rw [abs_mul]; gcongr; exacts [h₀ _ _, h₃ _ _])
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, pow_three]; gcongr; exact hI
  · rw [e, sum_comm, sum_comm (γ := A × S)]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [ind_eq, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq']
    simp only [mul_sum]
    rw [sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_comm]; congr! 2; ring

lemma Cyc.of_ladder {p q s s' : ℕ} {T : Arr A B D C ℤ} (h : Ladder N p q s s' T) :
    Cyc (Fin p) (Fin q) (Fin s) (Fin s') N fun a b c d => T (d, c) (a, b) := by
  obtain ⟨U, O, ⟨f, g, hf, hg, e⟩, ⟨f', g', hf', hg', e'⟩, rfl⟩ := h
  refine ⟨fun a y => f y.2 y.1 a, fun a y => g y.2 y.1 a, fun a y => g' y.2 a y.1, fun a y => f' y.2 a y.1,
    fun _ _ => hf .., fun _ _ => hg .., fun _ _ => hg' .., fun _ _ => hf' .., fun a b c d => ?_⟩
  simp only [Matrix.mul_apply, sum_prod_type, e, e', mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comm]; congr! 3; ring

lemma Cyc.ladder {p q s s' : ℕ} {f : α → α → α → α → ℤ} (h : Cyc (Fin p) (Fin q) (Fin s) (Fin s') N f)
    (a : A → α) (b : B → α) (c : C → α) (d : D → α) :
    Ladder N p q s s' (.of fun i j => f (a j.1) (b j.2) (c i.2) (d i.1) : Arr A B D C ℤ) := by
  obtain ⟨m₀, m₁, m₂, m₃, h₀, h₁, h₂, h₃, e⟩ := h
  refine ⟨.of fun i j => ∑ t, m₀ (a j.1) (i.1, t) * m₁ (b j.2) (i.2, t),
    .of fun i j => ∑ t, m₃ (d i.1) (j.1, t) * m₂ (c i.2) (j.2, t),
    ⟨fun t => .of fun i j => m₀ (a j) (i, t), fun t => .of fun i j => m₁ (b j) (i, t), fun _ _ _ => h₀ ..,
      fun _ _ _ => h₁ .., fun _ _ => rfl⟩,
    ⟨fun t => .of fun i j => m₃ (d i) (j, t), fun t => .of fun i j => m₂ (c i) (j, t), fun _ _ _ => h₃ ..,
      fun _ _ _ => h₂ .., fun _ _ => rfl⟩, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, sum_prod_type, e, mul_sum, sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_comm]; congr! 3; ring

/-- `Real.logb 2 (card X)`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.res_of_net`, `Cost.MonotoneAdditiveFunctionalsPrice.exists_bits`. -/
def lg (X : Type) [Fintype X] : ℝ := Real.logb 2 (card X)

lemma logCard_nonneg₂ (X : Type) [Fintype X] : 0 ≤ lg X := by unfold lg Real.logb; positivity

lemma exists_bits (X : Type) [Fintype X] [Nonempty X] :
    ∃ a : ℕ, card X ≤ 2 ^ a ∧ lg X ≤ a ∧ ∀ y : ℝ, card X ≤ y → a ≤ Real.logb 2 y + 1 := by
  have h0 : (0 : ℝ) < card X := by exact_mod_cast Fintype.card_pos
  refine ⟨⌈lg X⌉₊, ?_, Nat.le_ceil _, fun y hy => (Nat.ceil_lt_add_one (logCard_nonneg₂ X)).le.trans ?_⟩
  · exact_mod_cast (Real.logb_le_iff_le_rpow one_lt_two h0).1 (Nat.le_ceil (lg X))
  · gcongr; exact Real.logb_le_logb_of_le one_lt_two h0 hy

/-- `T ((x 3).2.2.2, (x 2).2.2.1) ((x 0).1, (x 1).2.1)`, as used in `Cost.MonotoneAdditiveFunctionalsPrice.res_of_net`, `Cost.MonotoneAdditiveFunctionalsPrice.quad`. -/
def lift {R : Type} (T : D × C → A × B → R) (x : Fin 4 → A × B × C × D) : R :=
  T ((x 3).2.2.2, (x 2).2.2.1) ((x 0).1, (x 1).2.1)

lemma res_of_net [Fintype A] [Fintype B] [Nonempty A] [Nonempty B] {ρ ρ' x : ℝ}
    {T : Arr A B D C ℤ} (h : Net 1 ρ ρ' N x T) (hρ : 0 ≤ ρ) (hρ' : 0 ≤ ρ') :
    ∃ (a b s s' : ℕ) (R : Rel (Fin 4)), R.st ≤ cyc a b s s' ∧ Res (N ^ 27) (lift T) R.val ∧
      a + b + s + s' ≤ 4 * (Real.logb 2 N + 1) ∧ a ≤ lg A + s + 1 ∧ b ≤ lg B + s + 1 ∧
      a + b + ρ * s + ρ' * s' ≤ x / Real.log 2 + (2 + ρ + ρ') := by
  obtain ⟨p, q, s, s', hp, hq, hs, hs', hN, h, hx⟩ := h
  have := NeZero.of_pos hp; have := NeZero.of_pos hq; have := NeZero.of_pos hs; have := NeZero.of_pos hs'
  have dv {n : ℕ} (h : n ∣ p * q * s * s') : (card (Fin n) : ℝ) ≤ N :=
    le_trans (by rw [Fintype.card_fin]; exact_mod_cast Nat.le_of_dvd (by positivity) h) hN
  have p1 := dv (n := p) ⟨q * s * s', by ring⟩; have q1 := dv (n := q) ⟨p * s * s', by ring⟩
  have s1 := dv (n := s) ⟨p * q * s', by ring⟩; have s1' := dv (n := s') ⟨p * q * s, by ring⟩
  have h1 : 1 ≤ N := le_trans (Nat.one_le_cast.2 Fintype.card_pos) p1
  obtain ⟨I, _, _, i1, i2, h⟩ := (Cyc.of_ladder h).narrow p1
  obtain ⟨J, _, _, j1, j2, h⟩ := h.flip.narrow (q1.trans (le_self_pow₀ h1 (by simp)))
  have i3 := (Nat.cast_le.2 i1).trans p1; have j3 := (Nat.cast_le.2 j1).trans q1
  have h9 : N ≤ (N ^ 3) ^ 3 := by rw [← pow_mul]; exact le_self_pow₀ h1 (by simp)
  obtain ⟨a, a1, -, a2⟩ := exists_bits I
  obtain ⟨b, b1, -, b2⟩ := exists_bits J
  obtain ⟨c, c1, c3, c2⟩ := exists_bits (Fin s)
  obtain ⟨d, d1, -, d2⟩ := exists_bits (Fin s')
  refine ⟨a, b, c, d, cycRel I J (Fin s) (Fin s'), ?_,
    (h.flip.res (α := A × B × C × D) (i3.trans h9) (j3.trans h9) (s1.trans h9) (s1'.trans h9) (·.1) (·.2.1)
      (·.2.2.1) (·.2.2.2)).mono (le_of_eq (by ring)), by linarith [a2 _ i3, b2 _ j3, c2 _ s1, d2 _ s1'], ?_, ?_, ?_⟩
  · simp only [cyc, ← st_mul]
    gcongr <;> exact link_le_bitWire_pow _ _ _ ‹_›
  · have := a2 _ (Nat.cast_le.2 i2)
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)] at this
    unfold lg at *; linarith
  · have := b2 _ (Nat.cast_le.2 j2)
    rw [Nat.cast_mul, Real.logb_mul (by positivity) (by positivity)] at this
    unfold lg at *; linarith
  · grw [a2 p (by simpa using i1), b2 q (by simpa using j1), c2 s (by simp), d2 s' (by simp), ← hx]
    unfold Real.logb; apply le_of_eq; ring

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

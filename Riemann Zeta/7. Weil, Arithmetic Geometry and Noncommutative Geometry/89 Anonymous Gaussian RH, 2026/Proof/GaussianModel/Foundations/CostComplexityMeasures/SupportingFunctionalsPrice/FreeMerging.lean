-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.CostComplexityMeasures.SupportingFunctionalsPrice.FunctionalComparison

noncomputable section
namespace GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice
open Fintype Real

lemma from_cyc (t : Stock (Fin 4)) : ∃ n : ℕ, From t (cyc n n n n) := by
  obtain ⟨n, h⟩ := from_star t 0
  refine ⟨2 * n, h.trans ?_⟩
  rw [Finset.prod_pow, ← cyc_pow]
  refine From.pow ?_ n
  rw [Fin.prod_univ_four]
  refine (((from_of_le le_rfl).mul (wire_from_wire_mul_wire 2 1 0)).mul (from_of_le le_rfl)).trans (from_of_le ?_)
  calc _ = cyc 1 1 2 0 := by
        simp only [cyc, bitWire, link_self, link_comm (1 : Fin 4) 0, link_comm (2 : Fin 4) 1,
          link_comm (3 : Fin 4) 0, pow_succ, pow_zero, one_mul, mul_one]
        ac_rfl
    _ ≤ _ := (le_mul_of_one_le_right' (Stock.one_le _)).trans (cyc_mul 1 1 2 0 1 1 0 2).le

theorem isBuiltFromBoundedLadders_of_forall_lt {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Nonempty A]
    [Nonempty B] [Nonempty C] [Nonempty D] {r : D × C → A × B → Prop} {T : Arr A B D C ℤ} {ρ x : ℝ}
    (hT : ∀ i j, T i j = ind (r i j)) (hr : ∃ i j, r i j) (hρ : 0 ≤ ρ)
    (h : ∀ p : Stock (Fin 4) → ℝ, IsMonotoneAdditiveOnArrays p → p (bitWire 0 3) = 1 → p (bitWire 1 2) = 1 → p (bitWire 0 1) ≤ ρ →
      p (bitWire 3 2) ≤ ρ → p (quad r hr).st < x) : IsBuiltFromBoundedLadders ρ ρ (x * log 2) T := by
  let Ψ (R : Stock (Fin 4)) (x : ℝ) := ∃ a b s s' : ℕ, From R (cyc a b s s') ∧ a + b + ρ * s + ρ * s' ≤ x
  have t : Tariff Ψ := ⟨⟨0, 0, 0, 0, rules.one _, by simp⟩,
    fun ⟨_, _, _, _, h, e⟩ ⟨_, _, _, _, k, f⟩ => ⟨_, _, _, _, cyc_mul .. ▸ h.mul k, by push_cast; linarith⟩,
    fun ⟨_, _, _, _, h, e⟩ k => ⟨_, _, _, _, h, e.trans k⟩,
    fun R => let ⟨_, h⟩ := from_cyc R; ⟨_, _, _, _, _, h, le_rfl⟩⟩
  obtain ⟨l, m, hm, k⟩ := affords rules t (V := cyc 1 1 0 0) (T := (quad r hr).st) (c := 2) (x := x)
    (fun p hp k e => by
      have (a b s s' : ℕ) := k _ _ (by positivity) ⟨a, b, s, s', from_of_le le_rfl, le_rfl⟩
      have h1 := this 1 0 0 0; have h2 := this 0 1 0 0; have h3 := this 0 0 1 0; have h4 := this 0 0 0 1
      simp [cyc, hp.mul] at h1 h2 h3 h4 e
      exact h p hp (by linarith) (by linarith) h3 h4)
    zero_le_two ⟨1, 1, 0, 0, from_of_le le_rfl, by norm_num⟩
  rw [mul_pow, ← pow_mul, cyc_pow, mul_comm, one_mul, zero_mul] at k
  exact isBuiltFromBoundedLadders_of_builds hT hr hm (k.cut fun R ⟨a, b, s, s', h, e⟩ =>
    h.trans (rules.refl ⟨a, b, s, s', rfl, by push_cast; linarith⟩))

variable (X : Type) [Fintype X] [DecidableEq X] [Nonempty X]

/-- Construction for free merging used in `Cost.MonotoneAdditiveFunctionalsPrice.le_swapRel`. -/
abbrev swapRel : Rel (Fin 4) := quad (fun i j : X × X => i = j.swap) ⟨_, Classical.arbitrary _, rfl⟩

omit [DecidableEq X] in
lemma le_swapRel : link 0 2 X * link 1 3 X ≤ (swapRel X).st :=
  st_le (T := (Rel.equalityWire 0 2 X).mul (.equalityWire 1 3 X)) (fun _ x => (x.1, x.2, x.1, x.2)) fun x => by
    simp only [lift, Prod.swap, Prod.mk.injEq]; grind

lemma IsMonotoneAdditiveFunctionalOfPrice.swap {p : Stock (Fin 4) → ℝ} (hp : IsMonotoneAdditiveOnArrays p) {ρ y : ℝ}
    (h : IsBuiltFromBoundedLadders ρ ρ (2 * log (card X) + y) (swapArray X)) (hρ : 0 ≤ ρ)
    (hs : p (bitWire 0 1) + |p (bitWire 0 3) - p (bitWire 1 2)| ≤ min (p (bitWire 0 3)) (p (bitWire 1 2)) * ρ)
    (hs' : p (bitWire 3 2) ≤ min (p (bitWire 0 3)) (p (bitWire 1 2)) * ρ) :
    lg X * (p (bitWire 0 2) + p (bitWire 1 3) - p (bitWire 0 3) - p (bitWire 1 2)) ≤
      min (p (bitWire 0 3)) (p (bitWire 1 2)) * (y / log 2) := by
  have := (hp.mono (le_swapRel X)).trans (hp.quad_le_log_bound (ℓ := min (p (bitWire 0 3)) (p (bitWire 1 2))) h
    (fun _ _ => (ind_eq _).symm) _ hρ hρ (le_min (hp.nonneg _) (hp.nonneg _))
    (sub_nonneg.2 (min_le_left (p (bitWire 0 3)) (p (bitWire 1 2))))
    (sub_nonneg.2 (min_le_right (p (bitWire 0 3)) (p (bitWire 1 2)))) (by ring) (by ring)
    (le_trans (by grind) hs) hs')
  rw [hp.mul, hp.link 0 2, hp.link 1 3] at this
  unfold lg logb at *
  linear_combination this

/-- Construction for free merging used in `Cost.MonotoneAdditiveFunctionalsPrice.from_merges`. -/
abbrev mergeRel (n : ℕ) : Rel (Fin 4) :=
  quad (fun (i : (Fin n → X) × (Fin n → X)) (j : (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) × (Fin n → X)) =>
    Sum.elim i.1 i.2 = Sum.elim j.1.2 j.2 ∘ j.1.1)
    (let x : Fin n → X := Classical.arbitrary _; ⟨(x, x), ((1, x), x), rfl⟩)

variable (n r : ℕ) [Nonempty {Z : Finset (Fin n) // Z.card = r}]

/-- Predicate for free merging used in `Cost.MonotoneAdditiveFunctionalsPrice.from_merges`, `Cost.MonotoneAdditiveFunctionalsPrice.exists_swaps`. -/
def Swaps (i : (Fin n → X) × (Fin n → X))
    (j : ({Z : Finset (Fin n) // Z.card = r} × (Fin n → X)) × (Fin n → X)) : Prop :=
  ∀ t, (i.1 t, i.2 t) = if t ∈ j.1.1.1 then (j.2 t, j.1.2 t) else (j.1.2 t, j.2 t)

omit [Fintype X] [DecidableEq X] in
lemma exists_swaps : ∃ i j, Swaps X n r i j :=
  let x : Fin n → X := Classical.arbitrary _; ⟨(x, x), ((Classical.arbitrary _, x), x), by simp [Swaps]⟩

omit [DecidableEq X] in
lemma from_merges : From (link 0 3 (Fin r → X) * link 1 3 (Fin (n - r) → X) *
      (link 1 2 (Fin r → X) * link 0 2 (Fin (n - r) → X)) * (quad _ (exists_swaps X n r)).st)
    (link 0 1 {Z : Finset (Fin n) // Z.card = r} *
      (push ![0, 1, 3, 3] (mergeRel X n).st * push ![0, 1, 2, 2] (mergeRel X n).st)) := by
  have (Z : {Z : Finset (Fin n) // Z.card = r}) :
      ∃ e : Fin r ⊕ Fin (n - r) ≃ Fin n, (∀ i, e (.inl i) ∈ Z.1) ∧ ∀ i, e (.inr i) ∉ Z.1 :=
    let a : Fin r ≃ {t // t ∈ Z.1} := equivOfCardEq (by simp [Z.2])
    let b : Fin (n - r) ≃ {t // t ∉ Z.1} := equivOfCardEq (by simp [Z.2])
    ⟨(a.sumCongr b).trans (Equiv.sumCompl _), fun i => (a i).2, fun i => (b i).2⟩
  choose e e1 e2 using this
  obtain ⟨o⟩ := ‹Nonempty {Z : Finset (Fin n) // Z.card = r}›
  let τ : Equiv.Perm ((Fin r ⊕ Fin (n - r)) ⊕ Fin r ⊕ Fin (n - r)) :=
    Function.Involutive.toPerm (Sum.elim (Sum.elim (.inr ∘ .inl) (.inl ∘ .inr))
      (Sum.elim (.inl ∘ .inl) (.inr ∘ .inr))) (by rintro ((_ | _) | _ | _) <;> rfl)
  let enc (u : Fin r → X) (v : Fin (n - r) → X) : Fin n → X := Sum.elim u v ∘ (e o).symm
  let lo (Z) (x : Fin n → X) (i) := x (e Z (.inl i))
  let hi (Z) (x : Fin n → X) (i) := x (e Z (.inr i))
  have (Z Z' : _) : ∃ g : Equiv.Perm (Fin n ⊕ Fin n), ∀ x y u v u' v',
      Sum.elim x y = Sum.elim (enc u v) (enc u' v') ∘ g ↔
        (lo Z x = u' ∧ hi Z x = v) ∧ lo Z' y = u ∧ hi Z' y = v' := by
    refine ⟨((e Z).sumCongr (e Z')).symm.trans (τ.trans ((e o).sumCongr (e o))), fun x y u v u' v' => ?_⟩
    rw [funext_iff, ((e Z).sumCongr (e Z')).surjective.forall]
    simp [τ, enc, lo, hi, funext_iff, Function.Involutive.toPerm]
  choose g hg using this
  have h1 (u v) : lo o (enc u v) = u := by simp [lo, enc]
  have h2 (u v) : hi o (enc u v) = v := by simp [hi, enc]
  have h3 (x y Z a b) : Swaps X n r (x, y) ((Z, a), b) ↔
      (lo Z x = lo Z b ∧ lo Z y = lo Z a) ∧ hi Z x = hi Z a ∧ hi Z y = hi Z b := by
    rw [Swaps, (e Z).surjective.forall, Sum.forall]
    simp only [e1, e2, ite_true, ite_false, Prod.mk.injEq, forall_and, funext_iff, lo, hi]
  clear_value enc lo hi
  simp only [link, push_st, st_mul]
  let v (x : (((Fin r → X) × (Fin (n - r) → X)) × (Fin r → X) × (Fin (n - r) → X)) ×
      (quad _ (exists_swaps X n r)).L) (Z) : _ × (Fin 4 → (mergeRel X n).L) × (Fin 4 → (mergeRel X n).L) :=
    (Z, fun _ => ((g Z o, enc x.1.1.1 (hi Z x.2.1.2)), enc (lo Z x.2.2.1) x.1.1.2, enc x.1.1.1 x.1.1.2, x.2.2.2.2),
      fun _ => ((g o Z, enc (lo Z x.2.1.2) x.1.2.2), enc x.1.2.1 (hi Z x.2.2.1), x.2.2.2.1, enc x.1.2.1 x.1.2.2))
  refine from_guess 1 (fun _ x => v x x.2.1.1) v (fun _ _ => True) (fun x => (x 0).2.1.1) fun x Z => ?_
  simp only [lift, Matrix.cons_val, Fin.reduceEq, ite_true, ite_false, v, h3, true_and]
  rw [eq_comm]
  refine and_congr_right fun h => ?_
  simp only [h, hg, h1, h2]
  grind

theorem freeMerging : FreeMerging := by
  intro n η hη
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨δ, hδ, hδη⟩ := exists_pos_mul_lt (div_pos hη l2) (n + 2 / log 2 + 2 * lg (Equiv.Perm (Fin n ⊕ Fin n)))
  refine ⟨min δ (1 / 2), by positivity, fun ρ ⟨hρ, hρδ⟩ X _ _ _ r y hr hm hs => ?_⟩
  obtain ⟨ρ1, ρ2⟩ := lt_min_iff.1 hρδ
  have : Nonempty {Z : Finset (Fin n) // Z.card = r} := card_pos_iff.1 (by simpa using Nat.choose_pos hr)
  rw [← div_mul_cancel₀ (2 * n * log (card X) + (r * y + η)) l2.ne']
  refine isBuiltFromBoundedLadders_of_forall_lt (r := Swaps X n r) (fun _ _ => by unfold Swaps; exact (ind_eq _).symm)
    (exists_swaps X n r) hρ.le fun p hp a b c d => ?_
  have h1 := hp.swap X hs hρ.le (by simpa [a, b]) (by simpa [a, b])
  have hP := logCard_nonneg₂ (Equiv.Perm (Fin n ⊕ Fin n))
  have hX (k : ℕ) : lg (Fin k → X) = k * lg X := by simp [lg, logb_pow]
  have h2 (o : Fin 4) (ho : p (bitWire 0 o) = 1 ∨ p (bitWire 1 o) = 1) : p (push ![0, 1, o, o] (mergeRel X n).st) ≤
      n * lg X * (p (bitWire 0 o) + p (bitWire 1 o)) + δ / log 2 + δ * lg (Equiv.Perm (Fin n ⊕ Fin n)) := by
    have t1 := hp.triangle 0 1 o
    have t2 := hp.triangle 1 0 o
    rw [show bitWire (1 : Fin 4) 0 = bitWire 0 1 from link_comm ..] at t2
    obtain ⟨ℓ, u, v, e1, e2, hu, hv, l0, l1, huv⟩ : ∃ ℓ u v, p (bitWire 0 o) = ℓ + u ∧ p (bitWire 1 o) = ℓ + v ∧
        0 ≤ u ∧ 0 ≤ v ∧ 1 / 2 ≤ ℓ ∧ ℓ ≤ 1 ∧ u + v ≤ ρ := by
      rcases le_total (p (bitWire 0 o)) (p (bitWire 1 o)) with h | h
      on_goal 1 => use p (bitWire 0 o), 0, p (bitWire 1 o) - p (bitWire 0 o)
      on_goal 2 => use p (bitWire 1 o), p (bitWire 0 o) - p (bitWire 1 o), 0
      all_goals cases ho <;> and_intros <;> linarith
    refine ((hp.push ![0, 1, o, o]).quad_le_log_bound (ℓ := ℓ) hm (fun _ _ => (ind_eq _).symm) _ (by positivity) le_rfl
      (by linarith) hu hv (by simpa) (by simpa) (by simp; nlinarith) (by simp [hp.one])).trans ?_
    rw [show lg (Equiv.Perm (Fin n ⊕ Fin n) × (Fin n → X)) = lg (Equiv.Perm (Fin n ⊕ Fin n)) + lg (Fin n → X) by
      simp [lg, logb_mul], hX, e1, e2, add_div, mul_div_assoc, show log (card X) / log 2 = lg X from rfl]
    have k1 : ℓ * (min δ (1 / 2) / log 2) ≤ 1 * (δ / log 2) := by gcongr; exact min_le_left _ _
    have k2 : u * lg (Equiv.Perm (Fin n ⊕ Fin n)) ≤ δ * lg (Equiv.Perm (Fin n ⊕ Fin n)) := by gcongr; linarith
    linarith
  have h3 := hp.of_from (from_merges X n r)
  have hl (a b : Fin 4) (k : ℕ) : p (link a b (Fin k → X)) = k * lg X * p (bitWire a b) := by rw [hp.link, ← hX]; rfl
  have h4 : p (link 0 1 {Z : Finset (Fin n) // Z.card = r}) ≤ n * δ := by
    grw [hp.mono (link_le_bitWire_pow 0 1 _ (k := n) (by simpa using Nat.choose_le_two_pow n r)), hp.pow, c, ρ1]
  simp only [hp.mul, hl, Nat.cast_sub hr] at h3
  have h5 := h2 3 (.inl a)
  have h6 := h2 2 (.inr b)
  simp only [a, b, min_self] at h1 h3 h5 h6
  rw [add_div, mul_div_assoc, show log (card X) / log 2 = lg X from rfl]
  linear_combination h3 + h4 + h5 + h6 + (r : ℝ) * h1 + hδη

end GaussianFoundations.Cost.MonotoneAdditiveFunctionalsPrice

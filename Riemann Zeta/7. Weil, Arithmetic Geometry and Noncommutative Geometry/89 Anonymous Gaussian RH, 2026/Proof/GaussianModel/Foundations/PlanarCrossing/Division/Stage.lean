-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.PlanarCrossing.Division.Defs

open Finset

namespace GaussianFoundations.Seed.Division

/-- Structure for stage with fields `G`, `n`, `mem`, `symm`. See `Seed.Division.Cubic.rk_mod`. -/
structure Cubic where
  /-- Field of `Cubic` used by `Seed.Division.Cubic.link_pos`, `Seed.Division.Cubic.sum_link`. -/
  G : Finset ℕ
  /-- Field of `Cubic` used by `Seed.Division.Cubic.link_pos`, `Seed.Division.Cubic.sum_link`. -/
  n : ℕ → ℕ → ℕ
  mem : ∀ v ∈ G, ∀ j < 3, n v j ∈ G
  symm : ∀ F : ℕ → ℕ → ℕ, ∑ v ∈ G, ∑ j ∈ range 3, F v (n v j) = ∑ v ∈ G, ∑ j ∈ range 3, F (n v j) v

lemma sum_min_le (S : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (m : ℕ → ℕ) (γ Q : ℕ) (hm : ∀ A, m A ≤ Q)
    (h : ∀ T : Finset ℕ, ∑ A ∈ T, ∑ B ∈ T, (if R A B then 1 else 0) ≤ 6 * (T.card + γ)) :
    ∑ A ∈ S, ∑ B ∈ S, (if R A B then min (m A) (m B) else 0) ≤ 6 * (∑ A ∈ S, m A + γ * Q) := by
  have hlayerCake (x : ℕ) (hx : x ≤ Q) : ∑ l ∈ range Q, (if l < x then 1 else 0) = x := by
    rw [← card_filter, show (range Q).filter (· < x) = range x by ext; simp; omega, card_range]
  calc _ = ∑ l ∈ range Q, ∑ A ∈ S with l < m A, ∑ B ∈ S with l < m B, if R A B then 1 else 0 := by
        simp only [sum_filter, ite_sum_zero]
        rw [sum_comm (s := range Q)]
        refine sum_congr rfl fun A _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun B _ => ?_
        by_cases hR : R A B
        · rw [← hlayerCake (min (m A) (m B)) ((min_le_left _ _).trans (hm A))]
          simp only [hR, ite_true, lt_min_iff, ite_and]
        · simp [hR]
    _ ≤ ∑ l ∈ range Q, 6 * ((S.filter (l < m ·)).card + γ) := sum_le_sum fun l _ => h _
    _ = _ := by
        simp only [← mul_sum, sum_add_distrib, card_filter]
        rw [sum_comm, sum_congr rfl fun A _ => hlayerCake _ (hm A)]
        simp [mul_comm]

lemma exists_kernel (S : Finset ℕ) (rk : ℕ → ℕ) (R : ℕ → ℕ → Prop) :
    ∃ K ⊆ S, ∀ A ∈ S, A ∈ K ↔ ∀ B ∈ K, R A B → rk B ≤ rk A := by
  induction S using Finset.induction_on_min_value rk with
  | empty => exact ⟨∅, by simp⟩
  | insert a S ha hmin ih =>
    obtain ⟨K, hK, h⟩ := ih
    by_cases hs : ∀ B ∈ K, R a B → rk B ≤ rk a
    · exact ⟨insert a K, insert_subset_insert _ hK, by grind⟩
    · exact ⟨K, hK.trans (subset_insert _ _), by grind⟩

namespace Cubic

variable (Γ : Cubic) (g N : ℕ) (c : ℕ → ℕ)

/-- Construction for stage used in `Seed.Division.Cubic.link_pos`, `Seed.Division.Cubic.sum_link`. -/
def link (A B : ℕ) : ℕ := ∑ v ∈ Γ.G, ∑ j ∈ range 3, if c v = A ∧ c (Γ.n v j) = B then 1 else 0

/-- Construction for stage used in `Seed.Division.Cubic.colourClassMass_eq`, `Seed.Division.Cubic.colourClassMass_pos`. -/
def colourClassMass (A : ℕ) : ℕ := ∑ v ∈ Γ.G, if c v = A then 1 + g * ∑ j ∈ range 3, (if c (Γ.n v j) = A then 0 else 1) else 0

/-- `Γ.colourClassMass g c A * N + A`, as used in `Seed.Division.Cubic.rk_mod`, `Seed.Division.Cubic.rk_inj`. -/
def rk (A : ℕ) : ℕ := Γ.colourClassMass g c A * N + A

/-- `∑ v ∈ Γ.G, ∑ j ∈ range 3, if c (Γ.n v j) = c v then 0 else 1`, as used in `Seed.Division.Cubic.cut_comp`, `Seed.Division.Cubic.Move.cut_le`. -/
def cut : ℕ := ∑ v ∈ Γ.G, ∑ j ∈ range 3, if c (Γ.n v j) = c v then 0 else 1

/-- Conditions for stage with fields `mem`, `idem`, `spread`. See `Seed.Division.Cubic.Move.conn`. -/
structure Conn : Prop where
  mem : ∀ v ∈ Γ.G, c v ∈ Γ.G
  idem : ∀ v ∈ Γ.G, c (c v) = c v
  spread : ∀ P : ℕ → Prop, (∀ v ∈ Γ.G, ∀ j < 3, c (Γ.n v j) = c v → (P v ↔ P (Γ.n v j))) → ∀ v ∈ Γ.G, P v ↔ P (c v)

/-- Predicate for stage used in `Seed.Division.Cubic.Move.cut_le`, `Seed.Division.Cubic.exists_true`. -/
def Sparse (γ : ℕ) : Prop :=
  ∀ T : Finset ℕ, ∑ A ∈ T, ∑ B ∈ T, (if A ≠ B ∧ 0 < Γ.link c A B then 1 else 0) ≤ 6 * (T.card + γ)

/-- Conditions for stage with fields including `mem`, `idem`, `leans`, `le`. See `Seed.Division.Cubic.Move.conn`. -/
structure Move (π : ℕ → ℕ) : Prop where
  mem : ∀ A ∈ Γ.G.image c, π A ∈ Γ.G.image c
  idem : ∀ A ∈ Γ.G.image c, π (π A) = π A
  leans : ∀ A ∈ Γ.G.image c, π A ≠ A → Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A (π A)
  le : ∀ A ∈ Γ.G.image c, Γ.rk g N c A ≤ Γ.rk g N c (π A)
  best : ∀ A ∈ Γ.G.image c, ∀ B ∈ Γ.G.image c, π B = B → Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B →
    Γ.rk g N c B ≤ Γ.rk g N c (π A)

lemma link_comm (A B : ℕ) : Γ.link c A B = Γ.link c B A := by
  rw [link, Γ.symm fun u v => if c u = A ∧ c v = B then 1 else 0]; simp only [link, and_comm]

lemma link_pos {A B : ℕ} : 0 < Γ.link c A B ↔ ∃ v ∈ Γ.G, ∃ j < 3, c v = A ∧ c (Γ.n v j) = B := by
  simp only [link, Finset.sum_pos_iff, mem_range]; grind

lemma sum_link (F : ℕ → ℕ → ℕ) : ∑ v ∈ Γ.G, ∑ j ∈ range 3, F (c v) (c (Γ.n v j)) =
    ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, Γ.link c A B * F A B := by
  simp only [link, sum_mul]
  rw [← sum_product', ← sum_product']
  simp only [← sum_product' Γ.G]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [mem_product, mem_range] at hx
  rw [sum_eq_single_of_mem (c x.1, c (Γ.n x.1 x.2))
    (mem_product.2 ⟨mem_image_of_mem c hx.1, mem_image_of_mem c (Γ.mem _ hx.1 _ hx.2)⟩)]
  · simp
  · grind

lemma colourClassMass_eq {A : ℕ} (hA : A ∈ Γ.G.image c) :
    Γ.colourClassMass g c A = #{v ∈ Γ.G | c v = A} + g * ∑ B ∈ Γ.G.image c, if B = A then 0 else Γ.link c A B := by
  have := Γ.sum_link c fun A' B => if A' = A then (if B = A then 0 else 1) else 0
  simp only [mul_ite, mul_zero, mul_one, ← ite_sum_zero, sum_ite_eq', ite_eq_left hA] at this
  rw [← this, card_filter, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun v _ => by split_ifs <;> simp

lemma colourClassMass_pos {A : ℕ} (hA : A ∈ Γ.G.image c) : 0 < Γ.colourClassMass g c A := by
  obtain ⟨v, hv, rfl⟩ := mem_image.1 hA
  exact Finset.sum_pos_iff.2 ⟨v, hv, by simp⟩

lemma card_le_colourClassMass (A : ℕ) : #{v ∈ Γ.G | c v = A} ≤ Γ.colourClassMass g c A := by
  rw [card_filter]; exact sum_le_sum fun v _ => by split_ifs <;> simp

lemma cut_comp (π : ℕ → ℕ) :
    Γ.cut (π ∘ c) = ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, if π B = π A then 0 else Γ.link c A B := by
  simpa only [mul_ite, mul_zero, mul_one, cut, Function.comp] using Γ.sum_link c fun A B => if π B = π A then 0 else 1

variable {Γ g N c}

lemma rk_mod {A : ℕ} (hA : A < N) : Γ.rk g N c A % N = A := by simp [rk, Nat.mod_eq_of_lt hA]

lemma rk_inj {A B : ℕ} (hA : A < N) (hB : B < N) (h : Γ.rk g N c A = Γ.rk g N c B) : A = B := by
  rw [← rk_mod (Γ := Γ) (g := g) (c := c) hA, h, rk_mod hB]

lemma exists_move (hN : ∀ A ∈ Γ.G.image c, A < N) : ∃ π, Γ.Move g N c π := by
  obtain ⟨K, hK, h⟩ := exists_kernel (Γ.G.image c) (Γ.rk g N c) fun A B => Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B
  choose π h1 h2 using fun A => exists_max_image (insert A (K.filter fun B => Γ.colourClassMass g c A ≤ 12 * g * Γ.link c A B))
    (Γ.rk g N c) (insert_nonempty _ _)
  simp only [mem_insert, mem_filter] at h1 h2
  have mem (A) (hA : A ∈ Γ.G.image c) : π A ∈ Γ.G.image c := (h1 A).elim (fun e => e.symm ▸ hA) fun e => hK e.1
  have stay (A) (hA : A ∈ K) : π A = A := (h1 A).elim id fun e =>
    rk_inj (hN _ (hK e.1)) (hN _ (hK hA)) (le_antisymm ((h A (hK hA)).1 hA _ e.1 e.2) (h2 _ _ (.inl rfl)))
  refine ⟨π, mem, fun A _ => (h1 A).elim (fun e => by simp [e]) fun e => stay _ e.1,
    fun A _ e => ((h1 A).resolve_left e).2, fun A _ => h2 _ _ (.inl rfl), fun A _ B hB e l => h2 _ _ (.inr ⟨?_, l⟩)⟩
  exact (h B hB).2 fun C hC l => by simpa [e] using h2 B C (.inr ⟨hC, l⟩)

variable {π : ℕ → ℕ}

lemma Move.conn (h : Γ.Move g N c π) (hc : Γ.Conn c) : Γ.Conn (π ∘ c) := by
  have key (v) (hv : v ∈ Γ.G) : π (c v) ∈ Γ.G ∧ c (π (c v)) = π (c v) := by
    obtain ⟨u, hu, e⟩ := mem_image.1 (h.mem _ (mem_image_of_mem c hv))
    exact e ▸ ⟨hc.mem u hu, hc.idem u hu⟩
  refine ⟨fun v hv => (key v hv).1, fun v hv => by simp [(key v hv).2, h.idem _ (mem_image_of_mem c hv)],
    fun P hP v hv => ?_⟩
  have old := hc.spread P fun v hv j hj e => hP v hv j hj (congrArg π e)
  have hA := mem_image_of_mem c hv
  by_cases e : π (c v) = c v
  · simpa [e] using old v hv
  obtain ⟨u, hu, j, hj, e1, e2⟩ := (Γ.link_pos c).1
    (Nat.pos_of_mul_pos_left ((Γ.colourClassMass_pos g c hA).trans_le (h.leans _ hA e)))
  rw [old v hv, Function.comp, ← e2, ← e1, ← old u hu, ← old _ (Γ.mem u hu j hj)]
  exact hP u hu j hj (by simp [e1, e2, h.idem _ hA])

lemma Move.colourClassMass_comp_le (h : Γ.Move g N c π) (B : ℕ) : Γ.colourClassMass g (π ∘ c) B ≤ 13 * Γ.colourClassMass g c B := by
  have h1 : Γ.colourClassMass g (π ∘ c) B ≤ ∑ A ∈ Γ.G.image c, if π A = B then Γ.colourClassMass g c A else 0 := by
    simp only [colourClassMass, ite_sum_zero]
    rw [sum_comm]
    refine sum_le_sum fun v hv => le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_image_of_mem c hv))
    simp only [Function.comp, ite_true]
    split_ifs with e
    · gcongr with j; grind
    · rfl
  refine h1.trans ?_
  by_cases hB : B ∈ Γ.G.image c
  · calc _ ≤ ∑ A ∈ Γ.G.image c, ((if A = B then Γ.colourClassMass g c B else 0) + 12 * g * if A = B then 0 else Γ.link c B A) :=
          sum_le_sum fun A hA => by have := h.leans A hA; rw [Γ.link_comm c B A]; grind
      _ ≤ _ := by
          rw [sum_add_distrib, sum_ite_eq', ite_eq_left hB, ← mul_sum]
          have := Γ.colourClassMass_eq g c hB
          rw [mul_assoc]; omega
  · rw [sum_eq_zero fun A hA => ite_eq_right fun e : π A = B => hB (e ▸ h.mem A hA)]; exact Nat.zero_le _

lemma Move.cut_le (h : Γ.Move g N c π) (hN : ∀ A ∈ Γ.G.image c, A < N) {γ Q : ℕ} (hs : Γ.Sparse c γ)
    (hQ : ∀ A, Γ.colourClassMass g c A ≤ Q) : 24 * (g * Γ.cut (π ∘ c)) ≤ 23 * (g * Γ.cut c) + (Γ.G.card + γ * Q) := by
  have e0 : Γ.cut c = _ := Γ.cut_comp c id
  have e1 := Γ.cut_comp c π
  have em : ∑ A ∈ Γ.G.image c, Γ.colourClassMass g c A = Γ.G.card + g * Γ.cut c := by
    rw [sum_congr rfl fun A => Γ.colourClassMass_eq g c, sum_add_distrib, ← card_eq_sum_card_image, ← mul_sum, e0]; rfl
  have light := sum_min_le (Γ.G.image c) _ _ γ Q hQ hs
  let σ (A B : ℕ) := if π A = B then (if π A = A then 0 else Γ.link c A B) else 0
  let μ (A B : ℕ) := if π A = A then 0 else if B = A then 0 else Γ.link c A B
  have h1 : Γ.cut (π ∘ c) + ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, (σ A B + σ B A) ≤ Γ.cut c := by
    simp only [e0, e1, ← sum_add_distrib]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    have i1 := h.idem A hA; have i2 := h.idem B hB
    simp only [σ, id, Γ.link_comm c B A]; clear * - i1 i2; grind
  have h2 : g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, μ A B ≤ 12 * g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, σ A B := by
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun A hA => ?_
    by_cases e : π A = A
    · simp [μ, e]
    · simp only [σ, μ, ite_eq_right e, sum_ite_eq, ite_eq_left (h.mem A hA)]
      exact le_trans (by rw [Γ.colourClassMass_eq g c hA]; omega) (h.leans A hA e)
  have h3 : 12 * g * Γ.cut c ≤ 12 * g * ∑ A ∈ Γ.G.image c, ∑ B ∈ Γ.G.image c, (μ A B + μ B A) + ∑ A ∈ Γ.G.image c,
      ∑ B ∈ Γ.G.image c, if A ≠ B ∧ 0 < Γ.link c A B then min (Γ.colourClassMass g c A) (Γ.colourClassMass g c B) else 0 := by
    simp only [e0, mul_sum, ← sum_add_distrib, id]
    refine sum_le_sum fun A hA => sum_le_sum fun B hB => ?_
    by_cases e : B = A
    · simp [e]
    by_cases hl : Γ.link c A B = 0
    · simp [hl]
    rw [ite_eq_right e, ite_eq_left ⟨Ne.symm e, Nat.pos_of_ne_zero hl⟩]
    by_cases st : π A = A ∧ π B = B
    · have b1 := h.best A hA B hB st.2
      have b2 := h.best B hB A hA st.1
      rw [st.1] at b1; rw [st.2, Γ.link_comm c B A] at b2
      have ne := mt (rk_inj (Γ := Γ) (g := g) (c := c) (hN B hB) (hN A hA)) e
      have mono (A B) (hA : A < N) (l : Γ.colourClassMass g c A < Γ.colourClassMass g c B) : Γ.rk g N c A < Γ.rk g N c B := by
        simp only [rk]; nlinarith
      have m1 := mono A B (hN A hA); have m2 := mono B A (hN B hB)
      refine le_add_left ?_
      clear * - b1 b2 ne m1 m2; omega
    · refine le_add_right (Nat.mul_le_mul_left _ ?_)
      simp only [μ, Γ.link_comm c B A]; clear * - st e; grind
  simp only [sum_add_distrib] at h1 h3
  rw [sum_comm (f := fun A B => σ B A)] at h1
  rw [sum_comm (f := fun A B => μ B A)] at h3
  rw [em] at light
  linarith [Nat.mul_le_mul_left g h1]

end Cubic

end GaussianFoundations.Seed.Division

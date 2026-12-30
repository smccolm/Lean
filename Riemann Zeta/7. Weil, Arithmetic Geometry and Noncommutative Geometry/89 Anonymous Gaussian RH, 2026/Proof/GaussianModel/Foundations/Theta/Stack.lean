-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Packing
import GaussianModel.Foundations.Sheaves.Reduction.Basic
import GaussianModel.Foundations.Slopes.TensorSlopes02

noncomputable section
namespace GaussianFoundations.Theta
open Lin.Sub Finset
open scoped BigOperators
variable {L : Lin} [World L] {ι κ : Type} [Finite ι] [Fintype κ] {V : L.Div}

theorem dist_le_one (X Y : L.Sub Unit) : dist X Y ≤ 1 := by rw [dist_eq_rk]; linarith [rk_le_one (X ⊔ Y), rk_nonneg (X ⊓ Y)]

theorem exists_move {A : Set Site} (c : A.Countable) :
    ∃ f : L.Sub ι → L.Sub ι, (∀ X, On Aᶜ (f X)) ∧ ∀ X Y, ∃ g, f X = perm g X ∧ f Y = perm g Y := by
  obtain ⟨e⟩ := Cardinal.eq.1 (Cardinal.mk_compl_of_infinite A (c.le_aleph0.trans_lt Cardinal.aleph0_lt_mk)).symm
  have ext {S : Set Site} (h : S.Countable) := Site.exists_extend h (Subtype.val_injective.comp e.injective).injOn
  choose S c o using exists_on (L := L) (ι := ι)
  choose g h using fun X => ext (c X)
  refine ⟨fun X => perm (g X) X, fun X => on_perm.2 (On.mono (o X) fun s m => ?_), fun X Y => ?_⟩
  · rw [Set.mem_preimage, h X s m]; exact (e s).2
  obtain ⟨k, p⟩ := ext ((c X).union (c Y))
  exact ⟨k, On.congr (o X) fun s m => by rw [h X s m, p s (.inl m)], On.congr (o Y) fun s m => by rw [h Y s m, p s (.inr m)]⟩

variable [Reductions L]

theorem dist_red_of_not (h : ¬PosDiv V) (X Y : L.Sub ι) : dist (red V X) (red V Y) = dist X Y := by
  have := rk_map_red_of_not h (.fst + .snd) (X.prod Y)
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map, ← Lin.Sub.sup_eq_map] at this
  simp [dist_eq_two_mul_excess, exc, this]

@[simp] theorem dist_red_zero (X Y : L.Sub ι) : dist (red 0 X) (red 0 Y) = dist X Y :=
  dist_red_of_not (fun h => by simpa using h.pos) X Y

variable (L κ) in
theorem exists_avg : ∃ f : (κ → L.Sub Unit) → L.Sub Unit, (∀ X, (∀ k, Bdl (X k)) → Bdl (f X) ∧ ht (f X) ≤ 𝔼 k, ht (X k)) ∧
    ∀ V X Y, dist (red V (f X)) (red V (f Y)) = 𝔼 k, dist (red V (X k)) (red V (Y k)) := by
  cases isEmpty_or_nonempty κ
  · exact ⟨fun _ => ⊥, by simp⟩
  obtain ⟨Φ, h, n⟩ := World.exists_packing (L := L) (κ × Unit)
  obtain ⟨A, c, o⟩ := exists_on (packBase Φ)
  obtain ⟨f, off, e⟩ := exists_move (L := L) (ι := κ × Unit) c
  have i X : Indep (f X) (packBase Φ) := ⟨Aᶜ, off X, by simpa⟩
  have q : Neutral (packBase Φ) := Neutral.packBase n
  refine ⟨fun X => pack Φ (f (pi X) ⊓ (packBase Φ).pow _), fun X b => ?_, fun V X Y => ?_⟩
  · obtain ⟨g, e, -⟩ := e (pi X) ⊥
    have b' : Bdl (f (pi X)) := e ▸ Invariant.bdl_perm g (Bdl.pi b)
    have b'' := Bdl.inf b' (Bdl.pow q.1)
    refine ⟨Bdl.pack n.1 b'', (ht_map_le _ (Bdl.inf n.1 (Bdl.comap b''))).trans ?_⟩
    grw [ht_inf_le n.1 (Bdl.comap b''), ht_comap_le _ b'', ht_inf_pow b' q.1 (i _), e, ht_perm g (Bdl.pi b)]
    simp [n.2, q.2, h.rk_base, ht_pi b, Fintype.expect_eq_sum_div_card, inv_mul_eq_div]
  obtain ⟨g, x, y⟩ := e (pi X) (pi Y)
  by_cases p : PosDiv V
  · have m (Z : L.Sub (κ × Unit)) : Z ⊓ (packBase Φ).pow _ ∈ Set.Icc (Φ.comap .inl) (Φ.map .fst) :=
      ⟨fun z m => (h.packs.zero_iff (x := z) (y := 0) (by simpa using m)).2 rfl ▸ zero_mem _, h.packs.map_fst ▸ inf_le_right⟩
    have e Z : pack Φ Z = Φ.relImage Z := by ext; simp [mem_pack, mem_relImage, Lin.Sub.Rel]
    simp only [← distAt_eq p, e]
    rw [distAt_relImage p n (m _) (m _), distAt_inf_pow p (i _) (i _), x, y, distAt_perm]
    simp [distAt_pi p, h.rk_base, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]
  · simp only [dist_red_of_not p, h.packs.pack_inf_base, h.packs.dist_pack (i _) (i _)]
    simp [x, y, h.rk_base, Fintype.expect_eq_sum_div_card, div_eq_mul_inv]

/-- `(exists_avg L κ).choose`, as used in `Theta.ht_avg`, `Theta.dist_avg`. -/
def avg : (κ → L.Sub Unit) → L.Sub Unit := (exists_avg L κ).choose

section
variable {X Y : κ → L.Sub Unit}
theorem bundle_avg (h : ∀ k, Bdl (X k)) : Bdl (avg X) := ((exists_avg L κ).choose_spec.1 X h).1
theorem ht_avg (h : ∀ k, Bdl (X k)) : ht (avg X) ≤ 𝔼 k, ht (X k) := ((exists_avg L κ).choose_spec.1 X h).2
theorem dist_red_avg : dist (red V (avg X)) (red V (avg Y)) = 𝔼 k, dist (red V (X k)) (red V (Y k)) := (exists_avg L κ).choose_spec.2 ..
theorem dist_avg : dist (avg X) (avg Y) = 𝔼 k, dist (X k) (Y k) := by simpa using dist_red_avg (V := 0) (X := X) (Y := Y)
end

/-- Construction for stack used in `Theta.ht_stack`, `Theta.dist_stack`. -/
def stack (m : ℕ) (X : ℕ → L.Sub Unit) : L.Sub Unit := avg fun i : Fin m => X i

variable {X Y : ℕ → L.Sub Unit} {m c : ℕ}

theorem isBundle_stack (h : ∀ i, Bdl (X i)) : Bdl (stack m X) := bundle_avg fun _ => h _
theorem ht_stack (h : ∀ i, Bdl (X i)) : ht (stack m X) ≤ (∑ i ∈ range m, ht (X i)) / m :=
  (ht_avg fun _ => h _).trans (by simp [expect_eq_sum_div_card, sum_range])
theorem dist_red_stack : dist (red V (stack m X)) (red V (stack m Y)) = 𝔼 i ∈ range m, dist (red V (X i)) (red V (Y i)) := by
  simp [stack, dist_red_avg, expect_eq_sum_div_card, sum_range]
theorem dist_stack : dist (stack m X) (stack m Y) = (∑ i ∈ range m, dist (X i) (Y i)) / m := by
  simpa [expect_eq_sum_div_card] using dist_red_stack (V := 0) (X := X) (Y := Y) (m := m)

theorem dist_stack_le {a : ℝ} (h : ∑ i ∈ range m, exc (X i) (Y i) ≤ a) (h' : ∑ i ∈ range m, exc (Y i) (X i) ≤ a) :
    dist (stack m X) (stack m Y) ≤ 2 * a / m := by
  rw [dist_stack]; gcongr; simp only [dist_eq_excess_add_excess, sum_add_distrib]; linarith

omit [Reductions L]

theorem sum_exc_le_of_le_shift (mono : Monotone Y) (h : ∀ i < m, X i ≤ Y (i + c)) : ∑ i ∈ range m, exc (X i) (Y i) ≤ c := by
  induction c generalizing X with
  | zero => simpa using sum_nonpos fun i l => (excess_eq_zero₂.2 (h i (mem_range.1 l))).le
  | succ c ih =>
    have := sum_le_sum (s := range m) fun i l => (excess_mono₃ (h i (mem_range.1 l)) le_rfl).trans (excess_triangle₄ _ (Y (i + c)) (Y i))
    have e i : exc (Y (i + (c + 1))) (Y (i + c)) = rk (Y (i + 1 + c)) - rk (Y (i + c)) := by
      rw [excess_of_ge₂ (mono (by omega))]; ring_nf
    simp only [sum_add_distrib, e, sum_range_sub fun i => rk (Y (i + c))] at this
    push_cast; linarith [ih fun _ _ => le_rfl, rk_le_one (Y (m + c)), rk_nonneg (Y (0 + c))]

theorem mul_sum_exc_le_sum_add_rank (hX : Monotone X) (hY : Monotone Y) (n : ℕ) :
    n * ∑ i ∈ range m, exc (X (i * n)) (Y (i * n)) ≤ ∑ j ∈ range (m * n), exc (X j) (Y j) + n * rk (Y (m * n)) := by
  induction m with
  | zero => simp [mul_nonneg]
  | succ m ih =>
    have := card_nsmul_le_sum (range n) (fun j => exc (X (m * n + j)) (Y (m * n + j)))
      (exc (X (m * n)) (Y (m * n)) - exc (Y (m * n + n)) (Y (m * n))) fun j l => sub_le_iff_le_add.2 <|
        (excess_triangle₄ _ (Y (m * n + n)) _).trans (by gcongr; exacts [hX (by omega), hY (by simpa using (mem_range.1 l).le)])
    rw [excess_of_ge₂ (hY (by omega)), card_range, nsmul_eq_mul] at this
    rw [sum_range_succ, add_one_mul, sum_range_add]; linarith

end GaussianFoundations.Theta

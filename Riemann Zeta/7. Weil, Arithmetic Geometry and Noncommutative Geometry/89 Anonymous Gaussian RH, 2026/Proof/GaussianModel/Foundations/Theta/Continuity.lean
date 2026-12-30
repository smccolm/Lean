-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.TestFunctions
import GaussianModel.Foundations.Theta.Stack

noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology
open Ideles hiding Class
open scoped Classical BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L} {X X' : Line 𝓜} {E : Finset K} {δ ε : ℝ}

theorem Line.rk_sections_le (X : Line 𝓜) {m α : ℕ} (h : α ∈ range m) (t) : rk (X.sections m (α * #X.pts - t)) ≤ m * #X.pts :=
  (rk_le_card _).trans (by rw [Nat.card_fin]; exact_mod_cast (Nat.sub_le ..).trans (Nat.mul_le_mul_right _ (mem_range.1 h).le))

theorem Line.count_nonneg (X : Line 𝓜) (g k) : 0 ≤ X.count g k :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => div_nonneg (rk_nonneg _) (by positivity)

/-- `∀ b ∉ E, (b ∈ X.pts ↔ b ∈ X'.pts) ∧ X.mark b = X'.mark b`, as used in `Theta.Differ.symm`, `Theta.Test.differ`. -/
def Differ (X X' : Line 𝓜) (E : Finset K) : Prop := ∀ b ∉ E, (b ∈ X.pts ↔ b ∈ X'.pts) ∧ X.mark b = X'.mark b

namespace Differ
variable (h : Differ X X' E)
include h

theorem symm : Differ X' X E := fun b n => ⟨(h b n).1.symm, (h b n).2.symm⟩
theorem card_le : #X.pts ≤ #X'.pts + #E := (card_le_card fun b _ => by have := h b; grind).trans (card_union_le ..)
theorem card_unmarkedPoints_le : #X.unmarkedPoints ≤ #X'.unmarkedPoints + #E :=
  (card_le_card fun b _ => by have := h b; by_cases b ∈ E <;> simp_all).trans (card_union_le ..)

theorem sum_le (S : Finset K) : ∑ b ∈ S, dist (X.mark b) (X'.mark b) ≤ #E := by
  grw [sum_le_sum_of_subset_of_nonneg (subset_union_left (s₂ := E)) fun _ _ _ => dist_nonneg,
    ← sum_subset subset_union_right fun b _ n => by simp [(h b n).2]]
  simpa using sum_le_card_nsmul E _ (1 : ℝ) fun b _ => dist_le_one (X.mark b) (X'.mark b)

variable [Lines 𝓜]

theorem sum_excess_step_le_card {a} (u : X.mark a = ⊤) (u' : X'.mark a = ⊤) (m D) : ∑ j ∈ range D, exc (X.step m a j) (X'.step m a j) ≤ m * #E := by
  grw [← h.sum_le (X.pts ∪ X'.pts), ← Lines.sum_dist_step X X' m D u u']
  exact sum_le_sum fun _ _ => excess_le_dist₂ ..

theorem sum_excess_value_le {a} (r : a ∈ X.unmarkedPoints) (u : X'.mark a = ⊤) (p : 0 ≤ δ) (e : #E ≤ δ * #X.pts) (e' : #E ≤ δ * #X'.pts) (m) :
    ∑ i ∈ range m, exc (X.value m a i) (X'.value m a i) ≤ 2 * δ * m + 2 := by
  have n : (0 : ℝ) < #X.pts := mod_cast card_pos.2 ⟨a, X.unmarkedPoints_subset r⟩
  have h1 : ∑ i ∈ range m, exc (X.value m a i) (X'.step m a (i * #X.pts)) ≤ δ * m + 1 := le_of_mul_le_mul_left (by
    unfold Line.value
    grw [mul_sum_exc_le_sum_add_rank (Lines.step_mono X m a) (Lines.step_mono X' m a), h.sum_excess_step_le_card (X.mem_unmarkedPoints.1 r).2 u, e, rk_le_one]
    linarith) n
  have h2 := sum_exc_le_of_le_shift (X := fun i => X'.step m a (i * #X.pts)) (Y := X'.value m a) (m := m) (c := ⌈δ * m⌉₊)
    (fun i j l => Lines.step_mono X' m a (by gcongr)) fun i l => Lines.step_mono X' m a <| by
      grw [h.card_le, mul_add, add_mul, add_le_add_iff_left, l.le]
      rify; grw [e', ← Nat.le_ceil]; linarith
  have := sum_le_sum (s := range m) fun i _ => excess_triangle₄ (X.value m a i) (X'.step m a (i * #X.pts)) (X'.value m a i)
  rw [sum_add_distrib] at this
  linarith [Nat.ceil_lt_add_one (a := δ * m) (by positivity)]

theorem rk_sections_le (m) {D D' t : ℕ} (l : D ≤ D' + t) : rk (X.sections m D) ≤ rk (X'.sections m D') + t + m * #E := by
  obtain ⟨a, n⟩ := (X.pts ∪ X'.pts).exists_notMem
  rw [notMem_union] at n
  have u := X.mark_eq_top n.1
  have u' := X'.mark_eq_top n.2
  grw [← Lines.sum_rk_step X m D u, ← Lines.sum_rk_step X' m D' u', ← h.sum_excess_step_le_card u u' m D,
    sum_le_sum fun j _ => rk_le_rk_add_excess (X.step m a j) (X'.step m a j), sum_add_distrib, add_le_add_iff_right,
    sum_le_sum_of_subset_of_nonneg (range_mono l) fun _ _ _ => rk_nonneg _, sum_range_add]
  simpa using sum_le_card_nsmul (range t) _ (1 : ℝ) fun j _ => rk_le_one (X'.step m a (D' + j))

theorem count_le (n : X.pts.Nonempty) (n' : X'.pts.Nonempty) (p : 0 ≤ δ) (e : #E ≤ δ * #X.pts) (g k) :
    X.count g k ≤ X'.count g k + 4 * δ := by
  obtain z | z := (g * k).eq_zero_or_pos
  · simpa [Line.count, z]
  simp only [Line.count, ← sub_le_iff_le_add', ← expect_sub_distrib, ← Nat.cast_mul g k]
  refine expect_le (nonempty_range_iff.2 z.ne') fun α a => expect_le nonempty_range_add_one fun l b => ?_
  have b : l * k ≤ g * k := Nat.mul_le_mul_right _ (mem_range_succ_iff.1 b)
  generalize g * k = m at *
  have := h.rk_sections_le m (D := α * #X.pts - l * k * #X.unmarkedPoints) (D' := α * #X'.pts - l * k * #X'.unmarkedPoints) (t := 2 * (m * #E)) (by
    have : α * #X.pts ≤ α * #X'.pts + m * #E := by grw [h.card_le, mul_add, ← (mem_range.1 a).le]
    have : l * k * #X'.unmarkedPoints ≤ l * k * #X.unmarkedPoints + m * #E := by grw [h.symm.card_unmarkedPoints_le, mul_add, ← b]
    omega)
  have n := n.card_pos
  have n' := n'.card_pos
  have c : (#X'.pts : ℝ) ≤ #X.pts + #E := mod_cast h.symm.card_le
  obtain ⟨r, r0, r1, q⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧ rk (X'.sections m (α * #X'.pts - l * k * #X'.unmarkedPoints)) = r * (m * #X'.pts) :=
    ⟨_, div_nonneg (rk_nonneg _) (by positivity), div_le_one_of_le₀ (X'.rk_sections_le a _) (by positivity), (div_mul_cancel₀ _ (by positivity)).symm⟩
  grw [this, q, mul_div_cancel_right₀ _ (by positivity), sub_le_iff_le_add, div_le_iff₀ (by positivity), c]
  push_cast; grw [e]
  nlinarith [mul_nonneg (sub_nonneg.2 r1) (by positivity : (0 : ℝ) ≤ m * δ * #X.pts)]

end Differ

/-- Predicate for continuity used in `Theta.Similar.card_eq`, `Theta.Similar.share_eq`. -/
def Similar (X X' : Line 𝓜) (a c : K) : Prop := c ≠ 0 ∧ ∀ b, (b ∈ X'.pts ↔ a + c * b ∈ X.pts) ∧ X'.mark b = X.mark (a + c * b)

namespace Similar
variable {a c : K} (h : Similar X X' a c)
include h

theorem card_eq : #X'.pts = #X.pts := card_equiv ((Equiv.mulLeft₀ c h.1).trans (.addLeft a)) fun b => (h.2 b).1
theorem card_unmarkedPoints_eq : #X'.unmarkedPoints = #X.unmarkedPoints := card_equiv ((Equiv.mulLeft₀ c h.1).trans (.addLeft a)) fun b => by simp [h.2 b]
theorem share_eq : X'.share = X.share := by simp only [Line.share, h.card_eq, h.card_unmarkedPoints_eq]
theorem count_eq [Lines 𝓜] (g k) : X'.count g k = X.count g k := by
  unfold Line.count
  simp only [fun m D => Lines.rk_sections_affine X X' m D h.1 fun b => (h.2 b).2]
  rw! [h.card_eq, h.card_unmarkedPoints_eq]; rfl

omit h in
theorem value_eq [Lines 𝓜] (h : Similar X X' a 1) (m) : X'.value m 0 = X.value m a := by
  unfold Line.value; rw [h.card_eq, Lines.step_translate X X' (a := a) m fun b => by rw [(h.2 b).2, one_mul]]

end Similar

namespace Test
variable (T : Test 𝓜) {x : Idele K} {z : Adele K}

theorem mem_unmarkedPoints_line {a} : a ∈ (T.line x z).unmarkedPoints ↔ a ∈ Ideles.box x z ∧ 2⁻¹ < ‖arch (site x z a)‖ := by
  rw [Line.mem_unmarkedPoints]; exact and_congr_right fun (h : a ∈ Ideles.box x z) => by simp [h, T.eq_top]

theorem zero_mem (m : z ∈ cube K 1) (r : 2⁻¹ < ‖arch z‖) (x) : 0 ∈ (T.line x z).unmarkedPoints := T.mem_unmarkedPoints_line.2 (by simp [m, r])

theorem similar_diag (x z) (b : Kˣ) : Similar (T.line x z) (T.line (x * Ideles.diag b) z) 0 b :=
  ⟨b.ne_zero, fun a => by simp only [line_pts, line_mark, zero_add, mem_box_diag, site_mul_diag, and_self]⟩

variable [Reductions L]

/-- Construction for continuity used in `Theta.Test.dist_val_le`, `Theta.Test.dist_val_diag`. -/
def val (m : ℕ) (x : Idele K) (z : Adele K) : L.Sub Unit := if 2⁻¹ < ‖arch z‖ then stack m ((T.line x z).value m 0) else ⊥

variable [Lines 𝓜]

theorem dist_val_diag (h : z ∈ cube K 1) (m x) (b : Kˣ) : dist (T.val m (x * Ideles.diag b) z) (T.val m x z) ≤ 2 / m := by
  unfold val; split_ifs with r
  · have (x) (b : Kˣ) := sum_exc_le_of_le_shift (X := (T.line (x * Ideles.diag b) z).value m 0) (Y := (T.line x z).value m 0) (m := m) (c := 1)
      (fun i j l => Lines.step_mono _ m _ (by gcongr)) fun i _ => by
        have s := T.similar_diag x z b
        rw [Line.value, Line.value, s.card_eq, add_one_mul]
        exact Lines.step_dilate _ _ m _ s.1 (fun a => by rw [(s.2 a).2, zero_add]) (T.zero_mem h r x)
    simpa using dist_stack_le (this x b) (by simpa using this (x * Ideles.diag b) b⁻¹)
  · rw [dist_self]; positivity

theorem dist_val_le {x'} (D : Differ (T.line x' z) (T.line x z) E) (h : z ∈ cube K 1) (p : 0 ≤ δ) (e : #E ≤ δ * #(Ideles.box x z))
    (e' : #E ≤ δ * #(Ideles.box x' z)) (m) : dist (T.val m x' z) (T.val m x z) ≤ 4 * δ + 4 / m := by
  unfold val; split_ifs with r
  · have a := T.zero_mem h r
    have b x := ((Line.mem_unmarkedPoints _).1 (a x)).2
    rw [← T.line_pts] at e e'
    grw [dist_stack_le (D.sum_excess_value_le (a _) (b _) p e' e m) (D.symm.sum_excess_value_le (a _) (b _) p e e' m)]
    linear_combination 4 * mul_le_of_le_one_right p (div_self_le_one (m : ℝ))
  · rw [dist_self]; positivity

omit [Reductions L] [Lines 𝓜] in
theorem differ (x x' z) : Differ (T.line x' z) (T.line x z) (exceptions T.y x z x' z) := fun a h => by
  rw [mem_exceptions, not_and, not_not] at h
  simp only [line_pts, line_mark]
  by_cases k : a ∈ Ideles.box x z ∨ a ∈ Ideles.box x' z
  exacts [by simp [h k], by simp [not_or.1 k]]

theorem exists_near (p : 0 < ε) : ∃ V ∈ 𝓝 (1 : Ideles.Class K), ↑(U K T.N) ⊆ V ∧ ∀ᶠ x in fine K, ∀ x' : Idele K, ↑(x' / x) ∈ V → ∀ z ∈ cube K 1,
    (∀ m : ℕ, dist (T.val m x' z) (T.val m x z) ≤ ε + 6 / m) ∧ ∀ g k, (T.line x' z).count g k ≤ (T.line x z).count g k + ε := by
  obtain ⟨C, c, H⟩ := T.isTest.card_exceptions
  obtain ⟨δ, ⟨d1, d2, d3⟩, d⟩ : ∃ δ : ℝ, (δ < 1 ∧ C * δ < 2⁻¹ ∧ C * δ < ε / 8) ∧ 0 < δ := by
    have t := (continuous_const_mul C).tendsto' 0 0 (mul_zero C)
    exact ((((eventually_lt_nhds one_pos).and ((t.eventually_lt_const (by positivity)).and
      (t.eventually_lt_const (by positivity)))).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have n : ∀ᶠ u : Idele K in 𝓝 1, u.1 - 1 ∈ small K T.N δ :=
    (Units.continuous_val.sub continuous_const).tendsto' 1 0 (sub_self _) (small_mem_nhds T.isTest.ne_zero d)
  have l {u} (h : u ∈ level K T.N) := small_mono dvd_rfl d.le (sub_one_of_level h)
  refine ⟨_, QuotientGroup.isOpenMap_coe.image_mem_nhds (n.and (continuous_inv.tendsto' 1 1 inv_one n)),
    fun _ ⟨u, h, e⟩ => ⟨u, ⟨l h, l (inv_mem h)⟩, e⟩, (H δ d d1.le).mono fun x H x' ⟨u, k, e⟩ z m => ?_⟩
  obtain ⟨b, e⟩ := QuotientGroup.eq.1 e
  obtain rfl : x' = u * x * Ideles.diag b := by rw [e, mul_right_comm]; simp
  specialize H z m z m u (by simpa using l (one_mem _)) k.1 k.2
  have D := T.differ x (u * x) z
  generalize exceptions T.y x z (u * x) z = E at *
  have c : (#(Ideles.box x z) : ℝ) ≤ #(Ideles.box (u * x) z) + #E := by rw [← T.line_pts, ← T.line_pts]; exact_mod_cast D.symm.card_le
  have n0 := (#(Ideles.box x z)).cast_nonneg (α := ℝ)
  have c : (#(Ideles.box x z) : ℝ) ≤ 2 * #(Ideles.box (u * x) z) := by nlinarith
  have e : #E ≤ ε / 4 * #(Ideles.box x z) := by nlinarith
  have e' : #E ≤ ε / 4 * #(Ideles.box (u * x) z) := by nlinarith
  have q : 0 ≤ ε / 4 := by positivity
  refine ⟨fun n => ?_, fun g k => ?_⟩
  · have := T.dist_val_le D m q e e' n
    linear_combination dist_triangle (T.val n (u * x * Ideles.diag b) z) (T.val n (u * x) z) (T.val n x z) + T.dist_val_diag m n (u * x) b + this
  · rw [(T.similar_diag ..).count_eq]
    linarith [D.count_le ⟨0, by simpa⟩ ⟨0, by simpa⟩ q (by rwa [line_pts]) g k]

end Test
end GaussianFoundations.Theta

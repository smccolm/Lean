-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Basic
import GaussianModel.Foundations.Limit.IncompleteModels
import GaussianModel.Foundations.Ultralimits.Diagonal
import GaussianModel.Foundations.Slopes.Height

noncomputable section
namespace GaussianFoundations
open Filter Topology Lin.Sub
variable {I ι κ : Type} [Finite ι] [Finite κ] {𝒰 : Ultrafilter I} {L : I → Lin} {c : I → ℝ} {L' : Lin}
  {X X' : ∀ n, (L n).Sub ι} {Y Y' : L'.Sub ι} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] [Ranked L'] [Degrees L']

/-- `∀ Z, Bdl Z → ht X ≤ ht Z + a * dist Z X + m`, as used in `Limit.Best.stable`, `Limit.To.best_of_stable`. -/
def Limit.Stable (a m : ℝ) (X : L'.Sub ι) : Prop := ∀ Z, Bdl Z → ht X ≤ ht Z + a * dist Z X + m

namespace Limit
variable (Λ : Limit 𝒰 L c L')

/-- Conditions for optimal representatives with fields `unbounded`. See `Limit.Full.toDiagonal`. -/
class Diagonal (Λ : Limit 𝒰 L c L') : Prop where
  unbounded : Unbounded (𝒰 : Filter I)

/-- Structure for optimal representatives with fields `exists_lim`. See `Limit.Full.toDiagonal`. -/
class Full : Prop extends Λ.Diagonal where
  exists_lim {ι : Type} [Finite ι] {X : ∀ n, (L n).Sub ι} : Tame 𝒰 c X → ∃ Y, Λ.To X Y

instance {𝒰 L c L'} [∀ n, World (L n)] [World L'] (Λ : ModelUltralimit 𝒰 L c L') : Λ.Full where
  unbounded := .of_le_atTop Λ.le_atTop
  exists_lim := Λ.exists_lim

theorem diagonal [h𝒰 : Λ.Diagonal] {T : I → Type*} {q : ∀ n, T n → Prop} {p : ℝ → ∀ n, T n → Prop} (x₀ : ∀ n, ∃ x, q n x)
    (h : ∀ ε > 0, ∀ᶠ n in 𝒰, ∃ x, q n x ∧ p ε n x) :
    ∃ (x : ∀ n, T n) (e : I → ℝ), (∀ n, q n (x n)) ∧ Tendsto e 𝒰 (𝓝 0) ∧ ∀ᶠ n in 𝒰, p (e n) n (x n) := by
  have := h𝒰.unbounded
  obtain ⟨e, -, t, h⟩ := exists_slow_pos h
  have key n : ∃ x, q n x ∧ ((∃ x, q n x ∧ p (e n) n x) → p (e n) n x) := by have := x₀ n; grind
  choose x hq hp using key
  exact ⟨x, e, hq, t, h.mono hp⟩

theorem closed_cls [Λ.Diagonal] (P : ∀ n, Class (L n)) : (Λ.cls P).Closed := fun ι _ => isClosed_of_closure_subset fun Y h => by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, hZ, he, d⟩ := Λ.diagonal (p := fun ε n Z => dist Z (X n) ≤ ε) (q := fun n Z => P n Z) (fun n => ⟨_, (P n).top⟩) fun ε p => by
    obtain ⟨Y', ⟨X', t', m⟩, d⟩ := Metric.mem_closure_iff.1 h ε p
    exact ((t'.tendsto_dist t).eventually_le_const (by rwa [dist_comm])).mono fun n d => ⟨_, m n, d⟩
  exact ⟨Z, t.congr_dist (squeeze_zero' (by simp) d he), hZ⟩

theorem exists_small [Λ.Diagonal] (Y : L'.Sub ι) {s : I → ℝ} (hs : Tendsto s 𝒰 atTop) :
    ∃ X, Λ.To X Y ∧ (∀ n, Bdl (X n)) ∧ Tendsto (fun n => ht (X n) / c n / s n) 𝒰 (𝓝 0) := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, b, he, d⟩ := Λ.diagonal (p := fun ε n Z => dist Z (X n) ≤ ε ∧ ‖ht Z / c n / s n‖ ≤ ε) (q := fun _ Z => Bdl Z)
    (fun n => ⟨_, Bdl.top⟩) fun ε p => by
      obtain ⟨C, h⟩ := t.tame ε p
      filter_upwards [h, hs.eventually_gt_atTop 0, (hs.const_div_atTop C).eventually_le_const p] with n ⟨Z, b, d, h⟩ s e
      have := Λ.pos n; have := ht_nonneg b
      exact ⟨Z, b, d, by rw [Real.norm_of_nonneg (by positivity)]; exact le_trans (by gcongr) e⟩
  exact ⟨Z, t.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) he), b, squeeze_zero_norm' (d.mono fun _ => And.right) he⟩

variable {Λ} {C : ℝ}

theorem To.eventually_lt (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (l : C < ht Y) : ∀ᶠ n in 𝒰, C < ht (X n) / c n := by
  by_contra e
  exact (h.ht_le ((Ultrafilter.eventually_not.2 e).mono fun n e => ⟨b n, not_lt.1 e⟩)).2.not_gt l

theorem To.best {a : I → ℝ} (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (t : Tendsto a 𝒰 (𝓝 C)) (l : C ≤ ht Y)
    (e : ∀ᶠ n in 𝒰, ht (X n) / c n ≤ a n) : Λ.Best X Y :=
  ⟨h, b, tendsto_order.2 ⟨fun _ => h.eventually_lt b, fun _ k => (t.eventually_lt_const (l.trans_lt k)).mp (e.mono fun _ => lt_of_le_of_lt)⟩⟩

variable (Λ) in
theorem exists_best [Λ.Diagonal] (h : Bdl Y) : ∃ X, Λ.Best X Y := by
  obtain ⟨X, t⟩ := Λ.exists_to Y
  obtain ⟨Z, e, b, he, d⟩ := Λ.diagonal (fun n => ⟨_, Bdl.top⟩) ((Λ.ht_le_iff t).1 ⟨h, le_rfl⟩)
  exact ⟨Z, (t.congr_dist (squeeze_zero' (by simp) (d.mono fun _ => And.left) he)).best b (he.const_add _) (by simp) (d.mono fun _ => And.right)⟩

theorem To.neutral (h : Λ.To X Y) (b : ∀ n, Neutral (X n)) : Neutral Y :=
  neutral_iff_le.2 (h.ht_le (.of_forall fun n => ⟨(b n).1, by simp [(b n).2]⟩))

theorem To.best_of_neutral (h : Λ.To X Y) (b : ∀ n, Neutral (X n)) : Λ.Best X Y :=
  ⟨h, fun n => (b n).1, by simp [(b _).2, (h.neutral b).2]⟩

variable (Λ) in theorem best_top : Λ.Best (ι := ι) (fun _ => ⊤) ⊤ := To.best_of_neutral Λ.to_top (by simp)
variable (Λ) in theorem best_bot : Λ.Best (ι := ι) (fun _ => ⊥) ⊥ := Λ.to_bot.best_of_neutral (by simp)

private theorem best_aux {Z Z'} (h : Λ.Best X Y) (h' : Λ.Best X' Y') (t : Λ.To Z Y) (t' : Λ.To Z' Y') (b : ∀ n, Bdl (Z n))
    (b' : ∀ n, Bdl (Z' n)) (e : ∀ n, ht (Z n) + ht (Z' n) ≤ ht (X n) + ht (X' n)) : Λ.Best Z Y := by
  refine ⟨t, b, tendsto_order.2 ⟨fun _ => t.eventually_lt b, fun C l => ?_⟩⟩
  filter_upwards [(h.tendsto_ht.add h'.tendsto_ht).eventually_lt_const (u := (ht Y + C) / 2 + ht Y') (by linarith),
    t'.eventually_lt b' (C := ht Y' - (C - ht Y) / 2) (by linarith)] with n _ _
  have := div_le_div_of_nonneg_right (e n) (Λ.pos n).le
  rw [add_div, add_div] at this; linarith

theorem Best.sup (h : Λ.Best X Y) (h' : Λ.Best X' Y') (l : Y' ≤ Y) : Λ.Best (fun n => X n ⊔ X' n) Y :=
  best_aux h h' (by simpa [l] using h.lim.sup h'.lim) (by simpa [l] using h.lim.inf h'.lim) (fun n => Bdl.sup (h.bdl n) (h'.bdl n))
    (fun n => Bdl.inf (h.bdl n) (h'.bdl n)) fun n => ht_sup_add_inf (h.bdl n) (h'.bdl n)

theorem Best.inf (h : Λ.Best X Y) (h' : Λ.Best X' Y') (l : Y ≤ Y') : Λ.Best (fun n => X n ⊓ X' n) Y :=
  best_aux h h' (by simpa [l] using h.lim.inf h'.lim) (by simpa [l] using h.lim.sup h'.lim) (fun n => Bdl.inf (h.bdl n) (h'.bdl n))
    (fun n => Bdl.sup (h.bdl n) (h'.bdl n)) fun n => (add_comm ..).trans_le (ht_sup_add_inf (h.bdl n) (h'.bdl n))

theorem Best.chain {α : Type*} [Preorder α] [LocallyFiniteOrderBot α] {X : α → ∀ n, (L n).Sub ι} {Y} (h : ∀ a, Λ.Best (X a) (Y a))
    (m : Monotone Y) (a) : Λ.Best (fun n => (Finset.Iic a).sup (X · n)) (Y a) := by
  have (s : Finset α) (l : ∀ b ∈ s, b ≤ a) : Λ.Best (fun n => X a n ⊔ s.sup (X · n)) (Y a) := by
    induction s using Finset.cons_induction with
    | empty => simpa using h a
    | cons b s _ ih => convert (ih fun b m => l b (by simp [m])).sup (h b) (m (l b (by simp))) using 2; rw [Finset.sup_cons]; order
  convert this (.Iic a) (by simp) using 2 with n
  exact (sup_eq_right.2 (Finset.le_sup (f := (X · n)) (by simp))).symm

theorem Best.stable (h : Λ.Best X Y) {ε : ℝ} (p : 0 < ε) : ∀ᶠ a in atTop, ∀ᶠ n in 𝒰, Stable (c n * a) (c n * ε) (X n) := by
  have := (Λ.ht_le_iff h.lim (C := ht Y - ε / 2)).not.1 fun h => by linarith [h.2]
  push Not at this
  obtain ⟨δ, d, e⟩ := this
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (ht Y / δ)] with a a0 a1
  filter_upwards [e, h.tendsto_ht.eventually_le_const (lt_add_of_pos_right _ (half_pos p))] with n e t Z b
  have q := Λ.pos n
  suffices ht (X n) / c n ≤ ht Z / c n + a * dist Z (X n) + ε by field_simp at this; linarith
  obtain l | l := le_total (dist Z (X n)) δ
  · linarith [e Z b l, mul_nonneg a0 (dist_nonneg (x := Z) (y := X n))]
  · linarith [(div_le_iff₀ d).1 a1, mul_le_mul_of_nonneg_left l a0, div_nonneg (ht_nonneg b) q.le]

theorem To.best_of_stable (h : Λ.To X Y) (b : ∀ n, Bdl (X n)) (s : ∀ ε > 0, ∃ a ≥ 0, ∀ᶠ n in 𝒰, Stable (c n * a) (c n * ε) (X n)) :
    Λ.Best X Y := by
  have key {n a ε δ Z} (s : Stable (c n * a) (c n * ε) (X n)) (p : 0 ≤ a) (b : Bdl Z) (d : dist Z (X n) ≤ δ) :
      ht (X n) / c n ≤ ht Z / c n + a * δ + ε := by
    have := Λ.pos n
    field_simp; exact (s Z b).trans (by gcongr)
  have bY : Bdl Y := by
    obtain ⟨a, p, s⟩ := s 1 one_pos
    exact (h.ht_le (C := a * Nat.card ι + 1) (s.mono fun n s => ⟨b n, by
      simpa using key s p Bdl.bot (δ := Nat.card ι) (by simpa [dist_of_le] using rk_le_card _)⟩)).1
  refine ⟨h, b, tendsto_order.2 ⟨fun _ => h.eventually_lt b, fun C l => ?_⟩⟩
  obtain ⟨ε, e, l⟩ := exists_pos_mul_lt (sub_pos.2 l) 2
  obtain ⟨a, p, s⟩ := s ε e
  obtain ⟨δ, d, _⟩ := exists_pos_mul_lt e (a + 1)
  filter_upwards [s, (Λ.ht_le_iff h).1 ⟨bY, le_rfl⟩ δ d] with n s ⟨Z, b, d, _⟩
  linarith [key s p b d]

end Limit
end GaussianFoundations

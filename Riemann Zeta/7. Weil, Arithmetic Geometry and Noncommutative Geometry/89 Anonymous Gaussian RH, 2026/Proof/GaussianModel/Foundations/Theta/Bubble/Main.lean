-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.Bubble.Comparison

noncomputable section
namespace GaussianFoundations.Theta
open Finset
open Ideles (Place pnorm IsRadius)
open scoped BigOperators
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] {𝓜 : LargeMatrices K L}

namespace Bubble
variable {X : Line 𝓜} {p : Place K} {θ : ℤ} {ρ : Kˣ} {g k m α l : ℕ} {r s h h' C : ℝ}

/-- Construction for bubble used in `Theta.Bubble.mean_le`, `Theta.Bubble.drop_eq`. -/
def mean (X : Line 𝓜) (g k : ℕ) (f : ℕ → ℕ → ℝ) : ℝ :=
  (∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), f α (l * k)) / ((g * k) ^ 2 * (g + 1)) / #X.pts

theorem mean_le {f} (c : 0 ≤ C) (h : ∀ α < g * k, ∀ l ≤ g * k, f α l ≤ C * ↑(g * k) * #X.pts) : mean X g k f ≤ C := by
  rw [mean, div_div]
  refine div_le_of_le_mul₀ (by positivity) c ((sum_le_sum fun α a => sum_le_sum fun l b =>
    h α (mem_range.1 a) _ (Nat.mul_le_mul_right k (mem_range_succ_iff.1 b))).trans ?_)
  simp; linarith

theorem drop_eq : X.drop g k p θ = mean X g k (loss X p θ (g * k)) := by
  let f (X : Line 𝓜) : ℝ := (∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), rk (X.sections (g * k) (α * #X.pts - l * k * #X.unmarkedPoints))) /
    ((g * k) ^ 2 * (g + 1))
  have c (X : Line 𝓜) : X.count g k = f X / #X.pts := by
    simp only [Line.count, f, expect_eq_sum_div_card, ← sum_div, card_range, div_div]; congr 1; push_cast; ring
  simp only [Line.drop, c, expect_eq_sum_div_card, sum_bubble X p θ f]
  simp only [mean, loss, f, ← sum_div, ← sub_div, sum_sub_distrib, sum_comm (s := univ)]

variable [Lines 𝓜] [Reductions L] (R : IsRadius X.pts ρ r) (hC : 2 * Module.finrank ℚ K + 10 ≤ C)
include R hC

theorem loss_bounds (H : X.Bubbling ρ p θ m s h) (t : α ≤ m) (hl : l ≤ m) : -loss X p θ m α l ≤ C * h * m * #X.pts ∧
    loss X p θ m α l ≤ defect ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l + C * h * m * #X.pts := by
  have := H.h_pos
  have a := abs_defect_sub l R H t hl
  grw [show Module.finrank ℚ K + 4 ≤ C by linarith, abs_le] at a
  constructor <;> linarith [defect_nonneg ((h * m * s * Real.log (pnorm p)) • 𝓜.div p) X ρ m α l]

theorem drop_nonneg (H : X.Bubbling ρ p θ (g * k) s h) : 0 ≤ X.drop g k p θ + C * h := by
  have := mean_le (mul_nonneg (by linarith) H.h_pos.le) fun α t l hl => (loss_bounds R hC H t.le hl).1
  simp only [drop_eq, mean, sum_neg_distrib, neg_div] at this ⊢; linarith

theorem sum_drop {θ : Place K → ℤ} {s : Place K → ℝ} {S : Finset _} (r0 : 0 ≤ r) (H : ∀ p ∈ S, X.Bubbling ρ p (θ p) (g * k) (s p) h) :
    ∑ p ∈ S, h * s p * Real.log (pnorm p) * (X.drop g k p (θ p) - C * h) ≤ C * r := by
  have c : 0 ≤ C := by linarith
  have w p (m : p ∈ S) : 0 ≤ h * s p * Real.log (pnorm p) := by have := (H p m).h_pos; have := (H p m).s_pos; positivity
  have e : ∑ p ∈ S, h * s p * Real.log (pnorm p) * X.drop g k p (θ p) =
      mean X g k fun α l => ∑ p ∈ S, h * s p * Real.log (pnorm p) * loss X p (θ p) (g * k) α l := by
    simp only [drop_eq, mean, ← mul_div_assoc, ← sum_div, mul_sum, sum_comm (s := S)]
  simp only [mul_sub, sum_sub_distrib, sub_le_iff_le_add, e]
  refine mean_le (add_nonneg (mul_nonneg c r0) (sum_nonneg fun p m => mul_nonneg (w p m) (mul_nonneg c (H p m).h_pos.le))) fun α t l hl => ?_
  generalize g * k = m at H t hl ⊢
  refine (sum_le_sum fun p m => mul_le_mul_of_nonneg_left (loss_bounds R hC (H p m) t.le hl).2 (w p m)).trans ?_
  simp only [mul_add, add_mul, sum_add_distrib, sum_mul, ← mul_assoc, add_le_add_iff_right]
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 t.pos)
  have := sum_defect (l := l) R r0 t.le S _ fun p m => depth_pos (H p m)
  grw [show Module.finrank ℚ K ≤ C by linarith] at this
  rw [mul_sum]
  exact (sum_congr rfl fun _ _ => by ring).trans_le (this.trans_eq (by ring))

theorem congruent (H : X.Bubbling ρ p θ (g * k) s h) (le : h ≤ h') (sh : ∀ a ∈ X.pts, |(X.bubble p θ a).share - X.share| ≤ (g : ℝ)⁻¹) :
    ∑ a ∈ X.unmarkedPoints, 𝔼 i ∈ range (g * k), distAt ((h' * (g * k) * s * Real.log (pnorm p)) • 𝓜.div (some p))
      (X.value (g * k) a i) ((X.bubble p θ a).value (g * k) a i) ≤ C * #X.pts * ((g : ℝ)⁻¹ + h' + g * (X.drop g k p θ + C * h)) := by
  obtain e | ne := X.pts.eq_empty_or_nonempty
  · simp [Line.unmarkedPoints, e]
  obtain ⟨g0, k0⟩ : 0 < g ∧ 0 < k := by have := (depth_pos H).ne'; simp at this; omega
  have H' := bubbling_mono H le
  have := H.h_pos; have := H'.h_pos; have := drop_nonneg R hC H
  simp only [← Nat.cast_mul, distAt_eq (Reduction.posDiv_prime _ _ (depth_pos H')), expect_eq_sum_div_card, ← sum_div, card_range]
  set V := (h' * ↑(g * k) * s * Real.log (pnorm p)) • 𝓜.div p
  have S := sum_le_sum (s := range g) fun l hl => sum_dist_value X p θ V ρ (m := g * k) (l := l * k) (by nlinarith [mem_range.1 hl]) k0 ne fun B => by
    obtain ⟨a, m, e⟩ := exists_centre B
    grw [← e, sh a m, mem_range_le hl]; push_cast; field_simp; rfl
  have T α (t : α ∈ range (g * k)) : ∑ l ∈ range g, (far X p θ V ρ (g * k) α (l * k) - far X p θ V ρ (g * k) α (l * k + k) +
      (defects X p θ V ρ (g * k) α (l * k) + defects X p θ V ρ (g * k) α (l * k + k))) ≤
      4 * h' * ↑(g * k) * #X.pts + 2 * ∑ l ∈ range (g + 1), (loss X p θ (g * k) α (l * k) + C * h * ↑(g * k) * #X.pts) := by
    replace t := mem_range_le t
    have b : ∑ l ∈ range (g + 1), defects X p θ V ρ (g * k) α (l * k) ≤
        ∑ l ∈ range (g + 1), (loss X p θ (g * k) α (l * k) + C * h * ↑(g * k) * #X.pts) :=
      sum_le_sum fun l hl => (defects_le _ R H t (Nat.mul_le_mul_right k (mem_range_succ_iff.1 hl)) le).trans (by gcongr; linarith)
    simp only [← add_one_mul]
    rw [sum_add_distrib, sum_range_sub' fun l => far X p θ V ρ (g * k) α (l * k), sum_add_distrib]
    refine add_le_add ((sub_le_self _ dist_nonneg).trans (far_le _ R H' t)) ?_
    linarith [(sum_range_succ ..).ge.trans b, (sum_range_succ' ..).ge.trans b, defects_nonneg X p θ V ρ (g * k) α (0 * k),
      defects_nonneg X p θ V ρ (g * k) α (g * k)]
  grw [sum_add_distrib, sum_comm (s := range g), sum_le_sum T] at S
  have e : ∑ α ∈ range (g * k), ∑ l ∈ range (g + 1), loss X p θ (g * k) α (l * k) = (g * k) ^ 2 * (g + 1) * #X.pts * X.drop g k p θ := by
    rw [drop_eq, mean]; field_simp
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, e] at S
  have g1 : (1 : ℝ) ≤ g := mod_cast g0
  calc _ ≤ #X.pts * (10 * (g : ℝ)⁻¹ + 4 * h' + 2 * (g + 1) * (X.drop g k p θ + C * h)) := by
        rw [sum_comm]; refine le_of_mul_le_mul_left ?_ (show (0 : ℝ) < (g * k) ^ 2 by positivity)
        convert S using 1 <;> push_cast <;> field_simp; ring
    _ ≤ #X.pts * (C * (g : ℝ)⁻¹ + C * h' + C * g * (X.drop g k p θ + C * h)) := by
      have : 10 ≤ C := by linarith
      gcongr _ * (?_ * _ + ?_ * _ + ?_ * _) <;> nlinarith only [this, g1]
    _ = _ := by ring

end Bubble

variable (𝓜) in
open Bubble in
theorem exists_bubbles [Lines 𝓜] [Reductions L] : ∃ C, Bubbles 𝓜 C := by
  refine ⟨2 * Module.finrank ℚ K + 10, by linarith, fun X _ _ m R p => ?_, fun X ρ r p θ s h m α R H t => ?_,
    fun _ _ _ _ _ _ _ _ _ R => drop_nonneg R le_rfl, fun _ _ _ _ _ _ _ _ _ R => sum_drop R le_rfl, fun _ _ _ _ _ _ _ _ _ _ R => congruent R le_rfl⟩
  · obtain ⟨B, b, d, h⟩ := exists_low X m R p
    exact ⟨B, b, fun a r => (d a r).trans (by linarith), h.trans (by gcongr; linarith)⟩
  · have := (loss_bounds R le_rfl H t m.zero_le).1
    simp only [loss, show ∀ (X : Line 𝓜) a b, rk (X.sections m (a - 0 * b)) = rk (X.sections m a) from fun _ _ _ => by rw [zero_mul]; rfl] at this
    rw [sum_add_distrib, sum_bubble X p θ fun B => rk (B.sections m (α * #B.pts)), sum_const, nsmul_eq_mul]; linarith

end GaussianFoundations.Theta

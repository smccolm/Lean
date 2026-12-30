-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Sites.Binomial

noncomputable section
namespace GaussianFoundations.Heights
open Finset Filter Topology MeasureTheory

/-- Construction for binomial used in `Heights.binMean_sq`, `Heights.binMean_mono`. -/
def binMean (p : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m + 1, f => (1 - p) * binMean p m f + p * binMean p m fun j => f (j + 1)

variable {p r : ℝ} {f g : ℕ → ℝ}

@[simp] theorem binMean_const (p m c) : binMean p m (fun _ => c) = c := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [binMean, ih]; ring

theorem binMean_mono (h0 : 0 ≤ p) (h1 : p ≤ 1) (m) (h : ∀ j, f j ≤ g j) : binMean p m f ≤ binMean p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih h) (by linarith)) (mul_le_mul_of_nonneg_left (ih fun j => h _) h0)

theorem binMean_nonneg (h0 : 0 ≤ p) (h1 : p ≤ 1) (m) (h : ∀ j, 0 ≤ f j) : 0 ≤ binMean p m f := by
  simpa using binMean_mono h0 h1 m h

theorem binMean_sq (p a b c : ℝ) (m) :
    binMean p m (fun j => a + b * (j + c) ^ 2) = a + b * ((m * p + c) ^ 2 + m * (p * (1 - p))) := by
  induction m generalizing c with
  | zero => simp [binMean]
  | succ m ih => simp only [binMean, Nat.cast_succ, add_assoc, ih]; ring

theorem binMean_le_sqrt (h0 : 0 ≤ p) (h1 : p ≤ 1) {m : ℕ} {a : ℝ} (h : ∀ j, f j ≤ a + |j - m * p|) : binMean p m f ≤ a + √m := by
  obtain rfl | hm := m.eq_zero_or_pos
  · simpa [binMean] using h 0
  have s : 0 < √m := by positivity
  have e := Real.mul_self_sqrt m.cast_nonneg
  refine (binMean_mono (g := fun j => (a + √m / 2) + (2 * √m)⁻¹ * (j + -(m * p)) ^ 2) h0 h1 m fun j => (h j).trans ?_).trans ?_
  · have : |j - m * p| - √m / 2 ≤ (2 * √m)⁻¹ * (j + -(m * p)) ^ 2 := by
      rw [le_inv_mul_iff₀ (by positivity)]; nlinarith [sq_nonneg (|j - m * p| - √m), sq_abs (j - m * p)]
    linarith
  · have : (2 * √m)⁻¹ * ((m * p + -(m * p)) ^ 2 + m * (p * (1 - p))) ≤ √m / 2 := by
      rw [inv_mul_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left (show p * (1 - p) ≤ 1 by nlinarith) m.cast_nonneg]
    rw [binMean_sq]; linarith

/-- Construction for binomial used in `Heights.deficit_nil`, `Heights.deficit_zero`. -/
def deficit (p : ℝ) (m k : ℕ) : ℝ := binMean p m fun j => (k - j : ℕ)

@[simp] theorem deficit_zero (p m) : deficit p m 0 = 0 := by simp [deficit]
@[simp] theorem deficit_nil (p k) : deficit p 0 k = k := rfl

theorem deficit_succ (p m k) : deficit p (m + 1) (k + 1) = (1 - p) * deficit p m (k + 1) + p * deficit p m k := by
  simp [deficit, binMean]

theorem deficit_add_one (p m k) : deficit p m (k + 1) = deficit p m k + (1 - binTail p m (k + 1)) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih => cases k <;> simp only [deficit_succ, binTail_succ, ih, deficit_zero, binTail_zero] <;> ring

theorem binTail_succ_le (h0 : 0 ≤ p) (h1 : p ≤ 1) (m k) : binTail p (m + 1) (k + 1) ≤ binTail p m k := by
  rw [binTail_succ]; nlinarith [binTail_antitone h0 h1 m k.le_succ]

theorem deficit_sub_le (h0 : 0 ≤ p) (l : p ≤ r) (h1 : r ≤ 1) (m k) :
    deficit p m k - deficit r m k ≤ (r - p) * m * (1 - binTail p m (k + 1)) := by
  have h := l.trans h1
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    obtain _ | k := k
    · rw [deficit_zero, deficit_zero, sub_self]
      exact mul_nonneg (mul_nonneg (by linarith) (by positivity)) (sub_nonneg.2 (binTail_le_one h0 h ..))
    have a := mul_le_mul_of_nonneg_left (ih (k + 1)) (sub_nonneg.2 h)
    have b := mul_le_mul_of_nonneg_left (ih k) h0
    have c := mul_le_mul_of_nonneg_left ((binTail_succ_le h0 h m (k + 1)).trans (binTail_mono h0 l h1 ..)) (sub_nonneg.2 l)
    rw [binTail_succ] at c ⊢
    rw [deficit_succ, deficit_succ]
    rw [deficit_add_one r] at a ⊢
    push_cast; linarith

variable {β : Type*} {l : Filter β} {m k : β → ℕ} {t t₁ δ : ℝ} (hm : Tendsto m l atTop)
  (hk : Tendsto (fun n => (k n : ℝ) / m n) l (𝓝 (1 - t)))
include hm hk

theorem eventually_error (hδ : 0 < δ) : ∀ᶠ n in l, |k n - m n * (1 - t)| + √(m n) ≤ m n * δ := by
  have a := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hm))
  filter_upwards [((hk.sub_const (1 - t)).abs.add a).eventually_le_const (by simpa using hδ), hm.eventually_gt_atTop 0] with n h p
  have p : (0 : ℝ) < m n := mod_cast p
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h p.le)
  simp only [Function.comp, mul_add, ← div_eq_mul_inv, Real.div_sqrt, div_sub' p.ne', abs_div, abs_of_pos p, mul_div_cancel₀ _ p.ne']

theorem eventually_binTail (ht : t₁ < t) (hδ : 0 < δ) :
    ∀ᶠ n in l, ∀ p, 0 ≤ p → p ≤ 1 → 1 - t₁ ≤ p → 1 - binTail p (m n) (k n + 1) ≤ δ := by
  have e : 0 < (t - t₁) / 2 := by linarith
  filter_upwards [((tendsto_hoeffding e).comp hm).eventually_le_const hδ, eventually_error hm hk e] with n a b p h0 h1 h
  refine (one_sub_binTail_hoeffding h0 h1 e.le ?_).trans a
  push_cast
  linarith [le_abs_self (k n - m n * (1 - t)), Real.sqrt_nonneg (m n), mul_le_mul_of_nonneg_left h (m n).cast_nonneg]

theorem eventually_deficit (ht : t₁ < t) (hδ : 0 < δ) : ∀ᶠ n in l, ∀ p r, 0 ≤ p → p ≤ r → r ≤ 1 → 1 - t₁ ≤ r →
    deficit p (m n) (k n) - deficit r (m n) (k n) ≤ m n * max (1 - p - t) 0 + m n * δ * (r - p) ∧
      binMean p (m n) (fun j => max (m n * max (1 - p - t) 0 - (k n - j : ℕ)) 0) ≤ m n * δ * (r - p) := by
  have e : 0 < (t - t₁) / 2 := by linarith
  filter_upwards [eventually_binTail (t₁ := (t + t₁) / 2) hm hk (by linarith) hδ, eventually_error hm hk (mul_pos hδ e)]
    with n a b p r h0 h h1 hr
  have hp := h.trans h1
  have big (H : (t - t₁) / 2 ≤ r - p) : |k n - m n * (1 - t)| + √(m n) ≤ m n * δ * (r - p) := b.trans (by rw [mul_assoc]; gcongr)
  have z : 0 ≤ m n * max (1 - p - t) 0 := by positivity
  have d := sub_nonneg.2 h
  constructor
  · obtain H | H := le_total ((t - t₁) / 2) (r - p)
    · have : deficit p (m n) (k n) ≤ m n * max (1 - p - t) 0 + |k n - m n * (1 - t)| + √(m n) := binMean_le_sqrt h0 hp fun j => by
        obtain c | c := le_total j (k n)
        · rw [Nat.cast_sub c]
          linarith [le_abs_self (k n - m n * (1 - t)), neg_abs_le (j - m n * p),
            mul_le_mul_of_nonneg_left (le_max_left (1 - p - t) 0) (m n).cast_nonneg]
        · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; positivity
      have : 0 ≤ deficit r (m n) (k n) := binMean_nonneg (h0.trans h) h1 _ fun _ => Nat.cast_nonneg _
      linarith [big H]
    · have := mul_le_mul_of_nonneg_left (a p h0 hp (by linarith)) (show 0 ≤ (r - p) * m n by positivity)
      linarith [deficit_sub_le h0 h h1 (m n) (k n)]
  · obtain H | H := le_total (1 - p - t) 0
    · simp only [max_eq_right H, mul_zero, zero_sub, fun j : ℕ => max_eq_right (neg_nonpos.2 (j.cast_nonneg (α := ℝ))), binMean_const]
      positivity
    · refine (binMean_le_sqrt h0 hp fun j => max_le ?_ (by positivity)).trans (big (by linarith))
      have : (k n : ℝ) ≤ (k n - j : ℕ) + j := mod_cast le_tsub_add
      rw [max_eq_left H]
      linarith [neg_abs_le (k n - m n * (1 - t)), le_abs_self (j - m n * p)]

end GaussianFoundations.Heights

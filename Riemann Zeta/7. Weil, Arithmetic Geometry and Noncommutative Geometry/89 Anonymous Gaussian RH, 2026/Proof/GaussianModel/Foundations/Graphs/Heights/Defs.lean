-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.Heights.WordsCutDivisor
import GaussianModel.Foundations.Graphs.Defs

noncomputable section
namespace GaussianFoundations
open Sheaf Places Filter Topology MeasureTheory Set Heights
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow}

/-- Predicate for heights used in `Curve.Point.Fine.cutsOut`, `Curve.Point.Fine.cutsOut_shift`. -/
def Heights.CutsOut (I : ℕ → L.Sheaf Unit) (t : ℝ) (J : L.Place → ℝ) : Prop :=
  ∀ (m k : ℕ → ℕ) (g : ℕ → ℕ → Equiv.Perm Site), Tendsto m atTop atTop → Tendsto (fun n => (k n : ℝ) / m n) atTop (𝓝 (1 - t)) →
    (∀ n, Separate (fun i => move (g n i) (I (m n))) (m n)) → TendsTo (fun n => words (fun i => move (g n i) (I (m n))) (m n) (k n)) J

theorem Heights.tendsto_level {t : ℝ} (h : t ≤ 1) : Tendsto (fun m : ℕ => (⌈(1 - t) * m⌉₊ : ℝ) / m) atTop (𝓝 (1 - t)) :=
  (tendsto_nat_ceil_mul_div_atTop (sub_nonneg.2 h)).comp tendsto_natCast_atTop_atTop

/-- `z * Z.real (-Real.log m)`, as used in `Heights.exp_low`, `Curve.Point.Fine.cutsOut`. -/
def Heights.low (z : Z) (m : ℕ) : Z := z * Z.real (-Real.log m)

theorem Heights.exp_low (z : Z) {m : ℕ} (h : 0 < m) : Z.exp (low z m) = Z.exp z / m := by
  simp [low, Real.exp_neg, Real.exp_log (Nat.cast_pos.2 h), div_eq_mul_inv]

namespace Curve.Point.Fine
variable {c : Curve L Z} [MovingDivisors c] [Graphs c] {y : c.Point} (F : y.Fine) {t h : ℝ} (ht : c.S.t₁ < t)
include F ht

theorem area_meet (z z' : Z) : area (y.meet z z') t =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹) := by
  filter_upwards [F.ae_unit_pos, ae_tail_zero (y.meet z z')] with v p s
  obtain u | u := (y.unit_nonneg v).eq_or_lt
  · have e a : tail (y.meet z z') v a ≤ t :=
      ((le_total a 0).elim (fun l => (tail_of_nonpos l).le) fun l => antitone_tail _ _ l).trans
        (s.trans_le ((F.share_meet_le (fun m => (p m).ne u) z z').trans ht.le))
    simp [area, Point.graph, ← u, e]
  · have e := Z.exp_pos z
    have := integral_comp_mul_left_Ioi (fun a => max (tail (y.meet z z') v a - t) 0) 0 (mul_pos u e)
    simp only [mul_assoc (y.unit v), F.tail_meet u, mul_zero, smul_eq_mul] at this
    rw [Point.graph, Agreement.bump, this, area]; field_simp

theorem cutsOut (z z' : Z) : CutsOut (fun m => y.meet (low z m) (low z' m)) t (y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹)) := by
  intro m k g hm hk s
  have A {m : ℕ} (p : 0 < m) :
      (fun v => m * area (y.meet (low z m) (low z' m)) t v) =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.bump t (z * σ * z'⁻¹) := by
    have e σ : low z m * σ * (low z' m)⁻¹ = z * σ * z'⁻¹ := by rw [low, low, mul_assoc z, Z.real_comm]; group
    filter_upwards [F.area_meet ht (low z m) (low z' m)] with v h
    simp only [h, Point.graph, e, exp_low z p]; field_simp
  obtain ⟨a, b, d⟩ := words_tend (I := fun n => y.meet (low z (m n)) (low z' (m n))) (g := g) (C := c.S.C₀ * Z.exp z) hm hk c.S.t₁_pos.le ht <|
    (hm.eventually_gt_atTop 0).mono fun n p => ⟨s n, F.corank_meet_le .., by
      rw [← le_div_iff₀' (by positivity), mul_div_assoc, ← exp_low z p]
      refine (height_sup_le ..).trans ?_
      rw [height_neutral (y.neutral _), height_sheaf (c.isBundle_of_expr (c.expr_tr _ c.expr_B)), add_zero]; exact c.ht_B _, A p⟩
  exact ⟨((integrable_area ((F.corank_meet_le ..).trans ht.le)).const_mul _).congr (A one_pos),
    .of_forall fun v => mul_nonneg (y.unit_nonneg v) (mul_nonneg (Z.exp_pos z).le (c.S.bump_nonneg ..)), a, b, d⟩

theorem cutsOut_shift (p : 0 < h) (z : Z) :
    CutsOut (fun m => y.meet (low (Z.real h.log) m) (low (z * Z.real h.log) m)) t (y.graph (h • Z.shift z (c.S.bump t))) := by
  convert F.cutsOut ht (Z.real h.log) (z * Z.real h.log) using 2
  ext σ; simp [Flow.shift, Real.exp_log p, Z.real_comm _ σ, mul_assoc]

theorem cutsOut_pullback (p : 0 < h) (z : Z) :
    CutsOut (fun m => y.meet (low (z * Z.real h.log) m) (low (Z.real h.log) m)) t (y.graph (h • Z.pullback z (c.S.bump t))) := by
  convert F.cutsOut ht (z * Z.real h.log) (Z.real h.log) using 2
  ext σ; simp [Flow.pullback, Real.exp_log p, Z.real_comm _ σ, mul_assoc, mul_left_comm]

end Curve.Point.Fine
end GaussianFoundations

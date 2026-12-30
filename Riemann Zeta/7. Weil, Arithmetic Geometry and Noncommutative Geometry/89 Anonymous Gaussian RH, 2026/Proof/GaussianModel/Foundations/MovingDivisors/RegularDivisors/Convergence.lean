-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.MovingDivisors.Defs
import GaussianModel.Foundations.Places.Basic

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {I I' : ℕ → L.Sheaf Unit} {J J' : L.Place → ℝ}

theorem Places.ofReal_lenTo (F : L.Sheaf ι) (v) {a : ℝ} (h : 0 ≤ a) : .ofReal (lenTo F v a) = ∫⁻ e, .ofReal a - e ∂law F v := by
  have l : 0 ≤ Nat.card ι * a - lenTo F v a := by nlinarith [lenTo_le F v h, tail_nonneg F v a]
  have e := lintegral_sub (μ := law F v) (f := fun _ => .ofReal a) (g := fun e => min e (.ofReal a)) (by fun_prop)
    (by simp [lintegral_min_law F v h]) (.of_forall fun _ => min_le_right ..)
  rw [lintegral_min_law F v h, lintegral_const, law_univ, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul h, ← ENNReal.ofReal_sub _ l] at e
  simpa [min_comm _ (ENNReal.ofReal a), tsub_min, mul_comm] using e.symm

namespace Sheaf

/-- `height F - rk (sat F) * (∫ v, J v) + lenMod J F`, as used in `Sheaf.waste_nonneg`, `Sheaf.TendsTo.waste`. -/
def waste (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := height F - rk (sat F) * (∫ v, J v) + lenMod J F

theorem hid_le_waste_of_integrable (h : Integrable J) (F : L.Sheaf ι) : hid F ≤ waste J F := by
  unfold waste; linarith [add_le_height h F]

theorem waste_nonneg (h : Integrable J) (F : L.Sheaf ι) : 0 ≤ waste J F := (hiddenDegree_nonneg F).trans (hid_le_waste_of_integrable h F)

/-- `∫ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v`, as used in `Sheaf.deviation_eq`, `Sheaf.deviation_nonneg`. -/
def deviation (J : L.Place → ℝ) (F : L.Sheaf ι) : ℝ := ∫ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v

theorem deviation_nonneg (J) (F : L.Sheaf ι) : 0 ≤ deviation J F := by unfold deviation; positivity

theorem deviation_eq (h : Integrable J) (p : 0 ≤ᵐ[volume] J) (F : L.Sheaf ι) : deviation J F = waste J F - hid F + lenMod J F := by
  have e : ∀ᵐ v, ∫ e in {∞}ᶜ, |e.toReal - J v| ∂law F v = locLen F v - rk (sat F) * J v + 2 * lenTo F v (J v) := by
    filter_upwards [p, ae_law_finite F] with v (p : 0 ≤ J v) ⟨m, l⟩
    have f : ∀ᵐ e ∂(law F v).restrict {∞}ᶜ, e ≠ ∞ := ae_restrict_mem (measurableSet_singleton _).compl
    have i : IntegrableOn ENNReal.toReal {∞}ᶜ (law F v) := integrable_toReal_of_lintegral_ne_top aemeasurable_id (by simp [l])
    have j : IntegrableOn (fun e => max (J v - e.toReal) 0) {∞}ᶜ (law F v) := ((integrable_const _).sub i).pos_part
    have a (x : ℝ) : |x - J v| = x - J v + 2 * max (J v - x) 0 := by grind
    simp only [a]
    rw [integral_add (by exact i.sub (integrable_const _)) (j.const_mul 2), integral_sub i (integrable_const _), integral_const_mul]
    congr 2
    · rw [integral_toReal (by fun_prop) (f.mono fun _ h => h.lt_top), l]; simp
    · simp [Measure.real, m]
    rw [integral_eq_lintegral_of_nonneg_ae (by exact .of_forall fun _ => le_max_right ..) j.1, ← ENNReal.toReal_ofReal (lenTo_nonneg ..),
      ofReal_lenTo F v p, ← setLIntegral_eq_of_support_subset (s := {∞}ᶜ) (f := fun e => .ofReal (J v) - e) (by simp)]
    exact congrArg _ (lintegral_congr_ae (f.mono fun e h => by simp [ENNReal.ofReal_sub, h]))
  rw [deviation, integral_congr_ae e, integral_add (by exact (integrable_locLen F).sub (h.const_mul _)) ((integrable_lenTo F h).const_mul 2),
    integral_sub (integrable_locLen F) (h.const_mul _), integral_const_mul, integral_const_mul, waste, hid, lenMod]
  ring

/-- `sheafCorank I + lenMod J I + |height I - ∫ v, J v|`, as used in `Sheaf.err_le`, `Sheaf.err_move`. -/
def err (J : L.Place → ℝ) (I : L.Sheaf Unit) : ℝ := sheafCorank I + lenMod J I + |height I - ∫ v, J v|

@[simp] theorem err_nonneg (J) (I : L.Sheaf Unit) : 0 ≤ err J I := add_nonneg (add_nonneg (by simp) (by simp)) (by simp)
@[simp] theorem err_move (J g) (I : L.Sheaf Unit) : err J (move g I) = err J I := by simp [err]

theorem err_congr (h : J =ᵐ[volume] J') (I : L.Sheaf Unit) : err J I = err J' I := by
  rw [err, err, lenMod_congr h, integral_congr_ae h]

theorem err_le (h : Integrable J) (h' : Integrable J') (I : L.Sheaf Unit) : err J I ≤ err J' I + 2 * ∫ v, |J v - J' v| := by
  have a := (abs_lenMod_sub_le h h' I).trans (mul_le_of_le_one_left (by positivity) (rk_le_one _))
  have b := abs_integral_le_integral_abs (μ := volume) (f := fun v => J v - J' v)
  rw [integral_sub h h'] at b
  unfold err; grind

theorem tendsTo_iff_err : TendsTo I J ↔ Integrable J ∧ 0 ≤ᵐ[volume] J ∧ Tendsto (fun n => err J (I n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.1, h.2, by simpa [err] using (h.cork.add h.lenMod).add (h.height.sub_const (∫ v, J v)).abs⟩, fun ⟨i, p, t⟩ => ?_⟩
  refine ⟨i, p, ?_, ?_, tendsto_iff_dist_tendsto_zero.2 ?_⟩ <;> refine squeeze_zero (by simp) (fun n => ?_) t <;>
    simp only [err, Real.dist_eq] <;> linarith [sheafCorank_nonneg (I n), lenMod_nonneg J (I n), abs_nonneg (height (I n) - ∫ v, J v)]

theorem tendsTo_of_height_le (i : Integrable J) (p : 0 ≤ᵐ[volume] J) (c : Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0))
    (l : Tendsto (fun n => lenMod J (I n)) atTop (𝓝 0)) {u : ℕ → ℝ} (t : Tendsto u atTop (𝓝 (∫ v, J v))) (h : ∀ n, height (I n) ≤ u n) :
    TendsTo I J := by
  refine ⟨i, p, c, l, tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using ((c.const_sub 1).mul_const (∫ v, J v)).sub l) t (fun n => ?_) h⟩
  simp only [sheafCorank_unit]; linarith [add_le_height i (I n), hiddenDegree_nonneg (I n)]

namespace TendsTo
variable (h : TendsTo I J)
include h

protected theorem err : Tendsto (fun n => err J (I n)) atTop (𝓝 0) := (tendsTo_iff_err.1 h).2.2
protected theorem rk : Tendsto (fun n => rk (sat (I n))) atTop (𝓝 1) := by simpa [sheafCorank_unit] using h.cork.const_sub 1

protected theorem waste : Tendsto (fun n => waste J (I n)) atTop (𝓝 0) := by
  simpa [waste] using (h.height.sub (h.rk.mul_const (∫ v, J v))).add h.lenMod

protected theorem hid : Tendsto (fun n => hid (I n)) atTop (𝓝 0) := squeeze_zero (by simp) (fun _ => hid_le_waste_of_integrable h.1 _) h.waste

theorem integral_nonneg : 0 ≤ ∫ v, J v := integral_nonneg_of_ae h.nonneg

theorem comp {f : ℕ → ℕ} (t : Tendsto f atTop atTop) : TendsTo (fun n => I (f n)) J :=
  ⟨h.1, h.2, h.cork.comp t, h.lenMod.comp t, h.height.comp t⟩

protected theorem move (g : ℕ → Equiv.Perm Site) : TendsTo (fun n => move (g n) (I n)) J := by simpa [tendsTo_iff_err] using h

theorem congr (e : J =ᵐ[volume] J') : TendsTo I J' :=
  tendsTo_iff_err.2 ⟨h.1.congr e, h.2.trans_eq e, by simpa only [err_congr e] using h.err⟩

theorem congr_left (e : I =ᶠ[atTop] I') : TendsTo I' J := tendsTo_iff_err.2 ⟨h.1, h.2, h.err.congr' (e.fun_comp (err J))⟩

end TendsTo

theorem tendsTo_iff_cork_hid_deviation (i : Integrable J) (p : 0 ≤ᵐ[volume] J) : TendsTo I J ↔ Tendsto (fun n => sheafCorank (I n)) atTop (𝓝 0) ∧
    Tendsto (fun n => hid (I n)) atTop (𝓝 0) ∧ Tendsto (fun n => deviation J (I n)) atTop (𝓝 0) := by
  refine ⟨fun h => ⟨h.cork, h.hid, by simpa [deviation_eq i p] using (h.waste.sub h.hid).add h.lenMod⟩, fun ⟨c, h, d⟩ => ?_⟩
  refine tendsTo_of_height_le i p c (squeeze_zero (by simp) (fun n => ?_) d) (by simpa using (h.add d).add_const (∫ v, J v)) fun n => ?_
  · linarith [deviation_eq i p (I n), hid_le_waste_of_integrable i (I n)]
  · rw [deviation_eq i p, waste]; nlinarith [lenMod_nonneg J (I n), rk_le_one (sat (I n)), integral_nonneg_of_ae p]

end Sheaf
end GaussianFoundations

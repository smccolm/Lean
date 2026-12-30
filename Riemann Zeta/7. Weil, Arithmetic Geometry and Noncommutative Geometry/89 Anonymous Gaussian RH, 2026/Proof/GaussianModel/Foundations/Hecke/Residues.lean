-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import Mathlib

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set

/-- Predicate for residues used in `HeckeCharacters₂.Residues.add`, `HeckeCharacters₂.Residues.mul`. -/
def Residues (F r : ℂ → ℂ) : Prop := ∃ G : ℂ → ℂ, (∀ s, 1 < s.re → G s = F s) ∧
  ∀ ρ, 1 / 2 < ρ.re → ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ G =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ)

theorem eventually_re {β : ℝ} {ρ : ℂ} (h : β < ρ.re) : ∀ᶠ s in 𝓝 ρ, β < s.re := continuous_re.continuousAt.eventually (lt_mem_nhds h)

theorem eq_of_punctured {F G : ℂ → ℂ} {s} (f : ContinuousAt F s) (g : ContinuousAt G s) (e : F =ᶠ[𝓝[≠] s] G) : F s = G s :=
  ((f.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE g).1 e).eq_of_nhds

theorem eventually_punctured {P : ℂ → Prop} {ρ : ℂ} (h : ∀ᶠ s in 𝓝[≠] ρ, P s) : ∀ᶠ s in 𝓝 ρ, ∀ᶠ w in 𝓝[≠] s, P w := by
  filter_upwards [eventually_nhdsWithin_iff.1 (eventually_nhdsNE_eventually_nhds_iff.2 h)] with s k
  obtain rfl | n := eq_or_ne s ρ
  exacts [h, nhdsWithin_le_nhds (k n)]

namespace Residues
variable {F F' H r r' : ℂ → ℂ} {β : ℝ} {ρ : ℂ}

theorem congr (h : Residues F r) (e : ∀ s, 1 < s.re → F s = F' s) (k : ∀ ρ, 1 / 2 < ρ.re → r ρ = r' ρ) : Residues F' r' :=
  h.imp fun _ h => ⟨fun s l => (h.1 s l).trans (e s l), fun ρ l => k ρ l ▸ h.2 ρ l⟩

theorem of_analytic (h : ∀ s, 1 / 2 < s.re → AnalyticAt ℂ F s) : Residues F fun _ => 0 :=
  ⟨F, by simp, fun ρ l => ⟨fun s => (s - ρ) * F s, .mul (by fun_prop) (h ρ l), by simp,
    eventually_nhdsWithin_of_forall fun s n => (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem add : Residues F r → Residues F' r' → Residues (fun s => F s + F' s) fun s => r s + r' s
  | ⟨G, e, h⟩, ⟨G', e', h'⟩ => ⟨G + G', fun s l => by simp [e s l, e' s l], fun ρ l => by
    obtain ⟨B, a, b, c⟩ := h ρ l
    obtain ⟨B', a', b', c'⟩ := h' ρ l
    exact ⟨B + B', a.add a', by simp [b, b'], (c.add c').trans (.of_forall (by simp [add_div]))⟩⟩

theorem mul (an : ∀ s, AnalyticAt ℂ H s) : Residues F r → Residues (fun s => H s * F s) fun s => H s * r s
  | ⟨G, e, h⟩ => ⟨H * G, fun s l => by simp [e s l], fun ρ l =>
    have ⟨B, a, b, c⟩ := h ρ l
    ⟨H * B, (an ρ).mul a, by simp [b], c.mono fun s k => by simp [k, mul_div_assoc]⟩⟩

theorem const_mul (h : Residues F r) (c : ℂ) : Residues (fun s => c * F s) fun s => c * r s := h.mul fun _ => analyticAt_const

theorem sub (h : Residues F r) (k : Residues F' r') : Residues (fun s => F s - F' s) fun s => r s - r' s := by
  simpa [sub_eq_add_neg] using h.add (k.const_mul (-1))

theorem pole (a : ℂ) : Residues (fun s => (s - a)⁻¹) fun s => if s = a then 1 else 0 := ⟨_, fun _ _ => rfl, fun ρ _ => by
  obtain rfl | n := eq_or_ne ρ a
  · exact ⟨1, analyticAt_const, by simp, by simp⟩
  exact ⟨fun s => (s - ρ) * (s - a)⁻¹, .mul (by fun_prop) (.inv (by fun_prop) (sub_ne_zero.2 n)), by simp [n],
    eventually_nhdsWithin_of_forall fun s n => (mul_div_cancel_left₀ _ (sub_ne_zero.2 n)).symm⟩⟩

theorem _root_.GaussianFoundations.HeckeCharacters₂.logDeriv_local (d : AnalyticAt ℂ F ρ) (ne : analyticOrderAt F ρ ≠ ⊤) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = (analyticOrderNatAt F ρ : ℂ) ∧ logDeriv F =ᶠ[𝓝[≠] ρ] fun s => B s / (s - ρ) := by
  obtain ⟨g, a, z, e⟩ := d.analyticOrderAt_ne_top.1 ne
  refine ⟨fun s => analyticOrderNatAt F ρ + (s - ρ) * (deriv g s / g s), .add analyticAt_const (.mul (by fun_prop) (a.deriv.div a z)),
    by simp, eventually_nhdsWithin_iff.2 ?_⟩
  filter_upwards [logDeriv_congr_nhds e, a.eventually_analyticAt, a.continuousAt.eventually_ne z] with s e a z n
  have n : s - ρ ≠ 0 := sub_ne_zero.2 n
  simp only [e, smul_eq_mul]
  rw [logDeriv_fun_mul (f := fun w => (w - ρ) ^ analyticOrderNatAt F ρ) s (pow_ne_zero _ n) z (by fun_prop) a.differentiableAt,
    logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply]; field_simp

theorem logDeriv (d : Differentiable ℂ F) (ne : ∀ s, analyticOrderAt F s ≠ ⊤) :
    Residues (logDeriv F) fun s => analyticOrderNatAt F s := ⟨_, fun _ _ => rfl, fun ρ _ => logDeriv_local (d.analyticAt ρ) (ne ρ)⟩

theorem exists_local (h : Residues F r) (half : 1 / 2 ≤ β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : 1 / 2 < ρ.re) :
    ∃ B, AnalyticAt ℂ B ρ ∧ B ρ = r ρ ∧ ∀ᶠ s in 𝓝 ρ, β < s.re → (s - ρ) * F s = B s := by
  obtain ⟨G, e, h⟩ := h
  have me : MeromorphicOn (F - G) {s | β < s.re} := fun s l =>
    have ⟨B, a, _, c⟩ := h s (half.trans_lt l)
    (an s l).meromorphicAt.sub ((a.meromorphicAt.fun_div (by fun_prop)).congr c.symm)
  obtain ⟨B, a, b, c⟩ := h ρ l
  refine ⟨B, a, b, ?_⟩
  filter_upwards [a.eventually_analyticAt, eventually_punctured (c.and self_mem_nhdsWithin)] with s a c l
  obtain ⟨x, lt⟩ := exists_gt (max β 1)
  rw [max_lt_iff] at lt
  have : meromorphicOrderAt (F - G) s = ⊤ := by_contra fun n =>
    me.meromorphicOrderAt_ne_top_of_isPreconnected (y := x) (convex_halfSpace_re_gt _).isPreconnected l lt.1 n
      (meromorphicOrderAt_eq_top_iff.2 (nhdsWithin_le_nhds ((eventually_re (ρ := x) lt.2).mono fun s l => sub_eq_zero.2 (e s l).symm)))
  refine eq_of_punctured (F := fun s => (s - ρ) * F s) (.mul (by fun_prop) (an s l).continuousAt) a.continuousAt ?_
  filter_upwards [meromorphicOrderAt_eq_top_iff.1 this, c] with w x y
  rw [sub_eq_zero.1 x, y.1, mul_div_cancel₀ _ (sub_ne_zero.2 y.2)]

theorem eq_zero (h : Residues F r) (half : 1 / 2 ≤ β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (l : β < ρ.re) : r ρ = 0 := by
  obtain ⟨B, -, b, c⟩ := h.exists_local half an (half.trans_lt l)
  simp [← b, ← c.self_of_nhds l]

theorem unique (h : Residues F r) (k : Residues F r') (l : 1 / 2 < ρ.re) : r ρ = r' ρ :=
  sub_eq_zero.1 ((h.sub k).eq_zero le_rfl (by simp [analyticAt_const]) l)

theorem nonneg (h : Residues F r) (half : 1 / 2 < β) (an : ∀ s, β < s.re → AnalyticAt ℂ F s) (pos : ∀ σ : ℝ, 0 ≤ (F σ).re) :
    0 ≤ (r β).re := by
  obtain ⟨B, a, b, c⟩ := h.exists_local (ρ := β) half.le an half
  have t : Tendsto ofReal (𝓝[>] β) (𝓝 β) := continuous_ofReal.continuousWithinAt
  refine b ▸ ge_of_tendsto ((continuous_re.continuousAt.comp a.continuousAt).tendsto.comp t) ?_
  filter_upwards [t.eventually c, self_mem_nhdsWithin] with σ e (l : β < σ)
  simpa [← e l] using mul_nonneg (sub_pos.2 l).le (pos σ)

theorem eventually_zero (h : Residues F r) (l : 1 / 2 < ρ.re) : ∀ᶠ s in 𝓝 ρ, s ≠ ρ → r s = 0 := by
  obtain ⟨G, -, h⟩ := h
  obtain ⟨B, a, -, c⟩ := h ρ l
  filter_upwards [a.eventually_analyticAt, eventually_punctured c, eventually_re l] with s a c l n
  obtain ⟨B', a', b', c'⟩ := h s l
  refine b'.symm.trans ((eq_of_punctured (G := fun w => (w - s) * (B w / (w - ρ))) a'.continuousAt
    (.mul (by fun_prop) (a.continuousAt.div (by fun_prop) (sub_ne_zero.2 n))) ?_).trans (by simp))
  filter_upwards [c, c', self_mem_nhdsWithin] with w x y z
  rw [← x, y, mul_div_cancel₀ _ (sub_ne_zero.2 z)]

theorem _root_.GaussianFoundations.HeckeCharacters₂.analyticAt_dslope (a : AnalyticAt ℂ F ρ) : AnalyticAt ℂ (dslope F ρ) ρ :=
  a.elim fun _ h => ⟨_, h.has_fpower_series_dslope_fslope⟩

theorem exists_analytic (h : Residues F r) (an : ∀ s, 1 < s.re → ContinuousAt F s) :
    ∃ G : ℂ → ℂ, (∀ s, 1 < s.re → G s = F s) ∧ ∀ ρ, 1 / 2 < ρ.re → r ρ = 0 → AnalyticAt ℂ G ρ := by
  obtain ⟨G, e, h⟩ := h
  have lim {A s} (a : ContinuousAt A s) (e : G =ᶠ[𝓝[≠] s] A) : limUnder (𝓝[≠] s) G = A s :=
    ((a.mono_left nhdsWithin_le_nhds).congr' e.symm).limUnder_eq
  refine ⟨fun s => limUnder (𝓝[≠] s) G, fun s l => lim (an s l) (nhdsWithin_le_nhds ((eventually_re l).mono e)), fun ρ l z => ?_⟩
  obtain ⟨B, a, b, c⟩ := h ρ l
  refine (analyticAt_dslope a).congr ?_
  filter_upwards [(analyticAt_dslope a).eventually_analyticAt, eventually_punctured (c.and self_mem_nhdsWithin)] with s a c
  exact (lim a.continuousAt (c.mono fun w k => by rw [k.1, dslope_of_ne _ k.2, slope_def_field, b, z, sub_zero])).symm

end Residues
end GaussianFoundations.HeckeCharacters₂

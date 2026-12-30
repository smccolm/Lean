-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.CompactDual
import GaussianModel.Foundations.Hecke.WienerIkehara

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set MeasureTheory
open scoped FourierTransform SchwartzMap

theorem schwartz_le (φ : 𝓢(ℝ, ℂ)) : ∃ A > 0, ∀ x, (1 + x ^ 2) * ‖φ x‖ ≤ A * (1 + x ^ 2)⁻¹ := by
  choose A p h using (φ.decay · 0)
  refine ⟨A 0 + 2 * A 2 + A 4, by linarith [p 0, p 2, p 4], fun x => (le_mul_inv_iff₀ (by positivity)).2 ?_⟩
  have h (k) : x ^ k * ‖φ x‖ ≤ A k := by grw [le_abs_self (x ^ k)]; simpa using h k x
  linarith [h 0, h 2, h 4]

variable {Ω : Type} [CommGroup Ω] [TopologicalSpace Ω] [IsTopologicalGroup Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {μ ν : Measure Ω} {X : Ω → ℝ} {f : Ω → ℂ} (sep : ∀ a ≠ (1 : Ω), ∃ χ : Ω →ₜ* Circle, χ a ≠ 1) (cX : Continuous X)
include sep cX

omit [MeasurableSpace Ω] [BorelSpace Ω] in
omit [IsTopologicalGroup Ω] in
theorem exists_approx (c : Continuous f) (k : HasCompactSupport f) (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b)) {ε : ℝ} (pos : 0 < ε) :
    ∃ ψ : 𝓢(ℝ, ℂ), HasCompactSupport ψ ∧ ∃ P ∈ Submodule.span ℂ (range fun (χ : Ω →ₜ* Circle) u => (χ u : ℂ)),
      ∀ u, ‖f u - P u * 𝓕 ψ (X u)‖ ≤ ε * (1 + X u ^ 2)⁻¹ := by
  obtain ⟨R, R₀, le⟩ := (k.image cX).isBounded.exists_pos_norm_le
  obtain ⟨ψ, supp, -, -, ne⟩ := exists_kernel R₀
  refine ⟨ψ, supp, ?_⟩
  generalize 𝓕 ψ = φ at ne ⊢
  have ne {u} (m : u ∈ tsupport f) := ne _ (le _ ⟨u, m, rfl⟩)
  have cg : Continuous fun u => f u * (φ (X u))⁻¹ := continuous_of_tsupport fun u m =>
    c.continuousAt.mul ((φ.continuous.comp cX).continuousAt.inv₀ (ne (tsupport_mul_subset_left m)))
  obtain ⟨B, B₀, b⟩ := (k.mul_right.isCompact_range cg).isBounded.exists_pos_norm_le
  have b (u) : ‖f u * (φ (X u))⁻¹‖ ≤ B := b _ ⟨u, rfl⟩
  obtain ⟨A, A₀, a⟩ := schwartz_le φ
  let T := (B + (B + ε / A)) / (ε / A)
  obtain ⟨P, m, far, near⟩ := exists_bounded_trigPolynomial_approx sep cg B₀ b (proper (-T) T) (div_pos pos A₀)
  refine ⟨P, m, fun u => ?_⟩
  have : ‖f u * (φ (X u))⁻¹ - P u‖ ≤ ε / A * (1 + X u ^ 2) := by
    obtain l | l := le_total |X u| T
    · exact (near u (abs_le.1 l)).trans (le_mul_of_one_le_right (by positivity) (by simp [sq_nonneg]))
    exact (norm_sub_le_of_le (b u) (far u)).trans ((div_le_iff₀' (by positivity)).1 (l.trans (by nlinarith [sq_abs (X u)])))
  calc _ = ‖f u * (φ (X u))⁻¹ - P u‖ * ‖φ (X u)‖ := by
        rw [← norm_mul, sub_mul, ← div_eq_mul_inv, div_mul_cancel_of_imp fun z => image_eq_zero_of_notMem_tsupport (ne · z)]
    _ ≤ ε / A * (A * (1 + X u ^ 2)⁻¹) := by grw [this, mul_assoc, a]
    _ = _ := by field_simp

theorem weyl (proper : ∀ a b, IsCompact (X ⁻¹' Icc a b)) (hom : ∀ u z, X (u * z⁻¹) = X u - X z) (a : Tame μ X) (b : Tame ν X)
    (h : ∀ χ : Ω →ₜ* Circle, ∃ G : ℂ → ℂ, ContinuousOn G {s | 0 ≤ s.re} ∧ ∀ s, 0 < s.re → G s = laplace μ X (χ ·) s - laplace ν X (χ ·) s)
    (c : Continuous f) (k : HasCompactSupport f) :
    Tendsto (fun z => ∫ u, f (u * z⁻¹) ∂μ - ∫ u, f (u * z⁻¹) ∂ν) (comap X atTop) (𝓝 0) := by
  obtain ⟨A, A₀, ha⟩ := a.bound
  obtain ⟨B, B₀, hb⟩ := b.bound
  refine Metric.tendsto_nhds.2 fun ε pos => ?_
  obtain ⟨δ, δ₀, lt⟩ := exists_pos_mul_lt (half_pos pos) (A + B)
  obtain ⟨ψ, supp, P, m, le⟩ := exists_approx sep cX c k proper δ₀
  let g (P : Ω → ℂ) (z u) := P (u * z⁻¹) * 𝓕 ψ (X u - X z)
  obtain ⟨cP, i, t⟩ : Continuous P ∧ (∀ {μ}, Tame μ X → ∀ z, Integrable (g P z) μ) ∧
      Tendsto (fun z => ∫ u, g P z u ∂μ - ∫ u, g P z u ∂ν) (comap X atTop) (𝓝 0) := by
    clear le
    induction m using Submodule.span_induction with
    | mem P m =>
      obtain ⟨χ, rfl⟩ := m
      obtain ⟨G, c, e⟩ := h χ
      have d : Continuous fun u => (χ u : ℂ) := by fun_prop
      simp only [g, mul_comm _ (_ : Ω)⁻¹, map_mul, Circle.coe_mul, mul_assoc, integral_const_mul, ← mul_sub]
      refine ⟨d, fun a z => (a.integrable d.measurable (by simp) _ _).const_mul _, tendsto_zero_iff_norm_tendsto_zero.2 ?_⟩
      simpa using ((a.wiener_ikehara_of_bounded_spectrum d.measurable (by simp) b c e supp).comp (tendsto_comap (f := X))).norm
    | zero => simp [g, continuous_zero, tendsto_const_nhds]
    | add P Q _ _ p q =>
      have e (z) : g (P + Q) z = g P z + g Q z := funext fun _ => add_mul ..
      refine ⟨p.1.add q.1, fun a z => e z ▸ (p.2.1 a z).add (q.2.1 a z), ?_⟩
      simpa only [e, integral_add' (p.2.1 a _) (q.2.1 a _), integral_add' (p.2.1 b _) (q.2.1 b _), add_sub_add_comm, add_zero] using p.2.2.add q.2.2
    | smul r P _ p =>
      have e (z) : g (r • P) z = (r * g P z ·) := funext fun _ => mul_assoc ..
      exact ⟨p.1.const_smul r, fun a z => e z ▸ (p.2.1 a z).const_mul r, by simpa [e, integral_const_mul, mul_sub] using p.2.2.const_mul r⟩
  filter_upwards [Metric.tendsto_nhds.1 t _ (half_pos pos)] with z l
  have m : Measurable fun u => f (u * z⁻¹) - g P z u := Continuous.measurable (by fun_prop)
  have x := ha (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have y := hb (X z) m δ₀.le fun u => by simpa only [hom] using le (u * z⁻¹)
  have p := integral_add x.1 (i a z)
  have q := integral_add y.1 (i b z)
  simp only [sub_add_cancel, dist_zero_right] at p q l ⊢
  grw [p, q, add_sub_add_comm, norm_add_le, norm_sub_le_of_le x.2 y.2]
  linarith

end GaussianFoundations.HeckeCharacters₂

-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Limit.Defs
import GaussianModel.Foundations.Slopes.Degree

noncomputable section
namespace GaussianFoundations.Limit
open Filter Topology
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Lin} [∀ n, Ranked (L n)] [∀ n, Degrees (L n)] {c : I → ℝ}

theorem tendsto_of_bounded {f : I → ℝ} {C : ℝ} (h : ∀ᶠ n in 𝒰, |f n| ≤ C) : Tendsto f 𝒰 (𝓝 (limUnder 𝒰 f)) :=
  let ⟨a, _, t⟩ := isCompact_Icc.ultrafilter_le_nhds' (𝒰.map f) (h.mono fun _ => abs_le.1)
  tendsto_nhds_limUnder ⟨a, t⟩

variable (𝒰 L) (pos : ∀ n, 0 < c n)

/-- Construction for divisors in terms of `Lin`, `Ranked`. -/
def bounded : Submodule ℝ (∀ n, (L n).Div) where
  carrier := {D | ∃ C, ∀ᶠ n in 𝒰, ddeg |D n| ≤ C * c n}
  zero_mem' := ⟨0, by simp⟩
  add_mem' {D E} := fun ⟨a, h⟩ ⟨b, k⟩ => ⟨a + b, by
    filter_upwards [h, k] with n h k
    exact (divisor_degree_mono (abs_add_le (D n) (E n))).trans (by rw [map_add]; linarith)⟩
  smul_mem' r D := fun ⟨a, h⟩ => ⟨|r| * a, h.mono fun n h => by
    rw [show |(r • D) n| = |r| • |D n| by ext; simp, map_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h (abs_nonneg r)⟩

include pos in
theorem exists_divisors : ∃ (𝒟 : Divisors) (t : ∀ n, 𝒟.group →ₗ[ℝ] (L n).Div), (∀ n D E, t n (D ⊔ E) = t n D ⊔ t n E) ∧
    (∀ n D E, t n (D ⊓ E) = t n D ⊓ t n E) ∧ (∀ D E, (∀ n, t n D = t n E) → D = E) ∧
    (∀ (D : ∀ n, (L n).Div) {C : ℝ}, (∀ᶠ n in 𝒰, ddeg |D n| / c n ≤ C) → ∃ D', ∀ n, t n D' = D n) ∧
    ∀ D, Tendsto (fun n => ddeg (t n D) / c n) 𝒰 (𝓝 (𝒟.degree D)) := by
  let u : (∀ n, (L n).Div) →ₗ[ℝ] (Σ n, (Degrees.divisors (L n)).P) → ℝ := ⟨⟨fun D p => (D p.1).1 p.2, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let G := (bounded 𝒰 L (c := c)).map u
  let t n : G →ₗ[ℝ] (L n).Div :=
    ⟨⟨fun D => ⟨fun p => D.1 ⟨n, p⟩, by obtain ⟨_, E, -, rfl⟩ := D; exact (E n).2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have lim (D : G) : ∃ a, Tendsto (fun n => ddeg (t n D) / c n) 𝒰 (𝓝 a) := by
    obtain ⟨_, D, ⟨C, h⟩, rfl⟩ := D
    refine ⟨_, tendsto_of_bounded (C := C) (h.mono fun n h => ?_)⟩
    rw [abs_div, abs_of_pos (pos n), div_le_iff₀ (pos n)]
    exact (abs_le'.2 ⟨divisor_degree_mono (le_abs_self (D n)), map_neg ddeg (D n) ▸ divisor_degree_mono (neg_le_abs (D n))⟩).trans h
  choose d lim using lim
  refine ⟨⟨_, G, ?_, ⟨⟨d, fun D E => ?_⟩, fun r D => ?_⟩, fun D h => ?_⟩, t, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun D E h => Subtype.ext (funext fun p => congrArg (·.1 p.2) (h p.1)),
    fun D C h => ⟨⟨_, D, ⟨C, h.mono fun n => (div_le_iff₀ (pos n)).1⟩, rfl⟩, fun _ => rfl⟩, lim⟩
  · rintro _ _ ⟨D, ⟨a, h⟩, rfl⟩ ⟨E, ⟨b, k⟩, rfl⟩
    refine ⟨D ⊔ E, ⟨a + b, ?_⟩, rfl⟩
    filter_upwards [h, k] with n h k
    exact (divisor_degree_mono (V := |D n| + |E n|) (Lin.Div.le_def.2 fun p => by simp; grind)).trans (by rw [map_add]; linarith)
  · exact tendsto_nhds_unique (lim _) (by simpa only [map_add, add_div] using (lim D).add (lim E))
  · exact tendsto_nhds_unique (lim _) (by simpa [mul_div_assoc] using (lim D).const_mul r)
  · exact ge_of_tendsto' (lim D) fun n => div_nonneg (divisor_degree_nonneg fun p => h ⟨n, p⟩) (pos n).le

end GaussianFoundations.Limit

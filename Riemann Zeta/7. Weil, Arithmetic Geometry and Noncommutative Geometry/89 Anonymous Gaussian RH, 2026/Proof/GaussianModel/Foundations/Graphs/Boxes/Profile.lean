-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flow.HaarVolume

noncomputable section
namespace GaussianFoundations
open Filter Topology MeasureTheory Set Function Metric
variable {Z : Flow} {φ ψ χ : Z → ℝ}

/-- Conditions for profile with fields `nonneg`, `integrable`, `compact`. See `IsProfile.add`. -/
structure IsProfile (φ : Z → ℝ) : Prop where
  nonneg (σ) : 0 ≤ φ σ
  integrable : Integrable φ
  compact : HasCompactSupport φ

namespace Flow
variable (Z)

/-- Construction for profile used in `Flow.shift_one`, `Flow.shift_add`. -/
def shift (u : Z) (φ : Z → ℝ) : Z → ℝ := fun σ => φ (σ * u⁻¹)

/-- Construction for profile used in `Flow.integral_pullback`, `IsProfile.pullback`. -/
def pullback (u : Z) (φ : Z → ℝ) : Z → ℝ := fun σ => Z.exp u * φ (u * σ)

/-- Construction for profile used in `IsProfile.adj`, `Boxes.Settled.adj`. -/
def adj (φ : Z → ℝ) : Z → ℝ := fun σ => (Z.exp σ)⁻¹ * φ σ⁻¹

/-- `∫ σ, |φ σ - ψ σ|`, as used in `Flow.dist₁_eq`, `Flow.dist₁_self`. -/
def dist₁ (φ ψ : Z → ℝ) : ℝ := ∫ σ, |φ σ - ψ σ|

variable {Z}

@[simp] theorem shift_one : Z.shift 1 φ = φ := by ext; simp [shift]
@[simp] theorem shift_zero (u : Z) : Z.shift u 0 = 0 := rfl
theorem shift_shift (u z : Z) : Z.shift u (Z.shift z φ) = Z.shift (z * u) φ := by ext; simp [shift, mul_assoc]
theorem shift_add (u : Z) : Z.shift u (φ + ψ) = Z.shift u φ + Z.shift u ψ := rfl
theorem shift_smul (u : Z) (h : ℝ) : Z.shift u (h • φ) = h • Z.shift u φ := rfl
@[simp] theorem integral_shift (u : Z) : ∫ σ, Z.shift u φ σ = ∫ σ, φ σ := integral_mul_right_eq_self ..
@[simp] theorem integral_pullback (u : Z) : ∫ σ, Z.pullback u φ σ = Z.exp u * ∫ σ, φ σ := by
  simp [pullback, integral_const_mul, integral_mul_left_eq_self]

theorem dist₁_nonneg : 0 ≤ Z.dist₁ φ ψ := integral_nonneg fun _ => abs_nonneg _
@[simp] theorem dist₁_self : Z.dist₁ φ φ = 0 := by simp [dist₁]
theorem dist₁_comm (φ ψ : Z → ℝ) : Z.dist₁ φ ψ = Z.dist₁ ψ φ := by simp [dist₁, abs_sub_comm]
@[simp] theorem dist₁_shift (u : Z) : Z.dist₁ (Z.shift u φ) (Z.shift u ψ) = Z.dist₁ φ ψ := integral_shift (φ := fun σ => |φ σ - ψ σ|) u
theorem dist₁_smul (h : ℝ) : Z.dist₁ (h • φ) (h • ψ) = |h| * Z.dist₁ φ ψ := by simp [dist₁, ← mul_sub, integral_const_mul]

theorem dist₁_triangle (hφ : Integrable φ) (hψ : Integrable ψ) (hχ : Integrable χ) : Z.dist₁ φ χ ≤ Z.dist₁ φ ψ + Z.dist₁ ψ χ :=
  (integral_mono (hφ.sub hχ).abs ((hφ.sub hψ).abs.add (hψ.sub hχ).abs) fun _ => abs_sub_le ..).trans_eq
    (integral_add (hφ.sub hψ).abs (hψ.sub hχ).abs)

theorem abs_integral_sub_le (hφ : Integrable φ) (hψ : Integrable ψ) : |(∫ σ, φ σ) - ∫ σ, ψ σ| ≤ Z.dist₁ φ ψ :=
  integral_sub hφ hψ ▸ abs_integral_le_integral_abs

theorem dist₁_eq (hφ : Integrable φ) (hψ : Integrable ψ) : Z.dist₁ φ ψ = (∫ σ, (φ ⊔ ψ) σ) - ∫ σ, (φ ⊓ ψ) σ := by
  rw [← integral_sub (hφ.sup hψ) (hφ.inf hψ)]; simp [dist₁, max_sub_min_eq_abs']

theorem dist₁_sum_le {α : Type*} (s : Finset α) {f g : α → Z → ℝ} (hf : ∀ i, Integrable (f i)) (hg : ∀ i, Integrable (g i)) :
    Z.dist₁ (∑ i ∈ s, f i) (∑ i ∈ s, g i) ≤ ∑ i ∈ s, Z.dist₁ (f i) (g i) := by
  have i : ∀ i ∈ s, Integrable fun σ => |f i σ - g i σ| := fun i _ => ((hf i).sub (hg i)).abs
  simp only [dist₁, ← integral_finsetSum s i, Finset.sum_apply, ← Finset.sum_sub_distrib]
  exact integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (integrable_finsetSum s i) (.of_forall fun _ => Finset.abs_sum_le_sum_abs ..)

end Flow

namespace IsProfile

theorem integral_nonneg (h : IsProfile φ) : 0 ≤ ∫ σ, φ σ := MeasureTheory.integral_nonneg h.nonneg
theorem of_continuous (c : Continuous φ) (k : HasCompactSupport φ) (h : ∀ σ, 0 ≤ φ σ) : IsProfile φ := ⟨h, c.integrable_of_hasCompactSupport k, k⟩
theorem zero : IsProfile (0 : Z → ℝ) := ⟨fun _ => le_rfl, integrable_zero .., .zero⟩
theorem add (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ + ψ) := ⟨fun σ => add_nonneg (h.1 σ) (h'.1 σ), h.2.add h'.2, h.3.add h'.3⟩
theorem sub (h : IsProfile φ) (h' : IsProfile ψ) (l : ψ ≤ φ) : IsProfile (φ - ψ) := ⟨fun σ => sub_nonneg.2 (l σ), h.2.sub h'.2, h.3.sub h'.3⟩
theorem sup (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ ⊔ ψ) := ⟨fun σ => le_max_of_le_left (h.1 σ), h.2.sup h'.2, h.3.sup h'.3⟩
theorem inf (h : IsProfile φ) (h' : IsProfile ψ) : IsProfile (φ ⊓ ψ) := ⟨fun σ => le_min (h.1 σ) (h'.1 σ), h.2.inf h'.2, h.3.inf h'.3⟩
theorem smul (h : IsProfile φ) {c : ℝ} (hc : 0 ≤ c) : IsProfile (c • φ) := ⟨fun σ => mul_nonneg hc (h.1 σ), h.2.smul c, h.3.mul_left⟩

theorem sum {α : Type*} {s : Finset α} {f : α → Z → ℝ} (h : ∀ i ∈ s, IsProfile (f i)) : IsProfile (∑ i ∈ s, f i) :=
  Finset.sum_induction f IsProfile (fun _ _ => add) zero h

theorem shift (h : IsProfile φ) (u : Z) : IsProfile (Z.shift u φ) := ⟨fun _ => h.1 _, h.2.comp_mul_right _, h.3.comp_homeomorph (.mulRight u⁻¹)⟩

theorem pullback (h : IsProfile φ) (u : Z) : IsProfile (Z.pullback u φ) :=
  smul (φ := fun σ => φ (u * σ)) ⟨fun _ => h.1 _, h.2.comp_mul_left _, h.3.comp_homeomorph (.mulLeft u)⟩ (Z.exp_pos u).le

theorem indicator (h : IsProfile φ) {S : Set Z} (hS : MeasurableSet S) : IsProfile (S.indicator φ) :=
  ⟨indicator_nonneg fun σ _ => h.1 σ, h.2.indicator hS, h.3.mono (by simp)⟩

theorem const {S : Set Z} (hS : MeasurableSet S) (b : Bornology.IsBounded S) {c : ℝ} (hc : 0 ≤ c) : IsProfile (S.indicator fun _ => c) :=
  ⟨indicator_nonneg fun _ _ => hc, (integrableOn_const b.measure_lt_top.ne).integrable_indicator hS,
    .intro b.isCompact_closure fun _ h => indicator_of_notMem (notMem_of_notMem_closure h) _⟩

theorem integrable_mul (h : IsProfile φ) {f : Z → ℝ} (c : Continuous f) : Integrable fun σ => f σ * φ σ :=
  (h.2.integrableOn.continuousOn_mul c.continuousOn h.3).integrable_of_forall_notMem_eq_zero fun σ n => by
    simp [image_eq_zero_of_notMem_tsupport n]

theorem adj (h : IsProfile φ) : IsProfile (Z.adj φ) :=
  have i : IsProfile fun σ => φ σ⁻¹ := ⟨fun _ => h.1 _, h.2.comp_inv, h.3.comp_homeomorph (.inv Z)⟩
  ⟨fun σ => mul_nonneg (inv_pos.2 (Z.exp_pos σ)).le (h.1 _), i.integrable_mul (Z.continuous_exp.inv₀ fun σ => (Z.exp_pos σ).ne'), i.3.mul_left⟩

theorem exists_continuous (h : IsProfile ψ) {U : Set Z} (o : IsOpen U) (s : support ψ ⊆ U) {ε : ℝ} (hε : 0 < ε) :
    ∃ g, IsProfile g ∧ Continuous g ∧ tsupport g ⊆ U ∧ Z.dist₁ ψ g < ε := by
  obtain ⟨ρ, e, hρ⟩ := perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.1 inferInstance Uᶜ o.isClosed_compl
  have e σ : σ ∈ U ↔ ρ σ ≠ 0 := by simpa using not_congr (Set.ext_iff.1 e σ)
  let cut (n : ℕ) (f : Z → ℝ) σ := max (min (f σ) (n * ρ σ - 1)) 0
  have m n : AEStronglyMeasurable (cut n ψ) := (h.2.1.inf (Continuous.aestronglyMeasurable (by fun_prop))).sup aestronglyMeasurable_const
  have l n σ : cut n ψ σ ≤ ψ σ := max_le (min_le_left ..) (h.1 σ)
  have t : Tendsto (fun n => Z.dist₁ ψ (cut n ψ)) atTop (𝓝 (∫ _ : Z, 0)) :=
    tendsto_integral_of_dominated_convergence ψ (fun n => (h.2.1.sub (m n)).norm) h.2
      (fun n => .of_forall fun σ => by
        rw [Real.norm_eq_abs, abs_abs, abs_of_nonneg (sub_nonneg.2 (l n σ))]; exact sub_le_self _ (le_max_right ..))
      (.of_forall fun σ => tendsto_nhds_of_eventually_eq <| by
        by_cases z : ψ σ = 0
        · simp [cut, z]
        filter_upwards [(tendsto_natCast_atTop_atTop.atTop_mul_const ((hρ σ).1.lt_of_ne' ((e σ).1 (s z)))).eventually_ge_atTop (ψ σ + 1)] with n hn
        simp [cut, min_eq_left (le_sub_iff_add_le.2 hn), h.1 σ])
  obtain ⟨n, hn⟩ := (t.eventually_lt_const (u := ε / 2) (by simpa)).exists
  obtain ⟨g, k, d, c, i⟩ := h.2.exists_hasCompactSupport_integral_sub_le (half_pos hε)
  have c' : Continuous (cut n g) := by fun_prop
  have p : IsProfile (cut n g) := of_continuous c' (k.mono fun σ => mt fun z => by simp [cut, z]) fun _ => le_max_right ..
  have i' : Integrable (cut n ψ) := h.2.mono' (m n) (.of_forall fun σ => (abs_of_nonneg (le_max_right ..)).trans_le (l n σ))
  refine ⟨_, p, c', (closure_minimal (t := {σ | 1 ≤ n * ρ σ}) (fun σ z => ?_) (isClosed_le (by fun_prop) (by fun_prop))).trans
    fun σ z => (e σ).2 fun z' => by norm_num [z'] at z, (Flow.dist₁_triangle h.2 i' p.2).trans_lt ?_⟩
  · exact le_of_not_gt (b := (n : ℝ) * ρ σ) (a := 1) fun l => z (max_eq_right (min_le_of_right_le (by linarith)))
  · have : Z.dist₁ (cut n ψ) (cut n g) ≤ ε / 2 := le_trans (integral_mono (i'.sub p.2).abs (h.2.sub i).norm fun σ =>
      (abs_max_sub_max_le_abs ..).trans ((abs_min_sub_min_le_max ..).trans (by simp))) d
    linarith

end IsProfile
end GaussianFoundations

import GaussianModel.Foundations.Graphs.Boxes.ThinBoxBounds
import GaussianModel.Foundations.Graphs.Bump

namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ω : ℝ → ℝ} {C t : ℝ}

theorem ae_continuousAt_q (S : Agreement Z) (σ : Z) : ∀ᵐ t, S.t₁ < t → ContinuousAt (S.q t) σ :=
  ((S.countable_not_continuousAt σ).ae_notMem volume).mono fun _ h l => not_not.1 fun n => h ⟨l, n⟩

variable (R : Rules Λ) {S : Agreement Z} (s : ∀ t ∈ Ioo S.t₁ S.γ, Symmetric Λ (S.q t))
include R s

theorem Rules.isEven_of_q : IsEven (ell Λ) := by
  obtain ⟨t, c, m⟩ := (Measure.dense_of_ae (ae_continuousAt_q S 1)).exists_between S.t₁_lt
  exact R.isEven (s t m) (c m.1) (S.q_one_pos m.1 m.2)

theorem Rules.adj_bump (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b)) (o : Tendsto ω (𝓝[>] 0) (𝓝 0)) (ht : S.t₁ < t) :
    Z.adj (S.bump t) = S.bump t := by
  ext σ
  simp only [Flow.adj, S.bump_eq_integral_q ht, ← integral_const_mul, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_ae measurableSet_Ioo ?_
  filter_upwards [ae_continuousAt_q S σ, ae_continuousAt_q S σ⁻¹] with u c c' m
  have l := ht.trans m.1
  exact R.adj_eq (s u ⟨l, m.2⟩) (R.isEven_of_q s) hC T o (c l) (c' l)

end GaussianFoundations.Boxes

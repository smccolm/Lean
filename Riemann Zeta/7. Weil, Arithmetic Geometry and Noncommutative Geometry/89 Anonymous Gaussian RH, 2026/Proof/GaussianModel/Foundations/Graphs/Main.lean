import GaussianModel.Foundations.Graphs.Thickness
import GaussianModel.Foundations.Graphs.Basic
import GaussianModel.Foundations.Graphs.TranslationDegree
import GaussianModel.Foundations.Graphs.Heights.Main
import GaussianModel.Foundations.Graphs.Boxes.Main

noncomputable section
namespace GaussianFoundations
open Lin.Sub Sheaf MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {ι : Type} [Finite ι] (c : Curve L Z) [MovingDivisors c]

instance [PurePlaces c] [Fibres c] : Graphs c := (Graphs.nonempty c).some

theorem Curve.excess_sections_le_modulus [Graphs c] {X : L.Sub ι} (e : c.Expr X) (o : On c.σ.sitesᶜ X) {Θ : Set Z} (m : MeasurableSet Θ)
    (b : Bornology.IsBounded Θ) {h : ℝ} (p : 0 < h) (u k) :
    exc (c.σ.Γ k (sheaf (c.tr u X))) ((c.K k (Θ.indicator fun _ => h)).left ι ⊔ (c.tr u X).right (Fin k)) ≤
      h * ∫ σ in Θ, c.modulus X 1 (h / Z.exp u) + dist (c.tr (u * σ * u⁻¹) X) X / 2 := by
  have a := c.alg_of_expr e
  have x := Z.exp_pos u
  have q := IsProfile.const m b p.le
  obtain ⟨y, l, f⟩ := ((c.eventually_exc_sections_le_excMod (c.alg_tr u a) (c.alg_tr u a) (c.isBundle_of_expr (c.expr_tr u e)) (c.on_tr u o) (c.on_tr u o) q k).and
    (c.excMod_graph a a)).exists
  have k : Continuous fun σ => c.tr (u * σ * u⁻¹) X := (c.continuous_tr X).comp (by fun_prop)
  rw [← integral_const_mul, ← integral_indicator m]
  refine (l.trans_eq (f _ q u u)).trans (integral_mono_of_nonneg
    (.of_forall fun σ => mul_nonneg x.le (integral_nonneg (c.drift_nonneg a (c.alg_tr _ a))))
    (((ContinuousOn.integrableOn_compact b.isCompact_closure (Continuous.continuousOn (by fun_prop))).mono_set subset_closure).integrable_indicator m)
    (.of_forall fun σ => ?_))
  by_cases s : σ ∈ Θ
  · simp only [Set.indicator_of_mem s]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (c.modulus_mul_le a 1 _ (div_pos p x)) p.le)
    rw [Curve.modulus, one_mul]; field_simp
  · simp [s]

end GaussianFoundations

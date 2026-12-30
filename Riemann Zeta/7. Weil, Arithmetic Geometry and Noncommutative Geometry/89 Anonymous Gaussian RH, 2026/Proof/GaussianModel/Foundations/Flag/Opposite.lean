-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.Steps
import GaussianModel.Foundations.Flag.TriangleInequality
import GaussianModel.Foundations.Flag.EuclideanFlags

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
variable {y y' z : Flag α}

theorem joint_eq_prod (h : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : joint y z = y.law.prod z.law :=
  joint_eq y z fun s t => by rw [measureReal_prod_prod, h, law_Ici, law_Ici]

theorem pair_eq_mul (h : ∀ s t, rk (y s ⊓ z t) = rk (y s) * rk (z t)) : pair y z = y.mean * z.mean := by
  rw [pair, joint_eq_prod h]; exact integral_prod_mul (fun x : ℝ => x) fun x : ℝ => x

variable [CompleteSpace α]

/-- `Function.rightLim y a`, as used in `Flag.above_le`, `Flag.le_above`. -/
def above (y : Flag α) (a : ℝ) : α := Function.rightLim y a

theorem tendsto_above (y : Flag α) (a : ℝ) : Tendsto y (𝓝[>] a) (𝓝 (y.above a)) := tendsto_rightLim y.antitone a
theorem above_le (y : Flag α) (a : ℝ) : y.above a ≤ y a :=
  le_of_tendsto (y.tendsto_above a) (eventually_nhdsWithin_of_forall fun _ l => y.antitone (le_of_lt l))
theorem le_above (y : Flag α) {a b : ℝ} (h : a < b) : y b ≤ y.above a := (near_rightLim y.antitone h).1
theorem above_ae (y : Flag α) : ∀ᵐ t, y t = y.above t := (near_rightLim y.antitone).ae y.antitone
theorem above_mem_closure (y : Flag α) (a : ℝ) : y.above a ∈ closure (range y) := mem_closure_of_tendsto (y.tendsto_above a) (by simp)
theorem In.above {P : α → Prop} (h : y.In P) (c : IsClosed {a | P a}) (a : ℝ) : P (y.above a) := c.mem_of_tendsto (y.tendsto_above a) (.of_forall h)

theorem isCompl_above (h : y + y' = 0) (a : ℝ) : IsCompl (y a) (y'.above (-a)) := by
  obtain ⟨i, s⟩ := add_eq_zero_iff_steps.1 h
  refine .of_le (le_of_tendsto (tendsto_const_nhds.inf_nhds (y'.tendsto_above _)) (eventually_nhdsWithin_of_forall fun b (l : -a < b) => ?_))
    (ge_of_tendsto ((y.tendsto_lt a).sup_nhds tendsto_const_nhds) (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_))
  · exact (i a b (by linarith)).le
  · exact (s b (-(a + b) / 2) (by linarith)).ge.trans (sup_le_sup_left (y'.le_above (by linarith)) _)

theorem split_of_meanOn (h : y + y' = 0) {Z : α} (e : 0 ≤ y.meanOn Z + y'.meanOn Z) (a : ℝ) : Z = Z ⊓ y a ⊔ Z ⊓ y'.above (-a) := by
  have r a : rk (Z ⊓ y a ⊔ Z ⊓ y'.above (-a)) = rk (y a ⊓ Z) + rk (y'.above (-a) ⊓ Z) := by
    rw [← rk_sup_add_inf, (((isCompl_above h a).disjoint.inf_left Z).inf_right Z).eq_bot]; simp [inf_comm]
  have i := y'.integrates_meanOn Z
  have i := (y.integrates_meanOn Z).add ⟨i.1.comp_neg, (integral_neg_eq_self (fun s => rk (y' s ⊓ Z) - if s ≤ 0 then rk Z else 0) _).trans i.2⟩
  have g : (fun s => (rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0) + (rk (y' (-s) ⊓ Z) - if -s ≤ 0 then rk Z else 0)) =ᵐ[volume]
      fun s => rk (Z ⊓ y s ⊔ Z ⊓ y'.above (-s)) - rk Z := by
    filter_upwards [(Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae y'.above_ae, volume.ae_ne (0 : ℝ)] with s e n
    rw [r, e]; grind
  have d := (integral_eq_iff_of_ae_le (i.1.congr g) (integrable_zero ..) (.of_forall fun _ => sub_nonpos.2 (rk_mono (by simp)))).1
    (le_antisymm (integral_mono (i.1.congr g) (integrable_zero ..) fun _ => sub_nonpos.2 (rk_mono (by simp)))
      (by rw [← integral_congr_ae g, i.2]; simpa))
  refine (eq_of_le_of_rk_le (by simp) ?_).symm
  refine ge_of_tendsto (tendsto_rk ((tendsto_const_nhds.inf_nhds (y.tendsto_lt a)).sup_nhds tendsto_const_nhds))
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)
  obtain ⟨s, e, h1, h2⟩ := (Measure.dense_of_ae d).exists_between l
  refine (sub_eq_zero.1 e).ge.trans ?_
  gcongr rk (_ ⊓ ?_ ⊔ _ ⊓ ?_)
  exacts [y.antitone h1.le, (y'.above_le _).trans (y'.le_above (neg_lt_neg h2))]

theorem meanOn_add_of_pair (e : pair (y + y') z ≤ pair y z + pair y' z) (t : ℝ) : (y + y').meanOn (z t) = y.meanOn (z t) + y'.meanOn (z t) :=
  z.in_of_ae (P := fun Z => (y + y').meanOn Z = y.meanOn Z + y'.meanOn Z) (isClosed_eq (by fun_prop) (by fun_prop))
    ((Integrates.zero.ae_eq (integrates_pair_add y y' z) (fun _ => sub_nonneg.2 (le_meanOn_add ..)) (by simpa)).mono fun _ e => sub_eq_zero.1 e.symm) t

theorem split_of_pair (h : y + y' = 0) (e : 0 ≤ pair y z + pair y' z) (a b : ℝ) : z b = z b ⊓ y a ⊔ z b ⊓ y'.above (-a) :=
  split_of_meanOn h (by rw [← meanOn_add_of_pair (by simpa [h])]; simp [h]) a

theorem additive_of_pair {G : Type*} [Add G] {q : G → Flag α} (h : ∀ ξ η ζ, pair (q ξ) (q (η + ζ)) = pair (q ξ) (q η) + pair (q ξ) (q ζ)) :
    Additive q := fun ξ η => eq_of_le_pair <| by
  rw [Flag.norm_add_sq]; simp only [← pair_self]
  linarith [le_pair_add_right (q (ξ + η)) (q ξ) (q η), h (ξ + η) ξ η, h ξ ξ η, h η ξ η, pair_comm (q ξ) (q η), pair_comm (q ξ) (q (ξ + η)),
    pair_comm (q η) (q (ξ + η))]

theorem linear_of_pair {E : Type*} [AddCommGroup E] [Module ℝ E] {q : E → Flag α} (B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (h : ∀ ξ η, pair (q ξ) (q η) = B ξ η) :
    Additive q ∧ ∀ c ≥ (0 : ℝ), ∀ ξ, q (c • ξ) = c • q ξ :=
  ⟨additive_of_pair fun _ _ _ => by simp only [h, map_add], fun c hc ξ => eq_of_le_pair <| by
    simp only [← pair_self, pair_smul_left _ _ hc, pair_smul_right _ _ hc, h, map_smul, LinearMap.smul_apply, smul_eq_mul, two_mul, le_rfl]⟩

end GaussianFoundations.Flag

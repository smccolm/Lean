-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Slopes.ConvexAnalysis
import GaussianModel.Foundations.CategoriesAndStructures.RanksDegreesSlopes

noncomputable section
namespace GaussianFoundations.Cat.Build
open Filter Topology MeasureTheory Set HarderNarasimhanLattice

/-- `∫ x, max (x + w) 0 ∂μ`, as used in `Cat.Build.le_positivePartIntegral`, `Cat.Build.positivePartIntegral_sub`. -/
def positivePartIntegral (μ : Measure ℝ) (w : ℝ) : ℝ := ∫ x, max (x + w) 0 ∂μ

/-- Structure for limit measures with fields `integrable`. See `Cat.Build.exists_law`. -/
class Moment (μ : Measure ℝ) : Prop extends IsFiniteMeasure μ where
  integrable : Integrable (fun x => x) μ

section
variable (μ ν : Measure ℝ) [Moment μ] [Moment ν] (v w : ℝ)

omit [Moment μ] in theorem positivePartIntegral_nonneg : 0 ≤ positivePartIntegral μ w := integral_nonneg fun _ => le_max_right ..

theorem integrable_shift : Integrable (fun x => x + w) μ := Moment.integrable.add (integrable_const w)

theorem integral_shift : ∫ x, x + w ∂μ = ∫ x, x ∂μ + w * μ.real univ := by simp [integral_add Moment.integrable (integrable_const w), mul_comm]

theorem positivePartIntegral_sub : positivePartIntegral μ w - (∫ x, x ∂μ + w * μ.real univ) = ∫ x, max (-x - w) 0 ∂μ := by
  rw [← integral_shift, positivePartIntegral, ← integral_sub (integrable_shift μ w).pos_part (integrable_shift μ w)]; congr; grind

theorem le_positivePartIntegral : ∫ x, x ∂μ + w * μ.real univ ≤ positivePartIntegral μ w := sub_nonneg.1 (positivePartIntegral_sub μ w ▸ integral_nonneg fun _ => le_max_right ..)

theorem positivePartIntegral_le_add : positivePartIntegral μ w ≤ positivePartIntegral μ v + max (w - v) 0 * μ.real univ := by
  rw [← sub_le_iff_le_add', positivePartIntegral, positivePartIntegral, ← integral_sub (integrable_shift μ w).pos_part (integrable_shift μ v).pos_part, mul_comm, ← smul_eq_mul,
    ← integral_const]
  exact integral_mono ((integrable_shift μ w).pos_part.sub (integrable_shift μ v).pos_part) (integrable_const _) fun x => by dsimp; grind

theorem abs_positivePartIntegral_sub_le : |positivePartIntegral μ w - positivePartIntegral μ v| ≤ |w - v| * μ.real univ := by
  have h v w : positivePartIntegral μ w - positivePartIntegral μ v ≤ |w - v| * μ.real univ := by grw [positivePartIntegral_le_add μ v w, max_le (le_abs_self (w - v)) (abs_nonneg _)]; simp
  exact abs_sub_le_iff.2 ⟨h v w, abs_sub_comm v w ▸ h w v⟩

instance : Moment (μ ∗ ν) where
  integrable := (integrable_map_measure aestronglyMeasurable_id (by fun_prop)).2 ((Moment.integrable.comp_fst ν).add (Moment.integrable.comp_snd μ))

theorem integrable_ramp_and_ramp_conv : Integrable (fun y => positivePartIntegral μ (y + w)) ν ∧ positivePartIntegral (μ ∗ ν) w = ∫ y, positivePartIntegral μ (y + w) ∂ν := by
  have i : Integrable (fun p : ℝ × ℝ => max (p.1 + (p.2 + w)) 0) (μ.prod ν) := ((Moment.integrable.comp_fst ν).add ((integrable_shift ν w).comp_snd μ)).pos_part
  refine ⟨i.integral_prod_right, ?_⟩
  rw [positivePartIntegral, Measure.conv, integral_map (by fun_prop) (by fun_prop)]; simp only [add_assoc]; exact integral_prod_symm _ i

end

theorem tendsto_exists_subgradient {f ρ : ℝ → ℝ} {l : Filter ℝ} {m d : ℝ} (h : HasSubgradient f ρ) (s : ∀ c, Tendsto (· + c) l l) (t : Tendsto (fun w => f w - w * m) l (𝓝 d)) :
    Tendsto ρ l (𝓝 m) := by
  have a := (t.sub (t.comp (s (-1)))).add_const m
  have b := ((t.comp (s 1)).sub t).add_const m
  rw [sub_self, zero_add] at a b
  exact a.squeeze b (fun w => by dsimp; linarith [h w (w + -1)]) fun w => by dsimp; linarith [h w (w + 1)]

theorem exists_law {f ρ : ℝ → ℝ} {m d : ℝ} (h : HasSubgradient f ρ) (h₀ : ∀ w, 0 ≤ f w) (h₁ : ∀ w, d + w * m ≤ f w) (t₀ : Tendsto f atBot (𝓝 0))
    (t₁ : Tendsto (fun w => f w - w * m) atTop (𝓝 d)) : ∃ μ, Moment μ ∧ μ.real univ = m ∧ ∫ x, x ∂μ = d ∧ ∀ w, f w = positivePartIntegral μ w := by
  let F := h.monotone.stieltjesFunction
  have k : HasSubgradient f F := fun w v => by
    have i : Tendsto (fun u => u) (𝓝[>] w) (𝓝 w) := nhdsWithin_le_nhds
    have := (((i.sub_const w).mul_const (ρ w)).const_add (f w)).add ((i.const_sub v).mul (h.monotone.tendsto_rightLim w))
    rw [sub_self, zero_mul, add_zero] at this
    exact le_of_tendsto' this fun u => by linarith [h w u, h u v]
  have a := tendsto_exists_subgradient (m := 0) (d := 0) k (tendsto_atBot_add_const_right _ · tendsto_id) (by simpa)
  have b := tendsto_exists_subgradient k (tendsto_atTop_add_const_right _ · tendsto_id) t₁
  have := F.isFiniteMeasure a b
  let μ := F.measure.map Neg.neg
  have e : μ.real univ = m := by
    simpa [μ, Measure.real, Measure.map_apply measurable_neg, F.measure_univ a b] using (F.mono.le_of_tendsto a 0).trans (F.mono.ge_of_tendsto b 0)
  have e' w : μ.real (Ici (-w)) = F w := by simpa [μ, Measure.real, Measure.map_apply measurable_neg, F.measure_Iic a] using F.mono.le_of_tendsto a w
  obtain ⟨i, (r : ∀ w, f w = positivePartIntegral μ w)⟩ := HasSubgradient.integrable_and_eq_integral_posPart_add (μ := μ) (by simpa only [e']) t₀ h₀ (e ▸ h₁)
  have : Moment μ := ⟨i⟩
  refine ⟨μ, this, e, tendsto_nhds_unique ?_ t₁, r⟩
  have := Bridge.tendsto_tail continuous_neg i.neg
  simp only [← positivePartIntegral_sub, ← r, e, sub_add_eq_sub_sub_swap] at this
  exact tendsto_sub_nhds_zero_iff.1 this

theorem exists_tendsto {U : Ultrafilter ℕ} {f : ℕ → ℝ} (a b : ℝ) (h : ∀ᶠ n in U, f n ∈ Icc a b) : ∃ c, Tendsto f U (𝓝 c) :=
  (isCompact_Icc.ultrafilter_le_nhds' (U.map f) h).imp fun _ => And.right

/-- Conditions for limit measures with fields `mass`, `mean`, `ramp`. See `Cat.Build.Converges.conv`. -/
structure Converges (l : Filter ℕ) (μ : ℕ → Measure ℝ) (ν : Measure ℝ) : Prop where
  mass : Tendsto (fun n => (μ n).real univ) l (𝓝 (ν.real univ))
  mean : Tendsto (fun n => ∫ x, x ∂μ n) l (𝓝 (∫ x, x ∂ν))
  ramp (w) : Tendsto (fun n => positivePartIntegral (μ n) w) l (𝓝 (positivePartIntegral ν w))

variable {μ ν : ℕ → Measure ℝ} [∀ n, Moment (μ n)] [∀ n, Moment (ν n)] {μ' ν' : Measure ℝ} [Moment μ'] [Moment ν'] {l : Filter ℕ}

theorem exists_converges {U : Ultrafilter ℕ} {r} (b : ∀ᶠ n in U, (μ n).real univ ≤ r)
    (h : ∀ ε > 0, ∀ᶠ a in atTop, ∀ᶠ n in U, positivePartIntegral (μ n) (-a) ≤ ε ∧ positivePartIntegral (μ n) a - a * (μ n).real univ - ∫ x, x ∂μ n ≤ ε) :
    ∃ ν, Moment ν ∧ Converges U μ ν := by
  obtain ⟨m, hm⟩ := exists_tendsto 0 r (b.mono fun _ h => ⟨measureReal_nonneg, h⟩)
  obtain ⟨a, p, k⟩ := ((eventually_ge_atTop 0).and (h 1 one_pos)).exists
  choose f hf using fun w => exists_tendsto 0 (1 + max (w - -a) 0 * r) ((k.and b).mono fun n h => ⟨positivePartIntegral_nonneg (μ n) w, by grw [positivePartIntegral_le_add _ (-a), h.1.1, h.2]⟩)
  choose ρ hρ using fun w => exists_tendsto 0 r (b.mono fun n h => ⟨measureReal_nonneg, (measureReal_mono (subset_univ (Ici (-w)))).trans h⟩)
  obtain ⟨d, hd⟩ := exists_tendsto (U := U) (f := fun n => ∫ x, x ∂μ n) (-1 - a * r) (f 0 + 1) <| by
    filter_upwards [k, b, (hf 0).eventually_le_const (lt_add_one _)] with n k b l
    exact ⟨by nlinarith [positivePartIntegral_nonneg (μ n) a], by linarith [le_positivePartIntegral (μ n) 0]⟩
  have h₀ w : 0 ≤ f w := ge_of_tendsto' (hf w) fun _ => positivePartIntegral_nonneg ..
  have h₁ w : d + w * m ≤ f w := le_of_tendsto_of_tendsto' (hd.add (hm.const_mul w)) (hf w) fun _ => le_positivePartIntegral ..
  have t ε (p : 0 < ε) : ∀ᶠ a in atTop, dist (f (-a)) 0 ≤ ε ∧ dist (f a - a * m) d ≤ ε := (h ε p).mono fun a h => by
    have := le_of_tendsto (hf (-a)) (h.mono fun _ => And.left)
    have := le_of_tendsto (((hf a).sub (hm.const_mul a)).sub hd) (h.mono fun _ => And.right)
    constructor <;> refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [h₀ (-a), h₁ a]
  obtain ⟨ν, i, rfl, rfl, e⟩ := exists_law (ρ := ρ)
    (fun w v => le_of_tendsto_of_tendsto' ((hf w).add ((hρ w).const_mul _)) (hf v) fun n => hasSubgradient_integral_posPart_add Moment.integrable w v) h₀ h₁
    (tendsto_comp_neg_atTop_iff.1 (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (t ε p).mono fun _ => And.left))
    (Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε p => (t ε p).mono fun _ => And.right)
  exact ⟨ν, i, hm, hd, fun w => e w ▸ hf w⟩

theorem Converges.uniform (h : Converges l μ μ') {ε : ℝ} (p : 0 < ε) : ∀ᶠ n in l, ∀ t, |Build.positivePartIntegral (μ n) t - Build.positivePartIntegral μ' t| ≤ ε * (1 + |t|) := by
  have far μ [Moment μ] t : |Build.positivePartIntegral μ t - max t 0 * μ.real univ| ≤ Build.positivePartIntegral μ 0 + |∫ x, x ∂μ| := by
    have := positivePartIntegral_le_add μ 0 t; have := le_positivePartIntegral μ t; have := positivePartIntegral_nonneg μ t; have := positivePartIntegral_nonneg μ 0; grind
  let A := Build.positivePartIntegral μ' 0 + |∫ x, x ∂μ'|
  have near : ∀ᶠ q in l ×ˢ 𝓝ˢ (Metric.closedBall 0 (2 * (2 * A + 1) / ε)), |Build.positivePartIntegral (μ q.1) q.2 - Build.positivePartIntegral μ' q.2| ≤ ε :=
    (isCompact_closedBall _ _).mem_prod_nhdsSet_of_forall fun t _ => by
      have := (((h.ramp t).comp tendsto_fst).sub_const (Build.positivePartIntegral μ' t)).abs.add
        (((tendsto_snd (g := 𝓝 t)).sub_const t).abs.mul ((h.mass.comp tendsto_fst).add_const (μ'.real univ)))
      filter_upwards [this.eventually_le_const (u := ε) (by simpa)] with q k
      have := abs_positivePartIntegral_sub_le (μ q.1) t q.2; have := abs_positivePartIntegral_sub_le μ' t q.2
      dsimp at k; rw [mul_add] at k; generalize |q.2 - t| = u at *; grind
  filter_upwards [near.curry, ((h.ramp 0).add h.mean.abs).eventually_le_const (lt_add_one A), Metric.tendsto_nhds.1 h.mass _ (half_pos p)] with n k a m t
  rcases le_total |t| (2 * (2 * A + 1) / ε) with c | c
  · nlinarith [k.self_of_nhdsSet t (by simpa), abs_nonneg t]
  · have : |max t 0 * ((μ n).real univ - μ'.real univ)| ≤ |t| * (ε / 2) := by rw [abs_mul]; exact mul_le_mul (by grind) m.le (abs_nonneg _) (abs_nonneg _)
    have u := far (μ n) t; have v : _ ≤ A := far μ' t
    rw [div_le_iff₀ p] at c; rw [abs_le] at this u v ⊢; constructor <;> linarith

omit [Moment ν'] in
theorem Converges.conv_sub (h : Converges l μ μ') (k : Converges l ν ν') (w) :
    Tendsto (fun n => Build.positivePartIntegral (μ n ∗ ν n) w - Build.positivePartIntegral (μ' ∗ ν n) w) l (𝓝 0) := by
  refine Asymptotics.IsLittleO.tendsto_zero_of_tendsto (.of_bound fun ε p => (h.uniform p).mono fun n u => ?_)
    (k.mass.add (((k.ramp w).const_mul 2).sub (k.mean.add (k.mass.const_mul w))))
  obtain ⟨⟨i, e⟩, i', e'⟩ := And.intro (integrable_ramp_and_ramp_conv (μ n) (ν n) w) (integrable_ramp_and_ramp_conv μ' (ν n) w)
  have j := integrable_shift (ν n) w
  rw [e, e', ← integral_sub i i']
  refine (norm_integral_le_of_norm_le (g := fun y => ε * (1 + |y + w|)) (((integrable_const 1).add j.abs).const_mul ε) (.of_forall fun _ => u _)).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) j.abs]
  simp only [show ∀ y, |y + w| = 2 * max (y + w) 0 - (y + w) by grind]
  rw [integral_sub (j.pos_part.const_mul 2) j, integral_const_mul, integral_shift, integral_const, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) p.le

theorem Converges.conv (h : Converges l μ μ') (k : Converges l ν ν') (w) :
    Tendsto (fun n => Build.positivePartIntegral (μ n ∗ ν n) w) l (𝓝 (Build.positivePartIntegral (μ' ∗ ν') w)) := tendsto_sub_nhds_zero_iff.1 <| by
  simpa [Measure.conv_comm μ'] using (h.conv_sub k w).add
    (k.conv_sub (ν := fun _ => μ') (ν' := μ') ⟨tendsto_const_nhds, tendsto_const_nhds, fun _ => tendsto_const_nhds⟩ w)

end GaussianFoundations.Cat.Build

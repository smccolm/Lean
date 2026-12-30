-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Flag.MonotoneFunctions

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
/-- Conditions for integrals with fields `integrable`, `eq`. See `Flag.Integrates.le`. -/
structure Integrates (g : ℝ → ℝ) (v : ℝ) : Prop where
  integrable : Integrable g
  eq : ∫ t, g t = v

namespace Integrates
variable {f g : ℝ → ℝ} {u v : ℝ}

theorem add (h : Integrates f u) (h' : Integrates g v) : Integrates (fun t => f t + g t) (u + v) :=
  ⟨h.1.add h'.1, by rw [integral_add h.1 h'.1, h.2, h'.2]⟩
theorem sub (h : Integrates f u) (h' : Integrates g v) : Integrates (fun t => f t - g t) (u - v) :=
  ⟨h.1.sub h'.1, by rw [integral_sub h.1 h'.1, h.2, h'.2]⟩
theorem mul (h : Integrates f u) (c : ℝ) : Integrates (fun t => c * f t) (c * u) := ⟨h.1.const_mul c, by rw [integral_const_mul, h.2]⟩
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {u : ι → ℝ} (h : ∀ i, Integrates (f i) (u i)) :
    Integrates (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, u i) :=
  ⟨integrable_finsetSum _ fun i _ => (h i).1, by rw [integral_finsetSum _ fun i _ => (h i).1]; simp only [(h _).2]⟩
theorem congr (h : Integrates f u) (e : ∀ t, f t = g t) (e' : u = v) : Integrates g v := funext e ▸ e' ▸ h
theorem le (h : Integrates f u) (h' : Integrates g v) (l : ∀ t, f t ≤ g t) : u ≤ v := h.2 ▸ h'.2 ▸ integral_mono h.1 h'.1 l
theorem unique (h : Integrates f u) (h' : Integrates g v) (e : ∀ t, f t = g t) : u = v := by rw [← h.2, ← h'.2, funext e]
theorem ae_eq (h : Integrates f u) (h' : Integrates g v) (l : ∀ t, f t ≤ g t) (e : v ≤ u) : ∀ᵐ t, f t = g t :=
  (integral_eq_iff_of_ae_le h.1 h'.1 (.of_forall l)).1 (by rw [h.2, h'.2]; exact (h.le h' l).antisymm e)
theorem zero : Integrates (fun _ => 0) 0 := ⟨by simp, by simp⟩
theorem on {S : Set ℝ} (h : Integrates f u) (m : MeasurableSet S) (e : ∀ t, f t = S.indicator g t) : IntegrableOn g S ∧ ∫ t in S, g t = u :=
  have h := h.congr e rfl
  ⟨(integrable_indicator_iff m).1 h.1, integral_indicator (f := g) m ▸ h.2⟩

end Integrates

section
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P] {X Z f : Ω → ℝ}

theorem integrates_swap {k : Ω → ℝ → ℝ} (m : Measurable fun p : Ω × ℝ => k p.1 p.2) (mf : Measurable f) (pos : ∀ ω t, 0 ≤ k ω t)
    (h : ∀ ω, Integrates (k ω) (X ω)) (i : Integrable (fun ω => f ω * X ω) P) :
    Integrates (fun t => ∫ ω, f ω * k ω t ∂P) (∫ ω, f ω * X ω ∂P) := by
  have : Integrable (Function.uncurry fun ω t => f ω * k ω t) (P.prod volume) := by
    refine (integrable_prod_iff ((mf.comp measurable_fst).mul m).aestronglyMeasurable).2
      ⟨.of_forall fun ω => (h ω).1.const_mul (f ω), i.norm.congr (.of_forall fun ω => ?_)⟩
    simp [abs_of_nonneg (pos _ _), integral_const_mul, (h ω).2, Integrates.zero.le (h ω) (pos ω)]
  exact ⟨this.integral_prod_right, by rw [← integral_integral_swap this]; simp only [integral_const_mul, (h _).2]⟩

theorem integrates_between (mX : Measurable X) (mZ : Measurable Z) (mf : Measurable f) (i : Integrable (fun ω => f ω * max (X ω - Z ω) 0) P) :
    Integrates (fun t => ∫ ω in {ω | t ≤ X ω ∧ Z ω < t}, f ω ∂P) (∫ ω, f ω * max (X ω - Z ω) 0 ∂P) := by
  refine (integrates_swap (k := fun ω => (Ioc (Z ω) (X ω)).indicator fun _ => 1) ?_ mf (fun _ => indicator_nonneg (by simp))
    (fun ω => ⟨by simp [integrable_indicator_iff], by simp⟩) i).congr (fun t => ?_) rfl
  · simp only [indicator_apply, mem_Ioc]; exact Measurable.ite (by measurability) measurable_const measurable_const
  · rw [← integral_indicator (by measurability)]; simp [indicator_apply, and_comm]

theorem integrates_layers (mX : Measurable X) (mf : Measurable f) (i : Integrable f P) (i' : Integrable (fun ω => f ω * X ω) P) :
    Integrates (fun t => (∫ ω in {ω | t ≤ X ω}, f ω ∂P) - if t ≤ 0 then ∫ ω, f ω ∂P else 0) (∫ ω, f ω * X ω ∂P) := by
  have j {Z : Ω → ℝ} (m : Measurable Z) (h : ∀ ω, |Z ω| ≤ |X ω|) : Integrable (fun ω => f ω * Z ω) P :=
    i'.mono (mf.mul m).aestronglyMeasurable (.of_forall fun ω => by simp only [norm_mul]; gcongr; exact h ω)
  have j1 := j (Z := fun ω => max (X ω - 0) 0) (by fun_prop) (by grind)
  have j2 := j (Z := fun ω => max (0 - X ω) 0) (by fun_prop) (by grind)
  refine ((integrates_between mX measurable_const mf j1).sub (integrates_between measurable_const mX mf j2)).congr (fun t => ?_) ?_
  · split_ifs with h
    · rw [← integral_add_compl (s := {ω | t ≤ X ω}) (by measurability) i]; simp [h, h.not_gt, compl_def]
    · simp [h, not_le.1 h]
  · rw [← integral_sub j1 j2]; simp [← mul_sub]

theorem integral_posPart_sq (mX : Measurable X) (i : MemLp X 2 P) : IntegrableOn (fun a => ∫ ω, max (X ω - a) 0 ∂P) (Ioi 0) ∧
    ∫ a in Ioi 0, ∫ ω, max (X ω - a) 0 ∂P = (∫ ω, max (X ω) 0 ^ 2 ∂P) / 2 := by
  have e (x : ℝ) : (Ioi 0).indicator (fun a => max (x - a) 0) = (Ioc 0 (max x 0)).indicator (max x 0 - ·) := by
    ext a; simp only [indicator_apply]; grind
  refine ((integrates_swap (P := P) (f := fun _ => 1) (X := fun ω => max (X ω) 0 ^ 2 / 2) (k := fun ω => (Ioi 0).indicator fun a => max (X ω - a) 0)
    ?_ measurable_const (fun _ => indicator_nonneg (by simp)) (fun ω => ?_) ((i.pos_part.integrable_sq.div_const 2).const_mul 1)).congr
    (fun _ => rfl) (by simp [integral_div])).on measurableSet_Ioi fun t => ?_
  · simp only [indicator_apply, mem_Ioi]; exact Measurable.ite (by measurability) (by fun_prop) measurable_const
  · rw [e]; refine ⟨(integrable_indicator_iff measurableSet_Ioc).2 (Continuous.integrableOn_Ioc (by fun_prop)), ?_⟩
    rw [integral_indicator measurableSet_Ioc, ← intervalIntegral.integral_of_le (by simp), intervalIntegral.integral_comp_sub_left fun x => x]; simp
  · by_cases h : 0 < t <;> simp [h]

theorem integral_sq_eq (mX : Measurable X) (i : MemLp X 2 P) :
    IntegrableOn (fun a => ∫ ω, max (X ω - a) 0 ∂P + ∫ ω, max (-X ω - a) 0 ∂P) (Ioi 0) ∧
    ∫ ω, X ω ^ 2 ∂P = 2 * ∫ a in Ioi 0, (∫ ω, max (X ω - a) 0 ∂P + ∫ ω, max (-X ω - a) 0 ∂P) := by
  have h := integral_posPart_sq mX i
  have h' := integral_posPart_sq (X := fun ω => -X ω) mX.neg i.neg
  refine ⟨h.1.add h'.1, ?_⟩
  rw [integral_add h.1 h'.1, h.2, h'.2, ← add_div, mul_div_cancel₀ _ two_ne_zero, ← integral_add i.pos_part.integrable_sq i.neg_part.integrable_sq]
  congr 1; ext ω; obtain h | h := le_total (X ω) 0 <;> simp [h]

end

variable (y z : Flag α) {c : ℝ}

theorem integrates_excess₂ : Integrates (fun t => exc (y t) (z t)) (∫ p, max (p.1 - p.2) 0 ∂joint y z) := by
  simpa using integrates_between (P := joint y z) (f := fun _ => 1) measurable_fst measurable_snd measurable_const
    (((memLp_sub y z).integrable one_le_two).pos_part.const_mul 1)

theorem integrates_excess_shift (a : ℝ) : Integrates (fun t => exc (y (t + a)) (z t)) (∫ p, max (p.1 - p.2 - a) 0 ∂joint y z) :=
  (integrates_excess₂ (y.shift (-a)) (z.shift 0)).congr (by simp) (by rw [shift, shift, integral_joint_comp _ _ _ _ _]; congr! 3; ring)

theorem integrates_excess_swap : Integrates (fun t => exc (z t) (y t)) (∫ p, max (-(p.1 - p.2)) 0 ∂joint y z) := by
  simpa [integral_swap y z] using integrates_excess₂ z y

theorem integrates_rk_sub : Integrates (fun t => rk (y t) - rk (z t)) (y.mean - z.mean) := by
  have i := (memLp_sub y z).integrable one_le_two
  refine ((integrates_excess₂ y z).sub (integrates_excess_swap y z)).congr (fun t => by linarith [excess_swap₂ (y t) (z t)]) ?_
  simp only [← integral_sub i.pos_part i.neg_part, max_zero_sub_max_neg_zero_eq_self]
  simp [integral_sub (integrable_fst y z) (integrable_snd y z)]

theorem integrates_abs : Integrates (fun t => dist (y t) (z t)) (∫ p, |p.1 - p.2| ∂joint y z) := by
  have i := (memLp_sub y z).integrable one_le_two
  refine ((integrates_excess₂ y z).add (integrates_excess_swap y z)).congr (fun t => rfl) ?_
  simp only [← integral_add i.pos_part i.neg_part, max_zero_add_max_neg_zero_eq_abs_self]

theorem mean_sup : (y ⊔ z).mean = z.mean + ∫ p, max (p.1 - p.2) 0 ∂joint y z := by
  rw [(integrates_excess₂ y z).unique (integrates_rk_sub (y ⊔ z) z) fun _ => rfl]; ring

theorem integral_joint_const (c : ℝ) (f : ℝ × ℝ → ℝ) (hf : Measurable f := by fun_prop) : ∫ p, f p ∂joint y (const c) = ∫ x, f (x, c) ∂y.law := by
  simpa using integral_joint_comp_self y .id (.const c) f

theorem integral_above (a : ℝ) : IntegrableOn (fun t => rk (y t)) (Ioi a) ∧ ∫ t in Ioi a, rk (y t) = ∫ x, max (x - a) 0 ∂y.law :=
  ((integrates_excess₂ y (const a)).congr (fun _ => rfl) (integral_joint_const y a _)).on measurableSet_Ioi fun t => by
    by_cases h : t ≤ a <;> simp [const_apply, indicator_apply, h]

theorem integral_below (a : ℝ) : IntegrableOn (fun t => rk (⊤ : α) - rk (y t)) (Iic a) ∧
    ∫ t in Iic a, (rk (⊤ : α) - rk (y t)) = ∫ x, max (a - x) 0 ∂y.law :=
  ((integrates_excess_swap y (const a)).congr (fun _ => rfl) (by rw [integral_joint_const y a _]; simp)).on measurableSet_Iic fun t => by
    by_cases h : t ≤ a <;> simp [const_apply, exc, h]

instance instMetricSpace : MetricSpace (Flag α) where
  dist y z := ∫ p, |p.1 - p.2| ∂joint y z
  dist_self y := (integrates_abs y y).unique .zero (by simp)
  dist_comm y z := (integrates_abs y z).unique (integrates_abs z y) fun _ => dist_comm ..
  dist_triangle x y z := (integrates_abs x z).le ((integrates_abs x y).add (integrates_abs y z)) fun _ => dist_triangle ..
  eq_of_dist_eq_zero {y z} h := eq_of_ae <|
    ((integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _) ((memLp_sub y z).integrable one_le_two).abs).1 h).mono (by simp [sub_eq_zero])

theorem dist_def : dist y z = ∫ p, |p.1 - p.2| ∂joint y z := rfl
theorem integrates_dist : Integrates (fun t => dist (y t) (z t)) (dist y z) := integrates_abs y z

theorem dist_eq_inf : dist y z = y.mean + z.mean - 2 * (y ⊓ z).mean := by
  rw [(integrates_dist y z).unique ((integrates_rk_sub y (y ⊓ z)).add (integrates_rk_sub z (y ⊓ z))) (by simp [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, inf_comm])]; ring

protected theorem dist_of_le {y z : Flag α} (h : y ≤ z) : dist y z = z.mean - y.mean := by rw [dist_eq_inf, inf_eq_left.2 h]; ring
theorem le_shift (h : 0 ≤ c) : y ≤ y.shift c := le_def.2 fun t => by rw [shift_apply]; gcongr; linarith

theorem dist_le_of_le_shift {y z : Flag α} (h : 0 ≤ c) (l : y ≤ z.shift c) : dist y z ≤ 2 * c * rk (⊤ : α) + z.mean - y.mean := by
  have := dist_triangle_right y z (z.shift c)
  rw [Flag.dist_of_le l, Flag.dist_of_le (z.le_shift h), mean_shift] at this; linarith

theorem abs_mean_sub_le : |y.mean - z.mean| ≤ dist y z := by
  rw [dist_eq_inf, abs_le]; constructor <;> linarith [mean_mono (inf_le_left : y ⊓ z ≤ y), mean_mono (inf_le_right : y ⊓ z ≤ z)]

theorem dist_sq_le : dist y z ^ 2 ≤ rk (⊤ : α) * d2 y z ^ 2 := sq_le_of_quad fun t => by
  have i := (memLp_sub y z).integrable_sq
  have := integral_mono (((memLp_sub y z).integrable one_le_two).abs.const_mul (2 * t)) (i.add (integrable_const (t ^ 2)))
    fun p => by simpa [add_comm] using two_mul_le_add_sq t |p.1 - p.2|
  simp only [integral_const_mul, integral_add' i (integrable_const _), ← dist_def, ← d2_sq_eq_integral, integral_const, joint_univ, smul_eq_mul] at this
  linarith

theorem dist_comp {φ : ℝ → ℝ} (h : Score φ) : dist (y.comp φ h) y = ∫ x, |φ x - x| ∂y.law := by
  simpa [dist_def] using integral_joint_comp_self y h .id fun p => |p.1 - p.2|
@[simp] theorem dist_shift (c : ℝ) : dist (y.shift c) (z.shift c) = dist y z := by
  rw [dist_def, shift, shift, integral_joint_comp _ _ _ _ _]; simp [dist_def]
protected theorem dist_smul (h : 0 ≤ c) : dist (c • y) (c • z) = c * dist y z := by
  rw [dist_def, smul_eq _ h, smul_eq _ h, integral_joint_comp _ _ _ _ _]; simp [dist_def, ← mul_sub, integral_const_mul, h]

/-- `∫ s, (rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0)`, as used in `Flag.meanOn_top`, `Flag.meanOn_bot`. -/
def meanOn (Z : α) : ℝ := ∫ s, (rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0)

theorem integrates_restrict (t : ℝ) :
    Integrates (fun s => rk (y s ⊓ z t) - if s ≤ 0 then rk (z t) else 0) (∫ p in {p | t ≤ p.2}, p.1 ∂joint y z) := by
  refine (integrates_layers (P := (joint y z).restrict {p | t ≤ p.2}) (f := fun _ => 1) measurable_fst measurable_const (integrable_const _)
    ((integrable_fst y z).restrict.const_mul 1)).congr (fun s => ?_) (by simp)
  simp only [integral_const, measureReal_restrict_apply_univ]
  rw [measureReal_restrict_apply (by measurability), ← ofPred_and]; simp

theorem integrates_meanOn (Z : α) : Integrates (fun s => rk (y s ⊓ Z) - if s ≤ 0 then rk Z else 0) (y.meanOn Z) :=
  ⟨by simpa [ind_apply, one_pos.not_ge] using (integrates_restrict y (ind Z) 1).1, rfl⟩

theorem integrates_mean : Integrates (fun s => rk (y s) - if s ≤ 0 then rk (⊤ : α) else 0) y.mean := by
  simpa [Flag.zero_apply, apply_ite rk] using integrates_rk_sub y 0

theorem meanOn_step (t : ℝ) : y.meanOn (z t) = ∫ p in {p | t ≤ p.2}, p.1 ∂joint y z := (integrates_restrict y z t).2
@[simp] theorem meanOn_top : y.meanOn ⊤ = y.mean := (y.integrates_meanOn ⊤).unique y.integrates_mean (by simp)
@[simp] theorem meanOn_bot : y.meanOn ⊥ = 0 := by simp [meanOn]

theorem integrates_pair : Integrates (fun t => y.meanOn (z t) - if t ≤ 0 then y.mean else 0) (pair y z) := by
  simpa [meanOn_step, pair] using integrates_layers measurable_snd measurable_fst (integrable_fst y z) (integrable_mul y z)

@[simp] theorem pair_ind (Z : α) : pair y (ind Z) = y.meanOn Z := by
  simpa using ((integrates_pair y (ind Z)).on (S := Ioc 0 1) (g := fun _ => y.meanOn Z) measurableSet_Ioc fun t => by
    simp only [ind_apply, apply_ite y.meanOn, meanOn_top, meanOn_bot, indicator_apply]; grind).2.symm

@[simp] theorem meanOn_ind (Y Z : α) : (ind Y).meanOn Z = rk (Y ⊓ Z) := by
  simpa using ((integrates_meanOn (ind Y) Z).on (S := Ioc 0 1) (g := fun _ => rk (Y ⊓ Z)) measurableSet_Ioc fun t => by
    by_cases h : t ≤ 0 <;> by_cases h' : t ≤ 1 <;> simp [ind_apply, indicator_apply, h, h']).2.symm

@[simp] theorem mean_ind (Y : α) : (ind Y).mean = rk Y := by simpa using meanOn_ind Y ⊤
@[simp] theorem meanOn_const (c : ℝ) (Z : α) : (const c).meanOn Z = c * rk Z := by rw [← pair_ind, pair_const_left, mean_ind]
@[simp] theorem meanOn_zero (Z : α) : meanOn 0 Z = 0 := by simpa using meanOn_const 0 Z

theorem integrates_covOn (Z : α) :
    Integrates (fun s => rk (⊤ : α) * rk (y s ⊓ Z) - rk (y s) * rk Z) (rk (⊤ : α) * y.meanOn Z - y.mean * rk Z) :=
  (((y.integrates_meanOn Z).mul (rk (⊤ : α))).sub (y.integrates_mean.mul (rk Z))).congr (fun t => by split_ifs <;> ring) (by ring)

theorem integrates_cov : Integrates (fun t => rk (⊤ : α) * y.meanOn (z t) - y.mean * rk (z t)) (rk (⊤ : α) * pair y z - y.mean * z.mean) :=
  (((integrates_pair y z).mul (rk (⊤ : α))).sub (z.integrates_mean.mul y.mean)).congr (fun t => by split_ifs <;> ring) rfl

theorem hoeffding : ∫ t, ∫ s, (rk (⊤ : α) * rk (y s ⊓ z t) - rk (y s) * rk (z t)) = rk (⊤ : α) * pair y z - y.mean * z.mean := by
  simp only [(y.integrates_covOn _).2, (integrates_cov y z).2]

end GaussianFoundations.Flag

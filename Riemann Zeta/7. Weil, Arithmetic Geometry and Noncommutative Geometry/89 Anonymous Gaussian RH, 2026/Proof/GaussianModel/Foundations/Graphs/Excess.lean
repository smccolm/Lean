-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Places.Values
import GaussianModel.Foundations.Places.Length

noncomputable section
namespace GaussianFoundations.Graphs
open Lin.Sub Sheaf Places MeasureTheory Set Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {X X' Y Y' : L.Sub ι} {J J' : L.Place → ℝ} {a b : ℝ}

/-- `Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v a - rk Y`, as used in `Graphs.excessAtDepth_le`, `Graphs.excessAtDepth_swap`. -/
def excessAtDepth (X Y : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := Nat.card ι - tailOf (.fst + .snd) (X.prod Y) v a - rk Y

/-- `∫ b in Ioc 0 a, excessAtDepth X Y v b`, as used in `Graphs.excessUpToDepth_le`, `Graphs.excessUpToDepth_mul`. -/
def excessUpToDepth (X Y : L.Sub ι) (v : L.Place) (a : ℝ) : ℝ := ∫ b in Ioc 0 a, excessAtDepth X Y v b

/-- `∫ v, excessUpToDepth X Y v (J v)`, as used in `Graphs.excMod_eq`, `Graphs.excMod_le`. -/
def excMod (J : L.Place → ℝ) (X Y : L.Sub ι) : ℝ := ∫ v, excessUpToDepth X Y v (J v)

theorem excAt_eq (h : Bdl X) (h' : Bdl Y) (v a) : excessAtDepth X Y v a = Nat.card ι - tail (sheaf X ⊔ sheaf Y) v a - rk Y := by
  rw [excessAtDepth, tailOf_eq _ (Bdl.prod h h'), sheaf_prod h h', ← Lin.Sub.sup_eq_map]

theorem excessAt_le_excess (X Y : L.Sub ι) (v a) : excessAtDepth X Y v a ≤ exc X Y := by
  have := le_tailOf (.fst + .snd) (X.prod Y) v a
  rw [← Lin.Sub.sup_eq_map] at this; unfold excessAtDepth exc; linarith

theorem excess_val_le_excessAt (X Y : L.Sub ι) (v a) : exc (val v X) (val v Y) ≤ excessAtDepth X Y v a := by
  have := tailOf_le_val (.fst + .snd) (X.prod Y) v a
  rw [Lax.map_prod, ← Lin.Sub.sup_eq_map] at this; simp only [excessAtDepth, exc, Spec.rk_eq]; linarith

theorem ae_excAt_zero (X Y : L.Sub ι) : ∀ᵐ v, excessAtDepth X Y v 0 = exc (val v X) (val v Y) :=
  (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v h => by simp [excessAtDepth, h, exc, ← Lin.Sub.sup_eq_map]

@[simp] theorem excAt_nonneg (X Y : L.Sub ι) (v a) : 0 ≤ excessAtDepth X Y v a := (exc_nonneg ..).trans (excess_val_le_excessAt ..)

theorem monotone_excAt (X Y : L.Sub ι) (v) : Monotone (excessAtDepth X Y v) := fun a b l => by
  unfold excessAtDepth; linarith [antitone_tailOf (.fst + .snd) (X.prod Y) v l]

theorem continuousWithinAt_excessAtDepth (X Y : L.Sub ι) (v a) : ContinuousWithinAt (excessAtDepth X Y v) (Ici a) a :=
  ((continuousWithinAt_tailOf ..).const_sub _).sub_const _

theorem excessAtDepth_of_nonpos (X Y : L.Sub ι) (v) (h : a ≤ 0) : excessAtDepth X Y v a = excessAtDepth X Y v 0 := by simp only [excessAtDepth, tailOf, tail_of_nonpos h]

theorem excessAtDepth_le (X Y X' Y' : L.Sub ι) (v a) : excessAtDepth X Y v a ≤ excessAtDepth X' Y' v a + (exc X X' + exc Y' Y) := by
  have := tailOf_le (.fst + .snd) (X'.prod Y') (X.prod Y) v a
  rw [excess_prod₂] at this; unfold excessAtDepth; linarith [excess_swap₂ Y Y']

theorem lipschitz_excessAtDepth (v a) : LipschitzWith 2 fun p : L.Sub ι × L.Sub ι => excessAtDepth p.1 p.2 v a := .of_le_add_mul _ fun p q => by
  rw [Prod.dist_eq]; push_cast
  linarith [excessAtDepth_le p.1 p.2 q.1 q.2 v a, excess_le_dist₂ p.1 q.1, excess_le_dist₂ q.2 p.2, dist_comm q.2 p.2,
    le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]

@[fun_prop] theorem continuous_excAt {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) (v a) :
    Continuous fun t => excessAtDepth (X t) (Y t) v a := (lipschitz_excessAtDepth v a).continuous.comp₂ h h'

theorem excessAtDepth_swap (X Y : L.Sub ι) (v a) : excessAtDepth Y X v a = excessAtDepth X Y v a + rk Y - rk X := by
  refine (Degrees.dense.prod Degrees.dense).induction (P := fun p : L.Sub ι × L.Sub ι => excessAtDepth p.2 p.1 v a = excessAtDepth p.1 p.2 v a + rk p.2 - rk p.1)
    (fun p h => ?_) (isClosed_eq (by fun_prop) (by fun_prop)) (X, Y)
  rw [excAt_eq h.1 h.2, excAt_eq h.2 h.1, sup_comm]; ring

@[fun_prop] theorem measurable_excessAtDepth {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => excessAtDepth X Y (v x) (a x) := by unfold excessAtDepth; fun_prop

theorem integrableOn_excessAtDepth (X Y : L.Sub ι) (v a b) : IntegrableOn (excessAtDepth X Y v) (Ioc a b) := (monotone_excAt X Y v).intervalIntegrable.1

@[fun_prop] theorem measurable_excessUpToDepth {α : Type*} [MeasurableSpace α] {v : α → L.Place} {a : α → ℝ} (hv : Measurable v) (ha : Measurable a) :
    Measurable fun x => excessUpToDepth X Y (v x) (a x) := by
  simp only [excessUpToDepth, ← integral_indicator measurableSet_Ioc]
  exact (Measurable.stronglyMeasurable (f := {p : α × ℝ | 0 < p.2 ∧ p.2 ≤ a p.1}.indicator fun p => excessAtDepth X Y (v p.1) p.2)
    (.indicator (by fun_prop) (by measurability))).integral_prod_right'.measurable

@[simp] theorem excessUpToDepth_nonneg (X Y : L.Sub ι) (v a) : 0 ≤ excessUpToDepth X Y v a := integral_nonneg fun _ => excAt_nonneg ..
theorem excessUpToDepth_of_nonpos (X Y : L.Sub ι) (v) (h : a ≤ 0) : excessUpToDepth X Y v a = 0 := by simp [excessUpToDepth, h]
@[simp] theorem excessUpToDepth_zero (X Y : L.Sub ι) (v) : excessUpToDepth X Y v 0 = 0 := by simp [excessUpToDepth]

theorem monotone_excessUpToDepth (X Y : L.Sub ι) (v) : Monotone (excessUpToDepth X Y v) := fun _ _ l =>
  setIntegral_mono_set (integrableOn_excessAtDepth ..) (.of_forall fun _ => excAt_nonneg ..) (Ioc_subset_Ioc_right l).eventuallyLE

theorem excessUpToDepth_le_mul (X Y : L.Sub ι) (v) (h : 0 ≤ a) : excessUpToDepth X Y v a ≤ a * excessAtDepth X Y v a :=
  (setIntegral_mono_on (integrableOn_excessAtDepth ..) (integrable_const _) measurableSet_Ioc fun _ m => monotone_excAt X Y v m.2).trans (by simp [h])

theorem excessUpToDepth_le (X Y X' Y' : L.Sub ι) (v) (h : 0 ≤ a) : excessUpToDepth X Y v a ≤ excessUpToDepth X' Y' v a + (exc X X' + exc Y' Y) * a := by
  refine (integral_mono (integrableOn_excessAtDepth ..) (Integrable.add (integrableOn_excessAtDepth ..) (integrable_const _)) (excessAtDepth_le X Y X' Y' v)).trans ?_
  rw [integral_add' (integrableOn_excessAtDepth ..) (integrable_const _)]; simp [excessUpToDepth, h, mul_comm]

@[fun_prop] theorem continuous_excessUpToDepth {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} {a : T → ℝ} (h : Continuous X) (h' : Continuous Y)
    (ha : Continuous a) (v) : Continuous fun t => excessUpToDepth (X t) (Y t) v (a t) := by
  have e (X Y : L.Sub ι) a : excessUpToDepth X Y v a = ∫ b in 0..max a 0, excessAtDepth X Y v b := by
    obtain l | l := le_total a 0 <;> simp [excessUpToDepth, l, intervalIntegral.integral_of_le]
  have : Continuous fun p : (L.Sub ι × L.Sub ι) × ℝ => ∫ b in 0..p.2, excessAtDepth p.1.1 p.1.2 v b := continuous_iff_continuousAt.2 fun ⟨p, b⟩ =>
    intervalIntegral.continuousAt_parametric_primitive_of_dominated (F := fun p : L.Sub ι × L.Sub ι => excessAtDepth p.1 p.2 v) (fun _ => Nat.card ι)
      (-|b| - 1) (|b| + 1) (fun _ => (monotone_excAt ..).measurable.aestronglyMeasurable)
      (.of_forall fun p => .of_forall fun a => (Real.norm_of_nonneg (by simp)).trans_le ((excessAt_le_excess ..).trans ((excess_le_rk₂ ..).trans (rk_le_card _))))
      intervalIntegrable_const (.of_forall fun _ => Continuous.continuousAt (by fun_prop)) (by grind) (by grind) (by simp)
  simp only [e]; exact this.comp₂ (h.prodMk h') (ha.max continuous_const)

theorem hasDerivWithinAt_excessUpToDepth (X Y : L.Sub ι) (v) (h : 0 ≤ a) : HasDerivWithinAt (excessUpToDepth X Y v) (excessAtDepth X Y v a) (Ici a) a :=
  (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (t := Ioi a) (monotone_excAt X Y v).intervalIntegrable
    (monotone_excAt X Y v).measurable.stronglyMeasurable.stronglyMeasurableAtFilter
    ((continuousWithinAt_excessAtDepth X Y v a).mono Ioi_subset_Ici_self)).congr_of_mem
    (fun _ m => (intervalIntegral.integral_of_le (h.trans m)).symm) (le_refl a)

theorem excessUpToDepth_mul (X Y : L.Sub ι) (v) (h : 0 < b) (a) : excessUpToDepth X Y v (b * a) = b * ∫ x in Ioc 0 a, excessAtDepth X Y v (b * x) := by
  obtain l | l := le_total a 0
  · simp [excessUpToDepth, l, mul_nonpos_of_nonneg_of_nonpos h.le l]
  · rw [excessUpToDepth, ← intervalIntegral.integral_of_le l, ← intervalIntegral.integral_of_le (by positivity)]; simp

theorem excTo_eq (h : Bdl X) (h' : Bdl Y) (v) (ha : 0 ≤ a) : excessUpToDepth X Y v a = lenTo (sheaf X ⊔ sheaf Y) v a - rk Y * a := by
  simp only [excessUpToDepth, excAt_eq h h']
  rw [integral_sub (integrableOn_sub_tail ..) (integrable_const _)]; simp [lenTo, ha, mul_comm]

theorem integrable_excessUpToDepth (X Y : L.Sub ι) (h : Integrable J) : Integrable fun v => excessUpToDepth X Y v (J v) := by
  refine (h.abs.mul_const (exc X Y)).mono' ?_ (.of_forall fun v => ?_)
  · exact ((measurable_excessUpToDepth measurable_fst measurable_snd).comp_aemeasurable (aemeasurable_id.prodMk h.aemeasurable)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by simp)]
    exact (monotone_excessUpToDepth X Y v (le_abs_self _)).trans ((excessUpToDepth_le_mul X Y v (by simp)).trans (by gcongr; apply excessAt_le_excess))

@[simp] theorem excMod_nonneg (J) (X Y : L.Sub ι) : 0 ≤ excMod J X Y := integral_nonneg fun _ => excessUpToDepth_nonneg ..

theorem excMod_congr (h : J =ᵐ[volume] J') (X Y : L.Sub ι) : excMod J X Y = excMod J' X Y := integral_congr_ae (h.mono fun _ e => by simp only [e])

theorem excMod_mono_left (h : Integrable J') (l : J ≤ᵐ[volume] J') (X Y : L.Sub ι) : excMod J X Y ≤ excMod J' X Y :=
  integral_mono_of_nonneg (.of_forall fun _ => excessUpToDepth_nonneg ..) (integrable_excessUpToDepth X Y h) (l.mono fun v l => monotone_excessUpToDepth X Y v l)

variable (hJ : Integrable J) (h0 : 0 ≤ᵐ[volume] J)
include hJ h0

theorem excMod_eq (h : Bdl X) (h' : Bdl Y) : excMod J X Y = lenMod J (sheaf X ⊔ sheaf Y) - rk Y * ∫ v, J v := by
  rw [← integral_const_mul, lenMod, ← integral_sub (integrable_lenTo _ hJ) (hJ.const_mul _)]
  exact integral_congr_ae (h0.mono fun v => excTo_eq h h' v)

theorem excMod_le (X Y X' Y' : L.Sub ι) : excMod J X Y ≤ excMod J X' Y' + (exc X X' + exc Y' Y) * ∫ v, J v := by
  rw [← integral_const_mul, excMod, excMod, ← integral_add (integrable_excessUpToDepth _ _ hJ) (hJ.const_mul _)]
  exact integral_mono_ae (integrable_excessUpToDepth _ _ hJ) ((integrable_excessUpToDepth _ _ hJ).add (hJ.const_mul _)) (h0.mono fun v => excessUpToDepth_le X Y X' Y' v)

theorem excMod_mono (l : X ≤ X') (l' : Y' ≤ Y) : excMod J X Y ≤ excMod J X' Y' := by
  simpa [excess_eq_zero₂.2 l, excess_eq_zero₂.2 l'] using excMod_le hJ h0 X Y X' Y'

theorem excMod_le_exc_mul_integral (X Y : L.Sub ι) : excMod J X Y ≤ exc X Y * ∫ v, J v := by
  rw [mul_comm, ← integral_mul_const]
  exact integral_mono_ae (integrable_excessUpToDepth _ _ hJ) (hJ.mul_const _) (h0.mono fun v h =>
    (excessUpToDepth_le_mul X Y v h).trans (mul_le_mul_of_nonneg_left (excessAt_le_excess ..) h))

theorem continuous_excMod {T : Type*} [TopologicalSpace T] {X Y : T → L.Sub ι} (h : Continuous X) (h' : Continuous Y) :
    Continuous fun t => excMod J (X t) (Y t) := by
  refine (LipschitzWith.of_le_add_mul' (f := fun p : L.Sub ι × L.Sub ι => excMod J p.1 p.2) (2 * ∫ v, J v) fun p q => ?_).continuous.comp₂ h h'
  have : exc p.1 q.1 + exc q.2 p.2 ≤ 2 * dist p q := by
    rw [Prod.dist_eq]
    linarith [excess_le_dist₂ p.1 q.1, excess_le_dist₂ q.2 p.2, dist_comm q.2 p.2, le_max_left (dist p.1 q.1) (dist p.2 q.2), le_max_right (dist p.1 q.1) (dist p.2 q.2)]
  nlinarith [excMod_le hJ h0 p.1 p.2 q.1 q.2, integral_nonneg_of_ae h0]

end GaussianFoundations.Graphs

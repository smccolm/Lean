import GaussianModel.Foundations.MovingDivisors.RegularDivisors.Convergence

noncomputable section
namespace GaussianFoundations.Vanishing
open Lin.Sub Sheaf Places Filter Topology MeasureTheory Set
open scoped ENNReal
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {F : L.Sheaf ι} {J J' : L.Place → ℝ}

theorem lenTo_smul_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (v) {a b : ℝ} (p : 0 ≤ a) (q : 0 ≤ b) :
    lenTo (I • F) v (a + b) ≤ Nat.card ι * lenTo I v a + lenTo F v b := by
  have := lenTo_nonneg I v a
  have := lenTo_nonneg F v b
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) this, ENNReal.ofReal_mul (by simp),
    ofReal_lenTo _ _ p, ofReal_lenTo _ _ q, ofReal_lenTo _ _ (add_nonneg p q), law_smul s, Measure.lintegral_conv (by fun_prop),
    ENNReal.ofReal_add p q]
  refine (lintegral_mono fun _ => lintegral_mono fun _ => add_tsub_add_le_tsub_add_tsub).trans_eq ?_
  simp only [lintegral_add_left measurable_const, lintegral_add_right _ measurable_const, lintegral_const, law_univ]
  rw [lintegral_mul_const _ (by fun_prop)]; simp [mul_comm]

theorem lenMod_smul_le {I : L.Sheaf Unit} (s : Sheaf.Apart I F) (i : Integrable J) (i' : Integrable J') (p : 0 ≤ᵐ[volume] J)
    (p' : 0 ≤ᵐ[volume] J') : lenMod (J + J') (I • F) ≤ Nat.card ι * lenMod J I + lenMod J' F := by
  have j := (integrable_lenTo I i).const_mul (Nat.card ι)
  rw [lenMod, lenMod, lenMod, ← integral_const_mul, ← integral_add j (integrable_lenTo F i')]
  exact integral_mono_of_nonneg (.of_forall (by simp)) (j.add (integrable_lenTo F i')) (p.mp (p'.mono fun v q p => lenTo_smul_le s v p q))

theorem lenMod_inf_le (i : Integrable J) (i' : Integrable J') (F G : L.Sheaf ι) : lenMod (J ⊔ J') (F ⊓ G) ≤ lenMod J F + lenMod J' G := by
  rw [lenMod, lenMod, lenMod, ← integral_add (integrable_lenTo F i) (integrable_lenTo G i')]
  refine integral_mono (integrable_lenTo _ (i.sup i')) ((integrable_lenTo F i).add (integrable_lenTo G i')) fun v => ?_
  obtain l | l := le_total (J v) (J' v)
  · exact le_add_of_nonneg_of_le (by simp) (lenTo_mono inf_le_right v (max_le l le_rfl))
  · exact le_add_of_le_of_nonneg (lenTo_mono inf_le_left v (max_le le_rfl l)) (by simp)

variable {I I' : ℕ → L.Sheaf Unit} (h : TendsTo I J) (h' : TendsTo I' J')
include h h'

theorem mul (s : ∀ n, Sheaf.Apart (I n) (I' n)) : TendsTo (fun n => I n * I' n) (J + J') where
  integrable := h.1.add h'.1
  nonneg := h'.2.mp (h.2.mono fun _ => add_nonneg)
  cork := by simpa only [sheafCorank_unit, rk_mul (s _), mul_one, sub_self] using (h.rk.mul h'.rk).const_sub 1
  lenMod := squeeze_zero (by simp) (fun n => lenMod_smul_le (s n) h.1 h'.1 h.2 h'.2) (by simpa using h.lenMod.add h'.lenMod)
  height := by simpa [height_mul (s _), integral_add h.1 h'.1] using (h'.rk.mul h.height).add (h.rk.mul h'.height)

theorem sup_inf : TendsTo (fun n => I n ⊔ I' n) (J ⊓ J') ∧ TendsTo (fun n => I n ⊓ I' n) (J ⊔ J') := by
  have i := h.1.inf h'.1
  have j := h.1.sup h'.1
  have l := h.lenMod.add h'.lenMod
  rw [add_zero] at l
  have c := squeeze_zero (f := fun n => sheafCorank (I n ⊔ I' n)) (by simp) (fun _ => sheafCorank_anti le_sup_left) h.cork
  have d : Tendsto (fun n => sheafCorank (I n ⊓ I' n)) atTop (𝓝 0) := by simpa [← cork_sup_add_cork_inf (I _)] using (h.cork.add h'.cork).sub c
  have a : Tendsto (fun n => lenMod (J ⊓ J') (I n ⊔ I' n)) atTop (𝓝 0) := squeeze_zero (by simp) (fun n => (lenMod_sup_le i ..).trans <|
    add_le_add (lenMod_mono_left h.1 (.of_forall fun _ => min_le_left ..) _) (lenMod_mono_left h'.1 (.of_forall fun _ => min_le_right ..) _)) l
  have b := squeeze_zero (by simp) (fun n => lenMod_inf_le h.1 h'.1 (I n) (I' n)) l
  have e : (∫ v, (J ⊓ J') v) + ∫ v, (J ⊔ J') v = (∫ v, J v) + ∫ v, J' v := by
    rw [← integral_add i j, ← integral_add h.1 h'.1]; simp
  constructor
  · have t := (h.height.add h'.height).sub (((d.const_sub 1).mul_const (∫ v, (J ⊔ J') v)).sub b)
    refine tendsTo_of_height_le i (h'.2.mp (h.2.mono fun _ => le_min)) c a (by convert t; linarith) fun n => ?_
    simp only [sheafCorank_unit]; linarith [add_le_height j (I n ⊓ I' n), hiddenDegree_nonneg (I n ⊓ I' n), height_sup_add_inf (I n) (I' n)]
  · have t := (h.height.add h'.height).sub (((c.const_sub 1).mul_const (∫ v, (J ⊓ J') v)).sub a)
    refine tendsTo_of_height_le j (h.2.mono fun _ => le_max_of_le_left) d b (by convert t; linarith) fun n => ?_
    simp only [sheafCorank_unit]; linarith [add_le_height i (I n ⊔ I' n), hiddenDegree_nonneg (I n ⊔ I' n), height_sup_add_inf (I n) (I' n)]

end GaussianFoundations.Vanishing

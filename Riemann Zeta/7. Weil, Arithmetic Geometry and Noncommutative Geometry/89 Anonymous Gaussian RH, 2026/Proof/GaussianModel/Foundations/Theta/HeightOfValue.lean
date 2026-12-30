-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.CountLimit

noncomputable section
namespace GaussianFoundations.Theta
open Finset Filter Topology MeasureTheory
open Ideles hiding Class
open scoped Classical
variable {K : Type} [Field K] [NumberField K] {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {C r : ℝ}

omit [Reductions L] in
theorem exists_best (p : 0 < r) (X : L.Sub Unit) : ∃ Y, (Bdl Y ∧ dist Y X ≤ r) ∧ ∀ Z, Bdl Z → dist Z X ≤ r → ht Y ≤ ht Z + 1 := by
  obtain ⟨Y, b, d⟩ := Degrees.dense.exists_dist_lt X p
  have : Nonempty {Y // Bdl Y ∧ dist Y X ≤ r} := ⟨Y, b, dist_comm X Y ▸ d.le⟩
  obtain ⟨Y, h⟩ := exists_lt_of_ciInf_lt (lt_add_one (⨅ Y : {Y // Bdl Y ∧ dist Y X ≤ r}, ht Y.1))
  refine ⟨Y, Y.2, fun Z b d => h.le.trans (add_le_add_left ?_ 1)⟩
  exact ciInf_le_of_le ⟨0, Set.forall_mem_range.2 fun Y => ht_nonneg Y.2.1⟩ ⟨Z, b, d⟩ le_rfl

variable (K) in
theorem reading_region_volume_pos : 0 < (law K).real {z | 2⁻¹ < ‖arch z‖} := by
  have p := volume_cube_pos K one_pos
  rw [law_real, show cube K 1 ∩ {z | 2⁻¹ < ‖arch z‖} = cube K 1 \ cube K 2⁻¹ by ext; simp +contextual [cube],
    measureReal_sdiff (cube_mono (by norm_num)) measurableSet_cube isCompact_cube.measure_ne_top, volume_cube (r := 2⁻¹) (by norm_num)]
  exact div_pos (sub_pos.2 (mul_lt_of_lt_one_left p (pow_lt_one₀ (by norm_num) (by norm_num) Module.finrank_pos.ne'))) p

namespace Test
variable (T : Test 𝓜) (B : Bubbles 𝓜 C) {x x' : Idele K} {m : ℕ}
include B

theorem exists_low (m0 : 0 < m) (l : inorm x ≤ 1) : ∃ f : Adele K → L.Sub Unit, IsStep f ∧ (∀ z, Bdl (f z)) ∧
    (∀ z, dist (f z) (T.val m x z) ≤ C / m) ∧ ∫ z, ht (f z) ∂law K ≤ (C * radiusSize K + 1) * (m / inorm x) := by
  have c := B.one_le
  have x0 := inorm_pos x
  choose f h best using exists_best (L := L) (r := C / m) (by positivity)
  refine ⟨_, (T.isStep_val m x).comp f, fun _ => (h _).1, fun _ => (h _).2, ?_⟩
  obtain ⟨i, e⟩ := integral_site x ((T.isStep_val m x).comp fun X => ht (f X)).integrable
  refine (e.ge.trans (mean_mono i (integrable_const (C * (radiusSize K / inorm x) * m + 1)) fun z z1 => ?_)).trans ?_
  swap
  · rw [integral_const, probReal_univ, one_smul]
    linear_combination (one_le_div x0).2 (l.trans (Nat.one_le_cast.2 m0))
  obtain ⟨Y, b, d, H⟩ := B.exists_low (T.line x z) m (isRadius l z) (div_pos (radiusSize_pos K) x0).le
  have := sum_le_sum (s := Ideles.box x z) (f := fun a => ht (f (T.val m x (site x z a))))
      (g := fun a => (if a ∈ (T.line x z).unmarkedPoints then (∑ i ∈ range m, ht (Y a i)) / m else 0) + 1) fun a k => by
    have e := (T.mem_unmarkedPoints_line (x := x) (z := z) (a := a)).trans (and_iff_right k)
    simp only [val, ← e, T.value_site]; split_ifs with r
    · grw [best _ _ (isBundle_stack (m := m) (b a)) (by grw [dist_stack, d a r]), ht_stack (b a)]
    · simpa using best ⊥ ⊥ Bdl.bot (by rw [dist_self]; positivity)
  rw [sum_add_distrib, sum_ite_mem, inter_eq_right.2 (by exact Line.unmarkedPoints_subset (T.line x z)), ← sum_div] at this
  grw [div_le_iff₀ (mod_cast card_pos.2 ⟨0, zero_mem_box.2 z1⟩), this, H]
  apply le_of_eq; simp [field]

theorem meanDist_liouville (m0 : 0 < m) (l : inorm x ≤ 1) (e : inorm x' = inorm x) {V : L.Div} (P : PosDiv V) :
    meanDist 0 (T.val m x') (T.val m x) ≤
      meanDist V (T.val m x') (T.val m x) + 4 * (C / m) + 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V := by
  obtain ⟨f, s, b, d, h⟩ := T.exists_low B m0 l
  obtain ⟨f', s', b', d', h'⟩ := T.exists_low B m0 (e.trans_le l)
  have near V := abs_le.1 ((abs_meanDist_sub (V := V) s' s (T.isStep_val m x') (T.isStep_val m x)).trans
    (add_le_add (meanDist_le fun z _ => d' z) (meanDist_le fun z _ => d z)))
  have i := (s.comp ht).integrable.const_mul 2
  have i' := (s'.comp ht).integrable.const_mul 2
  have j V := integrable_dist (V := V) s' s
  have := mean_mono (((j 0).sub' (j V)).const_mul (ddeg V)) (i'.fun_add i) fun z _ => by
    simpa only [dist_red_zero, distAt_eq P] using distAt_liouville P.nonneg (b' z) (b z)
  rw [integral_const_mul, integral_sub (j 0) (j V), integral_add i' i, integral_const_mul, integral_const_mul] at this
  have : meanDist 0 f' f - meanDist V f' f ≤ 4 * ((C * radiusSize K + 1) * (m / inorm x)) / ddeg V :=
    (le_div_iff₀' P.pos).2 (this.trans (by rw [e] at h'; linarith))
  linarith [(near 0).1, (near V).2]

end Test

theorem exists_apart [PrimeFacts K] [MarksSeparate 𝓜] (B : Bubbles 𝓜 C) {u : Idele K} (u1 : inorm u = 1) (ne : (u : Ideles.Class K) ≠ 1) :
    ∃ (T : Test 𝓜) (c : ℝ), 0 < c ∧ ∃ g > 0, ∀ᶠ m in atTop, g ∣ m → ∀ᶠ x in fine K, c ≤ meanDist 0 (T.val m (u * x)) (T.val m x) := by
  obtain ⟨c₀, p0, b₀, q0, sep⟩ := MarksSeparate.out (𝓜 := 𝓜) u u1 ne
  obtain ⟨c, c0, ec⟩ : ∃ c > 0, 5 * c = (law K).real {z | 2⁻¹ < ‖arch z‖} * c₀ :=
    ⟨_, div_pos (mul_pos (reading_region_volume_pos K) p0) (by simp), mul_div_cancel₀ _ (by simp)⟩
  obtain ⟨C', C0, cong⟩ := Test.exists_congruent B
  obtain ⟨g, g0, small⟩ := Real.exists_nat_pos_inv_lt (div_pos c0 C0)
  rw [lt_div_iff₀' C0] at small
  obtain ⟨b₁, q1, cong⟩ := cong g g0
  have C1 := B.one_le
  have d := density_pos K
  have r := radiusSize_pos K
  obtain ⟨h, h0, eh⟩ : ∃ h > 0, 4 * C * h = (g : ℝ)⁻¹ ^ 2 := ⟨(g : ℝ)⁻¹ ^ 2 / (4 * C), by positivity, by field⟩
  obtain ⟨b₂, q2, fits⟩ := Test.exists_fits 𝓜 h0
  obtain ⟨t, lt⟩ := (Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (lt_min q0 (lt_min q1 q2))).exists
  obtain ⟨w, w1, ew⟩ : ∃ w ≥ 1, h * density K * ((w - 1) / 2 * (C * h)) = 3 * (C * radiusSize K) :=
    ⟨6 * radiusSize K / (h ^ 2 * density K) + 1, le_add_of_nonneg_left (by positivity), by field⟩
  obtain ⟨T, sep⟩ := sep _ (Real.exp_pos (-(t + w)))
  refine ⟨T, c, c0, g, g0, ?_⟩
  filter_upwards [sep, eventually_gt_atTop 0, (tendsto_const_div_atTop_nhds_zero_nat C).eventually_le_const (by positivity : 0 < c / 4)]
  rintro _ sep m0 thick ⟨k, rfl⟩
  obtain ⟨a, big⟩ := ((eventually_cofinite.1 ((cong T).and ((fits T).and ((tendsto_log_pnorm.const_div_atTop
    (4 * (C * radiusSize K + 1) * g)).eventually_le_const c0)))).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [(tendsto_atTop_add_const_right _ (-(t + w)) tendsto_pos).eventually
    ((PrimeFacts.mertens (K := K) 2⁻¹ (by simp)).and (eventually_gt_atTop a)), tendsto_inorm.eventually_le_const one_pos] with x ⟨mass, far⟩ x1
  generalize ea : pos (x : Ideles.Class K) + -(t + w) = a' at *
  obtain ⟨S, eS⟩ := ((finite_log_le K (a' + w)).subset
    (t := {v | Real.log (pnorm v.1) ∈ Set.Ioc a' (a' + w)}) fun _ h => h.2).exists_finset_coe
  replace mass := (abs_le.1 (mass (a' + w) (by linarith))).1
  rw [← eS, primeMass, finsum_mem_coe_finset] at mass
  have window {p} (h : p ∈ S) : Real.log (pnorm p.1) ∈ Set.Ioc a' (a' + w) := eS.le h
  have good {p} (h : p ∈ S) := not_not.1 fun n => (big ⟨p.1, n, rfl⟩).not_gt (far.trans (window h).1)
  have moderate {p} (h : p ∈ S) : inorm (x / primeIdele p.1) ∈ Set.Icc (Real.exp (-(t + w))) (Real.exp (-t)) := by
    rw [inorm_eq_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    constructor <;> apply Real.exp_le_exp.2 <;> linarith [(window h).1, (window h).2]
  have le {v} (v1 : inorm v = 1) {p} (h : p ∈ S) : inorm (v * x / primeIdele p.1) ≤ min b₀ (min b₁ b₂) := by
    rw [mul_div_assoc, map_mul, v1, one_mul]; exact (moderate h).2.trans lt
  simp only [le_min_iff] at le
  have F {v} (v1 : inorm v = 1) {p} (h : p ∈ S) := (good h).2.1 _ (le v1 h).2.2
  let δ (v : Idele K) (p : DegOne K) := T.count g k (v * x / primeIdele p.1) - T.count g k (v * x) - C * h
  have total {v} (v1 : inorm v = 1) : h * density K * ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 * δ v p ≤ C * radiusSize K := by
    simpa only [sum_map] using! Test.sum_count B (x := v * x) (S := S.map (.subtype _)) (by simpa [v1]) (forall_mem_map.2 fun p => F v1) m0
  obtain ⟨p, s, low⟩ : ∃ p ∈ S, δ u p + δ 1 p ≤ C * h := by
    by_contra! H
    have := sum_le_sum fun p s => mul_le_mul_of_nonneg_left (H p s).le (by positivity : 0 ≤ Real.log (pnorm p.1) / pnorm p.1)
    simp only [← sum_mul, mul_add, sum_add_distrib] at this
    have e := ew.ge
    grw [show (w - 1) / 2 ≤ ∑ p ∈ S, Real.log (pnorm p.1) / pnorm p.1 by linarith, this] at e
    linarith [total u1, total (map_one _), (by positivity : 0 < C * radiusSize K)]
  have y0 := inorm_pos (x / primeIdele p.1)
  have lp := log_pnorm_pos p.1
  set V := ((g : ℝ)⁻¹ * (g * k : ℕ) / inorm (x / primeIdele p.1) * Real.log (pnorm p.1)) • 𝓜.div (some p.1)
  have up {v} (v1 : inorm v = 1) : -2 * (C * h) ≤ δ v p := by
    have := Test.count_prime B (F v1 s) m0 1
    rw [pow_one, div_mul_cancel] at this; unfold δ; linarith
  have near {v} (v1 : inorm v = 1) (l : δ v p ≤ 3 * (C * h)) : meanDist V (T.val (g * k) (v * x)) (T.val (g * k) (v * (x / primeIdele p.1))) ≤ c := by
    have := (good s).1 k (Nat.pos_of_mul_pos_left m0) _ (le v1 s).2.1 1
    rw [pow_one, div_mul_cancel] at this
    specialize this (by unfold δ at l; linarith) _ le_rfl
    rw [mul_div_assoc v, map_mul, v1, one_mul] at this
    exact this.trans small.le
  have h1 := near u1 (by linarith [up (map_one _)])
  have h2 := near (map_one _) (by linarith [up u1])
  simp only [one_mul] at h2
  have h3 := T.meanDist_liouville B (x := x / primeIdele p.1) (x' := u * (x / primeIdele p.1)) (V := V) m0
    (by simpa only [one_mul] using (F (map_one _) s).le_one) (by simp [u1]) (.smul ⟨𝓜.div_nonneg _, by simp [𝓜.divisorDegree_div]⟩ (by positivity))
  have h4 : 4 * ((C * radiusSize K + 1) * ((g * k : ℕ) / inorm (x / primeIdele p.1))) / ddeg V ≤ c :=
    le_of_eq_of_le (by rw [map_smul, 𝓜.divisorDegree_div, smul_eq_mul]; field) (good s).2.2
  have st := T.isStep_val (g * k)
  have h5 : 5 * c ≤ meanDist 0 (T.val (g * k) (u * (x / primeIdele p.1))) (T.val (g * k) (x / primeIdele p.1)) := by
    have R : MeasurableSet {z : Adele K | 2⁻¹ < ‖arch z‖} := (isOpen_lt continuous_const (by fun_prop)).measurableSet
    rw [ec, ← smul_eq_mul, ← integral_indicator_const _ R]
    refine mean_mono ((integrable_const _).indicator R) (integrable_dist (st _) (st _)) fun z m => Set.indicator_apply_le' (fun r => ?_) fun _ => dist_nonneg
    have r : 2⁻¹ < ‖arch z‖ := r
    simpa only [Test.val, r, ↓reduceIte, dist_red_zero, dist_stack, expect_eq_sum_div_card, card_range] using
      sep _ ⟨(moderate s).1, by simpa only [one_mul] using (le (map_one _) s).1⟩ z m r
  linarith [meanDist_le_zero (V := V) (st (u * x)) (st x),
    (abs_le.1 (abs_meanDist_sub (V := V) (st (u * x)) (st x) (st (u * (x / primeIdele p.1))) (st (x / primeIdele p.1)))).1]

end GaussianFoundations.Theta

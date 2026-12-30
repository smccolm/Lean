import GaussianModel.Foundations.Theta.Boxes
import GaussianModel.Foundations.Hecke.Defs

noncomputable section
namespace GaussianFoundations.Theta
open Filter Topology MeasureTheory
open Ideles hiding Class
variable {K : Type} [Field K] [NumberField K]

theorem tendsto_pos : Tendsto (fun x : Idele K => pos (x : Ideles.Class K)) (fine K) atTop :=
  tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_inorm, .of_forall inorm_pos⟩))

variable [PrimeFacts K]

theorem exists_prime {V : Set (Ideles.Class K)} (h : V ∈ 𝓝 1) {P : Place K → Prop} (big : ∀ᶠ p in cofinite, P p) (x₀ : Idele K) :
    ∀ᶠ x : Idele K in fine K, ∃ p, P p ∧ ↑(x / primeIdele p / x₀) ∈ V ∧ inorm (x / primeIdele p) ≤ Real.exp 1 * inorm x₀ := by
  have n : {c | c⁻¹ ∈ V ∧ pos c ∈ Set.Icc (-1) 1} ∈ 𝓝 (1 : Ideles.Class K) :=
    inter_mem (continuous_inv.tendsto' 1 1 inv_one h) (continuous_pos.tendsto' 1 0 pos_one (Icc_mem_nhds (by simp) one_pos))
  obtain ⟨f, f1, f0, c, b⟩ := exists_continuous_one_zero_of_isCompact isCompact_singleton isOpen_interior.isClosed_compl
    (Set.disjoint_singleton_left.2 (not_not.2 (mem_interior_iff_mem_nhds.2 n)))
  have i := f.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) (x := 1) c (fun x => (b x).1) (by simp [f1 rfl])
  have t : Tendsto (fun x : Idele K => pos (x / x₀ : Ideles.Class K)) (fine K) atTop := by
    simpa only [pos_div, sub_eq_add_neg] using tendsto_atTop_add_const_right _ _ tendsto_pos
  obtain ⟨a, A⟩ := ((eventually_cofinite.1 big).image fun p => Real.log (pnorm p)).bddAbove
  filter_upwards [((PrimeFacts.equidistribution f f.continuous c).comp (tendsto_comap_iff.2 t)).eventually_const_lt i,
    t.eventually_gt_atTop (a + 1)] with x s l
  obtain ⟨p, e⟩ : ∃ p : DegOne K, f (primeClass p.1 * (x / x₀ : Ideles.Class K)⁻¹) ≠ 0 := by
    contrapose! s; simp only [Function.comp, s, mul_zero, tsum_zero, le_refl]
  obtain ⟨v, lo, hi⟩ := interior_subset (not_not.1 (mt (@f0 _) e))
  simp only [pos_mul, pos_inv, pos_primeClass] at lo hi
  refine ⟨p, by_contra fun n => by linarith [A ⟨_, n, rfl⟩], ?_, ?_⟩
  · rwa [div_right_comm, QuotientGroup.mk_div, QuotientGroup.mk_div, ← inv_div, div_eq_mul_inv _ (_ / _)]
  · rw [inorm_eq_exp, inorm_eq_exp, ← Real.exp_add, Real.exp_le_exp, QuotientGroup.mk_div, pos_div, ← primeClass, pos_primeClass]
    rw [pos_div] at hi; linarith

variable {L : Lin} [World L] [Reductions L] {𝓜 : LargeMatrices K L} [Lines 𝓜] {C ε : ℝ} {g k : ℕ} (T : Test 𝓜) (B : Bubbles 𝓜 C)
include B

theorem Test.count_near (m : 0 < g * k) (e : 0 < ε) : ∃ b > 0, ∀ x x', inorm x ≤ b → inorm x' ≤ b → T.count g k x ≤ T.count g k x' + ε := by
  have c := B.one_le
  obtain ⟨b₁, p1, F⟩ := exists_fits 𝓜 (h := ε / 3 / C) (by positivity)
  obtain ⟨V, v, -, H⟩ := T.exists_near (ε := ε / 3) (by positivity)
  obtain ⟨b, b0, H⟩ := eventually_fine.1 (H.and (tendsto_inorm.eventually_le_const (div_pos p1 (Real.exp_pos 1))))
  have : Nonempty {x : Idele K // inorm x ≤ b} := ⟨realIdele K (-Real.log b), by simp [Real.exp_log b0]⟩
  obtain ⟨⟨x₀, l0⟩, low⟩ := exists_lt_of_ciInf_lt
    (lt_add_of_pos_right (⨅ x : {x : Idele K // inorm x ≤ b}, T.count g k x) (by positivity : 0 < ε / 3))
  obtain ⟨b₂, p2, P⟩ := eventually_fine.1 (exists_prime v (F T) x₀)
  refine ⟨min b b₂, lt_min b0 p2, fun x x' l l' => ?_⟩
  obtain ⟨p, F, v, s⟩ := P x (le_min_iff.1 l).2
  have h1 := count_prime B (F _ (s.trans ((le_div_iff₀' (Real.exp_pos 1)).1 (H x₀ l0).2))) m 1
  rw [pow_one, div_mul_cancel, mul_div_cancel₀ _ (by positivity)] at h1
  have h2 : T.count g k (x / primeIdele p) ≤ 1 * T.count g k x₀ + ε / 3 :=
    mean_le_affine (T.integrable _ (·.count g k)) (T.integrable _ (·.count g k)) _ _ fun z m => by
      rw [one_mul]; exact ((H x₀ l0).1 _ v z m).2 g k
  have h3 := ciInf_le (f := fun x : {x : Idele K // inorm x ≤ b} => T.count g k x)
    ⟨0, Set.forall_mem_range.2 fun x => integral_nonneg fun z => Line.count_nonneg ..⟩ ⟨x', (le_min_iff.1 l').1⟩
  linarith

theorem Test.congruent : ∃ C', ∀ g : ℕ, 0 < g → ∃ S ∈ cofinite, ∀ m > 0, g ∣ m → ∀ᶠ x in fine K, ∀ p ∈ S, ∀ j : ℕ, ∀ h ≥ (g : ℝ)⁻¹,
    meanDist ((h * m / inorm x * Real.log (pnorm p)) • 𝓜.div (some p)) (T.val m (x * primeIdele p ^ j)) (T.val m x) ≤ C' * h := by
  obtain ⟨C', -, H⟩ := exists_congruent B
  refine ⟨C', fun g g0 => ?_⟩
  obtain ⟨b, b0, H⟩ := H g g0
  refine ⟨_, H T, ?_⟩
  rintro _ m ⟨k, rfl⟩
  obtain ⟨b', b1, near⟩ := T.count_near B m (ε := (g : ℝ)⁻¹ ^ 2) (by positivity)
  filter_upwards [tendsto_inorm.eventually_le_const b0, tendsto_inorm.eventually_le_const b1] with x l l' p H j
  exact H k (Nat.pos_of_mul_pos_left m) x l j (near _ _ l' ((inorm_mul_prime x p j).trans l'))

end GaussianFoundations.Theta

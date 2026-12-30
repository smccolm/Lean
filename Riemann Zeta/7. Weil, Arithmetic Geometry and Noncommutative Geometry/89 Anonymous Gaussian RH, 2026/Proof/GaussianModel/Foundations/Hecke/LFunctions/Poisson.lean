-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.RapidDecay

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open MeasureTheory Real Matrix

/-- `Complex.exp ((2 * π * x : ℝ) * Complex.I)`, as used in `HeckeCharacters₂.Fast.poisson`, `HeckeCharacters₂.Fast.poisson_matrix`. -/
def ec (x : ℝ) : ℂ := Complex.exp ((2 * π * x : ℝ) * Complex.I)

@[simp] theorem norm_additiveCharacter₂ (x) : ‖ec x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem additiveCharacter_add₂ (x y) : ec (x + y) = ec x * ec y := by simp only [ec, ← Complex.exp_add]; push_cast; ring_nf
@[simp] theorem additiveCharacter_zero₂ : ec 0 = 1 := by simp [ec]
@[fun_prop] theorem continuous_additiveCharacter₄ : Continuous ec := by unfold ec; fun_prop

theorem additiveCharacter_eq_one {x : ℝ} : ec x = 1 ↔ ∃ n : ℤ, x = n := by
  rw [ec, Complex.exp_eq_one_iff, show ((2 * π * x : ℝ) : ℂ) * Complex.I = x * (2 * π * Complex.I) by push_cast; ring]
  exact exists_congr fun n => (mul_left_inj' Complex.two_pi_I_ne_zero).trans (by norm_cast)

variable {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℂ}

/-- Construction for poisson used in `HeckeCharacters₂.tiles_cube`, `HeckeCharacters₂.Fast.poisson`. -/
def pt (n : ι → ℤ) : ι → ℝ := fun i => n i

theorem summable_lattice : Summable fun n : ι → ℤ => exp (-(Fintype.card ι : ℝ) * ‖pt n‖) := by
  classical
  have g : Summable fun n : ℤ => exp (-|(n : ℝ)|) :=
    .of_nat_of_neg (by simpa using summable_exp_neg_nat) (by simpa using summable_exp_neg_nat)
  refine summable_of_sum_le (c := ∏ _i : ι, ∑' n : ℤ, exp (-|(n : ℝ)|)) (fun _ => (exp_pos _).le) fun s => ?_
  calc _ ≤ ∑ n ∈ s, ∏ i, exp (-|(n i : ℝ)|) := Finset.sum_le_sum fun n _ => by
        rw [← exp_sum, exp_le_exp]
        simpa [pt] using Pi.sum_norm_apply_le_norm (pt n)
    _ ≤ ∑ n ∈ Fintype.piFinset fun i => s.image (β := ℤ) (· i), ∏ i, exp (-|(n i : ℝ)|) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun n h => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ h)
          fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← Finset.prod_univ_sum _ fun _ (n : ℤ) => exp (-|(n : ℝ)|)]; gcongr
        exact g.sum_le_tsum _ fun _ _ => (exp_pos _).le

theorem Fast.summable (h : Fast f) : Summable fun n => f (pt n) := by
  obtain ⟨C, k⟩ := h.bound (Fintype.card ι)
  exact (summable_lattice.mul_left C).of_norm_bounded fun _ => k _

theorem Fast.translate {E : Type*} [NormedAddCommGroup E] {f : E → ℂ} (h : Fast f) (a : E) : Fast fun x => f (a + x) :=
  h.comp (by fun_prop) (a := 1) (b := ‖a‖) fun x => by simpa using norm_sub_le (a + x) a

theorem Fast.continuous_tsum (h : Fast f) : Continuous fun x => ∑' n, f (x + pt n) := by
  obtain ⟨C, hC, k⟩ := h.bound' (Fintype.card ι)
  have := h.1
  refine continuous_iff_continuousAt.2 fun x => ContinuousOn.continuousAt ?_ (Metric.closedBall_mem_nhds x one_pos)
  refine continuousOn_tsum (fun n => by fun_prop) (summable_lattice.mul_left (C * exp (Fintype.card ι * (‖x‖ + 1))))
    fun n y hy => (k _).trans ?_
  rw [mul_assoc C, ← exp_add]; gcongr C * exp ?_
  have : ‖pt n‖ ≤ ‖y + pt n‖ + ‖y‖ := by simpa using norm_sub_le (y + pt n) y
  nlinarith [norm_le_of_mem_closedBall hy, (Fintype.card ι).cast_nonneg (α := ℝ)]

/-- `∫ x, ec (-(y ⬝ᵥ x)) * f x`, as used in `HeckeCharacters₂.hat_gauss`, `HeckeCharacters₂.Fast.poisson`. -/
def hat (f : (ι → ℝ) → ℂ) (y : ι → ℝ) : ℂ := ∫ x, ec (-(y ⬝ᵥ x)) * f x

theorem tiles_cube : Tiles pt {x : ι → ℝ | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} := by
  refine ⟨by measurability, fun x => ?_⟩
  choose n a b using fun i => existsUnique_sub_zsmul_mem_Ioc one_pos (x i) 0
  exact ⟨n, by simpa [pt] using a, fun m h => funext fun i => b i _ (by simpa [pt] using h i)⟩

open UnitAddTorus in
theorem Fast.poisson (h : Fast f) (s : Summable fun m => hat f (pt m)) (x : ι → ℝ) :
    HasSum (fun m => hat f (pt m) * ec (pt m ⬝ᵥ x)) (∑' n, f (x + pt n)) := by
  let q (x : ι → ℝ) : UnitAddTorus ι := fun i => x i
  have hq : IsOpenQuotientMap q := .piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  have key (x) : ∑' n, f (Function.surjInv hq.1 (q x) + pt n) = ∑' n, f (x + pt n) := by
    have this (i) : ∃ k : ℤ, Function.surjInv hq.1 (q x) i = x i + k := by
      obtain ⟨k, e⟩ := QuotientAddGroup.eq.1 (congrFun (Function.surjInv_eq hq.1 (q x)) i).symm
      exact ⟨k, by simp at e; linarith⟩
    choose k e using this
    rw [← (Equiv.addLeft k).tsum_eq fun n => f (x + pt n)]
    exact tsum_congr fun n => congrArg f (funext fun i => by simp [e, pt, add_assoc])
  let F : C(UnitAddTorus ι, ℂ) := ⟨fun y => ∑' n, f (Function.surjInv hq.1 y + pt n),
    hq.continuous_comp_iff.1 (h.continuous_tsum.congr fun x => (key x).symm)⟩
  have wave (m x) : mFourier m (q x) = ec (pt m ⬝ᵥ x) := by
    simp only [mFourier, ContinuousMap.coe_mk, q, fourier_coe_apply, ec, dotProduct, pt, ← Complex.exp_sum]
    push_cast; rw [Finset.mul_sum, Finset.sum_mul]; congr 2; ext; ring
  have coeff : mFourierCoeff F = fun m => hat f (pt m) := funext fun m => by
    rw [mFourierCoeff_eq_integral _ _ fun _ => 0, hat,
      ← tiles_cube.integral_tsum (h.mul (by fun_prop) (B := 1) (D := 0) (by simp)).integrable]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change mFourier (-m) (q x) * ∑' n, _ = _
    rw [key, wave, ← tsum_mul_left]
    refine tsum_congr fun n => congrArg (· * _) ?_
    rw [dotProduct_add, neg_add, additiveCharacter_add₂, (additiveCharacter_eq_one (x := -(pt m ⬝ᵥ pt n))).2 ⟨-(m ⬝ᵥ n), by simp [dotProduct, pt]⟩]
    simp [dotProduct, pt]
  have := hasSum_mFourier_series_apply_of_summable (f := F) (coeff ▸ s) (q x)
  rw [coeff] at this
  simpa only [wave, smul_eq_mul, F, ContinuousMap.coe_mk, key] using this

theorem Fast.poisson_matrix [DecidableEq ι] (h : Fast f) (k : Fast (hat f)) {M N : Matrix ι ι ℝ} (e : Nᵀ * M = 1) (x) :
    ∃ S, HasSum (fun n => f (M *ᵥ (x + pt n))) S ∧
      HasSum (fun m => hat f (N *ᵥ pt m) * ec (pt m ⬝ᵥ x)) (|M.det| * S) := by
  have uM : IsUnit M.det := isUnit_det_of_left_inverse e
  have uN : IsUnit N.det := det_transpose N ▸ isUnit_det_of_right_inverse e
  have g : Fast fun x => f (M *ᵥ x) :=
    h.comp_linear (e := M.mulVecLin) (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 uM))
  have g' : Fast fun x => hat f (N *ᵥ x) :=
    k.comp_linear (e := N.mulVecLin) (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 uN))
  have tr (y) : hat (fun x => |M.det| * f (M *ᵥ x)) y = hat f (N *ᵥ y) := by
    have dot (x) : (N *ᵥ y) ⬝ᵥ (M *ᵥ x) = y ⬝ᵥ x := by
      rw [← vecMul_transpose N, ← dotProduct_mulVec, mulVec_mulVec, e, one_mulVec]
    have c := h.1
    have := integral_map (μ := volume) (toLin' M).continuous_of_finiteDimensional.aemeasurable
      (f := fun x => ec (-((N *ᵥ y) ⬝ᵥ x)) * f x) (Continuous.aestronglyMeasurable (by fun_prop))
    rw [map_matrix_volume_pi_eq_smul_volume_pi uM.ne_zero, integral_smul_measure] at this
    simp only [toLin'_apply, dot] at this
    simp only [hat, mul_left_comm (ec _), integral_const_mul, ← this]
    simp [uM.ne_zero]
  refine ⟨_, (g.translate x).summable.hasSum, ?_⟩
  simpa only [tr, tsum_mul_left] using (g.const_mul (|M.det| : ℝ)).poisson (by simpa only [tr] using g'.summable) x

/-- `Fintype.linearCombination ℝ c`, as used in `HeckeCharacters₂.lin_apply`, `HeckeCharacters₂.gauss_cons`. -/
def lin (c : ι → ℂ) : (ι → ℝ) →ₗ[ℝ] ℂ := Fintype.linearCombination ℝ c

theorem lin_apply (c : ι → ℂ) (x) : lin c x = ∑ i, c i * x i := by
  simp [lin, Fintype.linearCombination_apply, mul_comm]

variable {κ : Type*} (c : κ → ι → ℂ)

/-- `(∏ k ∈ s, lin (c k) x) * (exp (-π * ∑ i, x i ^ 2) : ℝ)`, as used in `HeckeCharacters₂.hat_gauss`, `HeckeCharacters₂.gauss_cons`. -/
def gauss (s : Finset κ) (x : ι → ℝ) : ℂ := (∏ k ∈ s, lin (c k) x) * (exp (-π * ∑ i, x i ^ 2) : ℝ)

theorem gauss_cons {s k} (h : k ∉ s) : gauss c (s.cons k h) = fun x => lin (c k) x * gauss c s x := by
  ext; simp only [gauss, Finset.prod_cons, mul_assoc]

theorem fast_gauss (s) : Fast (gauss c s) := by
  induction s using Finset.cons_induction with
  | cons k s h ih => rw [gauss_cons]; exact ih.lin_mul _
  | empty =>
    refine ⟨by unfold gauss; simp only [Finset.prod_empty]; fun_prop, fun A => ⟨exp (A ^ 2), fun x => ?_⟩⟩
    have : ‖x‖ ≤ √(∑ i, x i ^ 2) := (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun i =>
      abs_le_sqrt (Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i))
    rw [le_sqrt (norm_nonneg _) (by positivity)] at this
    rw [gauss, Finset.prod_empty, one_mul, Complex.norm_real, norm_of_nonneg (exp_pos _).le, ← exp_add, exp_le_exp]
    nlinarith [two_le_pi, sq_nonneg (A - ‖x‖), sq_nonneg A, sq_nonneg ‖x‖]

theorem integral_gauss {s : Finset κ} (o : (s : Set κ).Pairwise fun k l => c k ⬝ᵥ c l = 0) (w : ι → ℂ) :
    ∫ x, Complex.exp (lin w x) * gauss c s x = (∏ k ∈ s, c k ⬝ᵥ w / (2 * π)) * Complex.exp (w ⬝ᵥ w / (4 * π)) := by
  induction s using Finset.cons_induction generalizing w with
  | empty =>
    simpa [gauss, lin_apply, Complex.exp_add, dotProduct, sq, mul_comm] using
      GaussianFourier.integral_cexp_neg_mul_sum_add (b := π) (by simpa using pi_pos) w
  | cons k s h ih =>
    have d := ((fast_gauss c s).exp_mul (lin w)).hasDerivAt (μ := volume) (lin (c k)) .univ 0
    have e (u : ℂ) : ∫ x, Complex.exp (u * lin (c k) x) * (Complex.exp (lin w x) * gauss c s x) =
        (∏ l ∈ s, c l ⬝ᵥ w / (2 * π)) * Complex.exp ((w ⬝ᵥ w + u * (2 * (c k ⬝ᵥ w) + u * (c k ⬝ᵥ c k))) / (4 * π)) := by
      convert ih (o.mono (by simp)) (w + u • c k) using 2
      · ext x
        rw [← mul_assoc, ← Complex.exp_add]
        simp [lin_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, add_comm]
      · refine Finset.prod_congr rfl fun l m => ?_
        have : c l ⬝ᵥ c k = 0 := o (by simp [m]) (by simp) (by grind)
        simp [this]
      · simp [dotProduct_comm w (c k)]; ring_nf
    simp only [Measure.restrict_univ, e] at d
    have := d.unique ((((((hasDerivAt_id' 0).fun_mul ((hasDerivAt_mul_const (c k ⬝ᵥ c k)).const_add _)).const_add _).div_const
      _).cexp).const_mul _)
    simp only [zero_mul, Complex.exp_zero, one_mul, add_zero] at this
    simp only [gauss_cons, mul_left_comm (Complex.exp _), this, Finset.prod_cons]
    ring

theorem hat_gauss {s : Finset κ} (o : (s : Set κ).Pairwise fun k l => c k ⬝ᵥ c l = 0) :
    hat (gauss c s) = fun y => (-Complex.I) ^ s.card * gauss c s y := by
  ext y
  convert integral_gauss c o (fun i => -Complex.I * (2 * π) * y i) using 1
  · simp only [hat, ec, lin_apply, dotProduct]; congr; ext x; congr 2
    push_cast; rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.sum_mul]; congr; ext; ring
  · rw [gauss, ← mul_assoc, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    have : (π : ℂ) ≠ 0 := by simp
    push_cast
    simp only [lin_apply, dotProduct, Finset.sum_div, Finset.mul_sum]
    congr 2
    · ext k; congr; ext i; field_simp
    · congr; ext i; field_simp; simp only [Complex.I_sq]; ring

end GaussianFoundations.HeckeCharacters₂

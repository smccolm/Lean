-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Orbits.WeilInequality
import GaussianModel.Foundations.Orbits.Packing

noncomputable section
namespace GaussianFoundations.Orbits
open Filter Topology MeasureTheory Set Metric Bornology
variable {Z : Flow} {ψ ψ' : Z → ℝ} {B : Set Z}

/-- Construction for integrals used in `Orbits.crossings_of_bezout`, `Orbits.le_integral_crossing`. -/
def crossing (C : ℝ) (ψ ψ' : Z → ℝ) (π σ : Z) : ℝ := (ψ σ * ψ' (σ * π) - C * ψ' (σ * π) ^ 2 - C * (Z.exp π)⁻¹ * ψ σ ^ 2) * Z.exp σ

/-- Structure for integrals with fields including `δ`, `pos`, `a_nonneg`, `b_nonneg`. See `Orbits.exists_stairs`. -/
structure Stairs (ψ ψ' : Z → ℝ) (π : Z) (B : Set Z) extends Packing B where
  /-- Parameters of `Stairs` shared by the fields that follow. -/
  (a b ν ν' : ι → ℝ)
  /-- Field of `Stairs` used by `Curve.area_le`. -/
  δ : ℝ
  pos : 0 < δ
  a_nonneg (j) : 0 ≤ a j
  b_nonneg (j) : 0 ≤ b j
  near (j) : ∀ s ∈ set j, ∀ σ, dist σ s < δ → a j ≤ Z.exp σ * ψ σ ∧ b j ≤ ψ' (σ * π) ∧ Z.exp σ ≤ ν j ∧ (Z.exp (σ * π))⁻¹ ≤ ν' j

/-- Construction for integrals used in `Orbits.exists_stairs`, `Curve.area_le`. -/
def Stairs.area {π} (P : Stairs ψ ψ' π B) (C : ℝ) : ℝ := ∑ j, P.vol j * (P.a j * P.b j - C * P.ν j * P.b j ^ 2 - C * P.ν' j * P.a j ^ 2)

theorem exists_stairs (c : Continuous ψ) (c' : Continuous ψ') (n : ∀ σ, 0 ≤ ψ σ) (n' : ∀ σ, 0 ≤ ψ' σ) (m : MeasurableSet B) (b : IsBounded B)
    {C t π} (lt : t < ∫ σ in B, crossing C ψ ψ' π σ) : ∃ P : Stairs ψ ψ' π B, t < P.area C := by
  let x (η : ℝ) σ := max (Z.exp σ * ψ σ - η) 0
  let y (η : ℝ) σ := max (ψ' (σ * π) - η) 0
  let G η σ := x η σ * y η σ - C * (Z.exp σ + η) * y η σ ^ 2 - C * (Z.exp (σ * π)⁻¹ + η) * x η σ ^ 2
  have cG : Continuous G.uncurry := by simp only [Function.uncurry_def, G, x, y]; fun_prop
  have k := continuous_parametric_integral_of_continuous (μ := volume.restrict B) cG b.isCompact_closure
  rw [Measure.restrict_restrict' m, inter_eq_right.2 subset_closure] at k
  have e : crossing C ψ ψ' π = G 0 := funext fun σ => by
    have := Z.exp_pos σ
    simp [G, x, y, crossing, n', mul_nonneg this.le (n σ)]; field_simp
  rw [e] at lt
  obtain ⟨η, η₀, lt⟩ := ((k.tendsto 0).eventually_const_lt lt).exists_gt
  obtain ⟨δ, δ₀, near⟩ := mem_uniformity_dist.1 <| b.isCompact_closure.uniformContinuousAt_of_continuousAt
    (fun σ => (Z.exp σ * ψ σ, ψ' (σ * π), Z.exp σ, Z.exp (σ * π)⁻¹)) (fun _ _ => by fun_prop) (dist_mem_uniformity η₀)
  have := fine_neBot m b
  obtain ⟨P, lt, f⟩ := (((tendsto_sum b (cG.uncurry_left η)).eventually_const_lt lt).and (eventually_fine (half_pos δ₀))).exists
  refine ⟨⟨P, (x η <| P.pt ·), (y η <| P.pt ·), fun j => Z.exp (P.pt j) + η, fun j => Z.exp (P.pt j * π)⁻¹ + η, _, half_pos δ₀,
    fun _ => le_max_right .., fun _ => le_max_right .., fun j s h σ d => ?_⟩, lt⟩
  have := near (a := P.pt j) (b := σ) (by linarith [dist_triangle σ s (P.pt j), dist_comm σ (P.pt j), mem_ball.1 (f.2 j h)])
    (subset_closure (P.subset j (P.pt_mem j)))
  simp only [mem_ofPred_eq, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt] at this
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, _, _⟩ := this
  rw [← Z.exp_inv]
  exact ⟨max_le (by linarith) (mul_nonneg (Z.exp_pos σ).le (n σ)), max_le (by linarith) (n' _), by linarith, by linarith⟩

/-- `∫ σ, Z.exp σ * ψ σ * ψ (σ * u)`, as used in `Orbits.corr_nonneg_of_nonneg`, `Orbits.integral_exp_mul_corr`. -/
def corr (ψ : Z → ℝ) (u : Z) : ℝ := ∫ σ, Z.exp σ * ψ σ * ψ (σ * u)

theorem corr_nonneg_of_nonneg (n : ∀ σ, 0 ≤ ψ σ) (u) : 0 ≤ corr ψ u := integral_nonneg fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (n σ)) (n _)

variable (c : Continuous ψ) (k : HasCompactSupport ψ)

include k in
theorem compact_pair : HasCompactSupport fun p : Z × Z => Z.exp p.2 * ψ p.2 * ψ (p.2 * p.1) :=
  .intro ((IsCompact.mul (IsCompact.inv k) k).prod k) fun _ h => by_contra fun n => h <|
    have a := subset_tsupport ψ (right_ne_zero_of_mul (left_ne_zero_of_mul n))
    ⟨⟨_, Set.inv_mem_inv.2 a, _, subset_tsupport ψ (right_ne_zero_of_mul n), inv_mul_cancel_left ..⟩, a⟩

include k in
theorem hasCompactSupport_weightedAutocorrelation : HasCompactSupport (corr ψ) := .intro (IsCompact.image (compact_pair k) continuous_fst) fun u h =>
  integral_eq_zero_of_ae <| .of_forall fun σ => by_contra fun n => h ⟨(u, σ), subset_tsupport _ n, rfl⟩

include c k

theorem continuous_weightedAutocorrelation : Continuous (corr ψ) := continuousOn_univ.1 <|
  continuousOn_integral_of_compact_support k (Continuous.continuousOn (by fun_prop)) fun _ _ _ h => by simp [image_eq_zero_of_notMem_tsupport h]

theorem integral_exp_mul_corr : ∫ u, Z.exp u * corr ψ u = (∫ σ, ψ σ) * ∫ σ, Z.exp σ * ψ σ := by
  simp only [corr, ← integral_const_mul (Z.exp _)]
  rw [integral_integral_swap (f := fun u σ => Z.exp u * (Z.exp σ * ψ σ * ψ (σ * u)))
    (Continuous.integrable_of_hasCompactSupport (by fun_prop) ((compact_pair k).mono fun _ => right_ne_zero_of_mul)), ← integral_mul_const]
  congr 1; ext σ
  rw [← integral_mul_left_eq_self (fun σ => Z.exp σ * ψ σ) σ, ← integral_const_mul]
  congr 1; ext u; rw [Z.exp_mul]; ring

theorem le_integral_crossing {C : ℝ} (C₀ : 0 ≤ C) (h : ℝ) (π z : Z) :
    h * corr ψ (π * z⁻¹) - C * (h ^ 2 * (Z.exp (π * z⁻¹))⁻¹ + (Z.exp π)⁻¹) * corr ψ 1 ≤
      ∫ σ in tsupport ψ, crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) π σ := by
  have i u : Integrable fun σ => Z.exp σ * ψ σ * ψ (σ * u) := Continuous.integrable_of_hasCompactSupport (by fun_prop) k.mul_left.mul_right
  have a := ((i 1).comp_mul_right (π * z⁻¹)).const_mul (C * h ^ 2 * (Z.exp (π * z⁻¹))⁻¹)
  have b := (i 1).const_mul (C * (Z.exp π)⁻¹)
  have l := setIntegral_le_integral (s := tsupport ψ) (a.add b) (.of_forall fun σ => by
    simp only [Pi.add_apply, Pi.zero_apply, mul_one, mul_assoc _ (ψ _), ← sq, Flow.exp]; positivity)
  rw [integral_add' a b, integral_const_mul, integral_const_mul, integral_mul_right_eq_self fun σ => Z.exp σ * ψ σ * ψ (σ * 1)] at l
  have e := integral_sub (((i (π * z⁻¹)).const_mul h).restrict (s := tsupport ψ)) (a.add b).restrict
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun σ => Z.exp σ * ψ σ * ψ (σ * (π * z⁻¹)))
    fun _ h => by simp [image_eq_zero_of_notMem_tsupport h]] at e
  refine le_trans ?_ (e.ge.trans_eq ?_)
  · unfold corr; linarith
  · congr 1; ext σ
    have := Z.exp_pos π; have := Z.exp_pos z
    simp only [crossing, Pi.add_apply, mul_one, mul_assoc σ, Z.exp_mul, Z.exp_inv]; field_simp; ring

omit c in
theorem eventually_disjoint : ∀ᶠ z in comap Z.pos atTop, ∀ σ, ψ σ = 0 ∨ ψ (σ * z⁻¹) = 0 := by
  obtain ⟨R, b⟩ := IsCompact.exists_bound_of_continuousOn k Z.continuous_pos.continuousOn
  refine (tendsto_comap.eventually_gt_atTop (2 * R)).mono fun z l σ => ?_
  by_contra! n
  have := (abs_le.1 (b _ (subset_tsupport _ n.2))).1
  rw [Z.pos_mul, Z.pos_inv] at this
  linarith [(abs_le.1 (b _ (subset_tsupport _ n.1))).2]

theorem crossings_of_bezout {Γ : Type*} {τ : Γ → Z} (pos : ∀ γ, 0 < Z.pos (τ γ)) (n : ∀ σ, 0 ≤ ψ σ) (ne : ψ ≠ 0) {C D μ : ℝ} (C₀ : 0 ≤ C)
    (le : ∀ h > 0, ∀ z, (∀ σ, ψ σ = 0 ∨ ψ (σ * z⁻¹) = 0) → ∀ (s : Finset Γ) (j : Γ → ℕ),
      ∑ γ ∈ s, Z.pos (τ γ) * ∫ σ in tsupport ψ, crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) (τ γ ^ j γ) σ ≤
        (1 + h) * μ ^ 2 + D + h * Z.exp z * ((1 + h) * μ ^ 2 + D * h)) : Crossings τ (corr ψ) (μ ^ 2) := by
  refine ⟨pos, continuous_weightedAutocorrelation c k, hasCompactSupport_weightedAutocorrelation k, corr_nonneg_of_nonneg n, ?_, ?_⟩
  · obtain ⟨σ, ne⟩ := Function.ne_iff.1 ne
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := σ) (by fun_prop) k.mul_left.mul_right
      (fun σ => mul_nonneg (mul_nonneg (Z.exp_pos σ).le (n σ)) (n _)) (by simpa [(Z.exp_pos σ).ne'] using ne)
  obtain ⟨R, b⟩ := IsCompact.bddAbove_image (f := fun u => 2 * C * Z.exp u⁻¹ * corr ψ 1) (hasCompactSupport_weightedAutocorrelation k) (by fun_prop)
  obtain ⟨E, E₀, RE, DE⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_ge_atTop R).and (eventually_ge_atTop (3 * μ ^ 2 + 2 * D)))).exists
  refine ⟨E, E₀, ?_⟩
  filter_upwards [eventually_disjoint k, tendsto_exp.eventually_ge_atTop 1] with z d one s j m
  have sq := (Real.sq_sqrt (Z.exp_pos z).le).symm
  replace one := Real.one_le_sqrt.2 one
  generalize √(Z.exp z) = r at sq one
  have r₀ : 0 < r := by linarith
  refine le_of_mul_le_mul_left (le_trans ?_ ((le _ (inv_pos.2 r₀) z d s j).trans ?_)) (inv_pos.2 r₀)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun γ i => ?_
    rw [mul_left_comm]; refine mul_le_mul_of_nonneg_left (le_trans ?_ (le_integral_crossing c k C₀ ..)) (pos γ).le
    rw [mul_sub]; refine sub_le_sub_left ?_ _
    calc _ = r⁻¹ * (2 * C * Z.exp (τ γ ^ j γ * z⁻¹)⁻¹ * corr ψ 1 / r) := by simp only [Z.exp_inv, Z.exp_mul, sq]; field_simp; ring
      _ ≤ _ := by gcongr; exact (b ⟨_, subset_tsupport _ (m γ i), rfl⟩).trans RE
  · rw [sq]; field_simp; nlinarith [sq_nonneg μ]

end GaussianFoundations.Orbits

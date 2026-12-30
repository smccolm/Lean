-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Orbits.IndependentConditions

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf MeasureTheory Filter Topology Finset Orbits
variable {Z : Flow} {L : Lin} [World L] [Sheaves L] [Places L] (c : Curve L Z) [MovingDivisors c] [Graphs c] {ψ ψ' : Z → ℝ} {k : ℕ}

/-- Structure for bezout with fields `continuous`, `pos`, `balanced`, `ht_le`. See `Curve.IsBump.crossings`. -/
structure IsBump (ψ : Z → ℝ) : Prop extends IsProfile ψ where
  continuous : Continuous ψ
  pos : 0 < ∫ σ, ψ σ
  balanced : ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ
  ht_le : ∃ C, ∀ h > (0 : ℝ), ∀ z k, Bdl (c.K k (h • Z.shift z ψ)) ∧ ht (c.K k (h • Z.shift z ψ)) ≤ h * Z.exp z * ((∫ σ, ψ σ) * k + C * h)

variable [RegularDivisors L]

theorem exc_top_multiples_sup_le {g : Equiv.Perm Site} (hg : Disjoint c.σ.sites (g '' c.σ.sites)) (p : IsProfile ψ) (p' : IsProfile ψ')
    (dis : ∀ σ, ψ σ = 0 ∨ ψ' σ = 0) (w : (∫ σ, ψ σ) + ∫ σ, ψ' σ = k) (b : Bdl (c.K k ψ)) (b' : Bdl (c.K k ψ')) (k') :
    exc ⊤ (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') ≤ ht (c.K k ψ) + ht (c.K k ψ') := by
  have dom φ : c.σ.Dom (sheaf (perm g (c.K k φ))) := c.σ.dom_sheaf (c.reg_of_alg (by simp)) (On.compl (On.image (c.on_K k φ) g) hg)
  have riemann {φ} (b : Bdl (c.K k φ)) : k' * rk (c.K k φ) - ht (c.K k φ) ≤ rk (c.multiples g k' k φ) := by
    have := c.σ.le_rk_Γ (k := k') (dom φ)
    rwa [sat_sheaf (Invariant.bdl_perm g b), height_sheaf (Invariant.bdl_perm g b), Emb.rk_eq, Invariant.ht_perm g b] at this
  have sup : ψ ⊔ ψ' = ψ + ψ' := funext fun σ => by obtain e | e := dis σ <;> simp [e, p.nonneg, p'.nonneg]
  have inf : c.K k ψ ⊓ c.K k ψ' = ⊥ := by
    rw [← rk_eq_zero, ← c.K_sup p p', sup, c.rk_K (p.add p'), integral_add' p.integrable p'.integrable, w]; simp
  replace inf : c.multiples g k' k ψ ⊓ c.multiples g k' k ψ' = ⊥ := by
    rw [multiples, multiples, ← c.σ.Γ_inf _ (dom _) (dom _), ← sheaf_inf (Invariant.bdl_perm g b) (Invariant.bdl_perm g b'), ← Hom.map_inf, inf]; simp
  have sum : rk (c.K k ψ) + rk (c.K k ψ') = k := by simp [c.rk_K p, c.rk_K p', ← w, p.integral_nonneg, p'.integral_nonneg, add_comm]
  have := rk_sup_add_inf (c.multiples g k' k ψ) (c.multiples g k' k ψ')
  rw [inf, rk_bot] at this
  rw [Orbits.excess_top₂, Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul, ← sum]
  linarith [riemann b, riemann b']

variable [IsMulCommutative Z] [GraphBoxes c] [Fibres c] (lip : c.Lipschitz)
include lip

theorem bezout : ∃ C ≥ 0, ∀ {ψ ψ' : Z → ℝ} {k : ℕ}, IsProfile ψ → IsProfile ψ' → Continuous ψ → Continuous ψ' → (∀ σ, ψ σ = 0 ∨ ψ' σ = 0) →
    (∫ σ, ψ σ) + ∫ σ, ψ' σ = k → Bdl (c.K k ψ) → Bdl (c.K k ψ') → ∀ (I : Finset c.Orbit) (π : c.Orbit → Z) (B : c.Orbit → Set Z),
    (∀ γ, π γ ∈ Subgroup.zpowers γ.period) → (∀ γ, MeasurableSet (B γ) ∧ Bornology.IsBounded (B γ)) →
    ∑ γ ∈ I, Z.pos γ.period * ∫ σ in B γ, crossing C ψ ψ' (π γ) σ ≤ ht (c.K k ψ) + ht (c.K k ψ') := by
  obtain ⟨C, C₀, area⟩ := c.area_le lip
  refine ⟨C, C₀, fun {ψ ψ' k} p p' cψ cψ' dis w b b' I π B per hB => le_of_forall_pos_le_add fun ε pos => ?_⟩
  obtain ⟨g, hg⟩ := Site.exists_disjoint c.σ.countable c.σ.countable
  obtain ⟨τ, τ₀, hτ⟩ := ((Z.continuous_exp.mul cψ).bddAbove_range_of_hasCompactSupport p.compact.mul_left).exists_ge 1
  obtain ⟨η, η₀, small⟩ := exists_pos_mul_lt pos (∑ γ ∈ I, (Z.pos γ.period + 1) + k)
  choose P hP using fun γ => exists_stairs (C := C) (π := π γ) cψ cψ' p.nonneg p'.nonneg (hB γ).1 (hB γ).2 (sub_lt_self _ η₀)
  choose Q fine hQ using fun γ : c.Orbit =>
    have := fine_neBot (Ω := domain γ.out.period) measurableSet_domain isBounded_domain
    ((eventually_fine (Ω := domain γ.out.period) (P γ).pos).and
      (((tendsto_sum_vol isBounded_domain).mul_const ((P γ).area C)).eventually_const_lt (sub_lt_self _ η₀))).exists
  obtain ⟨k', le, wide⟩ := ((Periodic.sum_conditions_le I Quotient.out (fun _ _ _ _ => Quotient.out_equiv_out.1) (one_pos.trans_le τ₀) Q η₀).and
    (I.eventually_all.2 fun γ _ => eventually_all.2 fun j => tendsto_natCast_atTop_atTop.eventually_ge_atTop (τ * (Q γ).vol j))).exists
  specialize le _ (c.multiples g k' k ψ ⊔ c.multiples g k' k ψ') (c.C.neutral (c.C.toClass.sup (c.σ.const_Γ ..) (c.σ.const_Γ ..)))
  replace le := le_trans (sum_le_sum fun γ m => sum_le_sum fun j _ => area hg (c.place γ.out.place) (P γ) (γ.out.stab_eq.ge (per γ)) p p'
    (fun σ => hτ _ ⟨σ, rfl⟩) ((Q γ).compact j) ((fine γ).2 j) (wide γ m j) (by linarith [p.integral_nonneg])) le
  refine (sum_le_sum (g := fun γ => ∑ j, (Q γ).vol j * (P γ).area C + (Z.pos γ.period + 1) * η) fun γ _ => ?_).trans ?_
  · have := hQ γ
    rw [volume_domain γ.out.pos, sum_mul] at this
    unfold Orbit.period; linarith [mul_lt_mul_of_pos_left (hP γ) γ.out.pos]
  · rw [sum_add_distrib, ← sum_mul]
    rw [Nat.card_fin] at le
    linarith [c.exc_top_multiples_sup_le hg p p' dis w b b' k']

variable {c} in
theorem IsBump.crossings (b : c.IsBump ψ) : Crossings (Orbit.period (c := c)) (corr ψ) ((∫ σ, ψ σ) ^ 2) := by
  obtain ⟨C, C₀, le⟩ := c.bezout lip
  obtain ⟨p, cψ, pos, -, D, height⟩ := b
  refine crossings_of_bezout (D := D) cψ p.compact (fun γ => γ.out.pos) p.nonneg (by rintro rfl; simp at pos) C₀ fun h h₀ z dis I j => ?_
  obtain ⟨s, e⟩ : ∃ s, s = ((1 + h) * ∫ σ, ψ σ)⁻¹ := ⟨_, rfl⟩
  have s₀ : 0 < s := by rw [e]; positivity
  obtain ⟨b, t⟩ := height s s₀ 1 1
  obtain ⟨b', t'⟩ := height _ (mul_pos s₀ h₀) z 1
  replace le := (le ((p.shift 1).smul s₀.le) ((p.shift z).smul (mul_pos s₀ h₀).le) (by unfold Flow.shift; fun_prop) (by unfold Flow.shift; fun_prop)
    (by simpa [Flow.shift, s₀.ne', h₀.ne'] using dis) (by simp [integral_const_mul, e]; field_simp) b b' I (fun γ => γ.period ^ j γ) (fun _ => tsupport ψ)
    (by simp) fun _ => ⟨IsCompact.measurableSet p.compact, IsCompact.isBounded p.compact⟩).trans (add_le_add t t')
  have scale π σ : crossing C (s • Z.shift 1 ψ) ((s * h) • Z.shift z ψ) π σ = s ^ 2 * crossing C ψ (fun σ => h * ψ (σ * z⁻¹)) π σ := by
    simp only [crossing, Flow.shift, Pi.smul_apply, smul_eq_mul, inv_one, mul_one]; ring
  simp only [scale, integral_const_mul, mul_left_comm _ (s ^ 2), ← mul_sum] at le
  refine le_of_mul_le_mul_left (le.trans_eq ?_) (pow_pos s₀ 2)
  rw [e, Z.exp_one, Nat.cast_one]; field_simp

end GaussianFoundations.Curve

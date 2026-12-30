-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Graphs.SubspaceDrift

noncomputable section
namespace GaussianFoundations.Curve
open Lin.Sub Sheaf Places Graphs Filter Topology MeasureTheory Set
variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {t : ℝ}

omit [RegularDivisors L] in
theorem Point.Fine.quantile_meet {y : c.Point} (f : y.Fine) (l : c.S.t₁ < t) (z z' : Z) :
    quantile (y.meet z z') t =ᵐ[volume] y.graph fun σ => Z.exp z * c.S.q t (z * σ * z'⁻¹) := f.ae_unit_pos.mono fun v p => by
  by_cases m : v ∈ y.Ω univ
  · have k := mul_pos (p m) (Z.exp_pos z)
    have e := f.tail_meet (p m) z z'
    simp only [Point.graph, ← mul_assoc] at e ⊢
    have b := (e _).trans_le (c.S.s_q_le l _)
    refine (quantile_le (mul_nonneg k.le (by simp)) b).eq_of_not_lt fun h => lt_irrefl _ ((lt_quantile_iff ⟨_, b⟩ (by simp)).2 ?_)
    rwa [← div_lt_iff₀' k, c.S.lt_q_iff l (div_nonneg (by simp) k.le), ← e, mul_div_cancel₀ _ k.ne'] at h
  · rw [Point.graph, y.unit_eq_zero m, zero_mul]
    exact (quantile_le le_rfl ((tail_le_share ..).trans ((f.share_meet_le m z z').trans l.le))).antisymm (by simp)

variable (c)

omit [RegularDivisors L] in
theorem exists_bump [GraphHeights c] [GraphBoxes c] {V : Set Z} (hV : V ∈ 𝓝 1) : ∃ ψ, IsProfile ψ ∧ Continuous ψ ∧ tsupport ψ ⊆ V ∧
    0 < ∫ σ, ψ σ ∧ ∫ σ, Z.exp σ * ψ σ = ∫ σ, ψ σ ∧ ∀ h > (0 : ℝ), ∀ z k, Bdl (c.K k (h • Z.shift z ψ)) ∧
      ht (c.K k (h • Z.shift z ψ)) ≤ h * Z.exp z * ((∫ σ, ψ σ) * k + 450 * c.S.C₀ ^ 2 * h) := by
  obtain ⟨t, l, l', s⟩ := c.S.exists_bump hV
  refine ⟨_, c.S.isProfile_bump l, c.S.continuous_bump l, s, c.S.integral_bump_pos l l', ?_, fun h p z k => ?_⟩
  · conv_lhs => rw [← GraphBoxes.adj_bump l]
    simp [Flow.adj, (Z.exp_pos _).ne', integral_inv_eq_self]
  · simpa using GraphHeights.out (c := c) (k := k) z l l' p k.cast_nonneg le_rfl

theorem boxes [GraphBoxes c] (lip : c.Lipschitz) : ∃ C ≥ 0, ∀ {g : Equiv.Perm Site}, Disjoint (g '' c.σ.sites) c.σ.sites → ∀ {ψ}, IsProfile ψ →
    ∀ {Θ S : Set Z}, MeasurableSet Θ → Bornology.IsBounded Θ → MeasurableSet S → Bornology.IsBounded S → ∀ {a b ν : ℝ}, 0 ≤ a → 0 ≤ b → ∀ k' k,
    let e := exc ((c.σ.copy g).Γ k' (sheaf (c.K k ψ)))
      ((perm g (c.K k' (Θ.indicator fun _ => a))).left (Fin k) ⊔ (c.K k (S.indicator fun _ => b)).right (Fin k'))
    ((∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → Z.exp σ ≤ ν ∧ a ≤ Z.exp σ * ψ σ) → e ≤ C * ν * b ^ 2 * (volume.real Θ * volume.real S)) ∧
    (0 < ν → (∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → ν ≤ Z.exp σ ∧ b ≤ ψ σ) → e ≤ C * ν⁻¹ * a ^ 2 * (volume.real Θ * volume.real S)) := by
  obtain ⟨C, hC⟩ := GraphBoxes.thin_lipschitz lip
  have thin {m a b} (ha : 0 ≤ a) (hb : 0 ≤ b) (l : a ≤ m) : GraphBoxes.ℓ c m a b ≤ C * b ^ 2 := by simpa [l] using hC m a b (ha.trans l) ha hb
  have C0 : 0 ≤ C := by simpa using (GraphBoxes.nonneg ..).trans (thin le_rfl zero_le_one le_rfl)
  refine ⟨C, C0, fun {g} d ψ p Θ S m k m' k' a b ν ha hb n' n => ?_⟩
  intro e
  have key M (h : ∀ σ, ∀ θ ∈ Θ, σ * θ ∈ S → Z.exp σ * GraphBoxes.ℓ c (ψ σ) ((Z.exp σ)⁻¹ * a) b ≤ M) : e ≤ M * (volume.real Θ * volume.real S) := by
    refine (GraphBoxes.exc_le n' p (.const m k ha) (.const m' k' hb) d (c.reg_of_alg (c.alg_K _ _)) (On.compl (c.on_K _ _) d) le_rfl).trans ?_
    have mp := measurePreserving_prod_mul_swap_right (volume : Measure Z) volume
    have ms := mp.measurable (m.prod m')
    have v := mp.measure_preimage (m.prod m').nullMeasurableSet
    rw [Measure.prod_prod, ← Measure.volume_eq_prod] at v
    refine (integral_mono_of_nonneg (.of_forall fun x => mul_nonneg (Z.exp_pos _).le (GraphBoxes.nonneg ..))
      ((integrableOn_const (C := M) (v ▸ ENNReal.mul_ne_top k.measure_lt_top.ne k'.measure_lt_top.ne)).integrable_indicator ms)
      (.of_forall fun ⟨σ, θ⟩ => ?_)).trans_eq (by simp [integral_indicator_const _ ms, Measure.real, v, mul_comm])
    by_cases i : θ ∈ Θ ∧ σ * θ ∈ S
    · simpa [i] using h σ θ i.1 i.2
    have := Z.exp_pos σ
    rw [indicator_of_notMem (by exact i)]
    refine mul_nonpos_of_nonneg_of_nonpos this.le ((GraphBoxes.mono (p.nonneg σ) le_rfl le_rfl).trans ?_)
    rw [GraphBoxes.zero (mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => ha) _)) (indicator_nonneg (fun _ _ => hb) _)]
    obtain i | i := not_and_or.1 i <;> simp [i]
  refine ⟨fun h => key _ fun σ θ i j => ?_, fun p h => key _ fun σ θ i j => ?_⟩ <;> have x := Z.exp_pos σ <;> obtain ⟨l, l'⟩ := h σ θ i j
  · exact (mul_le_mul l (thin (by positivity) hb ((inv_mul_le_iff₀ x).2 l')) (GraphBoxes.nonneg ..) (x.le.trans l)).trans_eq (by ring)
  · rw [GraphBoxes.symm]
    calc _ ≤ Z.exp σ * (C * ((Z.exp σ)⁻¹ * a) ^ 2) := by gcongr; exact thin hb (by positivity) l'
      _ = C * (Z.exp σ)⁻¹ * a ^ 2 := by field_simp
      _ ≤ _ := by gcongr

end GaussianFoundations.Curve

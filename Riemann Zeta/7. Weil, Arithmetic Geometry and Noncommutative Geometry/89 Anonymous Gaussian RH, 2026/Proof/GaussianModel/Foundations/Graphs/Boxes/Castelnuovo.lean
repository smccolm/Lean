import GaussianModel.Foundations.Graphs.Boxes.ThinBoxBounds

noncomputable section
namespace GaussianFoundations.Boxes
open Filter Topology MeasureTheory Set
open scoped Pointwise
variable {Z : Flow} {Λ : (Z → ℝ) → (Z → ℝ) → (Z → ℝ) → ℝ} {ψ : Z → ℝ} {ω : ℝ → ℝ} {m H C : ℝ}

theorem Rules.castelnuovo (R : Rules Λ) (F : IsEven (ell Λ)) (hC : 0 < C) (T : ∀ b > 0, ell Λ 1 1 b ≤ C * b * ω (C * b))
    (t : Tendsto ω (𝓝[>] 0) (𝓝 0)) (h : IsProfile ψ) (hm : 0 ≤ m)
    (l : ∀ φ' φ, IsProfile φ' → IsProfile φ → ∫ σ, φ σ = m → (∫ σ, φ' σ) * m - Λ ψ φ' φ ≤ H) : m * ∫ σ, Z.exp σ * ψ σ ≤ H := by
  let c (n : ℝ) σ := min ((Z.exp σ)⁻¹ * n) (ψ σ)
  let G (n : ℝ) σ := Z.exp σ * (c n σ - n * ell Λ (ψ σ) (c n σ) n⁻¹)
  have e := Z.exp_pos
  have c0 {n} (p : 0 < n) σ : 0 ≤ c n σ := le_min (by have := e σ; positivity) (h.1 σ)
  have M n : AEStronglyMeasurable (G n) := by
    have : AEStronglyMeasurable (c n) := (Z.continuous_exp.aestronglyMeasurable.inv₀.mul_const n).inf h.2.1
    exact Z.continuous_exp.aestronglyMeasurable.mul
      (this.sub ((F.continuous.comp_aestronglyMeasurable (h.2.1.prodMk (this.prodMk aestronglyMeasurable_const))).const_mul n))
  have B {n} (p : 0 < n) σ : ‖G n σ‖ ≤ Z.exp σ * ψ σ := by
    have a := mul_nonneg p.le (F.nonneg (h.1 σ) (c0 p σ) (inv_pos.2 p).le)
    have b := (le_mul_inv_iff₀ p).1 (F.le (h.1 σ) (c0 p σ) (inv_pos.2 p).le)
    rw [Real.norm_of_nonneg (mul_nonneg (e σ).le (by linarith))]
    exact mul_le_mul_of_nonneg_left ((sub_le_self _ a).trans (min_le_right ..)) (e σ).le
  have i := h.integrable_mul Z.continuous_exp
  have pos := eventually_gt_atTop (0 : ℝ)
  refine le_of_tendsto ((tendsto_integral_filter_of_dominated_convergence _ (.of_forall M) (pos.mono fun n p => .of_forall (B p)) i
    (.of_forall fun σ => Tendsto.const_mul _ ?_)).const_mul m) (pos.mono fun n p => ?_)
  · have : Tendsto (fun n : ℝ => n * ell Λ (ψ σ) (ψ σ) n⁻¹) atTop (𝓝 0) := by
      obtain z | q := (h.1 σ).eq_or_lt'
      · exact tendsto_nhds_of_eventually_eq (pos.mono fun n p => by simp [z, F.zero le_rfl (inv_pos.2 p).le])
      refine squeeze_zero' (g := fun n => C * ψ σ * ω (n * (ψ σ / C))⁻¹) (pos.mono fun n p => mul_nonneg p.le (F.nonneg q.le q.le (by positivity)))
        (pos.mono fun n p => ?_) (mul_zero (C * ψ σ) ▸ (t.comp (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_id.atTop_mul_const (div_pos q hC)))).const_mul _)
      grw [F.thin T q le_rfl (by positivity)]
      apply le_of_eq; field_simp
    refine (sub_zero (ψ σ) ▸ this.const_sub (ψ σ) : Tendsto _ _ (𝓝 (ψ σ))).congr' ?_
    filter_upwards [eventually_ge_atTop (Z.exp σ * ψ σ)] with n k
    simp [c, min_eq_right ((le_inv_mul_iff₀ (e σ)).2 k)]
  have p' := (inv_pos.2 p).le
  set S := positionStrip Z (m * n / 2)
  have P : IsProfile (ind S n⁻¹) := (Piece.piece_positionStrip _).ind p'
  have P' := (Piece.of_compact (A := (tsupport ψ)⁻¹ * S) ((IsCompact.inv h.3).mul (Z.isCompact_setOf_pos_mem_Icc ..))).ind p.le
  have mass : ∫ σ, ind S n⁻¹ σ = m := by rw [(Piece.piece_positionStrip _).integral, volume_positionStrip (by positivity)]; field_simp
  refine le_trans ?_ (l _ _ P' P mass)
  have j := F.integrable h P' P
  rw [R.formula h P' P, mul_comm m]
  have mp : MeasurePreserving (Homeomorph.shearMulRight Z) := measurePreserving_prod_mul ..
  have : ∫ p : Z × Z, G n p.1 * ind S n⁻¹ (p.1 * p.2) = (∫ σ, G n σ) * m :=
    mass ▸ (mp.integral_comp (Homeomorph.measurableEmbedding _) fun p => G n p.1 * ind S n⁻¹ p.2).trans (integral_prod_mul ..)
  refine this.ge.trans ((integral_mono (f := fun p : Z × Z => G n p.1 * ind S n⁻¹ (p.1 * p.2))
    (mp.integrable_comp_of_integrable ((i.mono' (M n) (.of_forall (B p))).mul_prod P.2))
    ((integrable_sides P'.2 P.2).sub j) fun ⟨σ, θ⟩ => ?_).trans_eq (by rw [integral_sub' (integrable_sides P'.2 P.2) j, integral_sides, mass]))
  have e := e σ
  have a := mul_nonneg (inv_pos.2 e).le (P'.1 θ)
  simp only [Pi.sub_apply, integrand]
  by_cases k : ψ σ ≠ 0 ∧ σ * θ ∈ S
  · rw [ind_of_mem k.2, ind_of_mem (by simpa using mul_mem_mul (inv_mem_inv.2 (subset_tsupport ψ k.1)) k.2)]
    convert! mul_le_mul_of_nonneg_left (F.sub_mono (h.1 σ) (c0 p σ) p' (min_le_left ..) le_rfl) e.le using 1 <;> simp only [G, field]
  · have : G n σ * ind S n⁻¹ (σ * θ) = 0 := by
      obtain z | z := not_and_or.1 k
      · simp [show G n σ = 0 by simpa [not_not.1 z] using B p σ]
      · simp [ind, z]
    grw [this, F.le (h.1 σ) a (P.1 _)]
    simp [← mul_assoc, e.ne']

end GaussianFoundations.Boxes

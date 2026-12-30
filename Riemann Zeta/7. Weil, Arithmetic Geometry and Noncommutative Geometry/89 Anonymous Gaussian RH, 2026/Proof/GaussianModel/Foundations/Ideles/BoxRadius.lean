-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Ideles.UniformDistributionOfSites

noncomputable section
namespace GaussianFoundations.Ideles
open NumberField Filter Topology Function Module mixedEmbedding
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable (K) in
theorem finite_pnorm_le (t : ℝ) : {v : Place K | pnorm v ≤ t}.Finite :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) ⌊t⌋₊).preimage (f := fun v : Place K => v.asIdeal)
    fun _ _ _ _ => IsDedekindDomain.HeightOneSpectrum.ext).subset fun v (h : pnorm v ≤ t) => Nat.le_floor h

/-- `Nat.log (pnorm v) ⌊t⌋₊`, as used in `Ideles.le_lcmExp`, `Ideles.lcmExp_mul`. -/
def lcmExp (v : Place K) (t : ℝ) : ℕ := Nat.log (pnorm v) ⌊t⌋₊

theorem le_lcmExp {v : Place K} {t : ℝ} (h : 1 ≤ t) {k : ℕ} : k ≤ lcmExp v t ↔ (pnorm v : ℝ) ^ k ≤ t := by
  rw [lcmExp, Nat.le_log_iff_pow_le (one_lt_pnorm v) (Nat.floor_pos.2 h).ne', Nat.le_floor_iff (by positivity), Nat.cast_pow]

theorem lcmExp_mul (v : Place K) {t : ℝ} (h : 1 ≤ t) (j : ℕ) : lcmExp v (t * pnorm v ^ j) = lcmExp v t + j := by
  have key (k) : k + j ≤ lcmExp v (t * pnorm v ^ j) ↔ k ≤ lcmExp v t := by
    rw [le_lcmExp h, le_lcmExp (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (one_lt_pnorm' v).le)), pow_add,
      mul_le_mul_iff_left₀ (pow_pos (pnorm_pos v) j)]
  have := key (lcmExp v t); have := key (lcmExp v t + 1); omega

variable (K) in
/-- Construction for box radius used in `Ideles.norm_lcmIdele`, `Ideles.arch_lcmIdele_inv`. -/
def lcmIdele (t : ℝ) : Idele K := ∏ v ∈ (finite_pnorm_le K t).toFinset, primeIdele v ^ lcmExp v t

theorem arch_lcmIdele_inv (t : ℝ) : arch (lcmIdele K t)⁻¹.1 = 1 := arch_eq_one_iff.2 (by simp [lcmIdele])

theorem norm_lcmIdele (v : Place K) {t : ℝ} (h : 1 ≤ t) : ‖ev v (lcmIdele K t).1‖ = (pnorm v : ℝ)⁻¹ ^ lcmExp v t := by
  rw [lcmIdele, Units.coe_prod, map_prod, Finset.prod_eq_single v (fun v' _ n => by simp [ev_primeIdele_ne n.symm])]
  · simp
  intro n
  have : ¬1 ≤ lcmExp v t := by rw [le_lcmExp h]; simpa using n
  simp [show lcmExp v t = 0 by omega]

theorem chebyshev {t : ℝ} (h : 1 ≤ t) : inorm (lcmIdele K t)⁻¹ ≤ Real.exp (6 * t) ^ finrank ℚ K := by
  have le : (⌊t⌋₊.lcmUpto : ℝ) ≤ Real.exp (6 * t) := by
    rw [← Real.log_le_iff_le_exp (mod_cast Nat.lcmUpto_pos _), ← Chebyshev.psi_eq_log_lcmUpto, ← Chebyshev.psi_eq_psi_coe_floor]
    have : Real.log 4 = 2 * Real.log 2 := by rw [← Real.log_rpow two_pos]; norm_num
    nlinarith [Chebyshev.psi_le_const_mul_self (zero_le_one.trans h), Real.log_two_lt_d9]
  have dvd (v : Place K) : pnorm v ^ lcmExp v t ∣ ⌊t⌋₊.lcmUpto :=
    Finset.dvd_lcm (f := id) (Finset.mem_Icc.2 ⟨Nat.one_le_pow _ _ (one_lt_pnorm v).le, Nat.pow_log_le_self _ (Nat.floor_pos.2 h).ne'⟩)
  have ne := ⌊t⌋₊.lcmUpto_ne_zero
  generalize ⌊t⌋₊.lcmUpto = L at *
  have : ((lcmIdele K t)⁻¹ * diag (.mk0 (L : K) (mod_cast ne))).1 ∈ cube K (Real.exp (6 * t)) := by
    rw [Units.val_mul, diag_val, Units.val_mk0, map_natCast]
    refine ⟨?_, fun v => ?_⟩
    · rw [map_mul, arch_lcmIdele_inv, one_mul, map_natCast, norm_le_iff_normAtPlace]
      exact fun w => (normAtPlace_real w L).trans_le (by simpa)
    rw [map_mul, ev_inv, map_natCast, norm_mul, norm_inv, inv_mul_le_one₀ (norm_ev_pos ..), norm_lcmIdele v h]
    exact (norm_nat_le_of_dvd v (dvd v)).trans (by simpa using (norm_le_pow_iff v _ _).2 (Ideal.pow_mem_pow v.asIdeal.absNorm_mem (lcmExp v t)))
  simpa using inorm_le this ∅

private theorem lower {x : Idele K} (h : x.1 ∈ cube K 2) : (∀ v, (pnorm v : ℝ)⁻¹ ^ lcmExp v (2 ^ finrank ℚ K / inorm x) ≤ ‖ev v x.1‖) ∧
    ∀ w, (normAtPlace w (arch x.1))⁻¹ ≤ 2 ^ finrank ℚ K / inorm x := by
  have p := inorm_pos x
  refine ⟨fun v => ?_, fun w => ?_⟩
  · have one : 1 ≤ 2 ^ finrank ℚ K / inorm x := (one_le_div p).2 (by simpa using inorm_le h ∅)
    obtain ⟨k, e⟩ := Int.eq_ofNat_of_zero_le (a := ord v x) (by
      have := h.2 v
      rwa [norm_ev, zpow_le_one_iff_right₀ (one_lt_pnorm' v), neg_nonpos] at this)
    have e : ‖ev v x.1‖ = (pnorm v : ℝ)⁻¹ ^ k := by simp [norm_ev, e]
    refine e ▸ pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le) ((le_lcmExp one).2 ?_)
    rw [le_div_comm₀ (pow_pos (pnorm_pos v) k) p]
    simpa [e, div_eq_mul_inv] using inorm_le h {v}
  have pos (w) : 0 < normAtPlace w (arch x.1) := (normAtPlace_nonneg ..).lt_of_ne' ((x.isUnit.map arch).map _).ne_zero
  have le (w) : normAtPlace w (arch x.1) / 2 ≤ 1 := (div_le_one two_pos).2 (norm_le_iff_normAtPlace.1 h.1 w)
  have := Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun w => (normAtPlace w (arch x.1) / 2) ^ w.mult) (Finset.subset_univ {w})
    (fun w _ => (pow_pos (half_pos (pos w)) _).le) fun w _ _ => pow_le_one₀ (half_pos (pos w)).le (le w)
  rw [Finset.prod_singleton] at this
  replace := this.trans ((pow_le_of_le_one (half_pos (pos w)).le (le w) InfinitePlace.mult_ne_zero).trans (half_le_self (pos w).le))
  simp only [div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← mixedEmbedding.norm_apply] at this
  rw [inv_le_comm₀ (pos w) (by positivity), inv_div]
  refine le_trans (div_le_div_of_nonneg_right ?_ (by positivity)) this
  rw [inorm_eq]; exact mul_le_of_le_one_right (mixedEmbedding.norm_nonneg _) (finprod_le h.2 ∅)

/-- Predicate for box radius used in `Ideles.exists_radii`, `Theta.isRadius`. -/
def IsRadius (X : Finset K) (ρ : Kˣ) (size : ℝ) : Prop :=
  ∀ a ∈ X, ∀ b ∈ X, a ≠ b → IsIntegral ℤ (ρ / (a - b)) ∧ ∀ w : InfinitePlace K, w (ρ / (a - b)) ≤ Real.exp size / 2

variable (K) in
theorem exists_radii : ∃ C ≥ 1, ∃ (S : Finset (Place K)) (ρ : Idele K → Kˣ), ∀ x, inorm x ≤ 1 →
    (∀ z, IsRadius (box x z) (ρ x) (C / inorm x)) ∧ (∀ v : Place K, v.valuation K (ρ x) ≤ WithZero.exp (ord v x)) ∧
    ∀ v ∉ S, ∀ j : ℕ, v.valuation K (ρ (x * primeIdele v ^ j)) = v.valuation K (ρ x) := by
  obtain ⟨A, one, red⟩ := exists_reduced K
  have n : finrank ℚ K ≠ 0 := finrank_pos.ne'
  obtain ⟨t, ht⟩ : ∃ t : Idele K → ℝ, ∀ x, t x = 2 ^ finrank ℚ K / inorm x := ⟨_, fun _ => rfl⟩
  have big (x) (h : inorm x ≤ 1) : 1 ≤ t x := ht x ▸ (one_le_div (inorm_pos x)).2 (h.trans (one_le_pow₀ one_le_two))
  have : ∀ x : Idele K, inorm x ≤ 1 → ∃ ρ : Kˣ, ‖arch (x * diag ρ).1‖ ≤ A * Real.exp (6 * t x) ^ finrank ℚ K ∧ ∀ v,
      ‖ev v (x * diag ρ).1‖ ≤ (pnorm v : ℝ)⁻¹ ^ lcmExp v (t x) ∧ (A < pnorm v → (pnorm v : ℝ)⁻¹ ^ lcmExp v (t x) ≤ ‖ev v (x * diag ρ).1‖) := by
    intro x h
    have p := inorm_pos ((lcmIdele K (t x))⁻¹ * x)
    obtain ⟨r, q, e⟩ : ∃ r ≥ 0, r ^ finrank ℚ K = A * inorm ((lcmIdele K (t x))⁻¹ * x) :=
      ⟨_, by positivity, Real.rpow_inv_natCast_pow (by positivity) n⟩
    obtain ⟨ρ, m⟩ := red _ r q e.ge
    have low (v) := inorm_le m {v}
    simp only [inorm.map_mul _ (diag ρ), inorm_diag, e, Finset.prod_singleton, mul_comm A, mul_assoc (inorm _), mul_le_mul_iff_right₀ p] at low
    rw [mul_assoc, Units.val_mul] at m low
    refine ⟨ρ, le_trans (b := r) ?_ (le_of_pow_le_pow_left₀ n (by positivity) (le_trans ?_ (le_self_pow₀ ?_ n))), fun v => ?_⟩
    · have := m.1; rwa [map_mul, arch_lcmIdele_inv, one_mul] at this
    · have := inorm_pos (lcmIdele K (t x))⁻¹
      grw [e, map_mul, h, mul_one, chebyshev (big x h)]
    · exact one_le_mul_of_one_le_of_one_le one (one_le_pow₀ (Real.one_le_exp (by linarith [big x h])))
    rw [← norm_lcmIdele v (big x h), ← inv_mul_le_one₀ (norm_ev_pos ..), ← one_le_inv_mul₀ (norm_ev_pos v (lcmIdele K (t x))),
      ← norm_inv, ← norm_mul, ← ev_inv, ← map_mul]
    refine ⟨m.2 v, fun l => not_lt.1 fun k => (low v).not_gt ?_⟩
    grw [norm_lt_one_iff.1 k]; exact (inv_mul_lt_one₀ (pnorm_pos v)).2 l
  choose! ρ size le ge using this
  refine ⟨(2 * A + finrank ℚ K * 6) * 2 ^ finrank ℚ K, one_le_mul_of_one_le_of_one_le (le_add_of_le_of_nonneg (by linarith) (by positivity))
    (one_le_pow₀ one_le_two), (finite_pnorm_le K A).toFinset, ρ, fun x h => ⟨fun z a p b q ne => ?_, fun v => ?_, fun v m j => ?_⟩⟩
  · obtain ⟨fin, inf⟩ := lower (x := x * diag (.mk0 _ (sub_ne_zero.2 ne))) (sub_mem_of_box p q)
    rw [map_mul, inorm_diag, mul_one, ← ht] at fin inf
    refine ⟨isIntegral_iff.2 fun v => ?_, fun w => ?_⟩
    · have := (div_le_one (norm_ev_pos ..)).2 ((le x h v).trans (fin v))
      simpa only [Units.val_mul, map_mul, norm_mul, mul_div_mul_left _ _ (norm_ev_pos v x).ne', diag_val, ev_algebraMap, Units.val_mk0,
        map_div₀, norm_div] using this
    have := mul_le_mul (norm_le_iff_normAtPlace.1 (size x h) w) (inf w) (inv_nonneg.2 (normAtPlace_nonneg ..)) (by positivity)
    simp only [← div_eq_mul_inv, Units.val_mul, map_mul, mul_div_mul_left _ _ ((x.isUnit.map arch).map (normAtPlace w)).ne_zero, diag_val,
      arch_algebraMap, normAtPlace_apply, Units.val_mk0] at this
    grw [map_div₀, this, mul_div_assoc, ← ht, add_mul, Real.exp_add, mul_assoc _ 6, Real.exp_nat_mul, ← Real.add_one_le_exp (2 * A * t x)]
    linarith [show 0 < Real.exp (6 * t x) ^ finrank ℚ K by positivity]
  · exact integral_at_iff.1 ((le x h v).trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le)))
  have e (x) (h) := (le x h v).antisymm (ge x h v (by simpa using m))
  have := e (x * primeIdele v ^ j) (by
    rw [map_mul, map_pow, inorm_primeIdele]
    exact (mul_le_of_le_one_right (inorm_pos x).le (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_lt_pnorm' v).le))).trans h)
  rw [show t (x * primeIdele v ^ j) = t x * pnorm v ^ j by simp [ht]; field_simp, lcmExp_mul v (big x h), pow_add, ← e x h] at this
  simp only [Units.val_mul, map_mul, norm_mul, Units.val_pow_eq_pow_val, map_pow, norm_pow, norm_ev_primeIdele, diag_val, ev_algebraMap] at this
  rw [mul_right_comm, mul_left_inj' (pow_pos (inv_pos.2 (pnorm_pos v)) j).ne', mul_right_inj' (norm_ev_pos v x).ne'] at this
  simp only [← valued_algebraMap]
  exact (Valued.toNormedField.norm_le_iff.1 this.le).antisymm (Valued.toNormedField.norm_le_iff.1 this.ge)

end GaussianFoundations.Ideles

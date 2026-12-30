-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.Characters
import GaussianModel.Foundations.Hecke.Measures
import GaussianModel.Foundations.Hecke.Poles

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField Ideles Statement Filter Topology MeasureTheory Set Complex
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {χ : Class K →ₜ* Circle} {ψ : Hecke K} {s : ℂ}

/-- Predicate for laplace transforms used in `HeckeCharacters₂.Matches.prime`, `HeckeCharacters₂.exists_matches`. -/
def Matches (χ : Class K →ₜ* Circle) (ψ : Hecke K) : Prop :=
  ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 → Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → pull χ (atFin v ϖ) = ψ.χ v.asIdeal

theorem exists_matches (χ : Class K →ₜ* Circle) : ∃ ψ, Matches χ ψ := ((sameCharacters K).1 χ).imp fun _ h => h.1

theorem exists_matches' (ψ : Hecke K) : ∃ χ, Matches χ ψ := ((sameCharacters K).2.1 ψ).exists

theorem Matches.prime (h : Matches χ ψ) {v : Place K} (c : IsCoprime v.asIdeal ψ.𝔪) : χ (primeClass v) = ψ.χ v.asIdeal :=
  h v _ c ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap _).trans (intValuation_uniformiser v)))

theorem Matches.ext (h : Matches χ ψ) {η : Class K →ₜ* Circle} (n : ℕ) (k : ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 →
    Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → pull η (atFin v ϖ) = ψ.χ v.asIdeal ^ n) : ∀ z, χ z ^ n = η z :=
  QuotientGroup.mk_surjective.forall.2 fun x => (χ.pow_apply ..).symm.trans <| ext_uniformizer (pull_diag (χ ^ n)) (pull_diag η) ψ.ne_bot
    (fun v ϖ c e => (χ.pow_apply ..).trans (Circle.ext (by rw [k v ϖ c e, ← h v ϖ c e]; rfl))) x

variable (K) in
/-- Construction for laplace transforms used in `HeckeCharacters₂.normChar_apply`, `HeckeCharacters₂.exists_eq_normChar`. -/
def normChar (τ : ℝ) : Class K →ₜ* Circle :=
  ⟨.mk' (fun z => Circle.exp (τ * pos z)) (by simp [mul_add]), Circle.exp.continuous.comp (continuous_pos.const_mul τ)⟩

theorem normChar_apply (τ : ℝ) (z : Class K) : (normChar K τ z : ℂ) = exp (τ * I * pos z) :=
  (Circle.coe_exp _).trans (by simp [mul_right_comm])

theorem pos_atFin {v : Place K} {ϖ} (e : Valued.v ϖ.val = WithZero.exp (-1 : ℤ)) : pos (atFin v ϖ : Class K) = Real.log (pnorm v) := by
  have e := e.trans ((valued_algebraMap v _).trans ((v.valuation_of_algebraMap _).trans (intValuation_uniformiser v))).symm
  have : ‖ϖ.1‖ = (pnorm v : ℝ)⁻¹ :=
    (le_antisymm (Valued.toNormedField.norm_le_iff.2 e.le) (Valued.toNormedField.norm_le_iff.2 e.ge)).trans (norm_uniformiser v)
  rw [pos_mk, inorm_apply, finprod_eq_single _ v fun w n => by simp [fin_ne n]]
  simp [this]

theorem Matches.isPower_iff (h : Matches χ ψ) : ψ.IsPower s ↔ ∀ z, χ z = exp (s * pos z) := by
  have e (v : Place K) (s : ℂ) : (pnorm v : ℂ) ^ s = exp (s * Real.log (pnorm v)) := by
    rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.2 (one_lt_pnorm v).ne_bot), natCast_log, mul_comm]
  refine ⟨fun p z => ?_, fun k 𝔞 => ?_⟩
  · obtain ⟨τ, rfl⟩ : ∃ τ : ℝ, s = τ * I := ⟨s.im, by simpa [p.re] using s.re_add_im.symm⟩
    rw [← normChar_apply, ← h.ext (η := normChar K τ) 1 fun v ϖ c u => ?_, pow_one]
    rw [pow_one, p _ v.ne_bot c, e, ← pos_atFin u]; exact normChar_apply ..
  induction 𝔞 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ 𝔞 u => simp [Ideal.isUnit_iff.1 u]
  | h₃ 𝔞 𝔭 n p ih =>
    intro _ c
    let v : Place K := .ofPrime p
    have := h.prime (v := v) c.of_mul_left_left
    rw [k, pos_primeClass, ← e] at this
    rw [map_mul, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow, ih n c.of_mul_left_right]
    exact congrArg (· * _) this.symm

theorem finite_pnorm_eq (p : ℕ) : {v : DegOne K | pnorm v.1 = p}.Finite := (finite_pnorm_le K p).subset fun _ e => (Nat.cast_le (α := ℝ)).2 e.le

/-- Construction for laplace transforms used in `HeckeCharacters₂.poles_coef`, `HeckeCharacters₂.Matches.coef_eq`. -/
def coef (F : Class K → ℂ) (p : ℕ) : ℂ := ∑ v ∈ (finite_pnorm_eq (K := K) p).toFinset, F (primeClass v.1)

theorem Matches.coef_eq (h : Matches χ ψ) (F : ℂ → ℂ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → coef (fun z => F (χ z)) p = ∑ 𝔞 ∈ Hecke.ofNorm K p, F (ψ.χ 𝔞) := by
  filter_upwards [ψ.eventually_coprime] with p c hp
  refine Finset.sum_nbij (·.1.asIdeal) (by simp) (fun v _ w _ e => by ext1; ext1; exact e) (fun 𝔞 m => ?_)
    fun v m => congrArg F (h.prime (c hp _ (by simpa using m)))
  obtain rfl := Hecke.mem_ofNorm.1 m
  exact ⟨⟨⟨𝔞, Ideal.isPrime_of_irreducible_absNorm hp, mt Ideal.absNorm_eq_zero_iff.2 hp.ne_zero⟩, hp⟩, by simp, rfl⟩

variable (χ)

/-- `(exists_matches χ).choose.residue`, as used in `HeckeCharacters₂.res_eq_polar`, `HeckeCharacters₂.Matches.res_eq`. -/
def res : ℂ → ℂ := (exists_matches χ).choose.residue

theorem poles_coef : Poles (coef (χ ·)) (res χ) :=
  (Hecke.poles _).congr (((exists_matches χ).choose_spec.coef_eq id).mono fun _ e p => (e p).symm)

variable {χ} in
theorem Matches.res_eq (h : Matches χ ψ) (l : 1 / 2 < s.re) : res χ s = ψ.residue s := (poles_coef χ).unique ψ.poles (h.coef_eq id) l

/-- `if ∀ z, χ z = exp (s * pos z) then 1 else 0`, as used in `HeckeCharacters₂.res_eq_polar`, `HeckeCharacters₂.polar_eq_zero`. -/
def polar (s : ℂ) : ℂ := if ∀ z, χ z = exp (s * pos z) then 1 else 0

theorem res_eq_polar (l : 1 ≤ s.re) : res χ s = polar χ (s - 1) := by
  simp only [res, Hecke.res_eq _ l, (exists_matches χ).choose_spec.isPower_iff, polar]

theorem polar_eq_zero (n : s.re ≠ 0) : polar χ s = 0 := ite_eq_right fun h => n ((exists_matches χ).choose_spec.isPower_iff.2 h).re

theorem poles_value (ψ : Hecke K) {n : ℕ} (n₀ : 0 < n) (order : ∀ v : Place K, IsCoprime v.asIdeal ψ.𝔪 → ψ.χ v.asIdeal ^ n = 1)
    {ω : ℂ} (root : ω ^ n = 1) : ∃ χ : Class K →ₜ* Circle, (∀ z, (χ z : ℂ) ^ n = 1) ∧
      (∀ z, ∑ k ∈ .range n, ω⁻¹ ^ k * (χ ^ k) z = if χ z = ω then (n : ℂ) else 0) ∧
      Poles (fun p => ∑ 𝔞 ∈ Hecke.ofNorm K p, if ψ.χ 𝔞 = ω then n else 0) fun s => ∑ k ∈ .range n, ω⁻¹ ^ k * res (χ ^ k) s := by
  obtain ⟨χ, m⟩ := exists_matches' ψ
  have one (z) : (χ z : ℂ) ^ n = 1 := congr($(m.ext (η := 1) n (fun v _ c _ => (order v c).symm) z).1)
  have ω₀ : ω ≠ 0 := ne_zero_pow n₀.ne' (by simp [root])
  have sum (z) : ∑ k ∈ .range n, ω⁻¹ ^ k * (χ ^ k) z = if χ z = ω then (n : ℂ) else 0 := by
    simp only [χ.pow_apply, Circle.coe_pow, ← mul_pow]
    split_ifs with e
    · simp [e, ω₀]
    rw [geom_sum_eq (by rwa [Ne, inv_mul_eq_one₀ ω₀, eq_comm])]; simp [mul_pow, one, root]
  refine ⟨χ, one, sum, (Poles.sum (fun k => (poles_coef (χ ^ k)).const_mul _) _).congr
    ((m.coef_eq fun x => if x = ω then n else 0).mono fun p e hp => ?_)⟩
  simp only [← e hp, coef, ← sum, Finset.mul_sum]
  exact Finset.sum_comm

variable [Facts K]

omit [Facts K] in
theorem Tame.converges_char {μ : Measure (Class K)} (h : Tame μ pos) : Converges μ pos (χ ·) 0 :=
  h.converges (Continuous.measurable (by fun_prop)) (by simp)

theorem hasSum_laplace (l : 1 < s.re) :
    HasSum (fun v : DegOne K => Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1)) (laplace (primes K) pos (χ ·) (s - 1)) :=
  (hasSum_primes ((tame_primes K).converges_char χ (s - 1) (by simpa))).congr_fun fun v => by
    have : (pnorm v.1 : ℂ) ≠ 0 := mod_cast v.2.ne_zero
    rw [pos_primeClass, neg_sub, sub_eq_add_neg, add_mul, exp_add, one_mul, real_smul]; push_cast
    rw [exp_log this]; field_simp

theorem residues_primes : Residues (fun s => laplace (primes K) pos (χ ·) (s - 1)) (res χ) := by
  refine (poles_coef χ).2.congr (fun s l => .trans (tsum_congr fun p => ?_) ((hasSum_laplace χ l).tsum_fiberwise (pnorm ·.1)).tsum_eq) fun _ _ => rfl
  rw [show (fun v : DegOne K => pnorm v.1) ⁻¹' {p} = (finite_pnorm_eq (K := K) p).toFinset by ext; simp,
    Finset.tsum_subtype' _ fun v : DegOne K => Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1),
    LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re l), primed, ← ite_zero_mul, coef, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v m => ?_
  obtain rfl : pnorm v.1 = p := by simpa using m
  rw [ite_eq_left v.2, cpow_def_of_ne_zero (mod_cast v.2.ne_zero), neg_mul, exp_neg, natCast_log]; ring_nf

omit [Facts K] in
theorem exists_eq_normChar (h : ∀ z, pos z = 0 → χ z = 1) : ∃ τ, χ = normChar K τ := by
  obtain ⟨l, e⟩ := exists_linear ⟨fun t => χ (real K t), by simp, by simp [real_add]⟩ (χ.continuous.comp continuous_real)
  refine ⟨l 1, ContinuousMonoidHom.ext fun z => ?_⟩
  have := h (z / real K (pos z)) (by simp)
  rw [map_div, div_eq_one] at this
  exact this.trans ((e _).trans (congrArg _ (by simpa [mul_comm] using l.map_smul (pos z) 1)))

theorem residues_half {c : ℂ} (le : c.re ≤ 1) : Residues (fun s => laplace (half K) pos (χ ·) (s - c)) fun s => polar χ (s - c) := by
  by_cases! h : ∀ z, pos z = 0 → χ z = 1
  · obtain ⟨τ, rfl⟩ := exists_eq_normChar χ h
    obtain ⟨ψ, m⟩ := exists_matches (normChar K τ)
    refine (Residues.pole (τ * I + c)).congr (fun s l => ?_) fun s _ => ?_
    · have p := (Facts.measurePreserving_pos (K := K)).restrict_preimage (measurableSet_Ioi (a := 0))
      simp only [laplace, normChar_apply, ← exp_add, ← add_mul]
      rw [half, ← integral_map (f := fun x : ℝ => exp ((-(s - c) + τ * I) * x)) p.aemeasurable (by fun_prop), p.map_eq,
        integral_exp_mul_complex_Ioi (by simp; linarith), neg_div, ← div_neg]
      simp; ring
    · simp only [polar, ← sub_eq_iff_eq_add]; congr 1
      exact propext ⟨fun e => e ▸ normChar_apply τ, fun e => (m.isPower_iff.2 e).unique (m.isPower_iff.2 (normChar_apply τ))⟩
  obtain ⟨u, z, n⟩ := h
  have n : (χ u : ℂ) ≠ 1 := mt Circle.coe_eq_one.1 n
  refine (Residues.of_analytic (F := fun _ => 0) fun _ _ => analyticAt_const).congr (fun s _ => .symm ?_)
    fun s _ => (ite_eq_right fun e => n (by simp [e, z])).symm
  rw [laplace, half, ← integral_indicator (continuous_pos.measurable measurableSet_Ioi)]
  refine eq_zero_of_mul_eq_self_left n (.trans ?_ (integral_mul_left_eq_self _ u))
  simp [← integral_const_mul, indicator, z, mul_left_comm]

end GaussianFoundations.HeckeCharacters₂

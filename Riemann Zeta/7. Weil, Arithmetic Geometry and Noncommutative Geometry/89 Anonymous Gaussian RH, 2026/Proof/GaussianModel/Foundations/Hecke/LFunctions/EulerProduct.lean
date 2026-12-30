-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.PrimePowers

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField IsDedekindDomain Complex Filter Topology HeckeCharacters₂

local notation "Place" K:max => HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {s : ℂ} {𝔞 : Ideal (𝓞 K)}

variable (K) in
theorem summable_ideals {σ : ℝ} (h : 1 < σ) : Summable fun 𝔞 : Ideal (𝓞 K) => ((𝔞.absNorm : ℝ) ^ σ)⁻¹ := by
  obtain ⟨a, ne, le⟩ := (((tendsto_sub_one_mul_dedekindZeta_nhdsGT K).eventually_ne
    (ofReal_ne_zero.2 (dedekindZeta_residue_ne_zero K))).and
    (nhdsWithin_le_nhds (eventually_le_nhds h))).exists
  have := (LSeriesSummable.of_re_le_re (s := a) (s' := σ) le
    (not_not.1 (mt (LSeries.eq_zero_of_not_LSeriesSummable _ _) (right_ne_zero_of_mul ne)))).norm
  have _ (n) : Finite {𝔞 : Ideal (𝓞 K) // 𝔞.absNorm = n} := Ideal.finite_setOfPred_absNorm_eq n
  refine (Equiv.sigmaFiberEquiv fun 𝔞 : Ideal (𝓞 K) => 𝔞.absNorm).summable_iff.1 ((summable_sigma_of_nonneg fun _ => ?_).2
    ⟨fun n => .of_finite, this.congr fun n => ?_⟩)
  · dsimp; positivity
  rw [tsum_congr (g := fun _ => ((n : ℝ) ^ σ)⁻¹) fun a => by simp [a.2], LSeries.norm_term_eq]
  split_ifs with z
  · simp [z, (zero_lt_one.trans h).ne']
  · simp [div_eq_mul_inv]

/-- Construction for euler product used in `Statement.Hecke.term_eq`, `Statement.Hecke.term_apply`. -/
def term (s : ℂ) : Ideal (𝓞 K) →* ℂ where
  toFun 𝔞 := ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s
  map_one' := by simp
  map_mul' a b := by simp only [map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]; ring

theorem term_apply : ψ.term s 𝔞 = ψ.χ 𝔞 / (𝔞.absNorm : ℂ) ^ s := rfl

theorem term_eq : ψ.term s 𝔞 = ψ.χ 𝔞 * exp (-s * Real.log 𝔞.absNorm) := by
  obtain rfl | h := eq_or_ne 𝔞 ⊥
  · simp [term_apply]
  rw [term_apply, cpow_def_of_ne_zero (by simpa [Ideal.absNorm_eq_zero_iff]), div_eq_mul_inv, ← exp_neg]
  push_cast; ring_nf

theorem norm_term_le (h : s.re ≠ 0) : ‖ψ.term s 𝔞‖ ≤ ((𝔞.absNorm : ℝ) ^ s.re)⁻¹ := by
  rw [term_apply, norm_div, norm_natCast_cpow_of_re_ne_zero _ h, ← one_div]; gcongr; exact ψ.norm_le _

theorem norm_term_lt (h : 0 < s.re) (v : Place K) : ‖ψ.term s v.asIdeal‖ < 1 :=
  (ψ.norm_term_le h.ne').trans_lt (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (mod_cast HeightOneSpectrum.one_lt_absNorm v) h))

theorem summable_term (h : 1 < s.re) : Summable (ψ.term s) :=
  (summable_ideals K h).of_norm_bounded fun _ => ψ.norm_term_le (by linarith)

/-- `∑' 𝔞, ψ.term s 𝔞`, as used in `Statement.Hecke.series_eq`, `Statement.Hecke.twist_series`. -/
def series (s : ℂ) : ℂ := ∑' 𝔞, ψ.term s 𝔞

open Classical in
theorem sieve (h : 1 < s.re) (T : Finset (Place K)) :
    HasSum (fun 𝔞 => if ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0)
      ((∏ v ∈ T, (1 - ψ.term s v.asIdeal)) * ψ.series s) := by
  induction T using Finset.cons_induction with
  | empty => simpa [series] using (ψ.summable_term h).hasSum
  | cons v T m ih =>
    have k (w) (hw : w ∈ T) (𝔞) : w.asIdeal ∣ v.asIdeal * 𝔞 ↔ w.asIdeal ∣ 𝔞 := by
      rw [w.prime.dvd_mul, or_iff_right]
      exact fun d => m (IsDedekindDomain.HeightOneSpectrum.ext ((prime_dvd_prime_iff_eq w.prime v.prime).1 d) ▸ hw)
    have := ((mul_right_injective₀ v.ne_bot).hasSum_iff
      (f := fun 𝔞 => if v.asIdeal ∣ 𝔞 ∧ ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0)
        fun 𝔞 n => ite_eq_right fun ⟨⟨b, e⟩, _⟩ => n ⟨b, e.symm⟩).1
      ((ih.mul_left (ψ.term s v.asIdeal)).congr_fun fun 𝔞 => by simp +contextual [k])
    convert ih.sub this using 1
    · ext 𝔞; by_cases d : v.asIdeal ∣ 𝔞 <;> simp [d]
    · rw [Finset.prod_cons]; ring

/-- `ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / ((x.2 : ℕ) * (size x : ℂ) ^ s)`, as used in `Statement.Hecke.logTerm_eq`, `Statement.Hecke.summable_logTerm`. -/
def logTerm (s : ℂ) (x : Power K) : ℂ := ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / ((x.2 : ℕ) * (size x : ℂ) ^ s)

theorem logTerm_eq (x) : ψ.logTerm s x = ψ.term s (x.1.asIdeal ^ (x.2 : ℕ)) / (x.2 : ℕ) := by
  rw [term_apply, logTerm, map_pow, map_pow, size]; ring

theorem summable_logTerm (h : 1 < s.re) : Summable (ψ.logTerm s) :=
  ((ψ.summable_term h).norm.comp_injective pow_injective).of_norm_bounded fun x => by
    rw [logTerm_eq, norm_div, norm_natCast]; exact div_le_self (norm_nonneg _) (Nat.one_le_cast.2 x.2.2)

theorem hasSum_log (h : 1 < s.re) : HasSum (fun v : Place K => -log (1 - ψ.term s v.asIdeal)) (∑' x, ψ.logTerm s x) :=
  (ψ.summable_logTerm h).hasSum.prod_fiberwise fun v => by
    refine ((PNat.coe_injective.hasSum_iff fun n k => ?_).2
      (hasSum_taylorSeries_neg_log (ψ.norm_term_lt (zero_lt_one.trans h) v))).congr_fun fun n => ?_
    · simp [Nat.eq_zero_of_not_pos fun p => k ⟨⟨n, p⟩, rfl⟩]
    · simp [logTerm_eq]

theorem series_eq (h : 1 < s.re) : ψ.series s = exp (∑' x, ψ.logTerm s x) := by
  classical
  have lt := ψ.norm_term_lt (zero_lt_one.trans h)
  have P := (ψ.hasSum_log h).neg.cexp
  have e (v : Place K) : exp (log (1 - ψ.term s v.asIdeal)) = 1 - ψ.term s v.asIdeal :=
    exp_log (sub_ne_zero.2 fun e => by simpa [← e] using lt v)
  simp only [Function.comp_def, neg_neg, e] at P
  have Q := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (g := fun 𝔞 => if 𝔞 = 1 then 1 else 0)
    (f := fun (T : Finset (Place K)) 𝔞 => if ∀ v ∈ T, ¬v.asIdeal ∣ 𝔞 then ψ.term s 𝔞 else 0) (ψ.summable_term h).norm
    (fun 𝔞 => by
      split_ifs with t
      · subst t; exact tendsto_const_nhds.congr fun T => by rw [ite_eq_left fun v _ => v.prime.not_dvd_one, map_one]
      obtain ⟨M, m, le⟩ := 𝔞.exists_le_maximal (by simpa using t)
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop {⟨M, m.isPrime, NeZero.ne M⟩}).mono fun T k => ?_)
      exact (ite_eq_right fun a => a _ (k (Finset.mem_singleton_self _)) (Ideal.dvd_iff_le.2 le)).symm)
    (.of_forall fun T 𝔞 => by split_ifs <;> simp)
  simp only [(ψ.sieve h _).tsum_eq, tsum_ite_eq] at Q
  have := tendsto_nhds_unique (Tendsto.mul_const (ψ.series s) P) Q
  rw [exp_neg, inv_mul_eq_one₀ (exp_ne_zero _)] at this
  exact this.symm

theorem series_ne_zero (h : 1 < s.re) : ψ.series s ≠ 0 := ψ.series_eq h ▸ exp_ne_zero _

theorem hasProd (h : 1 < s.re) : HasProd (fun v : Place K => (1 - ψ.term s v.asIdeal)⁻¹) (ψ.series s) :=
  ψ.series_eq h ▸ (ψ.hasSum_log h).cexp.congr_fun fun v => by
    rw [Function.comp_apply, exp_neg, exp_log (sub_ne_zero.2 fun e => by simpa [← e] using ψ.norm_term_lt (zero_lt_one.trans h) v)]

theorem series_eq_exp (h : 1 < s.re) : ψ.series s = exp (LSeries ψ.logCoeff s) := by
  rw [ψ.series_eq h, ← ((ψ.summable_logTerm h).hasSum.tsum_fiberwise size).tsum_eq]
  refine congrArg _ (tsum_congr fun n => ?_)
  rw [show size ⁻¹' {n} = (powers K n : Set (Power K)) by ext; simp, Finset.tsum_subtype', LSeries.term_of_ne_zero' (ne_zero_of_one_lt_re h),
    logCoeff, Finset.sum_div]
  exact Finset.sum_congr rfl fun x m => by rw [logTerm, mem_powers.1 m, div_div]

/-- `(Ideal.finite_factors ψ.ne_bot).toFinset`, as used in `Statement.Hecke.coprime_iff`, `Statement.Hecke.Induces.series_eq`. -/
def bad : Finset (Place K) := (Ideal.finite_factors ψ.ne_bot).toFinset

theorem coprime_iff : IsCoprime 𝔞 ψ.𝔪 ↔ ∀ v ∈ ψ.bad, ¬v.asIdeal ∣ 𝔞 := by
  simp only [bad, Set.Finite.mem_toFinset]
  exact ⟨fun c v a b => v.prime.not_isUnit (c.isUnit_of_dvd' b a), fun h => Ideal.coprime_of_no_prime_ge fun P a b p =>
    h ⟨P, p, ne_bot_of_le_ne_bot ψ.ne_bot b⟩ (Ideal.dvd_iff_le.2 b) (Ideal.dvd_iff_le.2 a)⟩

/-- `ψ.𝔪 ≤ φ.𝔪 ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞`, as used in `Statement.Hecke.Induces.series_eq`, `Statement.Hecke.one_induces`. -/
def Induces (φ ψ : Hecke K) : Prop := ψ.𝔪 ≤ φ.𝔪 ∧ ∀ 𝔞, IsCoprime 𝔞 ψ.𝔪 → φ.χ 𝔞 = ψ.χ 𝔞

theorem Induces.series_eq {φ ψ : Hecke K} (i : φ.Induces ψ) (h : 1 < s.re) :
    ψ.series s = (∏ v ∈ ψ.bad, (1 - φ.term s v.asIdeal)) * φ.series s := by
  refine (tsum_congr fun 𝔞 => ?_).trans (φ.sieve h ψ.bad).tsum_eq
  split_ifs with c <;> rw [← coprime_iff] at c
  · simp only [term_apply, i.2 _ c]
  · simp [term_apply, ψ.eq_zero _ c]

/-- `ψ * power τ ⊤ top_ne_bot`, as used in `Statement.Hecke.twist_𝔪`, `Statement.Hecke.twist_n`. -/
def twist (τ : ℝ) : Hecke K := ψ * power τ ⊤ top_ne_bot

variable (τ : ℝ)

@[simp] theorem twist_𝔪 : (ψ.twist τ).𝔪 = ψ.𝔪 := inf_top_eq _
@[simp] theorem twist_n : (ψ.twist τ).n = ψ.n := add_zero _
@[simp] theorem twist_t (v) : (ψ.twist τ).t v = ψ.t v + τ * v.mult := rfl

theorem twist_χ : (ψ.twist τ).χ 𝔞 = ψ.χ 𝔞 * (𝔞.absNorm : ℂ) ^ (τ * I) := by
  by_cases h : 𝔞 = ⊥ <;> simp [twist, power_χ, coprime_top, h]

theorem twist_term : (ψ.twist τ).term (s + τ * I) 𝔞 = ψ.term s 𝔞 := by
  obtain rfl | h := eq_or_ne 𝔞 ⊥
  · simp [term_apply]
  have : (𝔞.absNorm : ℂ) ≠ 0 := by simpa [Ideal.absNorm_eq_zero_iff]
  rw [term_apply, twist_χ, cpow_add _ _ this, mul_div_mul_right _ _ (cpow_ne_zero_iff.2 (.inl this)), term_apply]

theorem twist_series : (ψ.twist τ).series (s + τ * I) = ψ.series s := tsum_congr fun _ => ψ.twist_term τ

theorem isPower_iff : ψ.IsPower s ↔ ∀ 𝔞 ≠ ⊥, IsCoprime 𝔞 ψ.𝔪 → ψ.term s 𝔞 = 1 :=
  forall₃_congr fun 𝔞 h _ => (div_eq_one_iff_eq (by simp [Ideal.absNorm_eq_zero_iff, h])).symm

theorem twist_isPower : (ψ.twist τ).IsPower (s + τ * I) ↔ ψ.IsPower s := by simp only [isPower_iff, twist_term, twist_𝔪]

theorem twist_shift (v) : (ψ.twist τ).shift v = ψ.shift v - τ * I := by
  have : (v.mult : ℂ) ≠ 0 := by simp
  simp only [shift, order, twist_n, twist_t]; push_cast; field_simp; ring

variable {ψ} in
theorem Primitive.twist (p : ψ.Primitive) : (ψ.twist τ).Primitive := by
  simp only [Primitive, twist_𝔪]
  refine fun 𝔫 le H => p 𝔫 le fun a h c m => ?_
  have h' : (a : K) ≠ 0 := by simpa using h
  have := H a h c m
  rwa [Hecke.twist, mul_χ, mul_t, mul_n, arch_add h', (power τ ⊤ top_ne_bot).eq_arch h trivial,
    mul_left_inj' (arch_ne_zero h')] at this

end GaussianFoundations.Statement.Hecke

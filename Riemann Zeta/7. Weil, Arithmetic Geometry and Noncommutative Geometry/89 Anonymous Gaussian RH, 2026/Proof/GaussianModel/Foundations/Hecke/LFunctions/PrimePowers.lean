-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Basic

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open NumberField IsDedekindDomain Statement.Hecke Finset
open ArithmeticFunction (vonMangoldt)

theorem isOpen_re (a : ℝ) : IsOpen {s : ℂ | a < s.re} := isOpen_lt continuous_const Complex.continuous_re

variable {K : Type} [Field K] [NumberField K] {n p : ℕ}

variable (K) in
/-- `HeightOneSpectrum (𝓞 K) × ℕ+`, as used in `HeckeCharacters₂.mem_powers`, `HeckeCharacters₂.sum_log_le`. -/
abbrev Power := HeightOneSpectrum (𝓞 K) × ℕ+

/-- `x.1.asIdeal.absNorm ^ (x.2 : ℕ)`, as used in `HeckeCharacters₂.mem_powers`, `Statement.Hecke.logTerm`. -/
def size (x : Power K) : ℕ := x.1.asIdeal.absNorm ^ (x.2 : ℕ)

theorem pow_injective : Function.Injective fun x : Power K => x.1.asIdeal ^ (x.2 : ℕ) := by
  rintro ⟨v, i⟩ ⟨w, j⟩ (e : v.asIdeal ^ (i : ℕ) = w.asIdeal ^ (j : ℕ))
  obtain rfl : v = w := HeightOneSpectrum.ext (eq_of_prime_pow_eq v.prime w.prime i.2 e)
  rw [PNat.eq (pow_injective_of_not_isUnit v.prime.not_isUnit v.ne_bot e)]

variable (K) in
/-- `(ofNorm K n).preimage _ pow_injective.injOn`, as used in `HeckeCharacters₂.mem_powers`, `HeckeCharacters₂.sum_log_le`. -/
def powers (n : ℕ) : Finset (Power K) := (ofNorm K n).preimage _ pow_injective.injOn

@[simp] theorem mem_powers {x : Power K} : x ∈ powers K n ↔ size x = n := by simp [powers, size]

theorem isPrimePow_absNorm (v : HeightOneSpectrum (𝓞 K)) : IsPrimePow v.asIdeal.absNorm := by
  let := Ideal.Quotient.field v.asIdeal
  let := Fintype.ofFinite (𝓞 K ⧸ v.asIdeal)
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply] using FiniteField.isPrimePow_card (𝓞 K ⧸ v.asIdeal)

theorem minFac_mem (v : HeightOneSpectrum (𝓞 K)) : (v.asIdeal.absNorm.minFac : 𝓞 K) ∈ v.asIdeal := by
  have := v.asIdeal.absNorm_mem
  rw [← (isPrimePow_absNorm v).minFac_pow_factorization_eq, Nat.cast_pow] at this
  exact v.isPrime.mem_of_pow_mem _ this

theorem prod_absNorm_le (h : 0 < p) {T : Finset (HeightOneSpectrum (𝓞 K))} (m : ∀ v ∈ T, (p : 𝓞 K) ∈ v.asIdeal) :
    ∏ v ∈ T, v.asIdeal.absNorm ≤ p ^ Module.finrank ℚ K := by
  have : ∏ v ∈ T, v.asIdeal ∣ .span {(p : 𝓞 K)} := prod_dvd_of_coprime
    (fun v _ w _ n => Ideal.isCoprime_of_isMaximal (mt HeightOneSpectrum.ext n)) fun v k => Ideal.dvd_span_singleton.2 (m v k)
  have := map_dvd Ideal.absNorm this
  rw [map_prod, Ideal.absNorm_span_natCast, RingOfIntegers.rank] at this
  exact Nat.le_of_dvd (by positivity) this

theorem card_over_le (h : 1 < p) {T : Finset (HeightOneSpectrum (𝓞 K))} (m : ∀ v ∈ T, v.asIdeal.absNorm.minFac = p) :
    #T ≤ Module.finrank ℚ K :=
  (Nat.pow_le_pow_iff_right h).1 ((pow_card_le_prod _ _ _ fun v k => m v k ▸ Nat.minFac_le (isPrimePow_absNorm v).pos).trans
    (prod_absNorm_le (by omega) fun v k => m v k ▸ minFac_mem v))

theorem sum_log_le (n : ℕ) : ∑ x ∈ powers K n, Real.log x.1.asIdeal.absNorm ≤ vonMangoldt n * Module.finrank ℚ K := by
  classical
  obtain e | ⟨x, m⟩ := (powers K n).eq_empty_or_nonempty
  · rw [e]; exact mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  have pp : IsPrimePow n := mem_powers.1 m ▸ (isPrimePow_absNorm x.1).pow x.2.ne_zero
  have pos (v : HeightOneSpectrum (𝓞 K)) : (0 : ℝ) < v.asIdeal.absNorm := mod_cast (isPrimePow_absNorm v).pos
  rw [← sum_image (f := fun v : HeightOneSpectrum (𝓞 K) => Real.log v.asIdeal.absNorm), ← Real.log_prod fun v _ => (pos v).ne',
    ArithmeticFunction.vonMangoldt_apply, ite_eq_left pp, mul_comm, ← Real.log_pow]
  · refine Real.log_le_log (prod_pos fun v _ => pos v) (mod_cast prod_absNorm_le n.minFac_pos (forall_mem_image.2 fun y k => ?_))
    rw [← mem_powers.1 k, size, Nat.pow_minFac y.2.ne_zero]; exact minFac_mem _
  rintro ⟨v, i⟩ a ⟨w, j⟩ b (rfl : v = w)
  rw [PNat.eq (m := i) (n := j) (Nat.pow_right_injective (HeightOneSpectrum.one_lt_absNorm v) ((mem_powers.1 a).trans (mem_powers.1 b).symm))]

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField IsDedekindDomain HeckeCharacters₂ Finset Complex
open ArithmeticFunction (vonMangoldt)

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {p : ℕ} {s : ℂ}

/-- `∑ x ∈ powers K n, ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / (x.2 : ℕ)`, as used in `Statement.Hecke.norm_logCoeff`, `Statement.Hecke.abscissa_lt`. -/
def logCoeff (n : ℕ) : ℂ := ∑ x ∈ powers K n, ψ.χ x.1.asIdeal ^ (x.2 : ℕ) / (x.2 : ℕ)

/-- `LSeries.logMul ψ.logCoeff`, as used in `Statement.Hecke.norm_mangoldt`, `Statement.Hecke.mangoldt_prime`. -/
def mangoldt : ℕ → ℂ := LSeries.logMul ψ.logCoeff

theorem norm_mangoldt (n) : ‖ψ.mangoldt n‖ ≤ vonMangoldt n * Module.finrank ℚ K := by
  rw [mangoldt, LSeries.logMul, logCoeff, mul_sum]
  refine (norm_sum_le_of_le _ fun x m => ?_).trans (sum_log_le n)
  rw [← mem_powers.1 m, ← natCast_log, norm_mul, Complex.norm_of_nonneg (Real.log_natCast_nonneg _), size, Nat.cast_pow, Real.log_pow,
    norm_div, norm_natCast, norm_pow]
  grw [ψ.norm_le]
  rw [one_pow]; exact le_of_eq (by field_simp)

theorem norm_logCoeff (n) : ‖ψ.logCoeff n‖ ≤ Module.finrank ℚ K := by
  obtain e | ⟨x, m⟩ := (powers K n).eq_empty_or_nonempty
  · simp [logCoeff, e]
  have pp : IsPrimePow n := mem_powers.1 m ▸ (isPrimePow_absNorm x.1).pow x.2.ne_zero
  have := ψ.norm_mangoldt n
  grw [ArithmeticFunction.vonMangoldt_le_log, mangoldt, LSeries.logMul, ← natCast_log, norm_mul,
    Complex.norm_of_nonneg (Real.log_natCast_nonneg _)] at this
  exact le_of_mul_le_mul_left this (Real.log_pos (mod_cast pp.one_lt))

theorem mangoldt_prime (hp : p.Prime) : ψ.mangoldt p = Real.log p * ψ.coeff p := by
  have mem {x : Power K} : x ∈ powers K p ↔ x.1.asIdeal.absNorm = p ∧ x.2 = 1 := by simp [size, hp.pow_eq_iff]
  rw [mangoldt, LSeries.logMul, natCast_log]
  refine congrArg _ (sum_nbij (·.1.asIdeal) (fun x m => mem_ofNorm.2 (mem.1 m).1)
    (fun x a y b e => Prod.ext (HeightOneSpectrum.ext e) ((mem.1 a).2.trans (mem.1 b).2.symm)) (fun 𝔞 m => ?_) fun x m => by simp [(mem.1 m).2])
  have e := mem_ofNorm.1 m
  exact ⟨(⟨𝔞, Ideal.isPrime_of_irreducible_absNorm (e ▸ hp), fun z => hp.ne_zero (by simp [← e, z])⟩, 1), mem.2 ⟨e, rfl⟩, rfl⟩

theorem abscissa_lt (h : 1 < s.re) : LSeries.abscissaOfAbsConv ψ.logCoeff < s.re :=
  (LSeries.abscissaOfAbsConv_le_of_le_const ⟨_, fun n _ => ψ.norm_logCoeff n⟩).trans_lt (mod_cast h)

theorem summable_mangoldt (h : 1 < s.re) : LSeriesSummable ψ.mangoldt s := LSeriesSummable_logMul_of_lt_re (ψ.abscissa_lt h)

end GaussianFoundations.Statement.Hecke

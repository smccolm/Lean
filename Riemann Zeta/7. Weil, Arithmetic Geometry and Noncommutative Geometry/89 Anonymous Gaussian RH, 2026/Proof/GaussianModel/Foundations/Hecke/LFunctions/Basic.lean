-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Statement.HeckeRiemannHypothesis

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Complex ComplexConjugate

/-- `(‖z‖ : ℂ) ^ (t * I) * (z / ‖z‖) ^ n`, as used in `Statement.Hecke.unitaryComplexCharacter_eq`, `Statement.Hecke.unitaryComplexCharacter_one`. -/
def unitaryComplexCharacter (t : ℝ) (n : ℤ) (z : ℂ) : ℂ := (‖z‖ : ℂ) ^ (t * I) * (z / ‖z‖) ^ n

section
variable {t t' : ℝ} {n n' : ℤ} {z w : ℂ}

theorem ofReal_cpow_eq {x : ℝ} (h : 0 < x) (s : ℂ) : (x : ℂ) ^ s = exp (Real.log x * s) := by
  rw [cpow_def_of_ne_zero (by exact_mod_cast h.ne'), ofReal_log h.le]

theorem unitaryComplexCharacter_eq (h : z ≠ 0) : unitaryComplexCharacter t n z = exp ((t * Real.log ‖z‖ : ℝ) * I) * (z / ‖z‖) ^ n := by
  rw [unitaryComplexCharacter, ofReal_cpow_eq (norm_pos_iff.2 h)]; push_cast; ring_nf

theorem norm_unitaryComplexCharacter (h : z ≠ 0) : ‖unitaryComplexCharacter t n z‖ = 1 := by
  rw [unitaryComplexCharacter_eq h, norm_mul, norm_exp_ofReal_mul_I]; simp [h]

@[simp] theorem unitaryComplexCharacter_one : unitaryComplexCharacter t n 1 = 1 := by simp [unitaryComplexCharacter]

@[simp] theorem unitaryChar_zero_zero : unitaryComplexCharacter 0 0 z = 1 := by simp [unitaryComplexCharacter]

theorem unitaryComplexCharacter_mul : unitaryComplexCharacter t n (z * w) = unitaryComplexCharacter t n z * unitaryComplexCharacter t n w := by
  simp only [unitaryComplexCharacter, norm_mul, ofReal_mul]
  rw [mul_cpow_ofReal_nonneg (norm_nonneg _) (norm_nonneg _), mul_div_mul_comm, mul_zpow]; ring

theorem unitaryComplexCharacter_add (h : z ≠ 0) : unitaryComplexCharacter (t + t') (n + n') z = unitaryComplexCharacter t n z * unitaryComplexCharacter t' n' z := by
  have : (‖z‖ : ℂ) ≠ 0 := by simpa using h
  simp only [unitaryComplexCharacter, ofReal_add, add_mul]
  rw [cpow_add _ _ this, zpow_add₀ (div_ne_zero h this)]; ring

theorem unitaryComplexCharacter_neg (h : z ≠ 0) : unitaryComplexCharacter (-t) (-n) z = conj (unitaryComplexCharacter t n z) := by
  rw [← inv_eq_conj (norm_unitaryComplexCharacter h)]
  exact eq_inv_of_mul_eq_one_left (by rw [← unitaryComplexCharacter_add h]; simp)

theorem unitaryChar_conj (h : z ≠ 0) : unitaryComplexCharacter t n (conj z) = unitaryComplexCharacter t (-n) z := by
  have : ‖z / ‖z‖‖ = 1 := by simp [h]
  rw [unitaryComplexCharacter, unitaryComplexCharacter, zpow_neg, ← inv_zpow, inv_eq_conj this]; simp

end

variable {K : Type} [Field K] [NumberField K]

/-- Construction for lfunctions used in `Statement.Hecke.arch_eq`, `Statement.Hecke.arch_add`. -/
def arch (t : InfinitePlace K → ℝ) (n : InfinitePlace K → ℤ) : K →* ℂ where
  toFun a := ∏ v, unitaryComplexCharacter (t v) (n v) (v.embedding a)
  map_one' := by simp
  map_mul' a b := by simp [unitaryComplexCharacter_mul, Finset.prod_mul_distrib]

section
variable {t t' : InfinitePlace K → ℝ} {n n' : InfinitePlace K → ℤ} {a : K}

theorem arch_apply : arch t n a = ∏ v, unitaryComplexCharacter (t v) (n v) (v.embedding a) := rfl

theorem arch_eq : arch t n a = ∏ v : InfinitePlace K, (v a : ℂ) ^ (t v * I) * (v.embedding a / v a) ^ n v := by
  simp only [arch_apply, unitaryComplexCharacter, InfinitePlace.norm_embedding_eq]

theorem norm_arch (h : a ≠ 0) : ‖arch t n a‖ = 1 := by
  rw [arch_apply, norm_prod]
  exact Finset.prod_eq_one fun v _ => norm_unitaryComplexCharacter (by simpa using h)

theorem arch_ne_zero (h : a ≠ 0) : arch t n a ≠ 0 := fun e => by simpa [e] using norm_arch (t := t) (n := n) h

@[simp] theorem arch_zero_zero : arch 0 0 a = 1 := by simp [arch_apply]

theorem arch_add (h : a ≠ 0) : arch (t + t') (n + n') a = arch t n a * arch t' n' a := by
  simp only [arch_apply, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun v _ => unitaryComplexCharacter_add (by simpa using h)

theorem arch_neg (h : a ≠ 0) : arch (-t) (-n) a = conj (arch t n a) := by
  simp only [arch_apply, map_prod]
  exact Finset.prod_congr rfl fun v _ => unitaryComplexCharacter_neg (by simpa using h)

theorem arch_norm (τ : ℝ) (h : a ≠ 0) :
    arch (fun v => τ * v.mult) 0 a = ((|Algebra.norm ℚ a| : ℚ) : ℝ) ^ (τ * I : ℂ) := by
  have pos (v : InfinitePlace K) : 0 < v a := InfinitePlace.pos_iff.2 h
  rw [← InfinitePlace.prod_eq_abs_norm, ofReal_cpow_eq (Finset.prod_pos fun v _ => pow_pos (pos v) _),
    Real.log_prod fun v _ => (pow_pos (pos v) _).ne', arch_eq, ofReal_sum, Finset.sum_mul, exp_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [ofReal_cpow_eq (pos v), Real.log_pow]; simp; ring_nf

theorem absNorm_span (a : 𝓞 K) : ((Ideal.span {a}).absNorm : ℚ) = |Algebra.norm ℚ (a : K)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int]

end

variable (ψ φ : Hecke K) {𝔞 : Ideal (𝓞 K)}

theorem eq_arch {a : 𝓞 K} (h : a ≠ 0) (m : a - 1 ∈ ψ.𝔪) : ψ.χ (.span {a}) = arch ψ.t ψ.n (a : K) := by
  rw [ψ.principal a h m, arch_eq]

@[simp] theorem χ_bot : ψ.χ ⊥ = 0 := map_zero ψ.χ

@[simp] theorem χ_top : ψ.χ ⊤ = 1 := by rw [← Ideal.one_eq_top, map_one]

theorem ne_zero_iff : ψ.χ 𝔞 ≠ 0 ↔ 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 ψ.𝔪 :=
  ⟨fun h => ⟨fun e => h (by simp [e]), not_not.1 fun k => h (ψ.eq_zero _ k)⟩,
    fun h e => by simpa [e] using ψ.norm_eq 𝔞 h.1 h.2⟩

theorem norm_le (𝔞) : ‖ψ.χ 𝔞‖ ≤ 1 := by
  by_cases h : ψ.χ 𝔞 = 0
  · simp [h]
  · exact (ψ.norm_eq 𝔞 (ψ.ne_zero_iff.1 h).1 (ψ.ne_zero_iff.1 h).2).le

theorem absNorm_pos : 0 < ψ.𝔪.absNorm := Nat.pos_of_ne_zero fun h => ψ.ne_bot (Ideal.absNorm_eq_zero_iff.1 h)

omit [NumberField K] in
theorem coprime_top (𝔞 : Ideal (𝓞 K)) : IsCoprime 𝔞 ⊤ := Ideal.one_eq_top (R := 𝓞 K) ▸ isCoprime_one_right

omit [NumberField K] in
theorem coprime_mono {𝔪 𝔫 : Ideal (𝓞 K)} (h : IsCoprime 𝔞 𝔪) (le : 𝔪 ≤ 𝔫) : IsCoprime 𝔞 𝔫 := by
  rw [Ideal.isCoprime_iff_sup_eq] at h ⊢
  exact top_unique (h ▸ sup_le_sup_left le _)

omit [NumberField K] in
theorem coprime_inf {𝔪 𝔫 : Ideal (𝓞 K)} : IsCoprime 𝔞 (𝔪 ⊓ 𝔫) ↔ IsCoprime 𝔞 𝔪 ∧ IsCoprime 𝔞 𝔫 :=
  ⟨fun h => ⟨coprime_mono h inf_le_left, coprime_mono h inf_le_right⟩,
    fun h => coprime_mono (h.1.mul_right h.2) Ideal.mul_le_inf⟩

instance instMul : Mul (Hecke K) where
  mul ψ φ :=
    { χ := ⟨⟨fun 𝔞 => ψ.χ 𝔞 * φ.χ 𝔞, by simp⟩, by simp, fun a b => by simp only [map_mul]; ring⟩
      𝔪 := ψ.𝔪 ⊓ φ.𝔪
      ne_bot := Ideal.inf_ne_bot_of_ne_bot ψ.ne_bot φ.ne_bot
      norm_eq 𝔞 h c := by simp [ψ.norm_eq 𝔞 h (coprime_inf.1 c).1, φ.norm_eq 𝔞 h (coprime_inf.1 c).2]
      eq_zero 𝔞 h := mul_eq_zero.2 ((not_and_or.1 (mt coprime_inf.2 h)).imp (ψ.eq_zero 𝔞) (φ.eq_zero 𝔞))
      t := ψ.t + φ.t
      n := ψ.n + φ.n
      principal a h m := by
        rw [← arch_eq, arch_add (by simpa using h), ← ψ.eq_arch h m.1, ← φ.eq_arch h m.2]; rfl }

@[simp] theorem mul_χ : (ψ * φ).χ 𝔞 = ψ.χ 𝔞 * φ.χ 𝔞 := rfl
@[simp] theorem mul_𝔪 : (ψ * φ).𝔪 = ψ.𝔪 ⊓ φ.𝔪 := rfl
@[simp] theorem mul_t : (ψ * φ).t = ψ.t + φ.t := rfl
@[simp] theorem mul_n : (ψ * φ).n = ψ.n + φ.n := rfl

instance instInv : Inv (Hecke K) where
  inv ψ :=
    { χ := ⟨⟨fun 𝔞 => conj (ψ.χ 𝔞), by simp⟩, by simp, by simp⟩
      𝔪 := ψ.𝔪
      ne_bot := ψ.ne_bot
      norm_eq 𝔞 h c := by simp [ψ.norm_eq 𝔞 h c]
      eq_zero 𝔞 h := by simp [ψ.eq_zero 𝔞 h]
      t := -ψ.t
      n := -ψ.n
      principal a h m := by rw [← arch_eq, arch_neg (by simpa using h), ← ψ.eq_arch h m]; rfl }

@[simp] theorem inv_χ : ψ⁻¹.χ 𝔞 = conj (ψ.χ 𝔞) := rfl
@[simp] theorem inv_𝔪 : ψ⁻¹.𝔪 = ψ.𝔪 := rfl
@[simp] theorem inv_t : ψ⁻¹.t = -ψ.t := rfl
@[simp] theorem inv_n : ψ⁻¹.n = -ψ.n := rfl

open Classical in
/-- Construction for lfunctions used in `Statement.Hecke.power_χ`, `Statement.Hecke.power_𝔪`. -/
def power (τ : ℝ) (𝔪 : Ideal (𝓞 K)) (h : 𝔪 ≠ ⊥) : Hecke K where
  χ.toFun 𝔞 := if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then (𝔞.absNorm : ℂ) ^ (τ * I) else 0
  χ.map_zero' := by simp
  χ.map_one' := by simp [(coprime_top 𝔪).symm]
  χ.map_mul' a b := by
    simp only [ne_eq, Ideal.mul_eq_bot, IsCoprime.mul_left_iff, map_mul, Nat.cast_mul, natCast_mul_natCast_cpow]
    grind
  𝔪 := 𝔪
  ne_bot := h
  norm_eq 𝔞 h c := by
    simp [h, c, norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.1 h))]
  eq_zero 𝔞 h := by simp [h]
  t v := τ * v.mult
  n := 0
  principal a h m := by
    have c : IsCoprime (Ideal.span {a}) 𝔪 :=
      Ideal.isCoprime_iff_exists.2 ⟨a, Ideal.mem_span_singleton_self a, _, 𝔪.neg_mem m, by ring⟩
    rw [← arch_eq (t := fun v => τ * v.mult), arch_norm τ (by simpa using h), ← absNorm_span]
    simp [h, c, -Ideal.absNorm_span_singleton]

open Classical in
theorem power_χ (τ 𝔪 h) :
    (power τ 𝔪 h).χ 𝔞 = if 𝔞 ≠ ⊥ ∧ IsCoprime 𝔞 𝔪 then (𝔞.absNorm : ℂ) ^ (τ * I) else 0 := rfl

@[simp] theorem power_𝔪 (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).𝔪 = 𝔪 := rfl
@[simp] theorem power_t (τ) (𝔪 : Ideal (𝓞 K)) (h v) : (power τ 𝔪 h).t v = τ * v.mult := rfl
@[simp] theorem power_n (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).n = 0 := rfl

theorem isPower_power (τ) (𝔪 : Ideal (𝓞 K)) (h) : (power τ 𝔪 h).IsPower (τ * I) := fun _ a b => by
  rw [power_χ]; exact ite_eq_left ⟨a, b⟩

instance instOne : One (Hecke K) := ⟨power 0 ⊤ top_ne_bot⟩

theorem one_χ (h : 𝔞 ≠ ⊥) : (1 : Hecke K).χ 𝔞 = 1 := (isPower_power 0 ⊤ top_ne_bot 𝔞 h (coprime_top _)).trans (by simp)
@[simp] theorem one_𝔪 : (1 : Hecke K).𝔪 = ⊤ := rfl
@[simp] theorem one_t : (1 : Hecke K).t = 0 := funext fun _ => zero_mul _
@[simp] theorem one_n : (1 : Hecke K).n = 0 := rfl

theorem isPower_one : (1 : Hecke K).IsPower 0 := fun _ h _ => by simp [one_χ h]

/-- Predicate for lfunctions used in `Statement.Hecke.primitive_of_top`, `Statement.Hecke.exists_xi`. -/
def Primitive : Prop := ∀ 𝔫, ψ.𝔪 ≤ 𝔫 →
  (∀ a : 𝓞 K, a ≠ 0 → IsCoprime (.span {a}) ψ.𝔪 → a - 1 ∈ 𝔫 → ψ.χ (.span {a}) = arch ψ.t ψ.n (a : K)) → 𝔫 ≤ ψ.𝔪

theorem primitive_of_top (h : ψ.𝔪 = ⊤) : ψ.Primitive := fun _ _ _ => h ▸ le_top

variable (K) in
/-- `(Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset`, as used in `Statement.Hecke.mem_ofNorm`, `WeilBound.residue_nonpos`. -/
def ofNorm (n : ℕ) : Finset (Ideal (𝓞 K)) := (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).toFinset

@[simp] theorem mem_ofNorm {n : ℕ} : 𝔞 ∈ ofNorm K n ↔ 𝔞.absNorm = n := by simp [ofNorm]

/-- `∑ 𝔞 ∈ ofNorm K n, ψ.χ 𝔞`, as used in `Statement.Hecke.poles`, `Statement.Hecke.rest_le`. -/
def coeff (n : ℕ) : ℂ := ∑ 𝔞 ∈ ofNorm K n, ψ.χ 𝔞

open Classical in
/-- `if v.IsReal then (ψ.n v).natAbs % 2 else (ψ.n v).natAbs`, as used in `Statement.Hecke.smooth_law`, `Statement.Hecke.harmonic_pow`. -/
def order (v : InfinitePlace K) : ℕ := if v.IsReal then (ψ.n v).natAbs % 2 else (ψ.n v).natAbs

/-- `(ψ.order v - ψ.t v * I) / v.mult`, as used in `Statement.Hecke.shift_re`, `Statement.Hecke.le_shift`. -/
def shift (v : InfinitePlace K) : ℂ := (ψ.order v - ψ.t v * I) / v.mult

/-- In the treatment of lfunctions, `shifts` denotes `∑ v : InfinitePlace K, (Multiset.range v.mult).map fun i : ℕ => ψ.shift v + i`. -/
def shifts : Multiset ℂ := ∑ v : InfinitePlace K, (Multiset.range v.mult).map fun i : ℕ => ψ.shift v + i

/-- `(discr K).natAbs * ψ.𝔪.absNorm`, as used in `Statement.Hecke.level_pos`, `Statement.Hecke.finrank_le`. -/
def level : ℕ := (discr K).natAbs * ψ.𝔪.absNorm

/-- Construction for lfunctions used in `Statement.Hecke.logCond_le`, `Statement.Hecke.half_le_logCond`. -/
def logCond (s : ℂ) : ℝ := Real.log ψ.level + ∑ v : InfinitePlace K, v.mult * Real.log (2 + ‖s + ψ.shift v‖)

/-- Predicate for lfunctions used in `Statement.Hecke.IsXi.re_eq`, `Statement.Hecke.logDeriv_le`. -/
def RiemannHypothesisForCharacter : Prop := ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 / 2 < s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0

/-- Conditions for lfunctions with fields `smooth`, `decay`, `sum`. -/
structure Weight (ρ : ℂ) (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ 1 φ
  decay (A : ℝ) : ∃ C, ∀ y, ‖φ y‖ ≤ C * Real.exp (-A * |y|) ∧ ‖deriv φ y‖ ≤ C * Real.exp (-A * |y|)
  sum : ∀ σ > (1 / 2 : ℝ), ∃ C, ∀ y ≥ (0 : ℝ), ∃ S,
    HasSum (fun p : Nat.Primes => (Real.log p / p : ℝ) * ψ.coeff p * φ (Real.log p - y)) S ∧
      ‖S - exp ((ρ - 1) * y)‖ ≤ C * Real.exp ((σ - 1) * y)

end GaussianFoundations.Statement.Hecke

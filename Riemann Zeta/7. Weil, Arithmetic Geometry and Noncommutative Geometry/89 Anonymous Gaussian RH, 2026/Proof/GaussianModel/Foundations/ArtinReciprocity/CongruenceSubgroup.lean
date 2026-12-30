-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.ArtinReciprocity.HerbrandQuotient

noncomputable section
namespace GaussianFoundations.Artin
open NumberField Finset

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {r i j : ℕ} {x y : K}

/-- `∃ a b : 𝓞 K, x * (1 + r * b) = r ^ i * a`, as used in `Artin.Small.tr`, `Artin.Small.add`. -/
def Small (r i : ℕ) (x : K) : Prop := ∃ a b : 𝓞 K, x * (1 + r * b) = r ^ i * a

theorem one_add_ne_zero (hr : 1 < r) (b : 𝓞 K) : (1 + r * b : K) ≠ 0 := fun e => by
  have : IsUnit (r : 𝓞 K) := .of_mul_eq_one (-b) (RingOfIntegers.ext (by simp; linear_combination -e))
  simpa [hr.ne', Int.ofNat_isUnit] using (isUnit_map_iff (algebraMap ℤ (𝓞 K)) (r : ℤ)).1 (by simpa using this)

namespace Small

omit [NumberField K] in
theorem zero : Small r i (0 : K) := ⟨0, 0, by simp⟩

omit [NumberField K] in
theorem add : Small r i x → Small r i y → Small r i (x + y) := fun ⟨a, b, e⟩ ⟨c, d, f⟩ =>
  ⟨a * (1 + r * d) + c * (1 + r * b), b + d + r * b * d, by simp; linear_combination (1 + r * d : K) * e + (1 + r * b : K) * f⟩

omit [NumberField K] in
theorem neg : Small r i x → Small r i (-x) := fun ⟨a, b, e⟩ => ⟨-a, b, by simpa⟩

omit [NumberField K] in
theorem mul : Small r i x → Small r j y → Small r (i + j) (x * y) := fun ⟨a, b, e⟩ ⟨c, d, f⟩ =>
  ⟨a * c, b + d + r * b * d, by simp; linear_combination congr($e * $f)⟩

omit [NumberField K] in
theorem mono (h : Small r j x) (le : i ≤ j := by decide) : Small r i x := by
  obtain ⟨a, b, e⟩ := h; obtain ⟨k, rfl⟩ := le.dest
  exact ⟨r ^ k * a, b, by simp; linear_combination e⟩

omit [NumberField K] in
theorem sum {ι : Type*} {s : Finset ι} {f : ι → K} (h : ∀ k, Small r i (f k)) : Small r i (∑ k ∈ s, f k) :=
  sum_induction f _ (fun _ _ => add) zero fun k _ => h k

omit [NumberField F] in
theorem map (g : Gal(K/F)) : Small r i x → Small r i (g x) := fun ⟨a, b, e⟩ =>
  ⟨g • a, g • b, show g x * (1 + r * g b) = r ^ i * g a by simpa using congrArg g e⟩

omit [NumberField K] in
theorem div (h : Small r (i + 1) x) (k : IsIntegral ℤ (r * y)) : Small r i (y * x) := by
  obtain ⟨a, b, e⟩ := h
  obtain ⟨c, f⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 K)).1 k
  exact ⟨c * a, b, by simp [f]; linear_combination y * e⟩

theorem ne_zero (hr : 1 < r) : Small r 1 (x - 1) → x ≠ 0 := by
  rintro ⟨a, b, e⟩ rfl
  exact one_add_ne_zero hr (a + b) (by simp; linear_combination -e)

theorem inv (hr : 1 < r) (h : Small r 1 (x - 1)) : Small r 0 x⁻¹ :=
  have ⟨a, b, e⟩ := h
  ⟨1 + r * b, a + b, by simp [inv_mul_eq_iff_eq_mul₀ (h.ne_zero hr)]; linear_combination -e⟩

end Small

variable (F) in
/-- Construction for congruence subgroup used in `Artin.tr_eq`, `Artin.Small.tr`. -/
def tr : K →+ K := .mk' (fun x => ∑ g : Gal(K/F), g x) fun x y => by simp [sum_add_distrib]

theorem Small.tr (h : Small r i x) : Small r i (tr F x) := .sum h.map

theorem tr_eq [IsGalois F K] (x : K) : tr F x = algebraMap F K (Algebra.trace F K x) := (trace_eq_sum_automorphisms x).symm

variable (F K) in
/-- Structure for congruence subgroup with fields including `r`, `θ`, `b`, `one_lt`. See `Artin.Level.mem_Λ`. -/
structure Level where
  /-- Field of `Level` used by `Artin.Level.mem_Λ`, `Artin.Level.small`. -/
  r : ℕ
  /-- Field of `Level` used by `Artin.Level.Λ`. -/
  θ : K
  /-- Field of `Level` with values in `Gal(K/F) → K`. -/
  b : Gal(K/F) → K
  one_lt : 1 < r
  tr_θ : tr F θ = 1
  expand (x : K) : ∑ g, b g * tr F (θ * g x) = x
  int_θ : IsIntegral ℤ (r * θ)
  int_b (g : Gal(K/F)) : IsIntegral ℤ (r * b g)
  int_card : IsIntegral ℤ (r * (Nat.card Gal(K/F) : K)⁻¹)

instance [IsGalois F K] : Nonempty (Level F K) := by
  classical
  let e := IsGalois.normalBasis F K
  have ee (g) : e g = g (e 1) := IsGalois.normalBasis_apply g
  let t := Algebra.trace F K (e 1)
  have t0 : t ≠ 0 := fun z => one_ne_zero (Fintype.linearIndependent_iff.1 e.linearIndependent (fun _ => 1)
    (by simpa [← ee] using (trace_eq_sum_automorphisms (K := F) (e 1)).symm.trans (congrArg _ z)) 1)
  let b (g : Gal(K/F)) := t • e.traceDual g⁻¹
  obtain ⟨d, d0, h⟩ := exists_integral_multiples ℤ ℚ (insert (t⁻¹ • e 1) (insert (Nat.card Gal(K/F) : K)⁻¹ (univ.image b)))
  have k {x : K} (h : IsIntegral ℤ (d • x)) : IsIntegral ℤ ((2 * d.natAbs ^ 2 : ℕ) * x) := by
    convert h.smul (2 * d) using 1
    rw [← Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Int.natAbs_sq]; simp; ring
  refine ⟨2 * d.natAbs ^ 2, t⁻¹ • e 1, b, by nlinarith [Int.natAbs_pos.2 d0], ?_, fun x => ?_, k (h _ (by simp)),
    fun g => k (h _ (by simp)), k (h _ (by simp))⟩
  · rw [tr_eq, map_smul, smul_eq_mul, inv_mul_cancel₀ t0, map_one]
  refine (Fintype.sum_equiv (.inv _) _ _ fun g => ?_).trans (e.traceDual.sum_repr x)
  have : Algebra.trace F K (e 1 * g x) = Algebra.trace F K (x * e g⁻¹) := by
    rw [← Algebra.trace_eq_of_algEquiv g (x * _), ee g⁻¹]; simp [mul_comm]
  rw [tr_eq, smul_mul_assoc t⁻¹, map_smul, this, mul_comm, ← Algebra.smul_def]
  simp [b, smul_comm _ t, mul_smul, t0]

namespace Level
variable (L : Level F K)

/-- Construction for congruence subgroup used in `Artin.Level.mem_Λ`, `Artin.Level.small`. -/
def Λ : AddSubgroup K where
  carrier := {x | ∀ g : Gal(K/F), Small L.r 5 (tr F (L.θ * g x))}
  zero_mem' g := by simpa using Small.zero
  add_mem' a b g := by simpa [mul_add] using (a g).add (b g)
  neg_mem' a g := by simpa using (a g).neg

theorem mem_Λ (h : Small L.r 6 x) : x ∈ L.Λ := fun g => ((h.map g).div L.int_θ).tr
theorem small (h : x ∈ L.Λ) : Small L.r 4 x := L.expand x ▸ .sum fun g => (h g).div (L.int_b g)

/-- Construction for congruence subgroup used in `Artin.Level.stable_U`, `Artin.Level.hilbert90`. -/
def U : Subgroup Kˣ where
  carrier := {x | (x : K) - 1 ∈ L.Λ}
  one_mem' := by simp
  mul_mem' {x y} a b := by
    show (x * y : K) - 1 ∈ L.Λ
    convert add_mem (add_mem (S := AddSubgroup K) (s := L.Λ) a b) (L.mem_Λ ((L.small a).mul (L.small b)).mono) using 1; ring
  inv_mem' {x} a := by
    have s := L.small a
    show (↑x⁻¹ : K) - 1 ∈ L.Λ
    convert sub_mem (L.mem_Λ ((s.mul s).mul (.inv L.one_lt s.mono)).mono) a using 1
    push_cast; field_simp; ring

theorem stable_U : Stable Gal(K/F) L.U := fun g x h k => by simpa using h (k * g)

theorem hilbert90 [IsGalois F K] {σ : Gal(K/F)} (gen : ∀ g, g ∈ Subgroup.zpowers σ) {x : Kˣ} (m : x ∈ L.U) (h : nrm Gal(K/F) x = 1) :
    ∃ y ∈ L.U, dif σ y = x := by
  rw [nrm_apply, prod_cyclic gen, orderOf_eq_card_of_forall_mem_zpowers gen] at h
  have int := L.int_card
  have n0 : (Nat.card Gal(K/F) : K) ≠ 0 := by simp
  generalize Nat.card Gal(K/F) = n at *
  let p (i) := ∏ j ∈ range i, σ ^ j • x
  have step (i) : (x : K) * σ (p i) = p (i + 1) := by simp [p, prod_range_succ', pow_succ', mul_comm]
  obtain ⟨z, sz, ez⟩ : ∃ z : K, Small L.r 3 (z - 1) ∧ x * σ z = z := by
    refine ⟨(n : K)⁻¹ * ∑ i ∈ range n, (p i : K), ?_, ?_⟩
    · simpa [mul_sub, n0] using (Small.sum (s := range n) fun i =>
        L.small (show p i ∈ L.U from L.U.prod_mem fun j _ => L.stable_U _ _ m)).div int
    rw [map_mul, map_inv₀, map_natCast, mul_left_comm, map_sum, mul_sum]
    simp only [step]
    exact congrArg _ (sub_eq_zero.1 (by rw [← sum_sub_distrib, sum_range_sub fun i => (p i : K)]; simp only [p, h]; simp))
  obtain ⟨y, sy, ty, ey⟩ : ∃ y : Kˣ, Small L.r 2 (y - 1 : K) ∧ tr F (L.θ * y) = 1 ∧ x * σ y = y := by
    have sc : Small L.r 2 (tr F (L.θ * z) - 1) := by simpa [mul_sub, L.tr_θ] using (sz.div L.int_θ).tr (F := F)
    have c0 := Small.ne_zero L.one_lt sc.mono
    have ci := Small.inv L.one_lt sc.mono
    rw [tr_eq] at sc c0 ci
    refine ⟨.mk0 ((Algebra.trace F K (L.θ * z))⁻¹ • z) (smul_ne_zero (by simpa using c0) (Small.ne_zero L.one_lt sz.mono)), ?_, ?_,
      by simp [Algebra.smul_def, mul_left_comm (x : K), ez]⟩
    · convert (sc.neg.add sz.mono).mul ci using 1
      rw [Units.val_mk0, Algebra.smul_def, map_inv₀]; field_simp; ring
    · simp [tr_eq, inv_mul_cancel₀ c0]
  replace ey : dif σ y = x := div_eq_iff_eq_mul.2 (Units.ext ey.symm)
  refine ⟨y, fun g => ?_, ey⟩
  have u : g • y / y ∈ L.U := by
    obtain ⟨i, rfl⟩ := mem_powers_iff_mem_zpowers.2 (gen g)
    have := L.U.prod_mem (t := range i) fun j _ => L.stable_U (σ ^ j) _ (L.U.inv_mem m)
    simpa only [← ey, dif_apply, inv_div, smul_div', ← mul_smul, ← pow_succ, prod_range_div (σ ^ · • y), pow_zero, one_smul] using this
  have := add_mem (L.mem_Λ ((L.small u).mul sy)) u 1
  rw [show ((g • y / y : Kˣ) - 1 : K) * (y - 1) + ((g • y / y : Kˣ) - 1) = g y - y by simp; field_simp; ring] at this
  simpa [mul_sub, ty, L.tr_θ] using this

end Level
end GaussianFoundations.Artin

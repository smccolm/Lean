-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.IdealLatticePoisson
import GaussianModel.Foundations.Hecke.LFunctions.Primitive

noncomputable section
namespace GaussianFoundations.Statement.Hecke
open NumberField Ideal Complex ComplexConjugate HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] (ψ : Hecke K) {𝔞 𝔟 : Ideal (𝓞 K)} {a b δ : 𝓞 K} {y : K}

instance : Fintype (𝓞 K ⧸ ψ.𝔪) := @Fintype.ofFinite _ (finiteQuotientOfFreeOfNeBot _ ψ.ne_bot)

/-- `∑ r : 𝓞 K ⧸ ψ.𝔪, ψ.fin r.out * tr (y * (r.out : 𝓞 K))`, as used in `Statement.Hecke.gaussSum_mul`, `Statement.Hecke.gaussSum_unit`. -/
def gaussSum (y : K) : ℂ := ∑ r : 𝓞 K ⧸ ψ.𝔪, ψ.fin r.out * tr (y * (r.out : 𝓞 K))

section
variable {ψ} (g : ∀ m ∈ ψ.𝔪, tr (y * m) = 1)
include g

theorem tr_congr (m : a - b ∈ ψ.𝔪) : tr (y * a) = tr (y * b) := by
  rw [← mul_one (tr (y * b)), ← g _ m, ← tr_add]; push_cast; ring_nf

theorem gaussSum_unit (c : IsCoprime (span {a}) ψ.𝔪) : ψ.fin a * ψ.gaussSum (y * a) = ψ.gaussSum y := by
  obtain ⟨b, m⟩ := coprime_span.1 c
  have u : IsUnit (Ideal.Quotient.mk ψ.𝔪 a) := .of_mul_eq_one (Ideal.Quotient.mk _ b) (Ideal.Quotient.eq.2 m)
  rw [gaussSum, Finset.mul_sum]
  refine Fintype.sum_equiv u.unit.mulLeft _ _ fun r => ?_
  have : (u.unit.mulLeft r).out - a * r.out ∈ ψ.𝔪 := Ideal.Quotient.eq.1 (by simp)
  rw [ψ.fin_congr this, tr_congr g this, fin_mul]; push_cast; simp only [mul_assoc]

theorem gaussSum_mul (p : ψ.Primitive) (a : 𝓞 K) : ψ.gaussSum (y * a) = conj (ψ.fin a) * ψ.gaussSum y := by
  by_cases c : IsCoprime (span {a}) ψ.𝔪
  · rw [← gaussSum_unit g c, ← mul_assoc, conj_mul', ψ.norm_fin c]; simp
  rw [ψ.fin_eq_zero c, map_zero, zero_mul]
  by_contra h
  have le := p (Submodule.comap (LinearMap.mulLeft (𝓞 K) a) ψ.𝔪) (fun x => ψ.𝔪.mul_mem_left a) fun b hb c m => by
    rw [← ψ.finitePart_eq_one hb, ← ψ.fin_eq hb]
    have u := gaussSum_unit (y := y * a) (fun m k => by simpa [mul_assoc] using g _ (ψ.𝔪.mul_mem_left a k)) c
    have : ψ.gaussSum (y * a * b) = ψ.gaussSum (y * a) := Finset.sum_congr rfl fun r _ => congrArg _ <| by
      simpa [mul_assoc] using tr_congr g (a := a * b * r.out) (b := a * r.out)
        (by convert ψ.𝔪.mul_mem_left r.out m using 1; simp; ring)
    rwa [this, mul_eq_right₀ h] at u
  have inj : Function.Injective (Ideal.Quotient.mk ψ.𝔪 a * ·) := by
    rintro ⟨x⟩ ⟨z⟩ e
    exact Ideal.Quotient.eq.2 (le (by simpa [mul_sub] using (Ideal.Quotient.eq (x := a * x) (y := a * z)).1 e))
  obtain ⟨⟨b⟩, e⟩ := Finite.surjective_of_injective inj 1
  exact c (coprime_span.2 ⟨b, Ideal.Quotient.eq.1 e⟩)

end

theorem exists_root (p : ψ.Primitive) : ∃ W : ℂ, ∀ 𝔞 (δ a : 𝓞 K), δ ≠ 0 ∧ ψ.𝔪 * diff K * 𝔞 = span {δ} ∧ a ≠ 0 ∧ a ∈ 𝔞 ∧
    a - 1 ∈ ψ.𝔪 → ∀ b : 𝓞 K, ψ.gaussSum (a / δ * b) = conj (ψ.fin b) * (W * ψ.χ 𝔞 / arch ψ.t ψ.n (δ : K)) := by
  by_contra! H
  obtain ⟨𝔟, ε, b, ⟨hε, f, hb, mb, ob⟩, -⟩ := H 0
  obtain ⟨𝔞, δ, a, ⟨hδ, e, ha, ma, oa⟩, z, H⟩ := H (ψ.gaussSum (b / ε) * arch ψ.t ψ.n (ε : K) / ψ.χ 𝔟)
  have g := gaussSum_mul ((mem_dual hδ ((mul_right_comm ..).trans e) _).2 ⟨a, ma, rfl⟩) p
  have g' := gaussSum_mul ((mem_dual hε ((mul_right_comm ..).trans f) _).2 ⟨b, mb, rfl⟩) p a
  obtain ⟨c, k, k'⟩ := exists_ratio f e hε mb
  have kk : (ε : K) * c = δ * b := by exact_mod_cast congrArg RingOfIntegers.val k
  have δ0 : (δ : K) ≠ 0 := by simpa using hδ
  have ε0 : (ε : K) ≠ 0 := by simpa using hε
  rw [show (b : K) / ε * a = a / δ * c by field_simp; linear_combination -a * kk, g, ψ.fin_congr oa, fin_one, map_one,
    one_mul] at g'
  have u := congrArg ψ.χ k'
  have v := congrArg (arch ψ.t ψ.n) kk
  have cop {𝔞 a} (m : a ∈ 𝔞) (o : a - 1 ∈ ψ.𝔪) : IsCoprime 𝔞 ψ.𝔪 := isCoprime_iff_exists.2 ⟨a, m, _, ψ.𝔪.neg_mem o, by ring⟩
  have n : conj (ψ.fin c) * ψ.fin c = 1 := by
    simp [conj_mul', ψ.norm_fin (k' ▸ (coprime_of_sub ob).mul_left (cop ma oa)).of_mul_left_left]
  simp only [map_mul] at u v
  rw [ψ.eq_arch hb ob, ← ψ.fin_mul_arch (right_ne_zero_of_mul (k ▸ mul_ne_zero hδ hb))] at u
  refine H ((g z).trans (congrArg _ ?_))
  rw [eq_div_iff (arch_ne_zero δ0), div_mul_eq_mul_div, eq_div_iff (ψ.ne_zero_iff.2 ⟨(ne_bot_of_mul f hε).2, cop mb ob⟩), ← g']
  apply mul_left_cancel₀ (arch_ne_zero (t := ψ.t) (n := ψ.n) (a := b) (by simpa using hb))
  grind

open Classical in
/-- Construction for theta used in `Statement.Hecke.harmonic_pow`, `Statement.Hecke.bell`. -/
def harmonic : Harmonic K where
  σ v := if 0 ≤ ψ.n v then v.embedding else ComplexEmbedding.conjugate v.embedding
  k := ψ.order
  mk_eq v := by split_ifs <;> simp
  le h := by simp only [order, h, ite_true]; omega

theorem harmonic_pow (v : InfinitePlace K) (h : y ≠ 0) :
    (ψ.harmonic.σ v y / v y) ^ ψ.order v = (v.embedding y / v y) ^ ψ.n v := by
  have u : ‖v.embedding y / v y‖ = 1 := by simp [InfinitePlace.norm_embedding_eq, abs_of_nonneg (apply_nonneg v y), h]
  have i := inv_eq_conj u
  rw [map_div₀, conj_ofReal] at i
  trans (ψ.harmonic.σ v y / v y) ^ (ψ.n v).natAbs
  · rw [order]; split_ifs with r
    swap; rfl
    have c := InfinitePlace.conjugate_embedding_eq_of_isReal r
    rw [← ComplexEmbedding.conjugate_coe_eq, c] at i
    refine (pow_eq_pow_mod _ ?_).symm
    simp only [harmonic, c, ite_self, sq]
    nth_rw 1 [← i]; exact inv_mul_cancel₀ (by simp [h])
  · rcases e : ψ.n v with n | n
    · simp [harmonic, e]
    · simp [harmonic, e, ← i, -inv_div]

/-- `v.mult * Real.log (v y)`, as used in `Statement.Hecke.bell_mul`, `Statement.Hecke.theta_law`. -/
def lg (y : K) (v : InfinitePlace K) : ℝ := v.mult * Real.log (v y)

/-- Construction for theta used in `Statement.Hecke.bell_mul`, `Statement.Hecke.theta_law`. -/
def bell (x : InfinitePlace K → ℝ) (y : K) : ℂ := (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) * ψ.harmonic.bell x y

theorem bell_mul (x) (h : y ≠ 0) (z : K) : ψ.bell x (y * z) = arch ψ.t ψ.n y * ψ.bell (x + lg y) z := by
  simp only [bell, Harmonic.bell, arch_eq, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  have pos : 0 < v y := InfinitePlace.pos_iff.2 h
  have r : radius (x + lg y) v = radius x v * v y := by simp [radius, lg, add_div, Real.exp_add, Real.exp_log pos]
  have e : exp (-(ψ.t v * I) * (x v / v.mult)) = (v y : ℂ) ^ (ψ.t v * I) * exp (-(ψ.t v * I) * ((x + lg y) v / v.mult)) := by
    rw [ofReal_cpow_eq pos, ← exp_add]; simp [lg, add_div]; ring_nf
  have s : radius x v * ψ.harmonic.σ v (y * z) = ψ.harmonic.σ v y / v y * ((radius x v * v y : ℝ) * ψ.harmonic.σ v z) := by
    have := ofReal_ne_zero.2 pos.ne'
    rw [map_mul]; push_cast; field_simp
  rw [r, e, s, mul_pow, ← ψ.harmonic_pow v h, map_mul, mul_assoc (radius x v), show ψ.harmonic.k = ψ.order from rfl]
  ring

/-- `∑' a : 𝔞, ψ.fin a * ψ.bell x a.1`, as used in `Statement.Hecke.theta_law`, `Statement.Hecke.theta_periodic`. -/
def theta (𝔞 : Ideal (𝓞 K)) (x : InfinitePlace K → ℝ) : ℂ := ∑' a : 𝔞, ψ.fin a * ψ.bell x a.1

theorem theta_law (p : ψ.Primitive) : ∃ W : ℂ, ∀ {𝔞 𝔟 δ}, δ ≠ 0 → ψ.𝔪 * diff K * (𝔞 * 𝔟) = span {δ} →
    IsCoprime 𝔞 ψ.𝔪 → IsCoprime 𝔟 ψ.𝔪 → ∀ x, HasSum (fun a : 𝔞 => ψ.fin a * ψ.bell x a.1)
      (W * ψ.χ 𝔞 * ψ.χ 𝔟 * conj (ψ.theta 𝔟 (-x - lg (δ : K))) / (𝔞.absNorm * Real.exp (∑ v, x v))) := by
  obtain ⟨c, P⟩ := ψ.harmonic.poisson
  obtain ⟨W, G⟩ := ψ.exists_root p
  refine ⟨c * W / ψ.𝔪.absNorm, fun {𝔞 𝔟 δ} hδ e ca cb x => ?_⟩
  have δ0 : (δ : K) ≠ 0 := by simpa using hδ
  have ne := (ne_bot_of_mul e hδ).2
  obtain ⟨a, 𝔠, ha, oa, -, f⟩ := exists_partner ne (ca.mul_left cb) ψ.ne_bot le_rfl
  have mab : a ∈ 𝔞 * 𝔟 := le_of_dvd (Dvd.intro _ f) (mem_span_singleton_self a)
  replace G := G _ _ _ ⟨hδ, e, ha, mab, oa⟩
  choose S h₁ h₂ using fun r : 𝓞 K ⧸ ψ.𝔪 => P (𝔞 := 𝔞 * ψ.𝔪) (𝔟 := 𝔟) hδ (by rw [← e]; ring) x (a * (r.out : 𝓞 K))
  let j (z : (𝓞 K ⧸ ψ.𝔪) × (𝔞 * ψ.𝔪 :)) : 𝔞 :=
    ⟨a * z.1.out + z.2, 𝔞.add_mem (𝔞.mul_mem_right _ (mul_le_inf mab).1) (mul_le_inf z.2.2).1⟩
  have one : Ideal.Quotient.mk ψ.𝔪 a = 1 := Ideal.Quotient.eq.2 oa
  have res (z) : Ideal.Quotient.mk ψ.𝔪 (j z) = z.1 := by simp [j, one, Quotient.eq_zero_iff_mem.2 (mul_le_inf z.2.2).2]
  have bij : Function.Bijective j := ⟨fun z w k => by
    have e : z.1 = w.1 := by rw [← res, k, res]
    exact Prod.ext e (by simpa [j, e] using k), fun b => ⟨⟨Ideal.Quotient.mk _ b, b - a * (Ideal.Quotient.mk ψ.𝔪 b).out, by
      rw [mul_eq_inf_of_isCoprime ca]
      exact ⟨𝔞.sub_mem b.2 (𝔞.mul_mem_right _ (mul_le_inf mab).1), Ideal.Quotient.eq.1 (by simp [one])⟩⟩, by simp [j]⟩⟩
  have A : HasSum (fun a : 𝔞 => ψ.fin a * ψ.harmonic.bell x a.1) (∑ r, ψ.fin r.out * S r) := by
    have fib (r) : HasSum (fun m => ψ.fin (j (r, m)) * ψ.harmonic.bell x (j (r, m)).1) (ψ.fin r.out * S r) :=
      ((h₁ r).mul_left _).congr_fun fun m => by rw [ψ.fin_congr (b := r.out) (Ideal.Quotient.eq.1 (by simp [res]))]; rfl
    refine (Equiv.ofBijective j bij).hasSum_iff.1 ((Equiv.sigmaEquivProd _ _).hasSum_iff.1 ?_)
    exact (hasSum_fintype _).sigma_of_hasSum fib (.of_norm
      ((summable_sigma_of_nonneg fun _ => norm_nonneg _).2 ⟨fun r => (fib r).summable.norm, .of_finite⟩))
  have B := (hasSum_sum (s := .univ) fun r _ => (h₂ r).mul_left (ψ.fin r.out)).mul_left
    (∏ v, exp (-(ψ.t v * I) * (x v / v.mult)))
  have T : conj (ψ.theta 𝔟 (-x - lg (δ : K))) * (c * W * ψ.χ (𝔞 * 𝔟)) = (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) *
      ∑ r, ψ.fin r.out * ((𝔞 * ψ.𝔪).absNorm * Real.exp (∑ v, x v) * S r) := by
    rw [theta, conj_tsum, ← tsum_mul_right]
    refine (tsum_congr fun b => ?_).trans B.tsum_eq
    have u := congrArg conj (ψ.bell_mul (-x - lg (δ : K)) δ0 (b.1 / δ))
    rw [mul_div_cancel₀ _ δ0, sub_add_cancel, map_mul, ← inv_eq_conj (norm_arch δ0)] at u
    trans (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) * (c * conj (ψ.harmonic.bell (-x) (b.1 / δ)) * ψ.gaussSum (a / δ * b.1))
    · rw [G, map_mul, u]; simp [bell, ← exp_conj, neg_div]; ring
    · rw [gaussSum, Finset.mul_sum]; congr 2; ext r; ring_nf
  convert A.mul_left (∏ v, exp (-(ψ.t v * I) * (x v / v.mult))) using 1
  · ext; rw [bell]; ring
  have m0 : (ψ.𝔪.absNorm : ℂ) ≠ 0 := Nat.cast_ne_zero.2 ψ.absNorm_pos.ne'
  rw [div_eq_iff (by simpa [absNorm_eq_zero_iff] using left_ne_zero_of_mul ne)]
  simp only [div_mul_eq_mul_div _ (ψ.𝔪.absNorm : ℂ), div_eq_iff m0]
  simp only [map_mul, Nat.cast_mul, mul_left_comm (ψ.fin _), ← Finset.mul_sum] at T
  linear_combination T

end GaussianFoundations.Statement.Hecke

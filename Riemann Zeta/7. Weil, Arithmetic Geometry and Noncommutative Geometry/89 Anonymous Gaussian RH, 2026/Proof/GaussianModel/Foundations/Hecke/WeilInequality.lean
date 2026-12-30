-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LaplaceTransforms

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Ideles Statement Filter Topology MeasureTheory Set Complex

variable {K : Type} [Field K] [NumberField K] (f : Class K → ℝ) (C : ℝ) (χ : Class K →ₜ* Circle) {s : ℂ} {β : ℝ}

/-- Construction for weil inequality used in `HeckeCharacters₂.hasSum_primeSum`, `HeckeCharacters₂.Bounds.laplace_primeSum`. -/
def primeSum (z : Class K) : ℝ := ∑' v : DegOne K, Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)

/-- Construction for weil inequality used in `HeckeCharacters₂.Bounds.residues`, `HeckeCharacters₂.Bounds.converges`. -/
def slack (z : Class K) : ℝ := Real.exp (pos z) * (∫ u, Real.exp (pos u) * f u) + C * Real.exp (pos z / 2) - primeSum f z

/-- `∫ u, exp (s * pos u) * (χ u : ℂ)⁻¹ * f u`, as used in `HeckeCharacters₂.Bounds.residues`, `HeckeCharacters₂.mellin_trivialChar`. -/
def characterMellinTransform (s : ℂ) : ℂ := ∫ u, exp (s * pos u) * (χ u : ℂ)⁻¹ * f u

/-- Conditions for weil inequality with fields including `continuous`, `compact`, `nonneg`, `ne_zero`. See `HeckeCharacters₂.Bounds.residues`. -/
structure Bounds : Prop where
  continuous : Continuous f
  compact : HasCompactSupport f
  nonneg : 0 ≤ f
  ne_zero : f ≠ 0
  small (u) : f u ≠ 0 → pos u < Real.log 2
  slack (z) : 0 ≤ slack f C z

variable {f C}

theorem hasSum_primeSum (k : HasCompactSupport f) (z) :
    HasSum (fun v : DegOne K => Real.log (pnorm v.1) * f (primeClass v.1 * z⁻¹)) (primeSum f z) :=
  (summable_of_hasFiniteSupport ((finite_support k z).subset fun _ h => by exact right_ne_zero_of_mul h)).hasSum

theorem _root_.GaussianFoundations.WeilBound.exists_bounds (W : WeilBound K) {P : ℂ × ℝ → Prop} (near : ∀ᶠ x in 𝓝 (1, 0), P x) :
    ∃ f C, Bounds f C ∧ ∀ u, f u ≠ 0 → P (χ u, pos u) := by
  obtain ⟨ε, p, near⟩ := Metric.eventually_nhds_iff.1 (near.and ((eventually_lt_nhds (Real.log_pos one_lt_two)).prod_inr_nhds _))
  obtain ⟨f, c, k, f₀, n, small, C, y, le⟩ := W χ ε p
  have near (u h) := @near (χ u, pos u) (by simpa [dist_eq_norm] using small u h)
  obtain ⟨B, b⟩ := c.bddAbove_range_of_hasCompactSupport k
  have B₀ : 0 ≤ B := (f₀ 1).trans (b ⟨1, rfl⟩)
  let T := (finite_log_le K (y + ε)).toFinset
  let A := ∑ v ∈ T, Real.log (pnorm v.1) * B
  refine ⟨f, max C A, ⟨c, k, f₀, n, fun u h => (near u h).2, fun z => sub_nonneg.2 ?_⟩, fun u h => (near u h).1⟩
  obtain l | l := le_total y (pos z)
  · grw [← le_max_left]; exact le z l
  refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_nonneg _) (integral_nonneg fun u => mul_nonneg (Real.exp_nonneg _) (f₀ u))) ?_
  grw [← le_max_right, primeSum, tsum_eq_sum' (s := T) fun v n => ?_, Finset.sum_mul]
  · refine Finset.sum_le_sum fun v _ => ?_
    by_cases e : f (primeClass v.1 * z⁻¹) = 0
    · rw [e, mul_zero]; positivity
    have : Real.log 2 ≤ Real.log (pnorm v.1) := by gcongr; exact mod_cast v.2.two_le
    have lt := (near _ e).2
    simp only [pos_mul, pos_primeClass, pos_inv] at lt
    grw [b ⟨_, rfl⟩, ← Real.one_le_exp (by linarith), mul_one]
  have := (abs_lt.1 (small _ (right_ne_zero_of_mul n)).2).2
  simp [T] at this ⊢; linarith

theorem mellin_trivialChar (σ : ℝ) : characterMellinTransform f 1 σ = (∫ u, Real.exp (σ * pos u) * f u : ℝ) := by simp [characterMellinTransform, ← integral_complex_ofReal]

variable [Facts K]

namespace Bounds
variable (h : Bounds f C)
include h

theorem integrable {w : Class K → ℂ} (c : Continuous w) : Integrable fun u => w u * f u :=
  (c.mul (continuous_ofReal.comp h.continuous)).integrable_of_hasCompactSupport (h.compact.comp_left ofReal_zero).mul_left

theorem analyticAt_mellin_char (s) : AnalyticAt ℂ (characterMellinTransform f χ) s := by
  have : Converges volume (-pos ·) (fun u => (χ u : ℂ)⁻¹ * f u) (s.re - 1) := fun s _ => by
    simp only [← mul_assoc]; exact h.integrable (by fun_prop (disch := simp))
  exact (this.analyticAt (by fun_prop) s (by simp)).congr (.of_forall fun s => by simp [characterMellinTransform, laplace, mul_assoc])

theorem re_mellin_pos (p : ∀ u, f u ≠ 0 → 0 < (exp (s * pos u) * (χ u : ℂ)⁻¹).re) : 0 < (characterMellinTransform f χ s).re :=
  re_integral_pos h.continuous h.compact h.nonneg h.ne_zero (by fun_prop (disch := simp)) p

theorem laplace_primeSum (l : 1 < s.re) : Integrable (fun z => exp (-s * pos z) * (χ z * primeSum f z)) (half K) ∧
    laplace (half K) pos (fun z => χ z * primeSum f z) s = characterMellinTransform f χ s * laplace (primes K) pos (χ ·) (s - 1) := by
  let g (u) : ℂ := exp (s * pos u) * (χ u : ℂ)⁻¹ * f u
  let c (v : DegOne K) : ℂ := Real.log (pnorm v.1) * exp (-s * Real.log (pnorm v.1)) * χ (primeClass v.1)
  have i : Integrable g := h.integrable (by fun_prop (disch := simp))
  have i (v : DegOne K) := (i.comp_div_left (primeClass v.1)).const_mul (c v)
  have sum : Summable fun v => ∫ z, ‖c v * g (primeClass v.1 / z)‖ := by
    simp only [norm_mul (c _), integral_const_mul, integral_div_left_eq_self (‖g ·‖)]
    exact (hasSum_laplace χ l).summable.norm.mul_right _
  have H (z) : HasSum (fun v => c v * g (primeClass v.1 / z)) (exp (-s * pos z) * (χ z * primeSum f z)) :=
    (((hasSum_ofReal.2 (hasSum_primeSum h.compact z)).mul_left (χ z : ℂ)).mul_left (exp (-s * pos z))).congr_fun fun v => by
      simp only [c, g, ← div_eq_mul_inv, pos_div, pos_primeClass, map_div, Circle.coe_div, ofReal_sub, ofReal_mul, mul_sub, exp_sub, neg_mul, exp_neg]
      field_simp [Circle.coe_ne_zero]
  refine ⟨(integrable_of_hasSum i sum H).restrict, ?_⟩
  have := hasSum_integral_of_summable_integral_norm i sum
  simp only [(H _).tsum_eq, integral_const_mul, integral_div_left_eq_self g] at this
  rw [laplace, half, setIntegral_eq_integral_of_forall_compl_eq_zero fun z n => ?_, mul_comm]
  · exact this.unique ((hasSum_laplace χ l).mul_right _)
  suffices ∀ v : DegOne K, f (primeClass v.1 * z⁻¹) = 0 by simp [primeSum, this]
  refine fun v => by_contra fun e => ?_
  have : Real.log 2 ≤ Real.log (pnorm v.1) := by gcongr; exact mod_cast v.2.two_le
  have lt := h.small _ e
  simp at lt n; linarith

theorem residues : Converges (half K) pos (fun z => χ z * HeckeCharacters₂.slack f C z) 1 ∧
    Residues (laplace (half K) pos fun z => χ z * HeckeCharacters₂.slack f C z) fun s => characterMellinTransform f 1 1 * polar χ (s - 1) - characterMellinTransform f χ s * res χ s := by
  have e (s : ℂ) (z) : exp (-s * pos z) * (χ z * HeckeCharacters₂.slack f C z) = characterMellinTransform f 1 1 * (exp (-(s - 1) * pos z) * χ z) +
      C * (exp (-(s - 1 / 2) * pos z) * χ z) - exp (-s * pos z) * (χ z * primeSum f z) := by
    have := mellin_trivialChar (f := f) 1
    simp only [ofReal_one, one_mul] at this
    simp only [this, HeckeCharacters₂.slack, neg_sub', sub_neg_eq_add, add_mul, exp_add]; push_cast; ring_nf
  have a (s : ℂ) (l : 1 < s.re) := ((tame_half K).converges_char χ (s - 1) (by simpa)).const_mul (characterMellinTransform f 1 1)
  have b (s : ℂ) (l : 1 < s.re) := ((tame_half K).converges_char χ (s - 1 / 2) (by simp; linarith)).const_mul (C : ℂ)
  refine ⟨fun s l => by simp only [e]; exact ((a s l).add (b s l)).sub (h.laplace_primeSum χ l).1,
    ((((residues_half χ (c := 1) le_rfl).const_mul (characterMellinTransform f 1 1)).add ((residues_half χ (c := 1 / 2) (by norm_num)).const_mul C)).sub
      ((residues_primes χ).mul (h.analyticAt_mellin_char χ))).congr (fun s l => ?_) fun s l => ?_⟩
  · rw [← (h.laplace_primeSum χ l).2]
    simp only [laplace, e]
    rw [integral_sub ((a s l).fun_add (b s l)) (h.laplace_primeSum χ l).1, integral_add (a s l) (b s l), integral_const_mul, integral_const_mul]
  rw [polar_eq_zero χ (s := s - 1 / 2) (by simp; linarith), mul_zero, add_zero]

theorem converges (le : 1 / 2 ≤ β) (z : ∀ σ ∈ Ioo β 1, (1 : Hecke K).residue σ = 0) : Converges (half K) pos (HeckeCharacters₂.slack f C ·) β := by
  obtain ⟨c, r⟩ := h.residues 1
  simp only [ContinuousMonoidHom.coe_one, Pi.one_apply, Circle.coe_one, one_mul] at c r
  refine r.converges continuous_pos.measurable (tame_half K).nonneg h.slack c le fun σ l => ?_
  obtain rfl | n := eq_or_ne σ 1
  · simp [res_eq_polar]
  have p := polar_eq_zero (K := K) 1 (s := σ - 1) (sub_ne_zero.2 n)
  obtain u | u := lt_or_ge σ 1
  · simp [p, Matches.res_eq (χ := 1) (ψ := (1 : Hecke K)) (s := σ) (fun v _ _ _ => (Hecke.one_χ v.ne_bot).symm) (le.trans_lt l), z σ ⟨l, u⟩]
  · simp [res_eq_polar, u, p]

end Bounds

variable (W : WeilBound K) (z : ∀ σ ∈ Ioo β 1, (1 : Hecke K).residue σ = 0) (ψ : Hecke K)
include W z

theorem _root_.GaussianFoundations.WeilBound.residue_eq_zero (le : 1 / 2 ≤ β) (l : β < s.re) (u : s.re < 1) : ψ.residue s = 0 := by
  obtain ⟨χ, m⟩ := exists_matches' ψ
  have c : ContinuousAt (fun x : ℂ × ℝ => (exp (s * x.2) * x.1⁻¹).re) (1, 0) := by fun_prop (disch := simp)
  obtain ⟨f, C, h, p⟩ := W.exists_bounds χ (c.eventually_const_lt (u := 0) (by simp))
  have := (h.residues χ).2.eq_zero le (((h.converges le z).mul (w := (χ ·)) (Continuous.measurable (by fun_prop))
    fun _ => (Circle.norm_coe _).le).analyticAt continuous_pos.measurable) l
  simpa [polar_eq_zero χ (s := s - 1) (sub_ne_zero.2 u.ne), ne_zero_of_re_pos (h.re_mellin_pos χ p), m.res_eq (le.trans_lt l)] using this

theorem _root_.GaussianFoundations.WeilBound.residue_nonpos (l : 1 / 2 < β) (u : β < 1) {n : ℕ} (n₀ : 0 < n)
    (order : ∀ v : Place K, IsCoprime v.asIdeal ψ.𝔪 → ψ.χ v.asIdeal ^ n = 1) {ω : ℂ} (root : ω ^ n = 1) {r : ℂ → ℂ}
    (P : Poles (fun p => ∑ 𝔞 ∈ Hecke.ofNorm K p, if ψ.χ 𝔞 = ω then n else 0) r) : (r β).re ≤ 0 := by
  obtain ⟨χ, one, sum, Q⟩ := poles_value ψ n₀ order root
  obtain ⟨f, C, h, p⟩ := W.exists_bounds χ (Eventually.prod_inl_nhds
    (((Polynomial.nthRootsFinset n (1 : ℂ)).erase 1).finite_toSet.isClosed.isOpen_compl.eventually_mem (by simp)) _)
  have e (k : ℕ) : characterMellinTransform f (χ ^ k) β = characterMellinTransform f 1 β := integral_congr_ae (.of_forall fun u => by
    by_cases z : f u = 0
    · simp [z]
    have : χ u = 1 := Circle.ext <| by simpa [Polynomial.mem_nthRootsFinset n₀, one] using p u z
    simp [this])
  let w (z) : ℝ := if χ z = ω then n else 0
  have sum (z) : (w z : ℂ) = _ := .trans (by simp only [w]; split_ifs <;> simp) (sum z).symm
  have R : Residues (laplace (half K) pos fun z => w z * slack f C z) _ :=
    (Residues.sum (fun k => (h.residues (χ ^ k)).2.const_mul (ω⁻¹ ^ k)) (.range n)).congr (fun s l => by
      simp only [laplace, ← integral_const_mul]
      rw [← integral_finsetSum _ fun k _ => ((h.residues (χ ^ k)).1 s l).const_mul _]
      simp only [sum, Finset.sum_mul, Finset.mul_sum, mul_assoc, mul_left_comm (exp _)]) fun _ _ => rfl
  have := R.nonneg l (((h.converges l.le z).mul (w := (w ·)) (C := n) (by simp only [sum]; exact Continuous.measurable (by fun_prop))
    fun _ => by simp only [w]; split_ifs <;> simp).analyticAt continuous_pos.measurable) fun σ => by
      simp only [← ofReal_mul, laplace_ofReal, ofReal_re]
      exact integral_nonneg fun z => by have := h.slack z; simp only [w, Pi.zero_apply]; positivity
  have p := h.re_mellin_pos 1 (s := β) fun u _ => by simp [exp_re, Real.exp_pos]
  simp only [polar_eq_zero _ (s := β - 1) (sub_ne_zero.2 u.ne), e, mul_zero, zero_sub, ← neg_mul, mul_left_comm _ (-characterMellinTransform f 1 β),
    ← Finset.mul_sum] at this
  rw [mellin_trivialChar] at p this
  rw [← P.2.unique Q.2 (ρ := β) l, ← ofReal_neg, re_ofReal_mul] at this
  exact nonpos_of_mul_nonneg_right this (neg_neg_of_pos p)

end GaussianFoundations.HeckeCharacters₂

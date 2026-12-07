module

public import Papers.arxiv_2404_19647.Defs
public import PaperLib.NumberTheory.DirichletCharacter.Decomposition
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.NumberTheory.ZetaValues

import PaperLib.NumberTheory.DirichletCharacter.RealPrimitive
import PaperLib.NumberTheory.LegendreSymbol.GaussSum
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.NumberTheory.LSeries.ZMod
import TauCeti.NumberTheory.DirichletCharacter.Conductor
import TauCeti.NumberTheory.DirichletCharacter.Even
import TauCeti.NumberTheory.DirichletCharacter.GaussSum

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian Conrey, "Character Sums and the
   Riemann Hypothesis", arXiv:2404.19647, https://arxiv.org/abs/2404.19647. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Rational Evaluations of Character Sine Series and Theorem 5 for `arXiv:2404.19647`

Formalization of Section 6 (first part) and Theorem 5 of Brian Conrey's paper
*"Character Sums and the Riemann Hypothesis"* (`arXiv:2404.19647`, compiled lines 369–479):

- `conreyProdChar`, `gaussSum_chineseRemainderProd`: the lifted product character
  $\chi_q \psi \bmod pq$ and Gauss sum multiplicativity across coprime moduli.
- `conreyFq_div_prime_eq_sum_all`, `conreyFq_div_prime_eq_sum_odd`,
  `conreyFq_div_prime_eq_sum_odd_split`: odd-character Dirichlet $L$-function expansion of
  $f_q(a/p)$ for odd primes $p$ and $\gcd(a, p) = 1$, splitting out $\chi_p$ when
  $p \equiv 3 \bmod 4$.
- `conreyFq_one_third_eq_LFunction`, `conreyFq_one_third_eq`, `conreyFq_one_third_pos`:
  $f_q(1/3) = (\sqrt{3}/2)\, L(2, \chi_q \chi_3) > 0$ for all $q \in \mathbb{N}$.
- `conreyPsi5`, `gaussSum_conreyPsi5`, `conreyFq_one_fifth_eq`,
  `conreyFq_one_fifth_eq_gaussSum`, `conreyFq_one_fifth_pos`: evaluation of $f_q(1/5)$ via the
  odd character $\psi_1 \bmod 5$ and positivity $f_q(1/5) > 0$ for all $q \in \mathbb{N}$.
- `LFunction_neg_one_of_even`, `LFunction_inv_two_of_isPrimitive_of_even`,
  `conrey_theorem_five`, `conrey_theorem_five_explicit`: evaluation at $s = -1$ via $B_2$,
  functional equation at $s = 2$, and Theorem 5 expressing $f_q(a/p)$ in terms of
  $\mathrm{test}_a(p, q)$ for distinct primes $p, q \equiv 3 \bmod 4$ with $1 \le a < p/2$.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L370–399: `conreyProdChar`, `conreyFq_div_prime_eq_sum_all`, `conreyFq_div_prime_eq_sum_odd`,
  `conreyFq_div_prime_eq_sum_odd_split`.
- L401–404: `conreyFq_one_third_eq_LFunction`, `conreyFq_one_third_eq`, `conreyFq_one_third_pos`.
- L401, L408–422: `conreyPsi5`, `gaussSum_conreyPsi5`, `conreyFq_one_fifth_eq`,
  `conreyFq_one_fifth_eq_gaussSum`, `conreyFq_one_fifth_pos`.
- L433–479: `gaussSum_chineseRemainderProd`, `LFunction_neg_one_of_even`,
  `LFunction_inv_two_of_isPrimitive_of_even`, `conrey_theorem_five`,
  `conrey_theorem_five_explicit`.
-/

public section

namespace Papers.arxiv_2404_19647

open Complex Finset Filter MeasureTheory Real Set
open scoped LSeries.notation Topology

/-! ### 1. Lifted product character and Gauss sum multiplicativity -/

/-- The lifted product Dirichlet character modulo `p * q` formed from the Jacobi character
`conreyChar q` modulo `q` and a Dirichlet character `ψ` modulo `p`. -/
noncomputable def conreyProdChar (p q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ p) : DirichletCharacter ℂ (p * q) :=
  (conreyChar q).changeLevel (Nat.dvd_mul_left q p) *
    ψ.changeLevel (Nat.dvd_mul_right p q)

theorem conreyProdChar_def (p q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ p) :
    conreyProdChar p q ψ =
      (conreyChar q).changeLevel (Nat.dvd_mul_left q p) *
        ψ.changeLevel (Nat.dvd_mul_right p q) := by rfl

@[simp]
theorem conreyProdChar_apply_nat (p q : ℕ) [NeZero q]
    (ψ : DirichletCharacter ℂ p) (n : ℕ) :
    conreyProdChar p q ψ (n : ZMod (p * q)) =
      (jacobiSym n q : ℂ) * ψ (n : ZMod p) := by
  rw [conreyProdChar_def, MulChar.mul_apply]
  by_cases hn : n.Coprime (p * q)
  · obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime n (p * q)).mpr hn
    rw [← hu, DirichletCharacter.changeLevel_eq_cast_of_dvd (conreyChar q) (Nat.dvd_mul_left q p),
      DirichletCharacter.changeLevel_eq_cast_of_dvd ψ (Nat.dvd_mul_right p q), hu]
    simp only [ZMod.cast_natCast (Nat.dvd_mul_left q p),
      ZMod.cast_natCast (Nat.dvd_mul_right p q), conreyChar_apply_nat]
  · rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]
    rcases not_and_or.mp (mt (fun h : n.Coprime p ∧ n.Coprime q ↦ h.1.mul_right h.2) hn) with
      hnp | hnq
    · rw [ψ.map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), mul_zero, zero_mul]
    · rw [← conreyChar_apply_nat q n,
        (conreyChar q).map_nonunit (by rwa [ZMod.isUnit_iff_coprime]), zero_mul, zero_mul]

theorem conreyProdChar_eq_chineseRemainderProd {p q : ℕ} [NeZero q]
    (hcop : p.Coprime q) (ψ : DirichletCharacter ℂ p) :
    conreyProdChar p q ψ = DirichletCharacter.chineseRemainderProd hcop ψ (conreyChar q) :=
  (conreyProdChar_def p q ψ).trans
    ((mul_comm _ _).trans (DirichletCharacter.chineseRemainderProd_def hcop ψ (conreyChar q)).symm)

/-- Multiplicativity of Gauss sums across coprime moduli:
`τ(θ₁ ⊠ θ₂) = θ₁(m₂) θ₂(m₁) τ(θ₁) τ(θ₂)`. -/
theorem gaussSum_chineseRemainderProd {m₁ m₂ : ℕ} [NeZero m₁] [NeZero m₂]
    (hcop : m₁.Coprime m₂) (θ₁ : DirichletCharacter ℂ m₁) (θ₂ : DirichletCharacter ℂ m₂) :
    gaussSum (DirichletCharacter.chineseRemainderProd hcop θ₁ θ₂) ZMod.stdAddChar =
      θ₁ (m₂ : ZMod m₁) * θ₂ (m₁ : ZMod m₂) *
        gaussSum θ₁ ZMod.stdAddChar * gaussSum θ₂ ZMod.stdAddChar := by
  simp only [gaussSum]
  rw [← (ZMod.bijective_crtCrossMap hcop).sum_comp]
  have hterm (p : ZMod m₁ × ZMod m₂) :
      DirichletCharacter.chineseRemainderProd hcop θ₁ θ₂ (ZMod.crtCrossMap m₁ m₂ p) *
          ZMod.stdAddChar (ZMod.crtCrossMap m₁ m₂ p) =
        (θ₁ (m₂ : ZMod m₁) * (θ₁ p.1 * ZMod.stdAddChar p.1)) *
          (θ₂ (m₁ : ZMod m₂) * (θ₂ p.2 * ZMod.stdAddChar p.2)) := by
    rw [ZMod.crtCrossMap_def, DirichletCharacter.chineseRemainderProd_natCast,
      ← ZMod.crtCrossMap_def, ZMod.stdAddChar_crtCrossMap]
    have h1 : ((m₂ * p.1.val + m₁ * p.2.val : ℕ) : ZMod m₁) = (m₂ : ZMod m₁) * p.1 := by
      push_cast; simp
    have h2 : ((m₂ * p.1.val + m₁ * p.2.val : ℕ) : ZMod m₂) = (m₁ : ZMod m₂) * p.2 := by
      push_cast; simp
    rw [h1, h2, map_mul, map_mul]; ring
  simp_rw [hterm, Fintype.sum_prod_type, ← mul_sum, ← sum_mul, ← mul_sum]
  ring

/-! ### 2. Odd-character Fourier decomposition of `f_q(a/p)` -/

private lemma summable_one_div_nat_sq_real :
    Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := by
  simpa only [one_div, inv_pow] using (Real.summable_one_div_nat_pow (p := 2)).mpr one_lt_two

private lemma tail_inv_sq_sum_lt_local (N : ℕ) (hN : 1 ≤ N) :
    (∑' n : ℕ, (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) < 1 / (N : ℝ) := by
  have hsum : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr summable_one_div_nat_sq_real
  have htele : HasSum (fun n : ℕ ↦ 1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ))
      (1 / (N : ℝ)) := by
    have h0 : Tendsto (fun M : ℕ ↦ (1 : ℝ) / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N))
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.mpr
      (one_div_le_one_div_of_le (Nat.cast_pos.mpr (by omega))
        (by exact_mod_cast Nat.le_succ (n + N)))) (1 / (N : ℝ))).mpr
      ((by simpa using tendsto_const_nhds.sub h0 :
        Tendsto (fun M : ℕ ↦ 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 (1 / (N : ℝ)))).congr
        fun M ↦ ?_)
    have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + (N : ℝ))) M
    calc 1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)
        = 1 / (((0 : ℕ) : ℝ) + (N : ℝ)) - 1 / ((M : ℝ) + (N : ℝ)) := by simp
      _ = ∑ i ∈ Finset.range M, (1 / ((i + N : ℕ) : ℝ) - 1 / ((i + N + 1 : ℕ) : ℝ)) := by
          rw [← hsub]; refine Finset.sum_congr rfl fun _ _ ↦ by push_cast; ring
  have hle (n : ℕ) : (1 : ℝ) / ((n + (N + 1) : ℕ) : ℝ) ^ 2 ≤
      1 / ((n + N : ℕ) : ℝ) - 1 / ((n + N + 1 : ℕ) : ℝ) := by
    rw [show (n + (N + 1) : ℕ) = n + N + 1 by omega,
      div_sub_div _ _ (Nat.cast_pos.mpr (by omega)).ne' (Nat.cast_pos.mpr (by omega)).ne',
      div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast; nlinarith
  have hlt0 : (1 : ℝ) / ((0 + (N + 1) : ℕ) : ℝ) ^ 2 <
      1 / ((0 + N : ℕ) : ℝ) - 1 / ((0 + N + 1 : ℕ) : ℝ) := by
    simp only [zero_add, Nat.cast_add, Nat.cast_one]
    rw [div_sub_div _ _ (Nat.cast_pos.mpr hN).ne' (by positivity),
      div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hrest := Summable.tsum_le_tsum (fun n ↦ hle (n + 1))
    ((summable_nat_add_iff 1).mpr hsum) ((summable_nat_add_iff 1).mpr htele.summable)
  rw [hsum.tsum_eq_zero_add]
  have ht0 := htele.summable.tsum_eq_zero_add
  rw [htele.tsum_eq] at ht0; linarith

private lemma norm_dirichletChar_unit_eq_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (u : (ZMod N)ˣ) : ‖χ u‖ = 1 := by
  have hpow : (χ u) ^ Fintype.card (ZMod N)ˣ = 1 := by
    rw [← MulChar.coe_toUnitHom, ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one,
      map_one, Units.val_one]
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp
    (by rw [← norm_pow, hpow, norm_one])

private lemma norm_dirichletChar_le_one {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ZMod N) : ‖χ x‖ ≤ 1 := by
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx; exact (norm_dirichletChar_unit_eq_one χ u).le
  · rw [χ.map_nonunit hx, norm_zero]; exact zero_le_one

private lemma norm_jacobi_mul_char_le_one {N : ℕ} [NeZero N] (q n : ℕ)
    (χ : DirichletCharacter ℂ N) : ‖(jacobiSym n q : ℂ) * χ (n : ZMod N)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_intCast]
  have hj : |(jacobiSym n q : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy n q with h | h | h <;> simp [h]
  nlinarith [norm_nonneg (χ (n : ZMod N)), norm_dirichletChar_le_one χ (n : ZMod N)]

private lemma conj_dirichletChar_apply {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (x : ZMod N) : starRingEnd ℂ (χ x) = χ⁻¹ x := by
  rw [MulChar.inv_apply_eq_inv']
  by_cases hx : IsUnit x
  · obtain ⟨u, rfl⟩ := hx
    have hsq : χ u * starRingEnd ℂ (χ u) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_dirichletChar_unit_eq_one χ u]
      norm_num
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hsq)
      (hsq.trans (mul_inv_cancel₀ (left_ne_zero_of_mul_eq_one hsq)).symm)
  · rw [χ.map_nonunit hx, map_zero, inv_zero]

private lemma conj_stdAddChar {N : ℕ} [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  obtain ⟨j, rfl⟩ := ZMod.intCast_surjective x
  rw [ZMod.stdAddChar_coe, ← Int.cast_neg, ZMod.stdAddChar_coe, ← Complex.exp_conj]
  congr 1; simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_ofReal,
    Complex.conj_I, map_intCast, Int.cast_neg]; ring

private lemma conj_gaussSum {N : ℕ} [NeZero N] (ψ : DirichletCharacter ℂ N) :
    starRingEnd ℂ (gaussSum ψ ZMod.stdAddChar) = ψ (-1) * gaussSum ψ⁻¹ ZMod.stdAddChar := by
  simp only [gaussSum, map_sum, map_mul, conj_dirichletChar_apply, conj_stdAddChar]
  rw [Fintype.sum_equiv (Equiv.neg (ZMod N))
    (fun x ↦ ψ⁻¹ x * ZMod.stdAddChar (-x)) (fun y ↦ ψ⁻¹ (-y) * ZMod.stdAddChar y)
    (fun _ ↦ by simp), mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [show -y = -1 * y by ring, map_mul]
  have hm1 : ψ⁻¹ (-1 : ZMod N) = ψ (-1 : ZMod N) := by
    rw [MulChar.inv_apply_eq_inv']
    exact inv_eq_of_mul_eq_one_right (by rw [← map_mul, neg_one_mul, neg_neg, map_one])
  rw [hm1]; ring

private lemma lseriesSummable_of_norm_le_one {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1) :
    LSeriesSummable f 2 := by
  rw [LSeriesSummable]
  refine Summable.of_norm_bounded summable_one_div_nat_sq_real fun n ↦ ?_
  rw [LSeries.norm_term_eq]; split_ifs with hn
  · positivity
  · simp only [Complex.re_ofNat, Real.rpow_two]; gcongr; exact hf n

private lemma tail_lseries_norm_sum_lt {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑' k : ℕ, ‖LSeries.term f 2 (k + (N + 1))‖) < 1 / (N : ℝ) := by
  refine (Summable.tsum_le_tsum (fun k ↦ ?_)
    ((summable_nat_add_iff (N + 1)).mpr (lseriesSummable_of_norm_le_one hf).norm)
    ((summable_nat_add_iff (N + 1)).mpr summable_one_div_nat_sq_real)).trans_lt
    (tail_inv_sq_sum_lt_local N hN)
  rw [LSeries.norm_term_eq, ite_eq_right_iff.mpr (by omega)]
  simp only [Complex.re_ofNat, Real.rpow_two]; gcongr; exact hf _

private lemma summable_re_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n : ℕ ↦ (f n).re) := Complex.reCLM.summable hf

private lemma summable_im_of_summable {f : ℕ → ℂ} (hf : Summable f) :
    Summable (fun n : ℕ ↦ (f n).im) := Complex.imCLM.summable hf

private lemma totient_five_real : (Nat.totient 5 : ℝ) = 4 := by
  exact_mod_cast (by decide : Nat.totient 5 = 4)

private lemma tail_lseries_re_abs_lt {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    |∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).re| < 1 / (N : ℝ) := by
  have hshift := (summable_nat_add_iff (N + 1)).mpr
    (summable_re_of_summable (lseriesSummable_of_norm_le_one hf))
  calc |∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).re|
      = ‖∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).re‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(LSeries.term f 2 (k + (N + 1))).re‖ := norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' k : ℕ, ‖LSeries.term f 2 (k + (N + 1))‖ := Summable.tsum_le_tsum
        (fun k ↦ Complex.abs_re_le_norm _) hshift.norm
        ((summable_nat_add_iff (N + 1)).mpr (lseriesSummable_of_norm_le_one hf).norm)
    _ < 1 / (N : ℝ) := tail_lseries_norm_sum_lt hf N hN

private lemma tail_lseries_im_abs_lt {f : ℕ → ℂ} (hf : ∀ n : ℕ, ‖f n‖ ≤ 1)
    (N : ℕ) (hN : 1 ≤ N) :
    |∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).im| < 1 / (N : ℝ) := by
  have hshift := (summable_nat_add_iff (N + 1)).mpr
    (summable_im_of_summable (lseriesSummable_of_norm_le_one hf))
  calc |∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).im|
      = ‖∑' k : ℕ, (LSeries.term f 2 (k + (N + 1))).im‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' k : ℕ, ‖(LSeries.term f 2 (k + (N + 1))).im‖ := norm_tsum_le_tsum_norm hshift.norm
    _ ≤ ∑' k : ℕ, ‖LSeries.term f 2 (k + (N + 1))‖ := Summable.tsum_le_tsum
        (fun k ↦ Complex.abs_im_le_norm _) hshift.norm
        ((summable_nat_add_iff (N + 1)).mpr (lseriesSummable_of_norm_le_one hf).norm)
    _ < 1 / (N : ℝ) := tail_lseries_norm_sum_lt hf N hN

private lemma natCast_cpow_two (n : ℕ) : (n : ℂ) ^ (2 : ℂ) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by
  rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast,
    Complex.ofReal_pow, Complex.ofReal_natCast]

private lemma char_inv_apply_unit {p : ℕ} (ψ : DirichletCharacter ℂ p)
    (u : (ZMod p)ˣ) : ψ⁻¹ (u : ZMod p) = ψ (u : ZMod p)⁻¹ := by
  rw [MulChar.inv_apply, Ring.inverse_unit u, ← ZMod.inv_coe_unit u]

private lemma sum_gaussSum_mul_inv_eq {p : ℕ} [NeZero p] (k : ℕ) :
    ∑ ψ : DirichletCharacter ℂ p, gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (k : ZMod p) =
      if IsUnit (k : ZMod p) then (p.totient : ℂ) * ZMod.stdAddChar (k : ZMod p) else 0 := by
  split_ifs with hk
  · obtain ⟨u, hu⟩ := hk
    have hswap :
        ∑ ψ : DirichletCharacter ℂ p, gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (k : ZMod p) =
          ∑ x : ZMod p, ZMod.stdAddChar x *
            ∑ ψ : DirichletCharacter ℂ p, ψ (u : ZMod p)⁻¹ * ψ x := by
      simp_rw [gaussSum, sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [← hu, char_inv_apply_unit]; ring
    rw [hswap]
    simp_rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq]; simp [hu, mul_comm]
  · refine Finset.sum_eq_zero fun ψ _ ↦ ?_
    rw [ψ⁻¹.map_nonunit hk, mul_zero]

private lemma sum_gaussSum_mul_inv_im {p : ℕ} [NeZero p] (hp : p.Prime) (k : ℕ) :
    (∑ ψ : DirichletCharacter ℂ p,
        gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (k : ZMod p)).im =
      (p.totient : ℝ) * Real.sin (2 * Real.pi * (k : ℝ) / (p : ℝ)) := by
  rw [congrArg Complex.im (sum_gaussSum_mul_inv_eq (p := p) k)]
  split_ifs with hk
  · rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
    congr 1
    rw [show (k : ZMod p) = ((k : ℤ) : ZMod p) by simp, ZMod.stdAddChar_coe,
      show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) / (p : ℂ) =
        ((2 * Real.pi * (k : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
      Complex.sin_ofReal_re, Complex.I_im, mul_one, Complex.sin_ofReal_im, Complex.I_re,
      mul_zero, add_zero, zero_add]
  · rw [Complex.zero_im]
    obtain ⟨m, rfl⟩ : p ∣ k := by_contra fun hnd ↦
      hk ((ZMod.isUnit_iff_coprime k p).mpr (hp.coprime_iff_not_dvd.mpr hnd).symm)
    rw [Nat.cast_mul,
      show 2 * Real.pi * ((p : ℝ) * (m : ℝ)) / (p : ℝ) = 0 + (m : ℕ) * (2 * Real.pi) by
        field_simp [Nat.cast_ne_zero.mpr hp.ne_zero]; ring,
      Real.sin_add_nat_mul_two_pi, Real.sin_zero, mul_zero]

private lemma LFunction_conreyProdChar_eq_tsum (p q : ℕ) [NeZero p] [NeZero q]
    (ψ : DirichletCharacter ℂ p) :
    DirichletCharacter.LFunction (conreyProdChar p q ψ) 2 =
      ∑' n : ℕ, LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * ψ (k : ZMod p)) 2 n := by
  rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (2 : ℂ).re)]
  exact (LSeries_congr (fun {n} _ ↦ (conreyProdChar_apply_nat p q ψ n).symm) 2).symm

/-- Full character sum expansion of `f_q(a/p)` over all Dirichlet characters modulo a prime `p`. -/
theorem conreyFq_div_prime_eq_sum_all {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime) (a : ℕ) :
    conreyFq q ((a : ℝ) / (p : ℝ)) =
      (1 / (p.totient : ℝ)) *
        ∑ ψ : DirichletCharacter ℂ p,
          (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2).im := by
  have hsumm (ψ : DirichletCharacter ℂ p) :=
    lseriesSummable_of_norm_le_one fun n ↦ norm_jacobi_mul_char_le_one q n ψ⁻¹
  have hswap :
      (∑ ψ : DirichletCharacter ℂ p,
          gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2) =
        ∑' n : ℕ, ∑ ψ : DirichletCharacter ℂ p,
          gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * ψ⁻¹ (k : ZMod p)) 2 n := by
    simp_rw [LFunction_conreyProdChar_eq_tsum p q, ← tsum_mul_left]
    exact (Summable.tsum_finsetSum fun ψ _ ↦ (hsumm ψ).mul_left _).symm
  rw [← Complex.im_sum, hswap,
    Complex.im_tsum (summable_sum fun ψ _ ↦ (hsumm ψ).mul_left _)]
  have hterm (n : ℕ) :
      (∑ ψ : DirichletCharacter ℂ p,
          gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * ψ⁻¹ (k : ZMod p)) 2 n).im =
        (p.totient : ℝ) * conreyFqTerm q ((a : ℝ) / (p : ℝ)) n := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp_rw [LSeries.term_of_ne_zero hn]
      have hre :
          (∑ ψ : DirichletCharacter ℂ p,
              gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
                ((jacobiSym n q : ℂ) * ψ⁻¹ (n : ZMod p) / (n : ℂ) ^ (2 : ℂ))) =
            (((jacobiSym n q : ℝ) / (n : ℝ) ^ 2 : ℝ) : ℂ) *
              ∑ ψ : DirichletCharacter ℂ p,
                gaussSum ψ ZMod.stdAddChar * ψ⁻¹ ((a * n : ℕ) : ZMod p) := by
        rw [mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [Nat.cast_mul, map_mul, natCast_cpow_two n]; push_cast; ring
      rw [hre, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        sum_gaussSum_mul_inv_im hp (a * n), conreyFqTerm_apply hn]
      push_cast
      rw [show 2 * Real.pi * ((a : ℝ) * (n : ℝ)) / (p : ℝ) =
        2 * Real.pi * (n : ℝ) * ((a : ℝ) / (p : ℝ)) by ring]
      ring
  simp_rw [hterm, tsum_mul_left, ← conreyFq_apply]
  field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp.pos).ne']

private lemma conj_charSumTerm {p q : ℕ} [NeZero p] [NeZero q] (a : ℕ)
    (ψ : DirichletCharacter ℂ p) :
    starRingEnd ℂ
        (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
          DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2) =
      ψ (-1) *
        (gaussSum ψ⁻¹ ZMod.stdAddChar * (ψ⁻¹)⁻¹ (a : ZMod p) *
          DirichletCharacter.LFunction (conreyProdChar p q (ψ⁻¹)⁻¹) 2) := by
  have hconj_tsum :
      starRingEnd ℂ
          (∑' n : ℕ, LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * ψ⁻¹ (k : ZMod p)) 2 n) =
        ∑' n : ℕ, LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * (ψ⁻¹)⁻¹ (k : ZMod p)) 2 n := by
    rw [Complex.conj_tsum]; refine tsum_congr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [LSeries.term_of_ne_zero hn, map_div₀, map_mul, map_intCast,
        conj_dirichletChar_apply]
      congr 1; rw [natCast_cpow_two n, Complex.conj_ofReal]
  rw [map_mul, map_mul, conj_gaussSum, conj_dirichletChar_apply,
    LFunction_conreyProdChar_eq_tsum p q ψ⁻¹, hconj_tsum,
    ← LFunction_conreyProdChar_eq_tsum p q (ψ⁻¹)⁻¹]
  ring

/-- Odd-character Fourier decomposition of `f_q(a/p)` for a prime `p`. -/
theorem conreyFq_div_prime_eq_sum_odd {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime)
    (a : ℕ) :
    conreyFq q ((a : ℝ) / (p : ℝ)) =
      (1 / (p.totient : ℝ)) *
        ∑ ψ ∈ @Finset.filter _ (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop)
            (fun _ ↦ Classical.propDecidable _) Finset.univ,
          (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2).im := by
  classical
  rw [conreyFq_div_prime_eq_sum_all hp a]; congr 1
  let Z : DirichletCharacter ℂ p → ℂ := fun ψ ↦
    gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
      DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2
  have hsplit :
      ∑ ψ : DirichletCharacter ℂ p, (Z ψ).im =
        (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
            (Z ψ).im) +
          ∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop),
            (Z ψ).im := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop)]
    congr 2; ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hne ↦ ψ.even_or_odd.resolve_left hne, fun hodd ↦ hodd.not_even⟩
  have heven_zero :
      (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
        (Z ψ).im) = 0 := by
    have hinv_sum :
        (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
            (Z ψ).im) =
          ∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
            (Z ψ⁻¹).im := by
      refine Finset.sum_nbij (fun ψ ↦ ψ⁻¹) (fun ψ hψ ↦ ?_) (fun _ _ _ _ h ↦ inv_injective h)
        (fun ψ hψ ↦ ⟨ψ⁻¹, ?_, inv_injective (inv_inv ψ⁻¹)⟩) (fun ψ _ ↦ by rw [inv_inv])
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
        exact (DirichletCharacter.even_inv_iff ψ).mpr hψ
      · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hψ ⊢
        exact (DirichletCharacter.even_inv_iff ψ).mpr hψ
    have hsum_neg :
        (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
            (Z ψ⁻¹).im) =
          -∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Even : DirichletCharacter ℂ p → Prop),
            (Z ψ).im := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ψ hψ ↦ ?_
      have hc : starRingEnd ℂ (Z ψ) = ψ (-1) * Z ψ⁻¹ := conj_charSumTerm (p := p) (q := q) a ψ
      rw [show ψ (-1) = 1 from (Finset.mem_filter.mp hψ).2, one_mul] at hc
      have him := congrArg Complex.im hc; rw [Complex.conj_im] at him; linarith
    linarith
  rw [hsplit, heven_zero, zero_add]

private lemma isPrimitive_of_prime_ne_one {p : ℕ} [NeZero p] (hp : p.Prime)
    {ψ : DirichletCharacter ℂ p} (hψ : ψ ≠ 1) : ψ.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  rcases hp.eq_one_or_self_of_dvd ψ.conductor ψ.conductor_dvd_level with hc | hc
  · exact False.elim (hψ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hc))
  · exact hc

private lemma odd_sq_eq_one_iff {p : ℕ} [NeZero p] (hp : p.Prime)
    (ψ : DirichletCharacter ℂ p) (hodd : ψ.Odd) :
    ψ ^ 2 = 1 ↔ p % 4 = 3 ∧ ψ = conreyChar p := by
  have : Fact p.Prime := ⟨hp⟩
  constructor
  · intro hsq
    have hp4 : p % 4 = 3 := by
      by_contra hne
      obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr hne
      have hr0 : r ≠ 0 := fun r0 ↦ by
        rw [r0, mul_zero] at hr; exact neg_ne_zero.mpr one_ne_zero hr
      have h1 : ψ (-1) = 1 := by
        rw [hr, map_mul, ← sq, show r = ((Units.mk0 r hr0 : (ZMod p)ˣ) : ZMod p) from rfl,
          ← MulChar.pow_apply_coe ψ 2 (Units.mk0 r hr0), hsq,
          MulChar.one_apply (Units.mk0 r hr0).isUnit]
      have hneg1 : ψ (-1) = -1 := hodd
      rw [h1] at hneg1; norm_num at hneg1
    refine ⟨hp4, ?_⟩
    have hne1 : ψ ≠ 1 := fun h1 ↦ by
      have hneg : ψ (-1) = -1 := hodd
      rw [h1, MulChar.one_apply isUnit_neg_one] at hneg; norm_num at hneg
    have hquad : ψ.IsQuadratic := fun x ↦ by
      by_cases hx : IsUnit x
      · obtain ⟨u, rfl⟩ := hx
        rcases sq_eq_one_iff.mp (by rw [← MulChar.pow_apply_coe ψ 2 u, hsq,
          MulChar.one_apply u.isUnit] : (ψ u) ^ 2 = 1) with h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · exact Or.inl (ψ.map_nonunit hx)
    apply MulChar.ext'; intro x
    obtain ⟨n, rfl⟩ := ZMod.intCast_surjective x
    rw [ψ.apply_intCast_eq_kroneckerSym (isPrimitive_of_prime_ne_one hp hne1) hquad n,
      ψ.associatedFundamentalDiscr_of_odd hodd, conreyChar_apply_int]
    have hm1 : (-p : ℤ) ≡ 1 [ZMOD 4] := by change (-p : ℤ) % 4 = (1 : ℤ) % 4; omega
    simpa [show (-p : ℤ).natAbs = p by omega] using TauCeti.kroneckerSym_eq_jacobiSym_natAbs hm1 n
  · rintro ⟨_, rfl⟩; ext u
    rw [MulChar.pow_apply_coe (conreyChar p) 2 u, MulChar.one_apply u.isUnit]
    rcases conreyChar_isQuadratic p u with h0 | h1 | hm1
    · exfalso
      have h1 : (conreyChar p) ((1 : (ZMod p)ˣ) : ZMod p) = 0 := by
        rw [← mul_inv_cancel u, Units.val_mul, map_mul, h0, zero_mul]
      exact one_ne_zero ((map_one (conreyChar p)).symm.trans h1)
    · rw [h1, one_pow]
    · rw [hm1]; norm_num

/-- Odd-character Fourier decomposition of `f_q(a/p)` splitting out the quadratic character `χ_p`
when `p ≡ 3 [MOD 4]` (`τ(χ_p) = i √p`). -/
theorem conreyFq_div_prime_eq_sum_odd_split {p q : ℕ} [NeZero p] [NeZero q] (hp : p.Prime)
    (a : ℕ) :
    conreyFq q ((a : ℝ) / (p : ℝ)) =
      (1 / (p.totient : ℝ)) *
        ∑ ψ ∈ @Finset.filter _ (fun ψ : DirichletCharacter ℂ p ↦ ψ.Odd ∧ ψ ^ 2 ≠ 1)
            (fun _ ↦ Classical.propDecidable _) Finset.univ,
          (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
            DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2).im +
      if p % 4 = 3 then
        (Real.sqrt p / (p.totient : ℝ)) *
          ((conreyChar p)⁻¹ (a : ZMod p) *
            DirichletCharacter.LFunction (conreyProdChar p q (conreyChar p)⁻¹) 2).re
      else 0 := by
  classical
  rw [conreyFq_div_prime_eq_sum_odd hp a]
  let f : DirichletCharacter ℂ p → ℝ := fun ψ ↦
    (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
      DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2).im
  have hpart :
      ∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop), f ψ =
        (∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.Odd ∧ ψ ^ 2 ≠ 1), f ψ) +
          ∑ ψ ∈ Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.Odd ∧ ψ ^ 2 = 1),
            f ψ := by
    rw [← Finset.sum_filter_add_sum_filter_not
      (Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop))
      (fun ψ : DirichletCharacter ℂ p ↦ ψ ^ 2 ≠ 1)]
    congr 1 <;> congr 1 <;> ext ψ <;> simp
  rw [hpart, mul_add,
    congrArg (fun S ↦ (1 / (p.totient : ℝ)) * ∑ ψ ∈ S, f ψ)
      (Finset.filter_congr_decidable Finset.univ _ _).symm]
  congr 1
  split_ifs with hp4
  · have hsing :
        Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.Odd ∧ ψ ^ 2 = 1) =
          {conreyChar p} := by
      ext ψ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun ⟨hodd, hsq⟩ ↦ ((odd_sq_eq_one_iff hp ψ hodd).mp hsq).2,
        fun h ↦ h ▸ ⟨conreyChar_odd hp4,
          (odd_sq_eq_one_iff hp (conreyChar p) (conreyChar_odd hp4)).mpr ⟨hp4, rfl⟩⟩⟩
    rw [hsing, Finset.sum_singleton]; dsimp only [f]
    rw [gaussSum_conreyChar hp.squarefree hp4,
      show (p : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt p : ℝ) : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p) (1 / 2)]; norm_num]
    have him (w : ℂ) : (Complex.I * ((Real.sqrt p : ℝ) : ℂ) * w).im = Real.sqrt p * w.re := by
      rw [mul_assoc, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im, one_mul, zero_add,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [mul_assoc (Complex.I * ((Real.sqrt p : ℝ) : ℂ)), him]; ring
  · have hemp :
        Finset.univ.filter (fun ψ : DirichletCharacter ℂ p ↦ ψ.Odd ∧ ψ ^ 2 = 1) = ∅ := by
      ext ψ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      exact fun ⟨hodd, hsq⟩ ↦ hp4 ((odd_sq_eq_one_iff hp ψ hodd).mp hsq).1
    rw [hemp, Finset.sum_empty, mul_zero]

/-! ### 3. Evaluation and positivity at `1 / 3` and `1 / 5` -/

private lemma jacobiSym_two_three : jacobiSym 2 3 = -1 := by
  rw [jacobiSym.at_two (by decide : Odd 3), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num

private lemma sin_two_pi_mul_div_three (n : ℕ) :
    Real.sin (2 * Real.pi * (n : ℝ) * (1 / 3)) =
      (Real.sqrt 3 / 2) * (jacobiSym n 3 : ℝ) := by
  have hmod : n = 3 * (n / 3) + n % 3 := (Nat.div_add_mod n 3).symm
  have hlt : n % 3 < 3 := Nat.mod_lt n (by norm_num)
  rw [show jacobiSym n 3 = jacobiSym (n % 3 : ℕ) 3 by rw [jacobiSym.mod_left, ← Int.natCast_emod]]
  have harg : 2 * Real.pi * (n : ℝ) * (1 / 3) =
      2 * Real.pi * ((n % 3 : ℕ) : ℝ) / 3 + (n / 3 : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [hmod]
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  interval_cases n % 3
  · simp [jacobiSym.zero_left (by norm_num : 1 < 3)]
  · rw [Nat.cast_one, Nat.cast_one, jacobiSym.one_left,
      show 2 * Real.pi * 1 / 3 = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    norm_num
  · rw [Nat.cast_ofNat, Nat.cast_ofNat, jacobiSym_two_three,
      show 2 * Real.pi * 2 / 3 = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
    norm_num

/-- Exact evaluation of `f_q(1/3)` via `DirichletCharacter.LFunction` of the lifted mod-`3q`
character. -/
theorem conreyFq_one_third_eq_LFunction (q : ℕ) [NeZero q] :
    (conreyFq q (1 / 3) : ℂ) =
      ((Real.sqrt 3 / 2 : ℝ) : ℂ) *
        DirichletCharacter.LFunction (conreyProdChar 3 q (conreyChar 3)) 2 := by
  have : NeZero (3 : ℕ) := ⟨by norm_num⟩
  have hL :
      DirichletCharacter.LFunction (conreyProdChar 3 q (conreyChar 3)) 2 =
        ∑' n : ℕ, LSeries.term
          (fun k : ℕ ↦ (jacobiSym k q : ℂ) * (jacobiSym k 3 : ℂ)) 2 n := by
    rw [DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (2 : ℂ).re)]
    exact (LSeries_congr (fun {n} _ ↦ by
      rw [conreyProdChar_apply_nat, conreyChar_apply_nat]) 2).symm
  rw [hL, ← tsum_mul_left, conreyFq_apply, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFqTerm_apply hn, LSeries.term_of_ne_zero hn, sin_two_pi_mul_div_three,
      natCast_cpow_two n]
    push_cast; ring

/-- Exact evaluation of `f_q(1/3)` via `(√3 / 2) * LSeries (fun n ↦ (n/q)(n/3)) 2`. -/
theorem conreyFq_one_third_eq (q : ℕ) [NeZero q] :
    conreyFq q (1 / 3) =
      (Real.sqrt 3 / 2) *
        (LSeries (fun n : ℕ ↦ (jacobiSym n q * jacobiSym n 3 : ℂ)) 2).re := by
  have h := congrArg Complex.re (conreyFq_one_third_eq_LFunction q)
  rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero,
    DirichletCharacter.LFunction_eq_LSeries _ (by norm_num : 1 < (2 : ℂ).re)] at h
  rw [h]; congr 2
  exact LSeries_congr (fun {n} _ ↦ by rw [conreyProdChar_apply_nat, conreyChar_apply_nat]) 2

/-- Positivity `f_q(1/3) > 0` for every `q : ℕ`. -/
theorem conreyFq_one_third_pos (q : ℕ) : 0 < conreyFq q (1 / 3) := by
  have htail := abs_conreyFq_sub_partialSum_lt q (1 / 3) (by norm_num : 1 ≤ 3)
  have hsum :
      ∑ n ∈ Finset.Icc 1 3, conreyFqTerm q (1 / 3) n =
        (Real.sqrt 3 / 2) * (1 - (jacobiSym 2 q : ℝ) / 4) := by
    rw [show Finset.Icc 1 3 = {1, 2, 3} by decide,
      Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
      Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3} : Finset ℕ)), Finset.sum_singleton,
      conreyFqTerm_apply (by norm_num), conreyFqTerm_apply (by norm_num),
      conreyFqTerm_apply (by norm_num), sin_two_pi_mul_div_three 1,
      sin_two_pi_mul_div_three 2, sin_two_pi_mul_div_three 3]
    push_cast
    have hj33 : jacobiSym 3 3 = 0 := jacobiSym.eq_zero_iff.mpr ⟨by norm_num, by decide⟩
    rw [jacobiSym.one_left, jacobiSym.one_left, jacobiSym_two_three, hj33]
    push_cast; ring
  have hjac2 : (jacobiSym 2 q : ℝ) ≤ 1 := by
    rcases jacobiSym.trichotomy 2 q with h | h | h <;> rw [h] <;> norm_num
  have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h3 : (Real.sqrt 3 / 2) * (3 / 4) ≤
      (Real.sqrt 3 / 2) * (1 - (jacobiSym 2 q : ℝ) / 4) := by gcongr; linarith
  rw [hsum] at htail; rw [abs_lt] at htail; nlinarith

private lemma zmod5_cases (x : ZMod 5) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
  revert x; decide

/-- The explicit odd primitive Dirichlet character `ψ₁` modulo `5` sending
`1 ↦ 1`, `2 ↦ i`, `3 ↦ -i`, and `4 ↦ -1`. -/
noncomputable def conreyPsi5 : DirichletCharacter ℂ 5 where
  toFun x := if x = 0 then 0 else if x = 1 then 1 else if x = 2 then Complex.I
    else if x = 3 then -Complex.I else -1
  map_one' := by simp [show (1 : ZMod 5) ≠ 0 by decide]
  map_mul' x y := by
    rcases zmod5_cases x with rfl | rfl | rfl | rfl | rfl <;>
      rcases zmod5_cases y with rfl | rfl | rfl | rfl | rfl <;>
      simp [show (1 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 0 by decide,
        show (2 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 0 by decide,
        show (3 : ZMod 5) ≠ 1 by decide, show (3 : ZMod 5) ≠ 2 by decide,
        show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
        show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide,
        show (2 : ZMod 5) * 2 = 4 by decide, show (2 : ZMod 5) * 3 = 1 by decide,
        show (2 : ZMod 5) * 4 = 3 by decide, show (3 : ZMod 5) * 2 = 1 by decide,
        show (3 : ZMod 5) * 3 = 4 by decide, show (3 : ZMod 5) * 4 = 2 by decide,
        show (4 : ZMod 5) * 2 = 3 by decide, show (4 : ZMod 5) * 3 = 2 by decide,
        show (4 : ZMod 5) * 4 = 1 by decide, Complex.I_mul_I]
  map_nonunit' x hx := by
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    rw [Classical.not_not.mp (mt isUnit_iff_ne_zero.mpr hx)]; simp

theorem conreyPsi5_def (x : ZMod 5) :
    conreyPsi5 x =
      if x = 0 then 0 else if x = 1 then 1 else if x = 2 then Complex.I
      else if x = 3 then -Complex.I else -1 := by rfl

@[simp] theorem conreyPsi5_zero : conreyPsi5 0 = 0 := by simp [conreyPsi5_def]
@[simp] theorem conreyPsi5_one : conreyPsi5 1 = 1 := by
  simp [conreyPsi5_def, show (1 : ZMod 5) ≠ 0 by decide]
@[simp] theorem conreyPsi5_two : conreyPsi5 2 = Complex.I := by
  simp [conreyPsi5_def, show (2 : ZMod 5) ≠ 0 by decide, show (2 : ZMod 5) ≠ 1 by decide]
@[simp] theorem conreyPsi5_three : conreyPsi5 3 = -Complex.I := by
  simp [conreyPsi5_def, show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
    show (3 : ZMod 5) ≠ 2 by decide]
@[simp] theorem conreyPsi5_four : conreyPsi5 4 = -1 := by
  simp [conreyPsi5_def, show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
    show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]

theorem conreyPsi5_odd : conreyPsi5.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 5) = 4 by decide, conreyPsi5_four]

@[simp] theorem conreyPsi5_inv_two : conreyPsi5⁻¹ 2 = -Complex.I := by
  rw [MulChar.inv_apply_eq_inv', conreyPsi5_two, inv_I]
@[simp] theorem conreyPsi5_inv_three : conreyPsi5⁻¹ 3 = Complex.I := by
  rw [MulChar.inv_apply_eq_inv', conreyPsi5_three, inv_neg, inv_I, neg_neg]
@[simp] theorem conreyPsi5_inv_four : conreyPsi5⁻¹ 4 = -1 := by
  rw [MulChar.inv_apply_eq_inv', conreyPsi5_four, inv_neg, inv_one]

private lemma stdAddChar_zmod_five_sub_neg {k : ℕ} :
    ZMod.stdAddChar ((k : ℤ) : ZMod 5) - ZMod.stdAddChar ((-k : ℤ) : ZMod 5) =
      2 * (Real.sin (2 * Real.pi * (k : ℝ) / 5) : ℂ) * Complex.I := by
  rw [ZMod.stdAddChar_coe, ZMod.stdAddChar_coe,
    show 2 * (Real.pi : ℂ) * Complex.I * ((k : ℤ) : ℂ) / ((5 : ℕ) : ℂ) =
      ((2 * Real.pi * (k : ℝ) / 5 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    show 2 * (Real.pi : ℂ) * Complex.I * ((-k : ℤ) : ℂ) / ((5 : ℕ) : ℂ) =
      ((- (2 * Real.pi * (k : ℝ) / 5) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
  push_cast; ring

/-- Explicit Gauss sum evaluation `τ(ψ₁) = 2 sin(2π/5) i - 2 sin(4π/5)` for `conreyPsi5`. -/
theorem gaussSum_conreyPsi5 :
    gaussSum conreyPsi5 ZMod.stdAddChar =
      2 * (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I -
        2 * (Real.sin (4 * Real.pi / 5) : ℂ) := by
  rw [gaussSum, show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide]
  simp only [Finset.sum_insert (by decide : (0 : ZMod 5) ∉ ({1, 2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (1 : ZMod 5) ∉ ({2, 3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (2 : ZMod 5) ∉ ({3, 4} : Finset (ZMod 5))),
    Finset.sum_insert (by decide : (3 : ZMod 5) ∉ ({4} : Finset (ZMod 5))),
    Finset.sum_singleton, conreyPsi5_zero, zero_mul, zero_add, conreyPsi5_one, one_mul,
    conreyPsi5_two, conreyPsi5_three, conreyPsi5_four]
  have h1 := stdAddChar_zmod_five_sub_neg (k := 1)
  have h2 := congrArg (Complex.I * ·) (stdAddChar_zmod_five_sub_neg (k := 2))
  simp only [Nat.cast_one, Int.cast_one, mul_one, show ((-1 : ℤ) : ZMod 5) = 4 by decide] at h1
  rw [show ((2 : ℕ) : ℤ) = (2 : ℤ) from rfl, Int.cast_ofNat,
    show ((-2 : ℤ) : ZMod 5) = 3 by decide,
    show 2 * Real.pi * ((2 : ℕ) : ℝ) / 5 = 4 * Real.pi / 5 by push_cast; ring] at h2
  linear_combination h1 + h2 + 2 * (Real.sin (4 * Real.pi / 5) : ℂ) * Complex.I_sq

/-- Explicit Gauss sum evaluation `τ(ψ₁⁻¹) = 2 sin(4π/5) + 2 sin(2π/5) i` for `conreyPsi5⁻¹`. -/
theorem gaussSum_conreyPsi5_inv :
    gaussSum conreyPsi5⁻¹ ZMod.stdAddChar =
      2 * (Real.sin (4 * Real.pi / 5) : ℂ) +
        2 * (Real.sin (2 * Real.pi / 5) : ℂ) * Complex.I := by
  have : NeZero (5 : ℕ) := ⟨by norm_num⟩
  have hc := conj_gaussSum conreyPsi5
  rw [show conreyPsi5 (-1) = -1 from conreyPsi5_odd, gaussSum_conreyPsi5] at hc
  have hneg := congrArg (fun z : ℂ ↦ -z) hc
  simp only [map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    neg_mul, one_mul, neg_neg] at hneg
  linear_combination -hneg

private lemma sin_two_pi_mul_div_five (n : ℕ) :
    Real.sin (2 * Real.pi * (n : ℝ) * (1 / 5)) =
      Real.sin (2 * Real.pi / 5) * (conreyPsi5 (n : ZMod 5)).re +
        Real.sin (4 * Real.pi / 5) * (conreyPsi5 (n : ZMod 5)).im := by
  have hmod : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  have hlt : n % 5 < 5 := Nat.mod_lt n (by norm_num)
  have hcast : (n : ZMod 5) = ((n % 5 : ℕ) : ZMod 5) := by
    conv_lhs => rw [hmod]
    push_cast; rw [show (5 : ZMod 5) = 0 by decide, zero_mul, zero_add]
  rw [hcast]
  have harg : 2 * Real.pi * (n : ℝ) * (1 / 5) =
      2 * Real.pi * ((n % 5 : ℕ) : ℝ) / 5 + (n / 5 : ℕ) * (2 * Real.pi) := by
    conv_lhs => rw [hmod]
    push_cast; ring
  rw [harg, Real.sin_add_nat_mul_two_pi]
  interval_cases n % 5
  · simp
  · simp [Nat.cast_one]
  · simp only [Nat.cast_ofNat, conreyPsi5_two, Complex.I_re, mul_zero, Complex.I_im,
      mul_one, zero_add]
    congr 1; ring
  · simp only [Nat.cast_ofNat, conreyPsi5_three, Complex.neg_re, Complex.I_re, neg_zero,
      mul_zero, Complex.neg_im, Complex.I_im, mul_neg, mul_one, zero_add]
    rw [show 2 * Real.pi * 3 / 5 = Real.pi / 5 + Real.pi by ring,
      show 4 * Real.pi / 5 = Real.pi - Real.pi / 5 by ring,
      Real.sin_add_pi, Real.sin_pi_sub]
  · simp only [Nat.cast_ofNat, conreyPsi5_four, Complex.neg_re, Complex.one_re, mul_neg,
      mul_one, Complex.neg_im, Complex.one_im, neg_zero, mul_zero, add_zero]
    rw [show 2 * Real.pi * 4 / 5 = 2 * Real.pi - 2 * Real.pi / 5 by ring,
      Real.sin_two_pi_sub]

private lemma lseries_term_psi5_re (q n : ℕ) (hn : n ≠ 0) :
    (LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * conreyPsi5 (k : ZMod 5)) 2 n).re =
      (jacobiSym n q : ℝ) * (conreyPsi5 (n : ZMod 5)).re / (n : ℝ) ^ 2 := by
  rw [LSeries.term_of_ne_zero hn, natCast_cpow_two n, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]
  simp [Complex.mul_re]

private lemma lseries_term_psi5_im (q n : ℕ) (hn : n ≠ 0) :
    (LSeries.term (fun k : ℕ ↦ (jacobiSym k q : ℂ) * conreyPsi5 (k : ZMod 5)) 2 n).im =
      (jacobiSym n q : ℝ) * (conreyPsi5 (n : ZMod 5)).im / (n : ℝ) ^ 2 := by
  rw [LSeries.term_of_ne_zero hn, natCast_cpow_two n, div_eq_mul_inv, ← Complex.ofReal_inv,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, div_eq_mul_inv]
  simp [Complex.mul_im]

/-- Exact evaluation of `f_q(1/5)` in terms of the real and imaginary parts of `L(2, χ_q ψ₁)`. -/
theorem conreyFq_one_fifth_eq (q : ℕ) :
    conreyFq q (1 / 5) =
      Real.sin (2 * Real.pi / 5) *
          (LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2).re +
        Real.sin (4 * Real.pi / 5) *
          (LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2).im := by
  have hsumm := lseriesSummable_of_norm_le_one fun n ↦ norm_jacobi_mul_char_le_one q n conreyPsi5
  rw [LSeries, Complex.re_tsum hsumm, Complex.im_tsum hsumm, ← tsum_mul_left, ← tsum_mul_left,
    ← ((summable_re_of_summable hsumm).mul_left _).tsum_add
      ((summable_im_of_summable hsumm).mul_left _),
    conreyFq_apply]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [conreyFqTerm_apply hn, lseries_term_psi5_re q n hn, lseries_term_psi5_im q n hn,
      sin_two_pi_mul_div_five]
    ring

/-- Character-sum evaluation of `f_q(1/5)` via `(2 / φ(5)) * Im(τ(ψ₁⁻¹) L(2, χ_q ψ₁))`. -/
theorem conreyFq_one_fifth_eq_gaussSum (q : ℕ) :
    conreyFq q (1 / 5) =
      (2 / (Nat.totient 5 : ℝ)) *
        (gaussSum conreyPsi5⁻¹ ZMod.stdAddChar *
          LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2).im := by
  rw [conreyFq_one_fifth_eq q, totient_five_real, gaussSum_conreyPsi5_inv, Complex.mul_im]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im]
  ring

private lemma sin_four_pi_div_five_eq :
    Real.sin (4 * Real.pi / 5) = Real.sin (2 * Real.pi / 5) * ((Real.sqrt 5 - 1) / 2) := by
  have hcos : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
    rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
      Real.cos_pi_div_five]
    have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 8 : ℝ) * hsq
  rw [show 4 * Real.pi / 5 = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul, hcos]; ring

private lemma sin_two_pi_div_five_pos : 0 < Real.sin (2 * Real.pi / 5) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

private lemma lseries_psi5_re_gt (q : ℕ) :
    (59 : ℝ) / 80 <
      (LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2).re := by
  let f : ℕ → ℂ := fun n ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)
  have hf : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ norm_jacobi_mul_char_le_one q n conreyPsi5
  rw [LSeries, Complex.re_tsum (lseriesSummable_of_norm_le_one hf),
    ← (summable_re_of_summable (lseriesSummable_of_norm_le_one hf)).sum_add_tsum_nat_add 6]
  have hhead : ∑ n ∈ Finset.range 6, (LSeries.term f 2 n).re = 1 - (jacobiSym 4 q : ℝ) / 16 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LSeries.term_zero,
      Complex.zero_re]
    rw [lseries_term_psi5_re q 1 (by norm_num), lseries_term_psi5_re q 2 (by norm_num),
      lseries_term_psi5_re q 3 (by norm_num), lseries_term_psi5_re q 4 (by norm_num),
      lseries_term_psi5_re q 5 (by norm_num)]
    simp only [Nat.cast_one, conreyPsi5_one, Complex.one_re, jacobiSym.one_left, Int.cast_one,
      Nat.cast_ofNat, conreyPsi5_two, Complex.I_re, conreyPsi5_three, Complex.neg_re,
      conreyPsi5_four, show (5 : ZMod 5) = 0 by decide, conreyPsi5_zero, Complex.zero_re]
    ring
  have hjac4 : (jacobiSym 4 q : ℝ) ≤ 1 := by
    rcases jacobiSym.trichotomy 4 q with h | h | h <;> rw [h] <;> norm_num
  have htail := tail_lseries_re_abs_lt hf 5 (by norm_num)
  rw [hhead]; rw [abs_lt] at htail; linarith

private lemma lseries_psi5_im_abs_lt (q : ℕ) :
    |(LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2).im| <
      101 / 180 := by
  let f : ℕ → ℂ := fun n ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)
  have hf : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ norm_jacobi_mul_char_le_one q n conreyPsi5
  rw [LSeries, Complex.im_tsum (lseriesSummable_of_norm_le_one hf),
    ← (summable_im_of_summable (lseriesSummable_of_norm_le_one hf)).sum_add_tsum_nat_add 6]
  have hhead : ∑ n ∈ Finset.range 6, (LSeries.term f 2 n).im =
      (jacobiSym 2 q : ℝ) / 4 - (jacobiSym 3 q : ℝ) / 9 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LSeries.term_zero,
      Complex.zero_im]
    rw [lseries_term_psi5_im q 1 (by norm_num), lseries_term_psi5_im q 2 (by norm_num),
      lseries_term_psi5_im q 3 (by norm_num), lseries_term_psi5_im q 4 (by norm_num),
      lseries_term_psi5_im q 5 (by norm_num)]
    simp only [Nat.cast_one, conreyPsi5_one, Complex.one_im, Nat.cast_ofNat,
      conreyPsi5_two, Complex.I_im, conreyPsi5_three, Complex.neg_im, conreyPsi5_four,
      show (5 : ZMod 5) = 0 by decide, conreyPsi5_zero, Complex.zero_im]
    ring
  have hjac2 : |(jacobiSym 2 q : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy 2 q with h | h | h <;> simp [h]
  have hjac3 : |(jacobiSym 3 q : ℝ)| ≤ 1 := by
    rcases jacobiSym.trichotomy 3 q with h | h | h <;> simp [h]
  have hhead_le : |∑ n ∈ Finset.range 6, (LSeries.term f 2 n).im| ≤ 1 / 4 + 1 / 9 := by
    rw [hhead]
    calc |(jacobiSym 2 q : ℝ) / 4 - (jacobiSym 3 q : ℝ) / 9|
        ≤ |(jacobiSym 2 q : ℝ) / 4| + |(jacobiSym 3 q : ℝ) / 9| := abs_sub _ _
      _ = |(jacobiSym 2 q : ℝ)| / 4 + |(jacobiSym 3 q : ℝ)| / 9 := by
          rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
            abs_of_pos (by norm_num : (0 : ℝ) < 9)]
      _ ≤ 1 / 4 + 1 / 9 := by linarith
  have htail := tail_lseries_im_abs_lt hf 5 (by norm_num)
  linarith [abs_add_le (∑ n ∈ Finset.range 6, (LSeries.term f 2 n).im)
    (∑' k : ℕ, (LSeries.term f 2 (k + 6)).im)]

/-- Positivity `f_q(1/5) > 0` for every `q : ℕ`. -/
theorem conreyFq_one_fifth_pos (q : ℕ) : 0 < conreyFq q (1 / 5) := by
  let L5 := LSeries (fun n : ℕ ↦ (jacobiSym n q : ℂ) * conreyPsi5 (n : ZMod 5)) 2
  rw [conreyFq_one_fifth_eq q, sin_four_pi_div_five_eq,
    show Real.sin (2 * Real.pi / 5) * L5.re +
        Real.sin (2 * Real.pi / 5) * ((Real.sqrt 5 - 1) / 2) * L5.im =
      Real.sin (2 * Real.pi / 5) * (L5.re + ((Real.sqrt 5 - 1) / 2) * L5.im) by ring]
  refine mul_pos sin_two_pi_div_five_pos ?_
  have hsqrt_lt : Real.sqrt 5 < 5 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hphi_pos : 0 < (Real.sqrt 5 - 1) / 2 := by linarith
  have hprod : |((Real.sqrt 5 - 1) / 2) * L5.im| < (3 / 4) * (101 / 180) := by
    rw [abs_mul, abs_of_pos hphi_pos]
    exact mul_lt_mul'' (by linarith) (lseries_psi5_im_abs_lt q) hphi_pos.le (abs_nonneg _)
  have hre : (59 : ℝ) / 80 < L5.re := lseries_psi5_re_gt q
  rw [abs_lt] at hprod; linarith

/-- Erratum in the `f_q(1/5)` formulas of Section 6: at `q = 1`, replacing `τ(ψ₁⁻¹) L(2, χ₁ ψ₁)`
by `τ(ψ₁) L(2, χ₁ ψ₁)` flips the sign of the `sin(4π/5) β` term (where `β > 0`), and the
subsequent numerical expression omits the `2 / φ(5) = 1 / 2` prefactor. -/
theorem erratum_one_fifth_l408_l409 :
    let L5 := LSeries (fun n : ℕ ↦ (jacobiSym n 1 : ℂ) * conreyPsi5 (n : ZMod 5)) 2
    (2 / (Nat.totient 5 : ℝ)) * (gaussSum conreyPsi5 ZMod.stdAddChar * L5).im ≠
        conreyFq 1 (1 / 5) ∧
      2 * Real.sin (2 * Real.pi / 5) * L5.re - 2 * Real.sin (4 * Real.pi / 5) * L5.im ≠
        conreyFq 1 (1 / 5) := by
  intro L5
  let f : ℕ → ℂ := fun n ↦ (jacobiSym n 1 : ℂ) * conreyPsi5 (n : ZMod 5)
  have hf : ∀ n : ℕ, ‖f n‖ ≤ 1 := fun n ↦ norm_jacobi_mul_char_le_one 1 n conreyPsi5
  have hsumm_im := summable_im_of_summable (lseriesSummable_of_norm_le_one hf)
  have hbeta_bounds : (29 : ℝ) / 1764 < L5.im ∧ L5.im < 7 / 18 := by
    change (29 : ℝ) / 1764 < (LSeries f 2).im ∧ (LSeries f 2).im < 7 / 18
    rw [LSeries, Complex.im_tsum (lseriesSummable_of_norm_le_one hf)]
    constructor
    · rw [← hsumm_im.sum_add_tsum_nat_add 8]
      have hhead8 : ∑ n ∈ Finset.range 8, (LSeries.term f 2 n).im = 281 / 1764 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LSeries.term_zero,
          Complex.zero_im]
        rw [lseries_term_psi5_im 1 1 (by norm_num), lseries_term_psi5_im 1 2 (by norm_num),
          lseries_term_psi5_im 1 3 (by norm_num), lseries_term_psi5_im 1 4 (by norm_num),
          lseries_term_psi5_im 1 5 (by norm_num), lseries_term_psi5_im 1 6 (by norm_num),
          lseries_term_psi5_im 1 7 (by norm_num)]
        simp only [jacobiSym.one_right, Int.cast_one, one_mul, Nat.cast_one, conreyPsi5_one,
          Complex.one_im, Nat.cast_ofNat, conreyPsi5_two, Complex.I_im, conreyPsi5_three,
          Complex.neg_im, conreyPsi5_four, show (5 : ZMod 5) = 0 by decide, conreyPsi5_zero,
          Complex.zero_im, show (6 : ZMod 5) = 1 by decide, show (7 : ZMod 5) = 2 by decide]
        norm_num
      have htail7 := tail_lseries_im_abs_lt hf 7 (by norm_num)
      rw [hhead8]; rw [abs_lt] at htail7; linarith
    · rw [← hsumm_im.sum_add_tsum_nat_add 5]
      have hhead5 : ∑ n ∈ Finset.range 5, (LSeries.term f 2 n).im = 5 / 36 := by
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, LSeries.term_zero,
          Complex.zero_im]
        rw [lseries_term_psi5_im 1 1 (by norm_num), lseries_term_psi5_im 1 2 (by norm_num),
          lseries_term_psi5_im 1 3 (by norm_num), lseries_term_psi5_im 1 4 (by norm_num)]
        simp only [jacobiSym.one_right, Int.cast_one, one_mul, Nat.cast_one, conreyPsi5_one,
          Complex.one_im, Nat.cast_ofNat, conreyPsi5_two, Complex.I_im, conreyPsi5_three,
          Complex.neg_im, conreyPsi5_four]
        norm_num
      have htail4 := tail_lseries_im_abs_lt hf 4 (by norm_num)
      rw [hhead5]; rw [abs_lt] at htail4; linarith
  have hsin4_pos : 0 < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hL408 :
      (2 / (Nat.totient 5 : ℝ)) * (gaussSum conreyPsi5 ZMod.stdAddChar * L5).im =
        Real.sin (2 * Real.pi / 5) * L5.re - Real.sin (4 * Real.pi / 5) * L5.im := by
    rw [totient_five_real, gaussSum_conreyPsi5, Complex.mul_im]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.I_re, Complex.I_im,
      Complex.sub_im, Complex.mul_im]
    ring
  constructor
  · intro heq
    rw [hL408, conreyFq_one_fifth_eq 1] at heq
    have hpos : 0 < Real.sin (4 * Real.pi / 5) * L5.im :=
      mul_pos hsin4_pos (by linarith [hbeta_bounds.1])
    linarith
  · intro heq
    rw [conreyFq_one_fifth_eq 1, sin_four_pi_div_five_eq] at heq
    have hdiff : Real.sin (2 * Real.pi / 5) *
        (L5.re - 3 * ((Real.sqrt 5 - 1) / 2) * L5.im) = 0 := by linear_combination heq
    have hsqrt_lt : Real.sqrt 5 < 9 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hsqrt_gt : 1 < Real.sqrt 5 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hre_gt : (59 : ℝ) / 80 < L5.re := lseries_psi5_re_gt 1
    have hterm_lt : 3 * ((Real.sqrt 5 - 1) / 2) * L5.im < 35 / 48 := by
      calc 3 * ((Real.sqrt 5 - 1) / 2) * L5.im
          < 3 * (5 / 8) * (7 / 18) :=
            mul_lt_mul'' (by linarith) hbeta_bounds.2 (by positivity) (by linarith [hbeta_bounds.1])
        _ = 35 / 48 := by norm_num
    linarith [mul_pos sin_two_pi_div_five_pos
      (by linarith : 0 < L5.re - 3 * ((Real.sqrt 5 - 1) / 2) * L5.im)]

/-! ### 4. Bernoulli evaluation at `-1`, functional equation, and Theorem 5 -/

/-- Evaluation of `L(-1, θ)` for an even Dirichlet character `θ` modulo `m` via the second
Bernoulli polynomial `B₂(b / m)`. -/
theorem LFunction_neg_one_of_even {m : ℕ} [NeZero m] {θ : DirichletCharacter ℂ m}
    (hθ : θ.Even) :
    DirichletCharacter.LFunction θ (-1) =
      -((m : ℂ) / 2) *
        ∑ b ∈ Finset.Icc 1 m,
          θ (b : ZMod m) * ((bernoulliFun 2 ((b : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  change ZMod.LFunction (θ : ZMod m → ℂ) (-1) = _
  rw [ZMod.LFunction_def_even hθ.to_fun (-1), neg_neg, Complex.cpow_one]
  have hterm (j : ZMod m) :
      HurwitzZeta.hurwitzZetaEven (ZMod.toAddCircle j) (-1) =
        -(1 / 2 : ℂ) * ((bernoulliFun 2 ((j.val : ℝ) / (m : ℝ)) : ℝ) : ℂ) := by
    have hx : (j.val : ℝ) / (m : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast (ZMod.val_lt j).le)⟩
    rw [ZMod.toAddCircle_apply, show (-1 : ℂ) = 1 - 2 * ((1 : ℕ) : ℂ) by norm_num,
      HurwitzZeta.hurwitzZetaEven_one_sub_two_mul_nat one_ne_zero hx]
    congr 1
    · norm_num
    · rw [bernoulliFun_two]
      simp only [Nat.mul_one, Polynomial.bernoulli_def, Finset.sum_range_succ,
        Finset.sum_range_zero, zero_add]
      norm_num [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
      ring
  simp_rw [hterm, mul_left_comm (θ _) (-(1 / 2 : ℂ)), ← Finset.mul_sum]
  rw [← mul_assoc]; congr 1
  · ring
  · symm
    refine Finset.sum_nbij (fun b : ℕ ↦ (b : ZMod m))
      (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
      (fun x _ ↦ ?_) (fun b hb ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_Icc] at hb₁ hb₂
      have hdvd : (m : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) := Int.modEq_iff_dvd.mp
        (Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff b₁ b₂ m).mp heq))
      have h0 := Int.eq_zero_of_abs_lt_dvd hdvd
        (abs_lt.mpr ⟨by omega, by omega⟩ : |(b₂ : ℤ) - (b₁ : ℤ)| < (m : ℤ))
      omega
    · rcases eq_or_ne x.val 0 with hx0 | hx0
      · exact ⟨m, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (NeZero.ne m), le_rfl⟩,
          by dsimp only; rw [ZMod.natCast_self, ← ZMod.natCast_zmod_val x, hx0, Nat.cast_zero]⟩
      · exact ⟨x.val, Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hx0, (ZMod.val_lt x).le⟩,
          ZMod.natCast_zmod_val x⟩
    · simp only [Finset.mem_Icc] at hb
      rcases lt_or_eq_of_le hb.2 with hlt | rfl
      · rw [ZMod.val_natCast_of_lt hlt]
      · rw [ZMod.natCast_self, ZMod.val_zero, Nat.cast_zero, zero_div, div_self hm0,
          bernoulliFun_endpoints_eq_of_ne_one (by decide : 2 ≠ 1)]

/-- Functional equation at `s = 2` for an even primitive Dirichlet character `θ` modulo `m`. -/
theorem LFunction_inv_two_of_isPrimitive_of_even {m : ℕ} [NeZero m]
    {θ : DirichletCharacter ℂ m} (hprim : θ.IsPrimitive) (heven : θ.Even) :
    DirichletCharacter.LFunction θ⁻¹ 2 =
      -(2 * (Real.pi : ℂ) ^ 2 / ((m : ℂ) * gaussSum θ ZMod.stdAddChar)) *
        DirichletCharacter.LFunction θ (-1) := by
  classical
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi0 : -(2 * (Real.pi : ℂ)) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero two_ne_zero hpi0)
  have hgs0 : gaussSum θ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive hprim (ZMod.isPrimitive_stdAddChar m)
  have hGamma_neg1 : Complex.Gammaℝ (-1) = -(2 * (Real.pi : ℂ)) := by
    have h := Complex.Gammaℝ_add_two (s := -1) (by norm_num)
    rw [show (-1 : ℂ) + 2 = 1 by norm_num, Complex.Gammaℝ_one] at h
    have h2 := congrArg (fun z : ℂ ↦ -(2 * (Real.pi : ℂ)) * z) h
    field_simp [hpi0] at h2; exact h2.symm
  have hGamma_2 : Complex.Gammaℝ 2 = (Real.pi : ℂ)⁻¹ := by
    rw [Complex.Gammaℝ_def, show (2 : ℂ) / 2 = 1 by norm_num, Complex.Gamma_one, mul_one,
      show -(2 : ℂ) / 2 = -1 by norm_num, Complex.cpow_neg_one]
  have hcomp_neg1 : DirichletCharacter.completedLFunction θ (-1) =
      -(2 * (Real.pi : ℂ)) * DirichletCharacter.LFunction θ (-1) := by
    rw [θ.LFunction_eq_completed_div_gammaFactor (-1) (.inl (by norm_num)),
      heven.gammaFactor_def, hGamma_neg1, mul_comm, div_mul_cancel₀ _ h2pi0]
  have hcomp_2 : DirichletCharacter.completedLFunction θ⁻¹ 2 =
      DirichletCharacter.LFunction θ⁻¹ 2 * (Real.pi : ℂ)⁻¹ := by
    rw [θ⁻¹.LFunction_eq_completed_div_gammaFactor 2 (.inl (by norm_num)),
      ((DirichletCharacter.even_inv_iff θ).mpr heven).gammaFactor_def, hGamma_2,
      div_mul_cancel₀ _ (inv_ne_zero hpi0)]
  have hroot : θ.rootNumber = gaussSum θ ZMod.stdAddChar / (m : ℂ) ^ (1 / 2 : ℂ) := by
    rw [DirichletCharacter.rootNumber, ite_eq_left_iff.mpr fun h ↦ False.elim (h heven),
      pow_zero, div_one]
  have hfe := hprim.completedLFunction_one_sub 2
  rw [show (1 : ℂ) - 2 = -1 by norm_num, hcomp_neg1, hcomp_2, hroot] at hfe
  have hmpow :
      (m : ℂ) ^ ((2 : ℂ) - 1 / 2) * (gaussSum θ ZMod.stdAddChar / (m : ℂ) ^ (1 / 2 : ℂ)) =
        (m : ℂ) * gaussSum θ ZMod.stdAddChar := by
    rw [mul_div_left_comm, ← Complex.cpow_sub _ _ hm0,
      show (2 : ℂ) - 1 / 2 - 1 / 2 = 1 by norm_num, Complex.cpow_one, mul_comm]
  rw [hmpow] at hfe
  calc DirichletCharacter.LFunction θ⁻¹ 2
      = (Real.pi : ℂ) * ((m : ℂ) * gaussSum θ ZMod.stdAddChar)⁻¹ *
          ((m : ℂ) * gaussSum θ ZMod.stdAddChar *
            (DirichletCharacter.LFunction θ⁻¹ 2 * (Real.pi : ℂ)⁻¹)) := by
          field_simp [hpi0, hm0, hgs0]
    _ = (Real.pi : ℂ) * ((m : ℂ) * gaussSum θ ZMod.stdAddChar)⁻¹ *
          (-(2 * (Real.pi : ℂ)) * DirichletCharacter.LFunction θ (-1)) := by rw [← hfe]
    _ = -(2 * (Real.pi : ℂ) ^ 2 / ((m : ℂ) * gaussSum θ ZMod.stdAddChar)) *
          DirichletCharacter.LFunction θ (-1) := by field_simp [hm0, hgs0]

private def resFilter (p q : ℕ) (c : ℤ) : Finset ℕ :=
  (Finset.Icc 1 (p * q)).filter (fun b : ℕ ↦ (b : ℤ) ≡ c [ZMOD p])

private def resSum (p q : ℕ) (c : ℤ) (k : ℕ) : ℤ :=
  ∑ b ∈ resFilter p q c, (b : ℤ) ^ k * jacobiSym b q

private lemma conreyTestA_eq_resSum (a p q : ℕ) :
    conreyTestA a p q =
      -(jacobiSym p q) *
        (resSum p q ((a : ℤ) * q) 2 - resSum p q (-((a : ℤ) * q)) 2) := by
  rw [conreyTestA_def]; rfl

private lemma not_modEq_neg_of_modEq {p c b : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hc : c.Coprime p) (h1 : (b : ℤ) ≡ (c : ℤ) [ZMOD p]) :
    ¬ ((b : ℤ) ≡ -(c : ℤ) [ZMOD p]) := by
  intro h2
  have hsum0 : ((b : ℤ) + (b : ℤ)) ≡ (c : ℤ) + -(c : ℤ) [ZMOD p] := h1.add h2
  rw [add_neg_cancel, ← two_mul] at hsum0
  rcases hp.dvd_mul.mp (by exact_mod_cast Int.modEq_zero_iff_dvd.mp hsum0 : p ∣ 2 * b) with
    hp2' | hpb
  · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2')
  · have hpc : p ∣ c := Int.ofNat_dvd.mp
      (by simpa using dvd_add (Int.modEq_iff_dvd.mp h1) (Int.ofNat_dvd.mpr hpb))
    exact hp.not_dvd_one (hc.symm.dvd_of_dvd_mul_left (dvd_mul_of_dvd_left hpc 1))

private lemma sum_odd_char_mul_inv_eq {p : ℕ} [NeZero p] (hp : p.Prime) (hp2 : p ≠ 2)
    {c : ℕ} (hc : c.Coprime p) (b : ℕ) :
    (∑ ψ ∈ @Finset.filter _ (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop)
        (fun _ ↦ Classical.propDecidable _) Finset.univ,
        ψ (b : ZMod p) * ψ⁻¹ (c : ZMod p)) =
      if (b : ℤ) ≡ (c : ℤ) [ZMOD p] then ((p.totient : ℂ) / 2)
      else if (b : ℤ) ≡ -(c : ℤ) [ZMOD p] then -((p.totient : ℂ) / 2)
      else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime c p).mpr hc
  have hind (ψ : DirichletCharacter ℂ p) :
      (if ψ.Odd then ψ (b : ZMod p) * ψ⁻¹ (c : ZMod p) else 0) =
        (1 / 2 : ℂ) * (ψ (u : ZMod p)⁻¹ * ψ (b : ZMod p) -
          ψ (u : ZMod p)⁻¹ * ψ (-(b : ZMod p))) := by
    rw [show -(b : ZMod p) = -1 * (b : ZMod p) by ring, map_mul, ← hu, char_inv_apply_unit]
    rcases ψ.even_or_odd with hev | hodd
    · rw [ite_eq_right_iff.mpr fun ho ↦ absurd ho hev.not_odd, show ψ (-1) = 1 from hev]; ring
    · rw [ite_eq_left_iff.mpr fun hno ↦ absurd hodd hno, show ψ (-1) = -1 from hodd]; ring
  rw [Finset.sum_filter]
  simp_rw [hind, ← Finset.mul_sum, Finset.sum_sub_distrib,
    DirichletCharacter.sum_char_inv_mul_char_eq ℂ u.isUnit, hu]
  have hmod1 : (c : ZMod p) = (b : ZMod p) ↔ (b : ℤ) ≡ (c : ℤ) [ZMOD p] := by
    rw [eq_comm, ← Int.cast_natCast b, ← Int.cast_natCast c, ZMod.intCast_eq_intCast_iff]
  have hmod2 : (c : ZMod p) = -(b : ZMod p) ↔ (b : ℤ) ≡ -(c : ℤ) [ZMOD p] := by
    rw [← neg_eq_iff_eq_neg, eq_comm, ← Int.cast_natCast b, ← Int.cast_natCast c,
      ← Int.cast_neg, ZMod.intCast_eq_intCast_iff]
  by_cases h1 : (b : ℤ) ≡ (c : ℤ) [ZMOD p]
  · have h2 := not_modEq_neg_of_modEq hp hp2 hc h1
    rw [ite_eq_left_iff.mpr fun hn ↦ absurd h1 hn,
      ite_eq_left_iff.mpr fun hn ↦ absurd (hmod1.mpr h1) hn,
      ite_eq_right_iff.mpr fun hy ↦ absurd (hmod2.mp hy) h2]; ring
  · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h1,
      ite_eq_right_iff.mpr fun hy ↦ absurd (hmod1.mp hy) h1]
    by_cases h2 : (b : ℤ) ≡ -(c : ℤ) [ZMOD p]
    · rw [ite_eq_left_iff.mpr fun hn ↦ absurd h2 hn,
        ite_eq_left_iff.mpr fun hn ↦ absurd (hmod2.mpr h2) hn]; ring
    · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy h2,
        ite_eq_right_iff.mpr fun hy ↦ absurd (hmod2.mp hy) h2]; ring

private lemma sum_conreyChar_resFilter_eq_zero {p q : ℕ} [NeZero q] (hp : p.Prime) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hpq : p ≠ q) (c : ℤ) :
    (∑ b ∈ resFilter p q c, jacobiSym b q) = 0 := by
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hsum_all : ∑ x : ZMod q, (conreyChar q x).re = 0 := by
    simpa using congrArg Complex.re (MulChar.sum_eq_zero_of_ne_one (conreyChar_ne_one hq4))
  suffices hR : (∑ b ∈ resFilter p q c, (jacobiSym b q : ℝ)) = 0 by exact_mod_cast hR
  rw [← hsum_all]
  refine Finset.sum_nbij (fun b : ℕ ↦ (b : ZMod q))
    (fun _ _ ↦ Finset.mem_univ _) (fun b₁ hb₁ b₂ hb₂ heq ↦ ?_)
    (fun x _ ↦ ?_) (fun b _ ↦ by rw [conreyChar_apply_nat, Complex.intCast_re])
  · simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
    have hdvd_q : (q : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) := Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr ((ZMod.natCast_eq_natCast_iff b₁ b₂ q).mp heq))
    have hdvd_pq : ((p * q : ℕ) : ℤ) ∣ (b₂ : ℤ) - (b₁ : ℤ) := by
      rw [Nat.cast_mul]
      exact (Nat.isCoprime_iff_coprime.mpr hcop).mul_dvd
        (Int.modEq_iff_dvd.mp (hb₁.2.trans hb₂.2.symm)) hdvd_q
    have hzero := Int.eq_zero_of_abs_lt_dvd hdvd_pq
      (abs_lt.mpr ⟨by omega, by omega⟩ : |(b₂ : ℤ) - (b₁ : ℤ)| < ((p * q : ℕ) : ℤ))
    omega
  · let c₀ : ℕ := Int.toNat (c % (p : ℤ))
    have hc₀_mod : (c₀ : ℤ) ≡ c [ZMOD p] := by
      rw [Int.toNat_of_nonneg (Int.emod_nonneg c (Nat.cast_pos.mpr hp.pos).ne')]
      exact Int.mod_modEq c p
    let w := Nat.chineseRemainder hcop c₀ x.val
    rcases eq_or_ne w.val 0 with hw0 | hw0
    · refine ⟨p * q, ?_, ?_⟩
      · simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hp.ne_zero hq.ne_zero), le_rfl⟩, ?_⟩
        have hpc₀ : p ∣ c₀ :=
          Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, hw0] using w.property.1.symm)
        exact (Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast dvd_mul_right p q)).trans
          ((Int.modEq_zero_iff_dvd.mpr (by exact_mod_cast hpc₀)).symm.trans hc₀_mod)
      · have hqx : q ∣ x.val :=
          Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq, hw0] using w.property.2.symm)
        dsimp only
        rw [Nat.cast_mul, ZMod.natCast_self, mul_zero, ← ZMod.natCast_zmod_val x,
          Nat.eq_zero_of_dvd_of_lt hqx (ZMod.val_lt x), Nat.cast_zero]
    · refine ⟨w.val, ?_, ?_⟩
      · simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.one_le_iff_ne_zero.mpr hw0,
          (Nat.chineseRemainder_lt_mul hcop c₀ x.val hp.ne_zero hq.ne_zero).le⟩,
          (Int.natCast_modEq_iff.mpr w.property.1).trans hc₀_mod⟩
      · exact ((ZMod.natCast_eq_natCast_iff w.val x.val q).mpr w.property.2).trans
          (ZMod.natCast_zmod_val x)

private lemma sum_lin_resFilter_sub_eq_zero {p q a : ℕ} [NeZero q] (hp : p.Prime) (hq : q.Prime)
    (hq4 : q % 4 = 3) (hpq : p ≠ q) (ha1 : 1 ≤ a) (ha2 : 2 * a < p) :
    (∑ b ∈ resFilter p q ((a : ℤ) * q), (b : ℤ) * jacobiSym b q) -
      (∑ b ∈ resFilter p q (-((a : ℤ) * q)), (b : ℤ) * jacobiSym b q) = 0 := by
  have haq_ndvd : ¬ p ∣ a * q := fun hdvd ↦ by
    rcases hp.dvd_mul.mp hdvd with hpa | hpq'
    · exact absurd (Nat.le_of_dvd ha1 hpa) (by omega)
    · exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hpq')
  have hne_pq {b : ℕ}
      (hb : (b : ℤ) ≡ (a : ℤ) * q [ZMOD p] ∨ (b : ℤ) ≡ -((a : ℤ) * q) [ZMOD p]) :
      b ≠ p * q := by
    rintro rfl
    have hd2 : (p : ℤ) ∣ ((p * q : ℕ) : ℤ) := by rw [Nat.cast_mul]; exact dvd_mul_right _ _
    rcases hb with h | h
    · exact haq_ndvd (by exact_mod_cast (by simpa using dvd_add (Int.modEq_iff_dvd.mp h) hd2 :
        (p : ℤ) ∣ (a : ℤ) * q))
    · have hd3 : (p : ℤ) ∣ -((a : ℤ) * q) := by simpa using dvd_add (Int.modEq_iff_dvd.mp h) hd2
      exact haq_ndvd (Int.ofNat_dvd.mp (by push_cast; exact dvd_neg.mp hd3))
  have hpq_mod {x y : ℤ} (hxy : x ≡ -y [ZMOD p]) : (p : ℤ) * q - x ≡ y [ZMOD p] := by
    obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp hxy
    exact Int.modEq_iff_dvd.mpr ⟨-k - q, by linear_combination -hk⟩
  have hbij :
      (∑ b ∈ resFilter p q (-((a : ℤ) * q)), (b : ℤ) * jacobiSym b q) =
        ∑ b ∈ resFilter p q ((a : ℤ) * q),
          (((p * q - b : ℕ) : ℤ) * jacobiSym (p * q - b) q) := by
    refine Finset.sum_nbij (fun b : ℕ ↦ p * q - b) (fun b hb ↦ ?_)
      (fun b₁ hb₁ b₂ hb₂ h ↦ ?_) (fun b hb ↦ ?_) (fun b hb ↦ ?_)
    · simp only [resFilter, Finset.mem_filter, Finset.mem_Icc] at hb ⊢
      have := hne_pq (Or.inr hb.2)
      exact ⟨⟨by omega, by omega⟩, by rw [Nat.cast_sub hb.1.2, Nat.cast_mul]; exact hpq_mod hb.2⟩
    · simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
      dsimp only at h; omega
    · simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hb
      have := hne_pq (Or.inl hb.2)
      refine ⟨p * q - b, ?_, by dsimp only; omega⟩
      simp only [resFilter, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, by omega⟩,
        by rw [Nat.cast_sub hb.1.2, Nat.cast_mul]; exact hpq_mod (by simpa using hb.2)⟩
    · simp only [resFilter, Finset.mem_filter, Finset.mem_Icc] at hb
      have hsub : p * q - (p * q - b) = b := Nat.sub_sub_self hb.1.2
      have hsubZ : (p : ℤ) * q - ((p * q - b : ℕ) : ℤ) = b := by
        rw [Nat.cast_sub hb.1.2, Nat.cast_mul]; ring
      simp only [hsub, hsubZ]
  rw [hbij]
  have hterm :
      ∑ b ∈ resFilter p q ((a : ℤ) * q),
          (((p * q - b : ℕ) : ℤ) * jacobiSym (p * q - b) q) =
        ∑ b ∈ resFilter p q ((a : ℤ) * q),
          ((b : ℤ) * jacobiSym b q - (p * q : ℤ) * jacobiSym b q) := by
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    simp only [resFilter, Finset.mem_filter, Finset.mem_Icc] at hb
    have hjac : jacobiSym (p * q - b) q = -jacobiSym b q := by
      have hmod : ((p : ℤ) * q - (b : ℤ)) % (q : ℤ) = (-(b : ℤ)) % (q : ℤ) := by
        rw [sub_eq_add_neg, add_comm, Int.add_mul_emod_self_right]
      rw [jacobiSym.mod_left' hmod, jacobiSym.neg (b : ℤ) (hq.odd_of_ne_two (by omega)),
        ZMod.χ₄_nat_three_mod_four hq4]; ring
    rw [hjac, Nat.cast_sub hb.1.2, Nat.cast_mul]; ring
  rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_conreyChar_resFilter_eq_zero hp hq hq4 hpq ((a : ℤ) * q), mul_zero, sub_zero, sub_self]

private lemma theorem_five_odd_term {p q a : ℕ} [NeZero p] [NeZero q] (hp : p.Prime)
    (hq : q.Prime) (hq4 : q % 4 = 3) (hcop : p.Coprime q) (ψ : DirichletCharacter ℂ p)
    (hψ : ψ.Odd) :
    (gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
        DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2).im =
      -((Real.pi ^ 2 * (jacobiSym p q : ℝ) / Real.sqrt q) *
        (∑ b ∈ Finset.Icc 1 (p * q),
          (jacobiSym b q : ℂ) * ψ (b : ZMod p) * ψ⁻¹ ((a * q : ℕ) : ZMod p) *
            ((bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)) : ℝ) : ℂ)).re) := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hqC : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hsqrtC : ((Real.sqrt q : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq.pos)).ne'
  have hψ_ne1 : ψ ≠ 1 := fun h1 ↦ by
    have hn : ψ (-1) = -1 := hψ
    rw [h1, MulChar.one_apply isUnit_neg_one] at hn; norm_num at hn
  let θ := DirichletCharacter.chineseRemainderProd hcop ψ (conreyChar q)
  have hθ_prim : θ.IsPrimitive :=
    (DirichletCharacter.isPrimitive_chineseRemainderProd_iff hcop ψ (conreyChar q)).mpr
      ⟨isPrimitive_of_prime_ne_one hp hψ_ne1, conreyChar_isPrimitive hq.squarefree hq4⟩
  have hθ_even : θ.Even := by
    rw [DirichletCharacter.Even, DirichletCharacter.chineseRemainderProd_apply_neg_one,
      show ψ (-1) = -1 from hψ, show conreyChar q (-1) = -1 from conreyChar_odd hq4]
    norm_num
  have hθ_inv : θ⁻¹ = conreyProdChar p q ψ⁻¹ := by
    rw [DirichletCharacter.chineseRemainderProd_inv,
      conreyProdChar_eq_chineseRemainderProd hcop ψ⁻¹]
    congr 1; exact (conreyChar_isQuadratic q).inv
  have hgs_ψ : gaussSum ψ ZMod.stdAddChar ≠ 0 :=
    DirichletCharacter.gaussSum_ne_zero_of_isPrimitive
      (isPrimitive_of_prime_ne_one hp hψ_ne1) (ZMod.isPrimitive_stdAddChar p)
  have hgs_θ :
      gaussSum θ ZMod.stdAddChar =
        ψ (q : ZMod p) * (jacobiSym p q : ℂ) * gaussSum ψ ZMod.stdAddChar *
          (Complex.I * ((Real.sqrt q : ℝ) : ℂ)) := by
    rw [gaussSum_chineseRemainderProd, conreyChar_apply_nat,
      gaussSum_conreyChar hq.squarefree hq4,
      show (q : ℂ) ^ (1 / 2 : ℂ) = ((Real.sqrt q : ℝ) : ℂ) by
        rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg q) (1 / 2)]; norm_num]
  have hL2 := LFunction_inv_two_of_isPrimitive_of_even hθ_prim hθ_even
  rw [hθ_inv, LFunction_neg_one_of_even hθ_even, hgs_θ] at hL2
  have hψq_ne : ψ (q : ZMod p) ≠ 0 := by
    intro h0
    obtain ⟨uq, huq⟩ := (ZMod.isUnit_iff_coprime q p).mpr hcop.symm
    have h1 : ψ ((1 : (ZMod p)ˣ) : ZMod p) = 0 := by
      rw [← mul_inv_cancel uq, Units.val_mul, map_mul, huq, h0, zero_mul]
    exact one_ne_zero ((map_one ψ).symm.trans h1)
  have hjac_pq_sq : (jacobiSym p q : ℂ) * (jacobiSym p q : ℂ) = 1 := by
    rcases jacobiSym.trichotomy p q with h0 | h1 | hm1
    · exact False.elim
        ((jacobiSym.eq_zero_iff_not_coprime.mp h0) (by simpa [Int.gcd] using hcop))
    · rw [h1]; norm_num
    · rw [hm1]; norm_num
  have hjac_inv : (jacobiSym p q : ℂ)⁻¹ = (jacobiSym p q : ℂ) :=
    inv_eq_of_mul_eq_one_right hjac_pq_sq
  have hcancel (S : ℂ) :
      gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
          (-(2 * (Real.pi : ℂ) ^ 2 /
              (((p * q : ℕ) : ℂ) *
                (ψ (q : ZMod p) * (jacobiSym p q : ℂ) * gaussSum ψ ZMod.stdAddChar *
                  (Complex.I * ((Real.sqrt q : ℝ) : ℂ))))) *
            (-(((p * q : ℕ) : ℂ) / 2) * S)) =
        -Complex.I *
          (((Real.pi ^ 2 * (jacobiSym p q : ℝ) / Real.sqrt q : ℝ) : ℂ) *
            (ψ⁻¹ (a : ZMod p) * (ψ (q : ZMod p))⁻¹ * S)) := by
    simp only [div_eq_mul_inv, mul_inv, hjac_inv, inv_I]
    push_cast; field_simp [hpC, hqC, hψq_ne, hgs_ψ, hsqrtC]
  have hprod_eq :
      gaussSum ψ ZMod.stdAddChar * ψ⁻¹ (a : ZMod p) *
          DirichletCharacter.LFunction (conreyProdChar p q ψ⁻¹) 2 =
        -Complex.I *
          (((Real.pi ^ 2 * (jacobiSym p q : ℝ) / Real.sqrt q : ℝ) : ℂ) *
            ∑ b ∈ Finset.Icc 1 (p * q),
              (jacobiSym b q : ℂ) * ψ (b : ZMod p) * ψ⁻¹ ((a * q : ℕ) : ZMod p) *
                ((bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    rw [hL2, hcancel]; congr 2; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [DirichletCharacter.chineseRemainderProd_natCast, conreyChar_apply_nat,
      ← MulChar.inv_apply_eq_inv',
      show ψ⁻¹ (a : ZMod p) * ψ⁻¹ (q : ZMod p) = ψ⁻¹ ((a * q : ℕ) : ZMod p) by
        rw [← map_mul, Nat.cast_mul]]
    ring
  rw [hprod_eq, neg_mul, Complex.neg_im, Complex.mul_im, Complex.I_re, zero_mul, Complex.I_im,
    one_mul, zero_add, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Theorem 5** (`arXiv:2404.19647`): for distinct primes `p, q ≡ 3 [MOD 4]` and `1 ≤ a < p / 2`,
`f_q(a / p) = π² test_a(p, q) / (2 p² q^(5/2))`. -/
theorem conrey_theorem_five {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hpq : p ≠ q) (ha1 : 1 ≤ a) (ha2 : 2 * a < p) :
    conreyFq q ((a : ℝ) / (p : ℝ)) =
      Real.pi ^ 2 * (conreyTestA a p q : ℝ) /
        (2 * (p : ℝ) ^ 2 * (q : ℝ) ^ ((5 : ℝ) / 2)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have haq_cop : (a * q).Coprime p :=
    (Nat.coprime_of_lt_prime (by omega : a ≠ 0) (by omega : a < p) hp).symm.mul_left hcop.symm
  have hphi_ne : (p.totient : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hp.pos).ne'
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hsqrt_q_ne : Real.sqrt q ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hq.pos)).ne'
  rw [conreyFq_div_prime_eq_sum_odd hp a,
    Finset.sum_congr rfl fun ψ hψ ↦
      theorem_five_odd_term hp hq hq4 hcop ψ (Finset.mem_filter.mp hψ).2,
    Finset.sum_neg_distrib, ← Finset.mul_sum, ← Complex.re_sum]
  have hswap_b :
      (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop),
          ∑ b ∈ Finset.Icc 1 (p * q),
            (jacobiSym b q : ℂ) * ψ (b : ZMod p) * ψ⁻¹ ((a * q : ℕ) : ZMod p) *
              ((bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)) : ℝ) : ℂ)) =
        (((p.totient : ℝ) / 2 *
          ((∑ b ∈ resFilter p q ((a : ℤ) * q),
            (jacobiSym b q : ℝ) * bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ))) -
          (∑ b ∈ resFilter p q (-((a : ℤ) * q)),
            (jacobiSym b q : ℝ) * bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)))) : ℝ) : ℂ) := by
    rw [Finset.sum_comm]
    have hinner (b : ℕ) :
        (∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop),
            (jacobiSym b q : ℂ) * ψ (b : ZMod p) * ψ⁻¹ ((a * q : ℕ) : ZMod p) *
              ((bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)) : ℝ) : ℂ)) =
          ((jacobiSym b q : ℂ) *
              ((bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ)) : ℝ) : ℂ)) *
            ∑ ψ ∈ Finset.univ.filter (DirichletCharacter.Odd : DirichletCharacter ℂ p → Prop),
              ψ (b : ZMod p) * ψ⁻¹ ((a * q : ℕ) : ZMod p) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ψ _ ↦ by ring
    simp_rw [hinner, sum_odd_char_mul_inv_eq hp hp2 haq_cop, Nat.cast_mul]
    dsimp only [resFilter]; push_cast
    rw [Finset.sum_filter, Finset.sum_filter, mul_sub, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h1 : (b : ℤ) ≡ (a : ℤ) * (q : ℤ) [ZMOD p]
    · have h2 : ¬ ((b : ℤ) ≡ -((a : ℤ) * (q : ℤ)) [ZMOD p]) := by
        simpa [Nat.cast_mul] using
          not_modEq_neg_of_modEq hp hp2 haq_cop (by simpa [Nat.cast_mul] using h1)
      simp only [h1, h2, ↓reduceIte]; ring
    · by_cases h2 : (b : ℤ) ≡ -((a : ℤ) * (q : ℤ)) [ZMOD p] <;>
        (simp only [h1, h2, ↓reduceIte]; ring)
  rw [hswap_b, Complex.ofReal_re]
  have hber_expand (c : ℤ) :
      (∑ b ∈ resFilter p q c,
          (jacobiSym b q : ℝ) * bernoulliFun 2 ((b : ℝ) / ((p * q : ℕ) : ℝ))) =
        (1 / ((p : ℝ) ^ 2 * (q : ℝ) ^ 2)) * (resSum p q c 2 : ℝ) -
          (1 / ((p : ℝ) * (q : ℝ))) * (resSum p q c 1 : ℝ) +
          (1 / 6) * (resSum p q c 0 : ℝ) := by
    simp only [resSum, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      pow_zero, one_mul, pow_one, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [bernoulliFun_two]; push_cast; field_simp [hp_ne, hq_ne]
  have hres0 (c : ℤ) : resSum p q c 0 = 0 := by
    simpa [resSum] using sum_conreyChar_resFilter_eq_zero hp hq hq4 hpq c
  have hlin_eq : resSum p q (-((a : ℤ) * q)) 1 = resSum p q ((a : ℤ) * q) 1 := by
    have h := sum_lin_resFilter_sub_eq_zero hp hq hq4 hpq ha1 ha2
    simp only [resSum, pow_one]; omega
  rw [hber_expand ((a : ℤ) * q), hber_expand (-((a : ℤ) * q)),
    hres0, hres0, Int.cast_zero, mul_zero, add_zero, add_zero, hlin_eq, conreyTestA_eq_resSum,
    ← (by rw [Real.sqrt_eq_rpow, ← Real.rpow_two (q : ℝ),
        ← Real.rpow_add (Nat.cast_pos.mpr hq.pos)]; norm_num :
      Real.sqrt q * (q : ℝ) ^ 2 = (q : ℝ) ^ ((5 : ℝ) / 2))]
  push_cast; field_simp [hphi_ne, hp_ne, hq_ne, hsqrt_q_ne]; ring

/-- Expanded congruence-sum form of **Theorem 5** (`arXiv:2404.19647`). -/
theorem conrey_theorem_five_explicit {p q a : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) (hpq : p ≠ q) (ha1 : 1 ≤ a) (ha2 : 2 * a < p) :
    conreyFq q ((a : ℝ) / (p : ℝ)) =
      -(Real.pi ^ 2 * (jacobiSym p q : ℝ) /
          (2 * (p : ℝ) ^ 2 * (q : ℝ) ^ ((5 : ℝ) / 2))) *
        (((∑ b ∈ (Finset.Icc 1 (p * q)).filter
              (fun b : ℕ ↦ (b : ℤ) ≡ (a : ℤ) * q [ZMOD p]),
            (b : ℤ) ^ 2 * jacobiSym b q) -
          ∑ b ∈ (Finset.Icc 1 (p * q)).filter
              (fun b : ℕ ↦ (b : ℤ) ≡ -((a : ℤ) * q) [ZMOD p]),
            (b : ℤ) ^ 2 * jacobiSym b q : ℤ) : ℝ) := by
  rw [conrey_theorem_five hp hq hp4 hq4 hpq ha1 ha2, conreyTestA_def]; push_cast; ring

/-- Erratum in the statement of Theorem 5: the hypothesis `p ≠ q` was omitted; for `p = q = 7`
and `a = 1`, all stated conditions (`Nat.Prime 7`, `7 % 4 = 3`, `1 ≤ 1 < 7 / 2`) hold and the
stated right-hand side is `0`, whereas `f_7(1/7) > 0`. -/
theorem erratum_theorem_five_eq_moduli :
    Nat.Prime 7 ∧ 7 % 4 = 3 ∧ 1 ≤ 1 ∧ 2 * 1 < 7 ∧
      Real.pi ^ 2 * (conreyTestA 1 7 7 : ℝ) /
        (2 * (7 : ℝ) ^ 2 * (7 : ℝ) ^ ((5 : ℝ) / 2)) = 0 ∧
      0 < conreyFq 7 (1 / 7) := by
  refine ⟨by decide, by norm_num, le_rfl, by norm_num, ?_, ?_⟩
  · rw [conreyTestA_def, jacobiSym.eq_zero_iff.mpr ⟨by norm_num, by decide⟩]; simp
  · have htail := abs_conreyFq_sub_partialSum_lt 7 (1 / 7) (by norm_num : 1 ≤ 2)
    have hjac27 : jacobiSym 2 7 = 1 := by
      rw [jacobiSym.at_two (by decide : Odd 7), ZMod.χ₈_nat_eq_if_mod_eight]; norm_num
    have hsin1 : (1 : ℝ) / 2 < Real.sin (2 * Real.pi * 1 * (1 / 7)) := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two
        (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hsin2 : 0 < Real.sin (2 * Real.pi * 2 * (1 / 7)) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    have hpart : (1 : ℝ) / 2 < ∑ n ∈ Finset.Icc 1 2, conreyFqTerm 7 (1 / 7) n := by
      rw [show Finset.Icc 1 2 = {1, 2} by decide]
      simp only [Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)),
        Finset.sum_singleton, conreyFqTerm_apply (by norm_num : (1 : ℕ) ≠ 0),
        conreyFqTerm_apply (by norm_num : (2 : ℕ) ≠ 0),
        Nat.cast_one, Nat.cast_ofNat, jacobiSym.one_left, hjac27]
      push_cast; linarith
    rw [abs_lt] at htail; linarith

end Papers.arxiv_2404_19647

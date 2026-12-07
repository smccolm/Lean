module

public import Papers.arxiv_2404_19647.Defs

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.NormNum.LegendreSymbol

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
# Character Imitation and Nonnegativity Criteria for `arXiv:2404.19647`

Dirichlet-prime imitation of the Liouville function $\lambda(n)$ by Legendre/Jacobi symbols
$(n/q)$, the concrete example $q = 163$, and the character nonnegativity criterion for
$f(x) \ge 0$ from Brian Conrey's paper *"Character Sums and the Riemann Hypothesis"*
(`arXiv:2404.19647`, compiled lines 110–129):

- `exists_prime_gt_modEq_eight_jacobiSym_eq_liouville`,
  `exists_prime_gt_modEq_four_jacobiSym_eq_liouville`,
  `exists_prime_gt_jacobiSym_eq_liouville`: for any $N$, there exists a prime $q > N$ with
  $q \equiv 3 \pmod 8$ (hence $q \equiv 3 \pmod 4$) such that $(n/q) = \lambda(n)$ for all
  $1 \le n \le N$.
- `jacobiSym_163_eq_liouville_on_Icc`, `jacobiSym_41_163_ne_liouville_41`: for $q = 163$,
  $(n/163) = \lambda(n)$ for all $1 \le n \le 40$, while $(41/163) = 1 \ne -1 = \lambda(41)$.
- `conreyF_nonneg_of_forall_prime_modEq_eight`,
  `conreyF_nonneg_of_forall_prime_modEq_four`,
  `conreyF_nonneg_of_forall_prime`,
  `conreyF_nonneg_of_conreyConj1`: nonnegativity of $f_q$ on $[0, \delta]$ for all primes
  $q \equiv 3 \pmod 8$ (or $q \equiv 3 \pmod 4$, or all sufficiently large primes) implies
  $f(x) \ge 0$ on $[0, \delta]$.

## Source correspondence (`character_sums_and_RH_for_Iwaniec_D1_submitted_revised_1.tex`)

- L112–113: `exists_prime_gt_jacobiSym_eq_liouville`.
- L114–115: `jacobiSym_163_eq_liouville_on_Icc`, `jacobiSym_41_163_ne_liouville_41`.
- L118–120: `exists_prime_gt_modEq_eight_jacobiSym_eq_liouville`,
  `conreyF_nonneg_of_forall_prime`, `conreyF_nonneg_of_forall_prime_modEq_eight`.
- L128: `exists_prime_gt_modEq_four_jacobiSym_eq_liouville`,
  `conreyF_nonneg_of_forall_prime_modEq_four`.
-/

public section

namespace Papers.arxiv_2404_19647

open ArithmeticFunction Real Set

/-! ### 1. Complete multiplicativity helper and prime imitation -/

private lemma liouville_prime {p : ℕ} (hp : p.Prime) : liouville p = -1 := by
  rw [liouville_apply hp.ne_zero, cardFactors_apply_prime hp, pow_one]

private lemma jacobiSym_eq_liouville_on_Icc_of_primes (q N : ℕ)
    (hp_neg : ∀ p : ℕ, p.Prime → p ≤ N → jacobiSym p q = -1) :
    ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases hn with ⟨hn1, hnN⟩
    rcases eq_or_lt_of_le hn1 with rfl | hn_gt
    · simp [liouville_apply_one]
    · set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      have hp_le : p ≤ n := Nat.minFac_le (by omega)
      set m := n / p
      have hm_pos : 1 ≤ m := Nat.div_pos hp_le hp.pos
      have hm_lt : m < n := Nat.div_lt_self (by omega) hp.one_lt
      have hm_le : m ≤ N := hm_lt.le.trans hnN
      have hn_eq : n = p * m := (Nat.mul_div_cancel' hpdvd).symm
      rw [hn_eq, Nat.cast_mul, jacobiSym.mul_left, liouville_apply_mul,
        hp_neg p hp (hp_le.trans hnN), liouville_prime hp, ih m hm_lt ⟨hm_pos, hm_le⟩]

private lemma exists_coprime_jacobiSym_eq_neg_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ a : ℕ, a.Coprime p ∧ jacobiSym a p = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hrc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    exact hp2
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hrc
  refine ⟨x.val, ?_, ?_⟩
  · have hx0 : x ≠ 0 := by
      rintro rfl
      exact hx ⟨0, (mul_zero (0 : ZMod p)).symm⟩
    have hval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx0 (by
      rw [← ZMod.natCast_zmod_val x, h, Nat.cast_zero])
    have hval_lt : x.val < p := ZMod.val_lt x
    exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
  · rw [← jacobiSym.legendreSym.to_jacobiSym, legendreSym.eq_neg_one_iff',
      ZMod.natCast_zmod_val]
    exact hx

/-- For every `N : ℕ`, there exists a prime `q > N` with `q ≡ 3 [MOD 8]` such that
`(n/q) = λ(n)` for all `1 ≤ n ≤ N`. -/
theorem exists_prime_gt_modEq_eight_jacobiSym_eq_liouville (N : ℕ) :
    ∃ q : ℕ, N < q ∧ Nat.Prime q ∧ q ≡ 3 [MOD 8] ∧
      ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n := by
  classical
  let P : Finset ℕ := (Finset.range (N + 1)).filter (fun p ↦ p.Prime ∧ p ≠ 2)
  let t : Finset ℕ := insert 8 P
  have hs : ∀ m ∈ t, (id m) ≠ 0 := by
    intro m hm
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · decide
    · rw [Finset.mem_filter] at hm
      exact hm.2.1.ne_zero
  have pp : Set.Pairwise (t : Set ℕ) Nat.Coprime := by
    intro m₁ hm₁ m₂ hm₂ hne
    rw [Finset.mem_coe, Finset.mem_insert] at hm₁ hm₂
    rcases hm₁ with rfl | hm₁ <;> rcases hm₂ with rfl | hm₂
    · exact (hne rfl).elim
    · rw [Finset.mem_filter] at hm₂
      have hcop := hm₂.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hm₂.2.2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hm₂.2.1.ne_one)
      exact (hcop.pow_right 3).symm
    · rw [Finset.mem_filter] at hm₁
      have hcop := hm₁.2.1.coprime_iff_not_dvd.mpr fun hdvd ↦
        hm₁.2.2 ((Nat.dvd_prime Nat.prime_two).mp hdvd |>.resolve_left hm₁.2.1.ne_one)
      exact hcop.pow_right 3
    · rw [Finset.mem_filter] at hm₁ hm₂
      exact (Nat.coprime_primes hm₁.2.1 hm₂.2.1).mpr hne
  let target : ℕ → ℕ := fun m ↦
    if m = 8 then 3
    else if hm : m.Prime ∧ m ≠ 2 then
      if m % 4 = 1 then (exists_coprime_jacobiSym_eq_neg_one hm.1 hm.2).choose else 1
    else 1
  obtain ⟨A, hA⟩ := Nat.chineseRemainderOfFinset target id t hs pp
  let M : ℕ := ∏ m ∈ t, m
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm ↦ hs m hm
  have hAM : A.Coprime M := by
    rw [Nat.coprime_prod_right_iff]
    intro m hm
    have hgcd : A.gcd m = (target m).gcd m := (hA m hm).gcd_eq
    change A.gcd m = 1
    rw [hgcd]
    change (target m).Coprime m
    rw [Finset.mem_insert] at hm
    rcases hm with rfl | hm
    · simp only [target, ↓reduceIte]
      decide
    · rw [Finset.mem_filter] at hm
      have hm8 : m ≠ 8 := by
        intro h8
        subst h8
        exact (by decide : ¬ Nat.Prime 8) hm.2.1
      dsimp only [target]
      rw [ite_eq_right hm8, dite_eq_left hm.2]
      split_ifs with h4
      · exact (exists_coprime_jacobiSym_eq_neg_one hm.2.1 hm.2.2).choose_spec.1
      · exact Nat.coprime_one_left m
  obtain ⟨q, hNq, hq_prime, hqA⟩ := Nat.forall_exists_prime_gt_and_modEq N hM hAM
  have h8t : 8 ∈ t := Finset.mem_insert_self 8 P
  have hq8 : q ≡ 3 [MOD 8] := by
    have hqA8 : q ≡ A [MOD 8] := hqA.of_dvd (Finset.dvd_prod_of_mem id h8t)
    have hA8 : A ≡ 3 [MOD 8] := by simpa [target] using hA 8 h8t
    exact hqA8.trans hA8
  have hq_mod8 : q % 8 = 3 := hq8
  have hq_mod4 : q % 4 = 3 := by omega
  have hq_mod2 : q % 2 = 1 := by omega
  have hq_odd : Odd q := Nat.odd_iff.mpr hq_mod2
  refine ⟨q, hNq, hq_prime, hq8, jacobiSym_eq_liouville_on_Icc_of_primes q N fun p hp hpN ↦ ?_⟩
  rcases eq_or_ne p 2 with rfl | hp2
  · rw [Nat.cast_ofNat, jacobiSym.at_two hq_odd, ZMod.χ₈_nat_eq_if_mod_eight, hq_mod2, hq_mod8]
    simp
  · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp, hp2⟩
    have hpt : p ∈ t := Finset.mem_insert_of_mem hpP
    have hqp : q ≡ target p [MOD p] :=
      (hqA.of_dvd (Finset.dvd_prod_of_mem id hpt)).trans (hA p hpt)
    have hp8 : p ≠ 8 := by
      intro h8
      subst h8
      exact (by decide : ¬ Nat.Prime 8) hp
    have hjac_eq : jacobiSym q p = jacobiSym (target p) p := by
      rw [jacobiSym.mod_left (q : ℤ) p, jacobiSym.mod_left ((target p : ℕ) : ℤ) p]
      have hmodZ : (q : ℤ) % p = ((target p : ℕ) : ℤ) % p := by
        rw [← Int.natCast_mod, ← Int.natCast_mod]
        exact congrArg Int.ofNat hqp
      rw [hmodZ]
    have hp_mod2 : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rcases Nat.odd_mod_four_iff.mp hp_mod2 with hp1 | hp3
    · rw [jacobiSym.quadratic_reciprocity_one_mod_four hp1 hq_odd, hjac_eq]
      have htp : target p = (exists_coprime_jacobiSym_eq_neg_one hp hp2).choose := by
        dsimp only [target]
        rw [ite_eq_right hp8, dite_eq_left ⟨hp, hp2⟩, ite_eq_left hp1]
      rw [htp]
      exact (exists_coprime_jacobiSym_eq_neg_one hp hp2).choose_spec.2
    · rw [jacobiSym.quadratic_reciprocity_three_mod_four hp3 hq_mod4, hjac_eq]
      have htp : target p = 1 := by
        dsimp only [target]
        rw [ite_eq_right hp8, dite_eq_left ⟨hp, hp2⟩, ite_eq_right (by omega : p % 4 ≠ 1)]
      rw [htp, Nat.cast_one, jacobiSym.one_left]

/-- For every `N : ℕ`, there exists a prime `q > N` with `q ≡ 3 [MOD 4]` such that
`(n/q) = λ(n)` for all `1 ≤ n ≤ N`. -/
theorem exists_prime_gt_modEq_four_jacobiSym_eq_liouville (N : ℕ) :
    ∃ q : ℕ, N < q ∧ Nat.Prime q ∧ q ≡ 3 [MOD 4] ∧
      ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n := by
  obtain ⟨q, hNq, hq_prime, hq8, hmatch⟩ :=
    exists_prime_gt_modEq_eight_jacobiSym_eq_liouville N
  exact ⟨q, hNq, hq_prime, hq8.of_dvd (by decide : 4 ∣ 8), hmatch⟩

/-- For every `N : ℕ`, there exists a prime `q > N` such that `(n/q) = λ(n)` for all
`1 ≤ n ≤ N`. -/
theorem exists_prime_gt_jacobiSym_eq_liouville (N : ℕ) :
    ∃ q : ℕ, N < q ∧ Nat.Prime q ∧ ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n := by
  obtain ⟨q, hNq, hq_prime, _, hmatch⟩ :=
    exists_prime_gt_modEq_eight_jacobiSym_eq_liouville N
  exact ⟨q, hNq, hq_prime, hmatch⟩

/-! ### 2. Concrete example `q = 163` (`L114–115`) -/

/-- For `q = 163`, `(n/163) = λ(n)` for every `1 ≤ n ≤ 40`. -/
theorem jacobiSym_163_eq_liouville_on_Icc :
    ∀ n ∈ Finset.Icc (1 : ℕ) 40, jacobiSym n 163 = liouville n := by
  refine jacobiSym_eq_liouville_on_Icc_of_primes 163 40 fun p hp hp40 ↦ ?_
  have hset : (Finset.Icc 1 40).filter Nat.Prime =
      {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by decide
  have hmem : p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} : Finset ℕ) :=
    hset ▸ Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, hp40⟩, hp⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num

/-- At `n = 41`, `(41/163) = 1 ≠ -1 = λ(41)`. -/
theorem jacobiSym_41_163_ne_liouville_41 :
    jacobiSym 41 163 = 1 ∧ liouville 41 = -1 ∧ jacobiSym 41 163 ≠ liouville 41 := by
  have h1 : jacobiSym 41 163 = 1 := by norm_num
  have h2 : liouville 41 = -1 := liouville_prime (by decide : Nat.Prime 41)
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  decide

/-! ### 3. Imitation implies `conreyF ≥ 0` (`L118–120`, `L128`) -/

private lemma conreyF_nonneg_at_of_imitation {x : ℝ}
    (him : ∀ N : ℕ, 1 ≤ N → ∃ q : ℕ, 0 ≤ conreyFq q x ∧
      ∀ n ∈ Finset.Icc 1 N, jacobiSym n q = liouville n) :
    0 ≤ conreyF x := by
  by_contra hx_neg
  have hfx : conreyF x < 0 := lt_of_not_ge hx_neg
  have hpos : 0 < -conreyF x := neg_pos.mpr hfx
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (-conreyF x))
  set K : ℕ := N + 1
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hN_lt_K : (N : ℝ) < (K : ℝ) := by
    rw [Nat.cast_succ]
    linarith
  have h2_lt : 2 / (K : ℝ) < -conreyF x :=
    (div_lt_comm₀ hK_pos hpos).mpr (hN.trans hN_lt_K)
  obtain ⟨q, hfq, hmatch⟩ := him K hK1
  have hdiff := abs_conreyF_sub_conreyFq_lt hK1 hmatch x
  rw [abs_lt] at hdiff
  linarith

/-- If `f_q(x) ≥ 0` on `[0, δ]` for all primes `q > M` with `q ≡ 3 [MOD 8]`, then
`f(x) ≥ 0` on `[0, δ]`. -/
theorem conreyF_nonneg_of_forall_prime_gt_modEq_eight {δ : ℝ} (M : ℕ)
    (hq : ∀ q : ℕ, M < q → Nat.Prime q → q ≡ 3 [MOD 8] → ∀ x ∈ Set.Icc (0 : ℝ) δ,
      0 ≤ conreyFq q x) :
    ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyF x := by
  intro x hx
  refine conreyF_nonneg_at_of_imitation fun N _ ↦ ?_
  obtain ⟨q, hq_gt, hq_prime, hq8, hmatch⟩ :=
    exists_prime_gt_modEq_eight_jacobiSym_eq_liouville (max N M)
  have hqM : M < q := (le_max_right N M).trans_lt hq_gt
  refine ⟨q, hq q hqM hq_prime hq8 x hx, fun n hn ↦ hmatch n ?_⟩
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).1, (Finset.mem_Icc.mp hn).2.trans
    (le_max_left N M)⟩

/-- If `f_q(x) ≥ 0` on `[0, δ]` for all primes `q ≡ 3 [MOD 8]`, then `f(x) ≥ 0` on `[0, δ]`. -/
theorem conreyF_nonneg_of_forall_prime_modEq_eight {δ : ℝ}
    (hq : ∀ q : ℕ, Nat.Prime q → q ≡ 3 [MOD 8] → ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) :
    ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyF x :=
  conreyF_nonneg_of_forall_prime_gt_modEq_eight 0 fun q _ hp h8 x hx ↦ hq q hp h8 x hx

/-- If `f_q(x) ≥ 0` on `[0, δ]` for all primes `q ≡ 3 [MOD 4]`, then `f(x) ≥ 0` on `[0, δ]`. -/
theorem conreyF_nonneg_of_forall_prime_modEq_four {δ : ℝ}
    (hq : ∀ q : ℕ, Nat.Prime q → q ≡ 3 [MOD 4] → ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) :
    ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyF x :=
  conreyF_nonneg_of_forall_prime_modEq_eight fun q hp h8 x hx ↦
    hq q hp (h8.of_dvd (by decide : 4 ∣ 8)) x hx

/-- If `f_q(x) ≥ 0` on `[0, δ]` for all primes `q`, then `f(x) ≥ 0` on `[0, δ]`. -/
theorem conreyF_nonneg_of_forall_prime {δ : ℝ}
    (hq : ∀ q : ℕ, Nat.Prime q → ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyFq q x) :
    ∀ x ∈ Set.Icc (0 : ℝ) δ, 0 ≤ conreyF x :=
  conreyF_nonneg_of_forall_prime_modEq_eight fun q hp _ x hx ↦ hq q hp x hx

/-- Conrey's Conjecture 1 (`conreyConj1`) implies `f(x) ≥ 0` for all `0 ≤ x ≤ 1/2`. -/
theorem conreyF_nonneg_of_conreyConj1 (hconj : conreyConj1) :
    ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2), 0 ≤ conreyF x := by
  refine conreyF_nonneg_of_forall_prime_modEq_eight fun q hp hq8 x hx ↦ ?_
  have hmod : q % 8 = 3 := hq8
  exact (conreyConj1_def.mp hconj) q hp.squarefree hmod x hx

end Papers.arxiv_2404_19647

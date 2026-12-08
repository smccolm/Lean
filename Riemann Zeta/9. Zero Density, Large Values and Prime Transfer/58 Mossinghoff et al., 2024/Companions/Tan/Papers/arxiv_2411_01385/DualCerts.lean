module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong Sheng Tan, "Optimal Cosine Polynomials
   for Riemann Zeta Zero-Free Region", arXiv:2411.01385v2, https://arxiv.org/abs/2411.01385v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Computable Rational Pairs and Chebyshev Dual Certificate Engine

This module defines an exact computable rational arithmetic layer (`RatPair := ℤ × ℕ`) suitable
for kernel `decide` evaluation, together with computable Chebyshev first-kind evaluation `chebT`,
Chebyshev moment verification `checkDualCert`, contiguous certificate chain verification
`checkDualChain`, and soundness bridge theorems translating verified dual chains into lower bounds
on `(∑_{k = 1}^n c_k) / (√a - 1)^2`.

## Main declarations

* Exact computable rational arithmetic: `RatPair`, `ratPairVal`, `rpNorm`, `rpAdd`, `rpSub`,
  `rpMul`, `rpNeg`, `rpLe`, `rpLt`, `rpEq`, and their real-casting soundness lemmas.
* Computable Chebyshev dual certificates: `chebT`, `cast_chebT_eq_eval_T`, `ratSum`, `ratDot`,
  `chebMoment`, `lastCert`, `checkDualCert`, `checkDualCertNeg`, `checkChainContig`,
  `checkDualChain`.
* Soundness bridges: `ratio_ge_of_chebyshevDualCert`, `ratio_ge_of_checkDualCert`,
  `ratio_ge_of_chebyshevDualCertNeg`, `ratio_ge_of_checkDualCertNeg`,
  `ratio_ge_of_checkDualCertNeg_Icc`, `ratio_ge_of_chebyshevDualChain`.

## Source correspondence

* `arXiv:2411.01385v2`, Sections 4--8 (lines 1053--2128): certified exact Chebyshev dual lower
  bounds for $\chi_n(a) / (\sqrt{a} - 1)^2$ across $a$-intervals for $4 \le n \le 8$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_01385

open scoped Polynomial

/-! ### Part 1: Computable Normalized Rational Pair Arithmetic -/

/-- Exact rational pair `(num, den)` with positive denominator, suitable for kernel `decide`. -/
abbrev RatPair : Type := ℤ × ℕ

/-- Real-valued interpretation `(q.1 : ℝ) / (q.2 : ℝ)` of a `RatPair`. -/
noncomputable def ratPairVal (q : RatPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

theorem ratPairVal_def (q : RatPair) : ratPairVal q = (q.1 : ℝ) / (q.2 : ℝ) := by rfl

@[simp]
theorem ratPairVal_mk (n : ℤ) (d : ℕ) : ratPairVal (n, d) = (n : ℝ) / (d : ℝ) := by rfl

/-- Computable normalization of an integer numerator and positive natural denominator. -/
@[expose]
def rpNorm (n : ℤ) (d : ℕ) : RatPair :=
  if d = 0 then (0, 1)
  else
    let g := Int.gcd n d
    (n / (g : ℤ), d / g)

/-- Computable addition on `RatPair`. -/
@[expose]
def rpAdd (a b : RatPair) : RatPair :=
  rpNorm (a.1 * (b.2 : ℤ) + b.1 * (a.2 : ℤ)) (a.2 * b.2)

/-- Computable subtraction on `RatPair`. -/
@[expose]
def rpSub (a b : RatPair) : RatPair :=
  rpNorm (a.1 * (b.2 : ℤ) - b.1 * (a.2 : ℤ)) (a.2 * b.2)

/-- Computable multiplication on `RatPair`. -/
@[expose]
def rpMul (a b : RatPair) : RatPair :=
  rpNorm (a.1 * b.1) (a.2 * b.2)

/-- Computable negation on `RatPair`. -/
@[expose]
def rpNeg (a : RatPair) : RatPair := (-a.1, a.2)

/-- Computable `≤` comparison on `RatPair` with positive denominators. -/
@[expose]
def rpLe (a b : RatPair) : Bool :=
  decide (a.1 * (b.2 : ℤ) ≤ b.1 * (a.2 : ℤ))

/-- Computable `<` comparison on `RatPair` with positive denominators. -/
@[expose]
def rpLt (a b : RatPair) : Bool :=
  decide (a.1 * (b.2 : ℤ) < b.1 * (a.2 : ℤ))

/-- Computable `=` comparison on `RatPair` with positive denominators. -/
@[expose]
def rpEq (a b : RatPair) : Bool :=
  decide (a.1 * (b.2 : ℤ) = b.1 * (a.2 : ℤ))

theorem rpNorm_pos_den (n : ℤ) {d : ℕ} (hd : 0 < d) : 0 < (rpNorm n d).2 := by
  dsimp only [rpNorm]
  rw [ite_eq_right hd.ne']
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hg_pos : 0 < Int.gcd n (d : ℤ) := Int.gcd_pos_iff.mpr (Or.inr hdZ)
  have hgd : Int.gcd n (d : ℤ) ∣ d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (d : ℤ))
  exact Nat.div_pos (Nat.le_of_dvd hd hgd) hg_pos

theorem ratPairVal_rpNorm (n : ℤ) {d : ℕ} (hd : 0 < d) :
    ratPairVal (rpNorm n d) = (n : ℝ) / (d : ℝ) := by
  dsimp only [ratPairVal, rpNorm]
  rw [ite_eq_right hd.ne']
  set g := Int.gcd n (d : ℤ)
  have hdZ : (d : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hd.ne'
  have hg_pos : 0 < g := Int.gcd_pos_iff.mpr (Or.inr hdZ)
  have hgn : (g : ℤ) ∣ n := Int.gcd_dvd_left n (d : ℤ)
  have hgd : g ∣ d := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right n (d : ℤ))
  have hn_eq : ((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ) = (n : ℝ) := by
    exact_mod_cast Int.ediv_mul_cancel hgn
  have hd_eq : ((d / g : ℕ) : ℝ) * (g : ℝ) = (d : ℝ) := by
    exact_mod_cast Nat.div_mul_cancel hgd
  have hdr : (d : ℝ) ≠ 0 := by positivity
  have hdgr : ((d / g : ℕ) : ℝ) ≠ 0 := by
    intro h; rw [h, zero_mul] at hd_eq; exact hdr hd_eq.symm
  rw [div_eq_div_iff hdgr hdr]
  calc ((n / (g : ℤ) : ℤ) : ℝ) * (d : ℝ)
      = ((n / (g : ℤ) : ℤ) : ℝ) * (((d / g : ℕ) : ℝ) * (g : ℝ)) := by rw [hd_eq]
    _ = (((n / (g : ℤ) : ℤ) : ℝ) * (g : ℝ)) * ((d / g : ℕ) : ℝ) := by ring
    _ = (n : ℝ) * ((d / g : ℕ) : ℝ) := by rw [hn_eq]

theorem rpAdd_pos_den {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (rpAdd a b).2 := rpNorm_pos_den _ (Nat.mul_pos ha hb)

theorem rpSub_pos_den {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (rpSub a b).2 := rpNorm_pos_den _ (Nat.mul_pos ha hb)

theorem rpMul_pos_den {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    0 < (rpMul a b).2 := rpNorm_pos_den _ (Nat.mul_pos ha hb)

theorem rpNeg_pos_den {a : RatPair} (ha : 0 < a.2) : 0 < (rpNeg a).2 := ha

theorem ratPairVal_rpAdd {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratPairVal (rpAdd a b) = ratPairVal a + ratPairVal b := by
  dsimp only [rpAdd]
  rw [ratPairVal_rpNorm _ (Nat.mul_pos ha hb)]
  dsimp only [ratPairVal]
  push_cast; field_simp [show (a.2 : ℝ) ≠ 0 by positivity, show (b.2 : ℝ) ≠ 0 by positivity]

theorem ratPairVal_rpSub {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratPairVal (rpSub a b) = ratPairVal a - ratPairVal b := by
  dsimp only [rpSub]
  rw [ratPairVal_rpNorm _ (Nat.mul_pos ha hb)]
  dsimp only [ratPairVal]
  push_cast; field_simp [show (a.2 : ℝ) ≠ 0 by positivity, show (b.2 : ℝ) ≠ 0 by positivity]

theorem ratPairVal_rpMul {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) :
    ratPairVal (rpMul a b) = ratPairVal a * ratPairVal b := by
  dsimp only [rpMul]
  rw [ratPairVal_rpNorm _ (Nat.mul_pos ha hb)]
  dsimp only [ratPairVal]
  push_cast; field_simp [show (a.2 : ℝ) ≠ 0 by positivity, show (b.2 : ℝ) ≠ 0 by positivity]

theorem ratPairVal_rpNeg (a : RatPair) : ratPairVal (rpNeg a) = -ratPairVal a := by
  dsimp only [ratPairVal, rpNeg]; push_cast; ring

theorem rpLe_sound {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) (h : rpLe a b = true) :
    ratPairVal a ≤ ratPairVal b := by
  have hi : a.1 * (b.2 : ℤ) ≤ b.1 * (a.2 : ℤ) := of_decide_eq_true h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  dsimp only [ratPairVal]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr hr

theorem rpLt_sound {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) (h : rpLt a b = true) :
    ratPairVal a < ratPairVal b := by
  have hi : a.1 * (b.2 : ℤ) < b.1 * (a.2 : ℤ) := of_decide_eq_true h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) < (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  dsimp only [ratPairVal]
  exact (div_lt_div_iff₀ (by positivity) (by positivity)).mpr hr

theorem rpEq_sound {a b : RatPair} (ha : 0 < a.2) (hb : 0 < b.2) (h : rpEq a b = true) :
    ratPairVal a = ratPairVal b := by
  have hi : a.1 * (b.2 : ℤ) = b.1 * (a.2 : ℤ) := of_decide_eq_true h
  have hr : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hi
  dsimp only [ratPairVal]
  exact (div_eq_div_iff (by positivity) (by positivity)).mpr hr

/-! ### Part 2: Computable Chebyshev Dual Certificates and Chain Verification -/

/-- Computable evaluation of the `k`-th Chebyshev polynomial of the first kind $T_k(x)$ over
`RatPair`. -/
@[expose]
def chebT : ℕ → RatPair → RatPair
  | 0, _ => (1, 1)
  | 1, x => x
  | k + 2, x => rpSub (rpMul (rpMul (2, 1) x) (chebT (k + 1) x)) (chebT k x)

@[simp]
theorem chebT_zero (x : RatPair) : chebT 0 x = (1, 1) := rfl

@[simp]
theorem chebT_one (x : RatPair) : chebT 1 x = x := rfl

@[simp]
theorem chebT_add_two (k : ℕ) (x : RatPair) :
    chebT (k + 2) x = rpSub (rpMul (rpMul (2, 1) x) (chebT (k + 1) x)) (chebT k x) := rfl

private lemma chebT_pos_den : ∀ (k : ℕ) {x : RatPair}, 0 < x.2 → 0 < (chebT k x).2
  | 0, _, _ => zero_lt_one
  | 1, _, hx => hx
  | k + 2, _x, hx =>
    rpSub_pos_den (rpMul_pos_den (rpMul_pos_den zero_lt_one hx) (chebT_pos_den (k + 1) hx))
      (chebT_pos_den k hx)

/-- Evaluating `chebT k x` as a real number agrees with `(Polynomial.Chebyshev.T ℝ k).eval` at
`ratPairVal x`. -/
theorem cast_chebT_eq_eval_T : ∀ (k : ℕ) {x : RatPair}, 0 < x.2 →
    ratPairVal (chebT k x) = (Polynomial.Chebyshev.T ℝ k).eval (ratPairVal x)
  | 0, _, _ => by simp
  | 1, _, _ => by simp
  | k + 2, x, hx => by
    have ih1 := cast_chebT_eq_eval_T (k + 1) hx
    have ih0 := cast_chebT_eq_eval_T k hx
    have hstep : Polynomial.Chebyshev.T ℝ (((k + 2 : ℕ) : ℤ)) =
        2 * Polynomial.X * Polynomial.Chebyshev.T ℝ (((k + 1 : ℕ) : ℤ)) -
          Polynomial.Chebyshev.T ℝ (k : ℤ) := by
      simp
    have h2 : ratPairVal (2, 1) = 2 := by norm_num
    rw [chebT_add_two,
      ratPairVal_rpSub (rpMul_pos_den (rpMul_pos_den zero_lt_one hx) (chebT_pos_den (k + 1) hx))
        (chebT_pos_den k hx),
      ratPairVal_rpMul (rpMul_pos_den zero_lt_one hx) (chebT_pos_den (k + 1) hx),
      ratPairVal_rpMul zero_lt_one hx, h2, ih1, ih0, hstep]
    simp

/-- Computable sum of a `RatPair` list, exposed for kernel `decide` evaluation. -/
@[expose]
def ratSum : List RatPair → RatPair
  | [] => (0, 1)
  | x :: xs => rpAdd x (ratSum xs)

/-- Computable dot product of two `RatPair` lists, exposed for kernel `decide` evaluation. -/
@[expose]
def ratDot : List RatPair → List RatPair → RatPair
  | w :: ws, x :: xs => rpAdd (rpMul w x) (ratDot ws xs)
  | _, _ => (0, 1)

/-- Computable `k`-th Chebyshev moment $\sum_i w_i T_k(t_i)$ of nodes `ts` and weights `ws`. -/
@[expose]
def chebMoment (k : ℕ) (ts ws : List RatPair) : RatPair :=
  ratDot ws (ts.map (chebT k))

private lemma ratSum_pos_den : ∀ {ws : List RatPair}, (∀ w ∈ ws, 0 < w.2) → 0 < (ratSum ws).2
  | [], _ => zero_lt_one
  | w :: _ws, hw =>
    rpAdd_pos_den (hw w List.mem_cons_self)
      (ratSum_pos_den fun w' hw' ↦ hw w' (List.mem_cons_of_mem w hw'))

private lemma ratDot_pos_den : ∀ {ws xs : List RatPair},
    (∀ w ∈ ws, 0 < w.2) → (∀ x ∈ xs, 0 < x.2) → 0 < (ratDot ws xs).2
  | [], _, _, _ => zero_lt_one
  | _ :: _, [], _, _ => zero_lt_one
  | w :: _ws, x :: _xs, hw, hx =>
    rpAdd_pos_den (rpMul_pos_den (hw w List.mem_cons_self) (hx x List.mem_cons_self))
      (ratDot_pos_den (fun w' hw' ↦ hw w' (List.mem_cons_of_mem w hw'))
        (fun x' hx' ↦ hx x' (List.mem_cons_of_mem x hx')))

private lemma chebMoment_pos_den (k : ℕ) {ts ws : List RatPair}
    (hts : ∀ t ∈ ts, 0 < t.2) (hws : ∀ w ∈ ws, 0 < w.2) :
    0 < (chebMoment k ts ws).2 := by
  dsimp only [chebMoment]
  refine ratDot_pos_den hws ?_
  intro x hx
  rcases List.mem_map.mp hx with ⟨t, ht, rfl⟩
  exact chebT_pos_den k (hts t ht)

private lemma cast_ratSum_eq_chebMoment_zero : ∀ {ws ts : List RatPair},
    ts.length = ws.length → (∀ w ∈ ws, 0 < w.2) → (∀ t ∈ ts, 0 < t.2) →
    ratPairVal (ratSum ws) = ratPairVal (chebMoment 0 ts ws)
  | [], [], _, _, _ => by simp [ratSum, chebMoment, ratDot]
  | w :: ws, t :: ts, hlen, hw, ht => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hw0 := hw w List.mem_cons_self
    have hws := fun w' hw' ↦ hw w' (List.mem_cons_of_mem w hw')
    have hts := fun t' ht' ↦ ht t' (List.mem_cons_of_mem t ht')
    have hmap : ∀ x ∈ List.map (chebT 0) ts, 0 < x.2 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨t', ht', rfl⟩; exact chebT_pos_den 0 (hts t' ht')
    change ratPairVal (rpAdd w (ratSum ws)) =
      ratPairVal (rpAdd (rpMul w (chebT 0 t)) (ratDot ws (List.map (chebT 0) ts)))
    rw [ratPairVal_rpAdd hw0 (ratSum_pos_den hws),
      ratPairVal_rpAdd (rpMul_pos_den hw0 zero_lt_one) (ratDot_pos_den hws hmap),
      ratPairVal_rpMul hw0 zero_lt_one, show ratPairVal (chebT 0 t) = 1 by simp,
      mul_one, cast_ratSum_eq_chebMoment_zero hlen hws hts]
    rfl

private lemma cast_ratDot_eq_chebMoment_one : ∀ {ws ts : List RatPair},
    (∀ w ∈ ws, 0 < w.2) → (∀ t ∈ ts, 0 < t.2) →
    ratPairVal (ratDot ws ts) = ratPairVal (chebMoment 1 ts ws)
  | [], _, _, _ => by simp [ratDot, chebMoment]
  | _ :: _, [], _, _ => by simp [ratDot, chebMoment]
  | w :: ws, t :: ts, hw, ht => by
    have hw0 := hw w List.mem_cons_self
    have ht0 := ht t List.mem_cons_self
    have hws := fun w' hw' ↦ hw w' (List.mem_cons_of_mem w hw')
    have hts := fun t' ht' ↦ ht t' (List.mem_cons_of_mem t ht')
    have hmap : ∀ x ∈ List.map (chebT 1) ts, 0 < x.2 := by
      intro x hx; rcases List.mem_map.mp hx with ⟨t', ht', rfl⟩; exact chebT_pos_den 1 (hts t' ht')
    change ratPairVal (rpAdd (rpMul w t) (ratDot ws ts)) =
      ratPairVal (rpAdd (rpMul w (chebT 1 t)) (ratDot ws (List.map (chebT 1) ts)))
    rw [chebT_one, ratPairVal_rpAdd (rpMul_pos_den hw0 ht0) (ratDot_pos_den hws hts),
      ratPairVal_rpAdd (rpMul_pos_den hw0 ht0) (ratDot_pos_den hws hmap),
      cast_ratDot_eq_chebMoment_one hws hts]
    rfl

private lemma nonneg_sum_chebMoment {n : ℕ} {c : ℕ → ℝ}
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t) :
    ∀ {ts ws : List RatPair}, ts.length = ws.length →
      (∀ t ∈ ts, 0 < t.2 ∧ -1 ≤ ratPairVal t ∧ ratPairVal t ≤ 1) →
      (∀ w ∈ ws, 0 < w.2 ∧ 0 ≤ ratPairVal w) →
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * ratPairVal (chebMoment k ts ws)
  | [], [], _, _, _ => by simp [chebMoment, ratDot]
  | t :: ts, w :: ws, hlen, hts, hws => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have ht0 := hts t List.mem_cons_self
    have hw0 := hws w List.mem_cons_self
    have hts' := fun t' ht' ↦ hts t' (List.mem_cons_of_mem t ht')
    have hws' := fun w' hw' ↦ hws w' (List.mem_cons_of_mem w hw')
    have ih := nonneg_sum_chebMoment hpoly hlen hts' hws'
    have hsplit :
        (∑ k ∈ Finset.range (n + 1), c k * ratPairVal (chebMoment k (t :: ts) (w :: ws))) =
        ratPairVal w * (∑ k ∈ Finset.range (n + 1),
            c k * (Polynomial.Chebyshev.T ℝ k).eval (ratPairVal t)) +
          ∑ k ∈ Finset.range (n + 1), c k * ratPairVal (chebMoment k ts ws) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hmap : ∀ x ∈ List.map (chebT k) ts, 0 < x.2 := by
        intro x hx; rcases List.mem_map.mp hx with ⟨t', ht', rfl⟩
        exact chebT_pos_den k (hts' t' ht').1
      change c k * ratPairVal (rpAdd (rpMul w (chebT k t)) (ratDot ws (List.map (chebT k) ts))) =
        ratPairVal w * (c k * (Polynomial.Chebyshev.T ℝ k).eval (ratPairVal t)) +
          c k * ratPairVal (ratDot ws (List.map (chebT k) ts))
      rw [ratPairVal_rpAdd (rpMul_pos_den hw0.1 (chebT_pos_den k ht0.1))
          (ratDot_pos_den (fun w' hw' ↦ (hws' w' hw').1) hmap),
        ratPairVal_rpMul hw0.1 (chebT_pos_den k ht0.1),
        cast_chebT_eq_eval_T k ht0.1]
      ring
    rw [hsplit]
    exact add_nonneg (mul_nonneg hw0.2 (hpoly (ratPairVal t) ⟨ht0.2.1, ht0.2.2⟩)) ih

private lemma dual_quad_nonpos {L c0 c1 u_lo u_hi u : ℝ}
    (hL : 0 ≤ L) (hu0 : 0 < u_lo) (hlo : u_lo ≤ u) (hhi : u ≤ u_hi)
    (hq_lo : (L - c1) * u_lo ^ 2 - 2 * L * u_lo + (L + c0) ≤ 0)
    (hq_hi : (L - c1) * u_hi ^ 2 - 2 * L * u_hi + (L + c0) ≤ 0) :
    (L - c1) * u ^ 2 - 2 * L * u + (L + c0) ≤ 0 := by
  rcases lt_or_ge (L - c1) 0 with hneg | hpos
  · have hdiff : ((L - c1) * u ^ 2 - 2 * L * u + (L + c0)) -
        ((L - c1) * u_lo ^ 2 - 2 * L * u_lo + (L + c0)) =
        (u - u_lo) * ((L - c1) * (u + u_lo) - 2 * L) := by ring
    have hfac : (u - u_lo) * ((L - c1) * (u + u_lo) - 2 * L) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by nlinarith)
    linarith
  · rcases eq_or_lt_of_le (hlo.trans hhi) with heq | hlt
    · rwa [show u = u_lo from le_antisymm (hhi.trans heq.symm.le) hlo]
    · have hid : (u_hi - u_lo) * ((L - c1) * u ^ 2 - 2 * L * u + (L + c0)) =
          (u_hi - u) * ((L - c1) * u_lo ^ 2 - 2 * L * u_lo + (L + c0)) +
            (u - u_lo) * ((L - c1) * u_hi ^ 2 - 2 * L * u_hi + (L + c0)) -
            (L - c1) * ((u_hi - u_lo) * ((u - u_lo) * (u_hi - u))) := by ring
      have hterm1 : (u_hi - u) * ((L - c1) * u_lo ^ 2 - 2 * L * u_lo + (L + c0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_lo
      have hterm2 : (u - u_lo) * ((L - c1) * u_hi ^ 2 - 2 * L * u_hi + (L + c0)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hq_hi
      have hterm3 : 0 ≤ (L - c1) * ((u_hi - u_lo) * ((u - u_lo) * (u_hi - u))) :=
        mul_nonneg hpos (mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith)))
      have hmul : (u_hi - u_lo) * ((L - c1) * u ^ 2 - 2 * L * u + (L + c0)) ≤ 0 := by linarith
      exact nonpos_of_mul_nonpos_right hmul (by linarith)

/-- Computable boolean verifier for a single `RatPair` Chebyshev dual certificate
`(u_lo, u_hi, ts, ws)`. -/
@[expose]
def checkDualCert (L : RatPair) (dropped kept : List ℕ)
    (cert : RatPair × RatPair × List RatPair × List RatPair) : Bool :=
  let u_lo := cert.1
  let u_hi := cert.2.1
  let ts := cert.2.2.1
  let ws := cert.2.2.2
  let c0 := ratSum ws
  let c1 := rpSub (1, 1) (ratDot ws ts)
  decide (0 < L.2) && decide (0 < u_lo.2) && decide (0 < u_hi.2) &&
    ts.all (fun t ↦ decide (0 < t.2) && rpLe (-1, 1) t && rpLe t (1, 1)) &&
    ws.all (fun w ↦ decide (0 < w.2) && rpLe (0, 1) w) &&
    rpLt (1, 1) u_lo && rpLe u_lo u_hi && rpLt (0, 1) L &&
    (ts.length == ws.length) &&
    dropped.all (fun k ↦ rpEq (chebMoment k ts ws) (1, 1)) &&
    kept.all (fun k ↦ rpLe (chebMoment k ts ws) (1, 1)) &&
    rpLe (rpAdd (rpSub (rpMul (rpSub L c1) (rpMul u_lo u_lo)) (rpMul (rpMul (2, 1) L) u_lo))
      (rpAdd L c0)) (0, 1) &&
    rpLe (rpAdd (rpSub (rpMul (rpSub L c1) (rpMul u_hi u_hi)) (rpMul (rpMul (2, 1) L) u_hi))
      (rpAdd L c0)) (0, 1)

/-- Computable boolean verifier for a single `RatPair` Chebyshev dual certificate
`(u_lo, u_hi, ts, ws)` that additionally allows sign-pruned indices `negSet` (`c k ≤ 0`) via
`1 ≤ chebMoment k ts ws`. -/
@[expose]
def checkDualCertNeg (L : RatPair) (dropped kept negSet : List ℕ)
    (cert : RatPair × RatPair × List RatPair × List RatPair) : Bool :=
  checkDualCert L dropped kept cert &&
    negSet.all (fun k ↦ rpLe (1, 1) (chebMoment k cert.2.2.1 cert.2.2.2))

/-- Bridge theorem from a `RatPair` Chebyshev dual certificate `(u_lo, u_hi, ts, ws)` with
sign-pruned indices `negSet` (`c k ≤ 0`, `1 ≤ chebMoment k ts ws`) to the real lower bound
`ratPairVal L ≤ (∑_{k=1}^n c_k) / (√a - 1)^2`. -/
theorem ratio_ge_of_chebyshevDualCertNeg {n : ℕ} (_hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L u_lo u_hi : RatPair} {dropped kept negSet : List ℕ} {ts ws : List RatPair}
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ k ∈ negSet ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hneg : ∀ k ∈ negSet, c k ≤ 0)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t)
    (h1_lo : 1 < ratPairVal u_lo) (h_ulo : ratPairVal u_lo ≤ Real.sqrt a)
    (h_uhi : Real.sqrt a ≤ ratPairVal u_hi) (hL : 0 < ratPairVal L)
    (hlen : ts.length = ws.length)
    (hts : ∀ t ∈ ts, 0 < t.2 ∧ -1 ≤ ratPairVal t ∧ ratPairVal t ≤ 1)
    (hws : ∀ w ∈ ws, 0 < w.2 ∧ 0 ≤ ratPairVal w)
    (hdrop : ∀ k ∈ dropped, ratPairVal (chebMoment k ts ws) = 1)
    (hkpt : ∀ k ∈ kept, ratPairVal (chebMoment k ts ws) ≤ 1)
    (hnegm : ∀ k ∈ negSet, 1 ≤ ratPairVal (chebMoment k ts ws))
    (hq_lo : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_lo) ^ 2 -
      2 * ratPairVal L * ratPairVal u_lo + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0)
    (hq_hi : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_hi) ^ 2 -
      2 * ratPairVal L * ratPairVal u_hi + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 := by
  have hts_den := fun t ht ↦ (hts t ht).1
  have hws_den := fun w hw ↦ (hws w hw).1
  have hnn := nonneg_sum_chebMoment hpoly hlen hts hws
  have hsplit : Finset.range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hsplit, Finset.sum_insert (by simp), Finset.sum_insert (by simp), hc0, hc1, one_mul,
    ← cast_ratSum_eq_chebMoment_zero hlen hws_den hts_den,
    ← cast_ratDot_eq_chebMoment_one hws_den hts_den] at hnn
  have htail : ∑ k ∈ Finset.Icc 2 n, c k * ratPairVal (chebMoment k ts ws) ≤
      ∑ k ∈ Finset.Icc 2 n, c k := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rcases hcov k hk with hd | hk_in | hk_neg | hzero
    · rw [hdrop k hd, mul_one]
    · have hck : 0 ≤ c k := hkept k hk_in
      have hmk : ratPairVal (chebMoment k ts ws) ≤ 1 := hkpt k hk_in
      nlinarith
    · have hck : c k ≤ 0 := hneg k hk_neg
      have hmk : 1 ≤ ratPairVal (chebMoment k ts ws) := hnegm k hk_neg
      nlinarith
    · rw [hzero, zero_mul]
  have hsum1 : ∑ k ∈ Finset.Icc 1 n, c k = a + ∑ k ∈ Finset.Icc 2 n, c k := by
    have hIcc : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc1]
  have hdual_lin : (1 - ratPairVal (ratDot ws ts)) * a - ratPairVal (ratSum ws) ≤
      ∑ k ∈ Finset.Icc 1 n, c k := by linarith
  set u := Real.sqrt a
  have hu1 : 1 < u := h1_lo.trans_le h_ulo
  have ha_pos : 0 < a := by
    by_contra! hle; linarith [Real.sqrt_eq_zero_of_nonpos hle]
  have hu_sq : u ^ 2 = a := Real.sq_sqrt ha_pos.le
  have hquad_u : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * u ^ 2 -
      2 * ratPairVal L * u + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0 :=
    dual_quad_nonpos hL.le (by linarith) h_ulo h_uhi hq_lo hq_hi
  rw [le_div_iff₀ (sq_pos_of_pos (by linarith : 0 < u - 1))]
  have halg : ratPairVal L * (u - 1) ^ 2 =
      (1 - ratPairVal (ratDot ws ts)) * u ^ 2 - ratPairVal (ratSum ws) +
        ((ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * u ^ 2 -
          2 * ratPairVal L * u + (ratPairVal L + ratPairVal (ratSum ws))) := by ring
  rw [hu_sq] at halg hquad_u
  linarith

/-- Bridge theorem from a verified `RatPair` Chebyshev dual certificate `(u_lo, u_hi, ts, ws)` to
the real lower bound `ratPairVal L ≤ (∑_{k=1}^n c_k) / (√a - 1)^2`. -/
theorem ratio_ge_of_chebyshevDualCert {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L u_lo u_hi : RatPair} {dropped kept : List ℕ} {ts ws : List RatPair}
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t)
    (h1_lo : 1 < ratPairVal u_lo) (h_ulo : ratPairVal u_lo ≤ Real.sqrt a)
    (h_uhi : Real.sqrt a ≤ ratPairVal u_hi) (hL : 0 < ratPairVal L)
    (hlen : ts.length = ws.length)
    (hts : ∀ t ∈ ts, 0 < t.2 ∧ -1 ≤ ratPairVal t ∧ ratPairVal t ≤ 1)
    (hws : ∀ w ∈ ws, 0 < w.2 ∧ 0 ≤ ratPairVal w)
    (hdrop : ∀ k ∈ dropped, ratPairVal (chebMoment k ts ws) = 1)
    (hkpt : ∀ k ∈ kept, ratPairVal (chebMoment k ts ws) ≤ 1)
    (hq_lo : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_lo) ^ 2 -
      2 * ratPairVal L * ratPairVal u_lo + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0)
    (hq_hi : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_hi) ^ 2 -
      2 * ratPairVal L * ratPairVal u_hi + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 :=
  ratio_ge_of_chebyshevDualCertNeg hn hc0 hc1
    (fun k hk ↦ by
      rcases hcov k hk with hd | hk' | hz
      · exact Or.inl hd
      · exact Or.inr (Or.inl hk')
      · exact Or.inr (Or.inr (Or.inr hz)))
    hkept (fun _ hk ↦ (List.not_mem_nil hk).elim) hpoly h1_lo h_ulo h_uhi hL hlen hts hws
    hdrop hkpt (fun _ hk ↦ (List.not_mem_nil hk).elim) hq_lo hq_hi

private lemma unpack_checkDualCert {L u_lo u_hi : RatPair} {dropped kept : List ℕ}
    {ts ws : List RatPair}
    (hcheck : checkDualCert L dropped kept (u_lo, u_hi, ts, ws) = true) :
    0 < u_lo.2 ∧ 0 < u_hi.2 ∧ 1 < ratPairVal u_lo ∧ ratPairVal u_lo ≤ ratPairVal u_hi ∧
      0 < ratPairVal L ∧ ts.length = ws.length ∧
      (∀ t ∈ ts, 0 < t.2 ∧ -1 ≤ ratPairVal t ∧ ratPairVal t ≤ 1) ∧
      (∀ w ∈ ws, 0 < w.2 ∧ 0 ≤ ratPairVal w) ∧
      (∀ k ∈ dropped, ratPairVal (chebMoment k ts ws) = 1) ∧
      (∀ k ∈ kept, ratPairVal (chebMoment k ts ws) ≤ 1) ∧
      ((ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_lo) ^ 2 -
        2 * ratPairVal L * ratPairVal u_lo + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0) ∧
      ((ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_hi) ^ 2 -
        2 * ratPairVal L * ratPairVal u_hi + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0) := by
  dsimp only [checkDualCert] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true] at hcheck
  rcases hcheck with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hL_den, hulo_den⟩, huhi_den⟩, hts_raw⟩, hws_raw⟩, h1_lo⟩, h_lohi⟩, hL⟩, hlen⟩,
      hdrop_raw⟩, hkpt_raw⟩, hq_lo_raw⟩, hq_hi_raw⟩
  have hts : ∀ t ∈ ts, 0 < t.2 ∧ -1 ≤ ratPairVal t ∧ ratPairVal t ≤ 1 := by
    intro t ht
    obtain ⟨⟨ht_den, h1⟩, h2⟩ := hts_raw t ht
    have hneg1 : ratPairVal (-1, 1) = -1 := by norm_num
    have hpos1 : ratPairVal (1, 1) = 1 := by norm_num
    exact ⟨ht_den, hneg1 ▸ rpLe_sound zero_lt_one ht_den h1,
      hpos1 ▸ rpLe_sound ht_den zero_lt_one h2⟩
  have hws : ∀ w ∈ ws, 0 < w.2 ∧ 0 ≤ ratPairVal w := by
    intro w hw
    obtain ⟨hw_den, h0⟩ := hws_raw w hw
    have hzero : ratPairVal (0, 1) = 0 := by norm_num
    exact ⟨hw_den, hzero ▸ rpLe_sound zero_lt_one hw_den h0⟩
  have hts_den := fun t ht ↦ (hts t ht).1
  have hws_den := fun w hw ↦ (hws w hw).1
  have h1_lo' : 1 < ratPairVal u_lo := by simpa using rpLt_sound zero_lt_one hulo_den h1_lo
  have h_lohi' : ratPairVal u_lo ≤ ratPairVal u_hi := rpLe_sound hulo_den huhi_den h_lohi
  have hL' : 0 < ratPairVal L := by simpa using rpLt_sound zero_lt_one hL_den hL
  have hdrop : ∀ k ∈ dropped, ratPairVal (chebMoment k ts ws) = 1 := by
    intro k hk
    simpa using rpEq_sound (chebMoment_pos_den k hts_den hws_den) zero_lt_one (hdrop_raw k hk)
  have hkpt : ∀ k ∈ kept, ratPairVal (chebMoment k ts ws) ≤ 1 := by
    intro k hk
    simpa using rpLe_sound (chebMoment_pos_den k hts_den hws_den) zero_lt_one (hkpt_raw k hk)
  have hc0_den : 0 < (ratSum ws).2 := ratSum_pos_den hws_den
  have hdot_den : 0 < (ratDot ws ts).2 := ratDot_pos_den hws_den hts_den
  have hc1_den : 0 < (rpSub (1, 1) (ratDot ws ts)).2 := rpSub_pos_den zero_lt_one hdot_den
  have hc1_val : ratPairVal (rpSub (1, 1) (ratDot ws ts)) = 1 - ratPairVal (ratDot ws ts) := by
    rw [ratPairVal_rpSub zero_lt_one hdot_den]; norm_num
  have hq_lo_val : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_lo) ^ 2 -
      2 * ratPairVal L * ratPairVal u_lo + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0 := by
    have h := rpLe_sound
      (rpAdd_pos_den (rpSub_pos_den (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den hulo_den hulo_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) hulo_den))
        (rpAdd_pos_den hL_den hc0_den)) zero_lt_one hq_lo_raw
    rw [ratPairVal_rpAdd (rpSub_pos_den (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den hulo_den hulo_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) hulo_den))
        (rpAdd_pos_den hL_den hc0_den),
      ratPairVal_rpSub (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den hulo_den hulo_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) hulo_den),
      ratPairVal_rpMul (rpSub_pos_den hL_den hc1_den) (rpMul_pos_den hulo_den hulo_den),
      ratPairVal_rpSub hL_den hc1_den, hc1_val,
      ratPairVal_rpMul hulo_den hulo_den,
      ratPairVal_rpMul (rpMul_pos_den zero_lt_one hL_den) hulo_den,
      ratPairVal_rpMul zero_lt_one hL_den,
      ratPairVal_rpAdd hL_den hc0_den] at h
    have h2 : ratPairVal (2, 1) = 2 := by norm_num
    have h0 : ratPairVal (0, 1) = 0 := by norm_num
    rw [h2, h0] at h
    linarith [show ratPairVal u_lo * ratPairVal u_lo = (ratPairVal u_lo) ^ 2 by ring]
  have hq_hi_val : (ratPairVal L - (1 - ratPairVal (ratDot ws ts))) * (ratPairVal u_hi) ^ 2 -
      2 * ratPairVal L * ratPairVal u_hi + (ratPairVal L + ratPairVal (ratSum ws)) ≤ 0 := by
    have h := rpLe_sound
      (rpAdd_pos_den (rpSub_pos_den (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den huhi_den huhi_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) huhi_den))
        (rpAdd_pos_den hL_den hc0_den)) zero_lt_one hq_hi_raw
    rw [ratPairVal_rpAdd (rpSub_pos_den (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den huhi_den huhi_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) huhi_den))
        (rpAdd_pos_den hL_den hc0_den),
      ratPairVal_rpSub (rpMul_pos_den (rpSub_pos_den hL_den hc1_den)
          (rpMul_pos_den huhi_den huhi_den))
        (rpMul_pos_den (rpMul_pos_den zero_lt_one hL_den) huhi_den),
      ratPairVal_rpMul (rpSub_pos_den hL_den hc1_den) (rpMul_pos_den huhi_den huhi_den),
      ratPairVal_rpSub hL_den hc1_den, hc1_val,
      ratPairVal_rpMul huhi_den huhi_den,
      ratPairVal_rpMul (rpMul_pos_den zero_lt_one hL_den) huhi_den,
      ratPairVal_rpMul zero_lt_one hL_den,
      ratPairVal_rpAdd hL_den hc0_den] at h
    have h2 : ratPairVal (2, 1) = 2 := by norm_num
    have h0 : ratPairVal (0, 1) = 0 := by norm_num
    rw [h2, h0] at h
    linarith [show ratPairVal u_hi * ratPairVal u_hi = (ratPairVal u_hi) ^ 2 by ring]
  exact ⟨hulo_den, huhi_den, h1_lo', h_lohi', hL', hlen, hts, hws, hdrop, hkpt, hq_lo_val,
    hq_hi_val⟩

/-- Soundness of `checkDualCert` on a single interval `[ratPairVal cert.1, ratPairVal cert.2.1]`
containing `√a`. -/
theorem ratio_ge_of_checkDualCert {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L : RatPair} {dropped kept : List ℕ} {cert : RatPair × RatPair × List RatPair × List RatPair}
    (hcheck : checkDualCert L dropped kept cert = true)
    (h_ulo : ratPairVal cert.1 ≤ Real.sqrt a) (h_uhi : Real.sqrt a ≤ ratPairVal cert.2.1)
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 := by
  rcases cert with ⟨u_lo, u_hi, ts, ws⟩
  obtain ⟨_, _, h1_lo', _, hL', hlen, hts, hws, hdrop, hkpt, hq_lo_val, hq_hi_val⟩ :=
    unpack_checkDualCert hcheck
  exact ratio_ge_of_chebyshevDualCert hn hc0 hc1 hcov hkept hpoly
    h1_lo' h_ulo h_uhi hL' hlen hts hws hdrop hkpt hq_lo_val hq_hi_val

/-- Soundness of `checkDualCertNeg` on a single interval `[ratPairVal cert.1, ratPairVal cert.2.1]`
containing `√a`, supporting sign-pruned indices `negSet` (`c k ≤ 0`). -/
theorem ratio_ge_of_checkDualCertNeg {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L : RatPair} {dropped kept negSet : List ℕ}
    {cert : RatPair × RatPair × List RatPair × List RatPair}
    (hcheck : checkDualCertNeg L dropped kept negSet cert = true)
    (h_ulo : ratPairVal cert.1 ≤ Real.sqrt a) (h_uhi : Real.sqrt a ≤ ratPairVal cert.2.1)
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ k ∈ negSet ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hneg : ∀ k ∈ negSet, c k ≤ 0)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 := by
  rcases cert with ⟨u_lo, u_hi, ts, ws⟩
  dsimp only [checkDualCertNeg] at hcheck
  rw [Bool.and_eq_true, List.all_eq_true] at hcheck
  obtain ⟨_, _, h1_lo', _, hL', hlen, hts, hws, hdrop, hkpt, hq_lo_val, hq_hi_val⟩ :=
    unpack_checkDualCert hcheck.1
  have hnegm : ∀ k ∈ negSet, 1 ≤ ratPairVal (chebMoment k ts ws) := fun k hk ↦ by
    simpa using rpLe_sound zero_lt_one
      (chebMoment_pos_den k (fun t ht ↦ (hts t ht).1) (fun w hw ↦ (hws w hw).1)) (hcheck.2 k hk)
  exact ratio_ge_of_chebyshevDualCertNeg hn hc0 hc1 hcov hkept hneg hpoly
    h1_lo' h_ulo h_uhi hL' hlen hts hws hdrop hkpt hnegm hq_lo_val hq_hi_val

/-- Soundness of `checkDualCertNeg` on an `a`-interval `[ratPairVal a_lo, ratPairVal a_hi]`
using computable `rpLe` square-endpoint checks. -/
theorem ratio_ge_of_checkDualCertNeg_Icc {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L a_lo a_hi : RatPair} {dropped kept negSet : List ℕ}
    {cert : RatPair × RatPair × List RatPair × List RatPair}
    (hcheck : checkDualCertNeg L dropped kept negSet cert = true)
    (halo : 0 < a_lo.2) (hahi : 0 < a_hi.2)
    (hsq_lo : rpLe (rpMul cert.1 cert.1) a_lo = true)
    (hsq_hi : rpLe a_hi (rpMul cert.2.1 cert.2.1) = true)
    (ha : a ∈ Set.Icc (ratPairVal a_lo) (ratPairVal a_hi))
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ k ∈ negSet ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hneg : ∀ k ∈ negSet, c k ≤ 0)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 := by
  rcases cert with ⟨u_lo, u_hi, ts, ws⟩
  have hchk0 := hcheck
  dsimp only [checkDualCertNeg] at hchk0
  rw [Bool.and_eq_true] at hchk0
  obtain ⟨hulo_den, huhi_den, h1_lo', h_lohi', _⟩ := unpack_checkDualCert hchk0.1
  have hu_lo : ratPairVal u_lo ≤ Real.sqrt a := by
    refine Real.le_sqrt_of_sq_le ?_
    have hfs := rpLe_sound (rpMul_pos_den hulo_den hulo_den) halo hsq_lo
    rw [ratPairVal_rpMul hulo_den hulo_den] at hfs
    have hsq : (ratPairVal u_lo) ^ 2 = ratPairVal u_lo * ratPairVal u_lo := by ring
    linarith [ha.1]
  have hu_hi : Real.sqrt a ≤ ratPairVal u_hi := by
    have huhi_nn : 0 ≤ ratPairVal u_hi := by linarith
    refine (Real.sqrt_le_left huhi_nn).mpr (ha.2.trans ?_)
    have hls := rpLe_sound hahi (rpMul_pos_den huhi_den huhi_den) hsq_hi
    rw [ratPairVal_rpMul huhi_den huhi_den] at hls
    have hsq : (ratPairVal u_hi) ^ 2 = ratPairVal u_hi * ratPairVal u_hi := by ring
    linarith
  exact ratio_ge_of_checkDualCertNeg hn hcheck hu_lo hu_hi hc0 hc1 hcov hkept hneg hpoly

/-- Computable last-element selector on certificate chains, exposed for kernel `decide`. -/
@[expose]
def lastCert :
    (RatPair × RatPair × List RatPair × List RatPair) →
    List (RatPair × RatPair × List RatPair × List RatPair) →
    (RatPair × RatPair × List RatPair × List RatPair)
  | c, [] => c
  | _, c' :: cs => lastCert c' cs

/-- Computable contiguity check ensuring no gaps occur between consecutive `[u_lo, u_hi]`
certificates in a chain. -/
@[expose]
def checkChainContig : List (RatPair × RatPair × List RatPair × List RatPair) → Bool
  | [] => false
  | [_] => true
  | c₁ :: c₂ :: rest => rpLe c₂.1 c₁.2.1 && checkChainContig (c₂ :: rest)

/-- Computable boolean verifier for a contiguous chain of `RatPair` Chebyshev dual certificates
covering `a ∈ [ratPairVal a_lo, ratPairVal a_hi]`. -/
@[expose]
def checkDualChain (L : RatPair) (dropped kept : List ℕ) (a_lo a_hi : RatPair)
    (certs : List (RatPair × RatPair × List RatPair × List RatPair)) : Bool :=
  match certs with
  | [] => false
  | first :: tail =>
    let last := lastCert first tail
    decide (0 < a_lo.2) && decide (0 < a_hi.2) &&
      rpLe (rpMul first.1 first.1) a_lo && rpLe a_hi (rpMul last.2.1 last.2.1) &&
      checkChainContig (first :: tail) && (first :: tail).all (checkDualCert L dropped kept)

private lemma lastCert_mem :
    ∀ (first : RatPair × RatPair × List RatPair × List RatPair)
      (tail : List (RatPair × RatPair × List RatPair × List RatPair)),
      lastCert first tail ∈ first :: tail
  | _c, [] => List.mem_singleton.mpr rfl
  | c, c' :: cs => List.mem_cons_of_mem c (lastCert_mem c' cs)

private lemma cert_pos_den_of_checkDualCert {L : RatPair} {dropped kept : List ℕ}
    {cert : RatPair × RatPair × List RatPair × List RatPair}
    (h : checkDualCert L dropped kept cert = true) :
    0 < cert.1.2 ∧ 0 < cert.2.1.2 := by
  dsimp only [checkDualCert] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.1.1.1.1.1.1.1.2⟩

private lemma exists_cert_covering :
    ∀ (first : RatPair × RatPair × List RatPair × List RatPair)
      (tail : List (RatPair × RatPair × List RatPair × List RatPair)) {u : ℝ},
      (∀ cert ∈ first :: tail, 0 < cert.1.2 ∧ 0 < cert.2.1.2) →
      checkChainContig (first :: tail) = true →
      ratPairVal first.1 ≤ u → u ≤ ratPairVal (lastCert first tail).2.1 →
      ∃ cert ∈ first :: tail, ratPairVal cert.1 ≤ u ∧ u ≤ ratPairVal cert.2.1
  | c, [], _, _, _, hlo, hhi => ⟨c, List.mem_singleton.mpr rfl, hlo, hhi⟩
  | c₁, c₂ :: rest, u, hden, hcontig, hlo, hhi => by
    dsimp only [checkChainContig] at hcontig
    rw [Bool.and_eq_true] at hcontig
    rcases le_or_gt u (ratPairVal c₁.2.1) with hu1 | hu1
    · exact ⟨c₁, List.mem_cons_self, hlo, hu1⟩
    · have hc2_den := (hden c₂ (List.mem_cons_of_mem c₁ List.mem_cons_self)).1
      have hc1_den := (hden c₁ List.mem_cons_self).2
      have hc2_le : ratPairVal c₂.1 ≤ u :=
        (rpLe_sound hc2_den hc1_den hcontig.1).trans hu1.le
      obtain ⟨cert, hmem, h1, h2⟩ := exists_cert_covering c₂ rest
        (fun cert hc ↦ hden cert (List.mem_cons_of_mem c₁ hc)) hcontig.2 hc2_le hhi
      exact ⟨cert, List.mem_cons_of_mem c₁ hmem, h1, h2⟩

/-- Soundness of `checkDualChain`: if `checkDualChain L dropped kept a_lo a_hi certs = true`, then
every Chebyshev polynomial sequence `c` feasible at
`a ∈ [ratPairVal a_lo, ratPairVal a_hi]` satisfies
`ratPairVal L ≤ (∑_{k=1}^n c_k) / (√a - 1)^2`. -/
theorem ratio_ge_of_chebyshevDualChain {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {c : ℕ → ℝ}
    {L a_lo a_hi : RatPair} {dropped kept : List ℕ}
    {certs : List (RatPair × RatPair × List RatPair × List RatPair)}
    (hcheck : checkDualChain L dropped kept a_lo a_hi certs = true)
    (ha : a ∈ Set.Icc (ratPairVal a_lo) (ratPairVal a_hi))
    (hc0 : c 0 = 1) (hc1 : c 1 = a)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept ∨ c k = 0)
    (hkept : ∀ k ∈ kept, 0 ≤ c k)
    (hpoly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range (n + 1), c k * (Polynomial.Chebyshev.T ℝ k).eval t) :
    ratPairVal L ≤ (∑ k ∈ Finset.Icc 1 n, c k) / (Real.sqrt a - 1) ^ 2 := by
  cases certs with
  | nil => simp [checkDualChain] at hcheck
  | cons first tail =>
    dsimp only [checkDualChain] at hcheck
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcheck
    rcases hcheck with ⟨⟨⟨⟨⟨halo_den, hahi_den⟩, hfirst_sq⟩, hlast_sq⟩, hcontig⟩, hall⟩
    set last := lastCert first tail
    have hden_all : ∀ cert ∈ first :: tail, 0 < cert.1.2 ∧ 0 < cert.2.1.2 :=
      fun cert hmem ↦ cert_pos_den_of_checkDualCert (hall cert hmem)
    have hfirst_den := (hden_all first List.mem_cons_self).1
    have hlast_den := (hden_all last (lastCert_mem first tail)).2
    have hlast_cert := hall last (lastCert_mem first tail)
    have hlast_pos : (0 : ℝ) ≤ ratPairVal last.2.1 := by
      dsimp only [checkDualCert] at hlast_cert
      simp only [Bool.and_eq_true] at hlast_cert
      have h1_lt : ratPairVal (1, 1) < ratPairVal last.1 :=
        rpLt_sound zero_lt_one (hden_all last (lastCert_mem first tail)).1
          hlast_cert.1.1.1.1.1.1.1.2
      have h1_le : ratPairVal last.1 ≤ ratPairVal last.2.1 :=
        rpLe_sound (hden_all last (lastCert_mem first tail)).1 hlast_den
          hlast_cert.1.1.1.1.1.1.2
      have h1_eq : ratPairVal (1, 1) = 1 := by norm_num
      linarith
    have hu_lo : ratPairVal first.1 ≤ Real.sqrt a := by
      refine Real.le_sqrt_of_sq_le ?_
      have hfs := rpLe_sound (rpMul_pos_den hfirst_den hfirst_den) halo_den hfirst_sq
      rw [ratPairVal_rpMul hfirst_den hfirst_den] at hfs
      have hsq : (ratPairVal first.1) ^ 2 = ratPairVal first.1 * ratPairVal first.1 := by ring
      linarith [ha.1]
    have hu_hi : Real.sqrt a ≤ ratPairVal last.2.1 := by
      refine (Real.sqrt_le_left hlast_pos).mpr (ha.2.trans ?_)
      have hls := rpLe_sound hahi_den (rpMul_pos_den hlast_den hlast_den) hlast_sq
      rw [ratPairVal_rpMul hlast_den hlast_den] at hls
      have hsq : (ratPairVal last.2.1) ^ 2 = ratPairVal last.2.1 * ratPairVal last.2.1 := by ring
      linarith
    obtain ⟨cert, hmem, hc_lo, hc_hi⟩ :=
      exists_cert_covering first tail hden_all hcontig hu_lo hu_hi
    exact ratio_ge_of_checkDualCert hn (hall cert hmem) hc_lo hc_hi hc0 hc1 hcov hkept hpoly

private theorem checkDualChain_smoke_test :
    checkDualChain (1744961293, 50000000) [2, 3, 4] []
      (15597515, 10000000) (16447331, 10000000)
      [((12489001, 10000000), (12824871, 10000000),
        [(-1, 1), (-250000001, 500000000), (-249999987, 500000000)],
        [(4394531285156241320312629749999903312497971999997803,
            1464843761718747039062527000000329062498985999997803),
          (152343743398437568656250000000000000000000000,
            41015623195312510937500187249999476749998817),
          (11718750039062500031250000000000000000000000,
            41015625492187419062500432250010942750015379)])] = true := by
  decide

end Papers.arxiv_2411_01385

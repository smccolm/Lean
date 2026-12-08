module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bhargavi Jonnadula, Jon Keating, Francesco
   Mezzadri, "On the moments of characteristic polynomials", arXiv:2106.11743,
   https://arxiv.org/abs/2106.11743, DOI: https://doi.org/10.1017/S0017089522000258. Original
   paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_11743.LowWeightDet

import Mathlib.Tactic.LinearCombination

/-!
# Weight-6 Rectangular Hermite Determinant Evaluations and Prefix-Shifted Block Lemmas

This module proves:
1. A general `r`-prefix shifted half-factorial block determinant formula
   `Papers.arxiv_2106_11743.invEvenHalfFactorial_blockDet_prefix_shift` and its shift-factor
   evaluations `Papers.arxiv_2106_11743.prefixShiftFactor_*`.
2. Master cutoff determinant evaluations `rectHermiteBoxDet_{even,odd}_of_cutoff`,
   `rectHermiteBoxDet_cutoff_pair`, and `parity_evenCols_card_ne_of_cutoff`.
3. Bounded-part Young diagram enumeration (`boundedParts`, `sum_subdiagrams_filter_card_eq`) and
   Frobenius hook-dimension evaluation (`finrank_spechtModule_div_factorial_ofRowLens`,
   `listHookNum`, `listHookDen`).
4. Exact evaluations `rectHermiteBoxDet_<shape>_{even,odd}` for all 11 partitions of $6$ and
   weighted sums `rectHermiteBoxDet_weight_six_sum_{even,odd}` (eqs. (4.14)–(4.15) at $t^6$).

All declarations are proved under standard Lean axioms.

## Source correspondence

* `moments_v7.tex`:
  - Section 4.2, eqs. (4.14)–(4.15) (`\label{eq:moments_t_exp}`, lines 527–538):
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_six_sum_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_six_sum_odd`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### General $r$-prefix shifted half-factorial block determinant -/

section PrefixShift

/-- Rational prefix-shift Vandermonde factor for shift tuple `d : Fin r → ℕ`. -/
def prefixShiftFactor {r : ℕ} (d : Fin r → ℕ) (a p : ℕ) : ℚ :=
  ((∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
    (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (((j : ℚ) - (d j : ℚ)) - ((i : ℚ) - (d i : ℚ)))) *
    (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((p : ℚ) - (i : ℚ) + (t : ℚ)))) /
    ((∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) *
      (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((r : ℚ) - (i : ℚ) + (t : ℚ))))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.prefixShiftFactor`. -/
theorem prefixShiftFactor_def {r : ℕ} (d : Fin r → ℕ) (a p : ℕ) :
    prefixShiftFactor d a p =
      ((∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
        (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (((j : ℚ) - (d j : ℚ)) - ((i : ℚ) - (d i : ℚ)))) *
        (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((p : ℚ) - (i : ℚ) + (t : ℚ)))) /
        ((∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) *
          (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((r : ℚ) - (i : ℚ) + (t : ℚ)))) := by rfl

private lemma prod_filter_lt_eq {r p : ℕ} (hr : r ≤ p) (g : Fin p → ℚ) :
    (∏ c ∈ Finset.univ.filter (fun c : Fin p ↦ c.1 < r), g c) =
      ∏ i : Fin r, g (Fin.castLE hr i) :=
  Finset.prod_bij (fun c hc ↦ ⟨c.1, (Finset.mem_filter.mp hc).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
    (fun i _ ↦ ⟨Fin.castLE hr i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩)
    (fun _ _ ↦ rfl)

private lemma prod_Ico_shift_telescope (r p i d : ℕ) (hrp : r ≤ p) :
    (∏ t ∈ Finset.range d, ((r : ℚ) - i + t)) * ∏ j ∈ Finset.Ico r p, ((j : ℚ) - i + d) =
      (∏ t ∈ Finset.range d, ((p : ℚ) - i + t)) * ∏ j ∈ Finset.Ico r p, ((j : ℚ) - i) := by
  rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
  have hp : (p : ℚ) = (r : ℚ) + ((p - r : ℕ) : ℚ) := by
    exact_mod_cast (Nat.add_sub_of_le hrp).symm
  rw [Finset.prod_congr rfl (fun x _ ↦ show (((r + x : ℕ) : ℚ) - i + d) =
        (r : ℚ) - i + ((d + x : ℕ) : ℚ) by push_cast; ring),
    Finset.prod_congr rfl (fun t _ ↦ show ((p : ℚ) - i + t) =
        (r : ℚ) - i + (((p - r) + t : ℕ) : ℚ) by rw [hp]; push_cast; ring),
    Finset.prod_congr rfl (fun x _ ↦ show (((r + x : ℕ) : ℚ) - i) =
        (r : ℚ) - i + x by push_cast; ring),
    ← Finset.prod_range_add (fun s ↦ (r : ℚ) - i + s) d (p - r),
    mul_comm (∏ t ∈ Finset.range d, _),
    ← Finset.prod_range_add (fun s ↦ (r : ℚ) - i + s) (p - r) d, Nat.add_comm d (p - r)]

private lemma prod_Ioi_split_prefix {r p : ℕ} (hr : r ≤ p) (f : Fin p → Fin p → ℚ) :
    (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, f i j) =
      (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, f (Fin.castLE hr i) (Fin.castLE hr j)) *
        (∏ i : Fin r, ∏ j ∈ Finset.Ico r p,
          if h : j < p then f (Fin.castLE hr i) ⟨j, h⟩ else 1) *
        (∏ i ∈ Finset.univ.filter (fun c : Fin p ↦ r ≤ c.1), ∏ j ∈ Finset.Ioi i, f i j) := by
  have houter := Finset.prod_filter_mul_prod_filter_not Finset.univ
    (fun i : Fin p ↦ i.1 < r) (fun i : Fin p ↦ ∏ j ∈ Finset.Ioi i, f i j)
  simp only [not_lt] at houter; rw [← houter]; congr 1
  rw [prod_filter_lt_eq hr, ← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hinner := Finset.prod_filter_mul_prod_filter_not (Finset.Ioi (Fin.castLE hr i))
    (fun j : Fin p ↦ j.1 < r) (fun j : Fin p ↦ f (Fin.castLE hr i) j)
  simp only [not_lt] at hinner; rw [← hinner]; congr 1
  · exact Finset.prod_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ hj ↦ Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (Fin.lt_def.mp
        (Finset.mem_Ioi.mp (Finset.mem_filter.mp hj).1))))
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun b hb ↦ ⟨Fin.castLE hr b, Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr
        (Fin.mk_lt_mk.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hb))), b.isLt⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  · exact Finset.prod_bij (fun j _ ↦ j.1)
      (fun j hj ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Ioi.mpr (Fin.mk_lt_mk.mpr (lt_of_lt_of_le i.isLt
          (Finset.mem_Ico.mp hj).1)), (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
      (fun j _ ↦ by simp [j.isLt])

/-- General `r`-prefix shifted half-factorial block determinant evaluation for `r ≤ p`. -/
theorem invEvenHalfFactorial_blockDet_prefix_shift (r a p : ℕ) (hr : r ≤ p) (d : Fin r → ℕ) :
    (Matrix.of fun row col : Fin p ↦
        invEvenHalfFactorial (2 * ((if h : col.1 < r then (a : ℤ) + col.1 - d ⟨col.1, h⟩
          else (a : ℤ) + col.1) - row.1))).det =
      prefixShiftFactor d a p * ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  rw [prefixShiftFactor_def]
  by_cases hneg : ∃ i : Fin r, a + i.1 < d i
  · obtain ⟨i, hi⟩ := hneg
    rw [invEvenHalfFactorial_blockDet_of_neg (s := fun col : Fin p ↦ if h : col.1 < r
        then (a : ℤ) + col.1 - d ⟨col.1, h⟩ else (a : ℤ) + col.1)
        ⟨Fin.castLE hr i, by simp [i.isLt]; omega⟩,
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Nat.descFactorial_of_lt hi])]; simp
  · push Not at hneg
    let u : Fin p → ℕ := fun col ↦ if h : col.1 < r then a + col.1 - d ⟨col.1, h⟩ else a + col.1
    have hu_eq (col : Fin p) : (if h : col.1 < r then (a : ℤ) + col.1 - d ⟨col.1, h⟩
        else (a : ℤ) + col.1) = (u col : ℤ) := by
      dsimp only [u]; split_ifs with h
      · have hd : d ⟨col.1, h⟩ ≤ a + col.1 := hneg ⟨col.1, h⟩; omega
      · omega
    simp_rw [hu_eq]
    rw [invEvenHalfFactorial_blockDet_of_nonneg, ← invEvenHalfFactorial_blockDet_base a p,
      invEvenHalfFactorial_blockDet_of_nonneg]
    have hdesc : (∏ i : Fin r, (((a + i.1 - d i)! : ℚ)⁻¹)) =
        (∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
          ∏ i : Fin r, (((a + i.1)! : ℚ)⁻¹) := by
      rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hmQ : ((a + i.1 - d i)! : ℚ) * ((a + i.1).descFactorial (d i) : ℚ) =
          ((a + i.1)! : ℚ) := by exact_mod_cast Nat.factorial_mul_descFactorial (hneg i)
      have h1 : ((a + i.1 - d i)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2 : ((a + i.1)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [h1, h2]; rw [← hmQ]
    have hhead_fac : (∏ c ∈ Finset.univ.filter (fun c : Fin p ↦ c.1 < r), ((u c)! : ℚ)⁻¹) =
        (∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
          ∏ c ∈ Finset.univ.filter (fun c : Fin p ↦ c.1 < r), (((a + c.1)! : ℚ)⁻¹) := by
      rw [prod_filter_lt_eq hr, prod_filter_lt_eq hr]
      simpa [u, Fin.val_castLE, Fin.isLt] using hdesc
    have htail_fac :
        (∏ c ∈ Finset.univ.filter (fun c : Fin p ↦ ¬ c.1 < r), ((u c)! : ℚ)⁻¹) =
          ∏ c ∈ Finset.univ.filter (fun c : Fin p ↦ ¬ c.1 < r), (((a + c.1)! : ℚ)⁻¹) :=
      Finset.prod_congr rfl fun c hc ↦ by simp [u, (Finset.mem_filter.mp hc).2]
    have hfac : (∏ col : Fin p, ((u col)! : ℚ)⁻¹) =
        (∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
          ∏ col : Fin p, (((a + col.1)! : ℚ)⁻¹) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin p ↦ c.1 < r)
          (fun c ↦ ((u c)! : ℚ)⁻¹),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun c : Fin p ↦ c.1 < r)
          (fun c ↦ (((a + c.1)! : ℚ)⁻¹)), hhead_fac, htail_fac]; ring
    let f₁ : Fin p → Fin p → ℚ := fun i j ↦ (u j : ℚ) - (u i : ℚ)
    let f₀ : Fin p → Fin p → ℚ := fun i j ↦ ((a + j.1 : ℕ) : ℚ) - ((a + i.1 : ℕ) : ℚ)
    have htail_eq :
        (∏ i ∈ Finset.univ.filter (fun c : Fin p ↦ r ≤ c.1), ∏ j ∈ Finset.Ioi i, f₁ i j) =
          ∏ i ∈ Finset.univ.filter (fun c : Fin p ↦ r ≤ c.1), ∏ j ∈ Finset.Ioi i, f₀ i j :=
      Finset.prod_congr rfl fun i hi ↦ Finset.prod_congr rfl fun j hj ↦ by
        have hir : ¬ i.1 < r := not_lt.mpr (Finset.mem_filter.mp hi).2
        have hjr : ¬ j.1 < r := not_lt.mpr
          ((Finset.mem_filter.mp hi).2.trans (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)).le)
        simp [f₁, f₀, u, hir, hjr]
    have hprefix_eq : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          f₁ (Fin.castLE hr i) (Fin.castLE hr j)) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (((j : ℚ) - (d j : ℚ)) - ((i : ℚ) - (d i : ℚ))) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ by
        simp only [f₁, u, Fin.val_castLE, i.isLt, j.isLt, ↓reduceDIte, Fin.eta]
        push_cast [hneg i, hneg j]; ring
    have hprefix₀_eq : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
          f₀ (Fin.castLE hr i) (Fin.castLE hr j)) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ)) :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ _ ↦ by simp [f₀]
    have hcross₁ : (∏ i : Fin r, ∏ j ∈ Finset.Ico r p,
          if h : j < p then f₁ (Fin.castLE hr i) ⟨j, h⟩ else 1) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ico r p, ((j : ℚ) - (i : ℚ) + (d i : ℚ)) :=
      Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ by
        have hjp := (Finset.mem_Ico.mp hj).2
        have hjr : ¬ j < r := not_lt.mpr (Finset.mem_Ico.mp hj).1
        simp only [hjp, ↓reduceDIte, f₁, u, Fin.val_castLE, i.isLt, hjr, Fin.eta]
        push_cast [hneg i]; ring
    have hcross₀ : (∏ i : Fin r, ∏ j ∈ Finset.Ico r p,
          if h : j < p then f₀ (Fin.castLE hr i) ⟨j, h⟩ else 1) =
        ∏ i : Fin r, ∏ j ∈ Finset.Ico r p, ((j : ℚ) - (i : ℚ)) :=
      Finset.prod_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun _ hj ↦ by
        simp [(Finset.mem_Ico.mp hj).2, f₀]
    have htel : (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((r : ℚ) - (i : ℚ) + (t : ℚ))) *
            (∏ i : Fin r, ∏ j ∈ Finset.Ico r p, ((j : ℚ) - (i : ℚ) + (d i : ℚ))) =
          (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((p : ℚ) - (i : ℚ) + (t : ℚ))) *
            (∏ i : Fin r, ∏ j ∈ Finset.Ico r p, ((j : ℚ) - (i : ℚ))) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ prod_Ico_shift_telescope r p i.1 (d i) hr
    have hden1 : (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ by
        linarith [(Nat.cast_lt.mpr (Fin.lt_def.mp (Finset.mem_Ioi.mp hj)) : (i : ℚ) < j)]
    have hden2 : (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((r : ℚ) - (i : ℚ) + (t : ℚ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun t _ ↦ by
        linarith [(Nat.cast_lt.mpr i.isLt : (i : ℚ) < r), (Nat.cast_nonneg t : (0 : ℚ) ≤ t)]
    have hv_rel : (Matrix.vandermonde (fun col : Fin p ↦ (u col : ℚ))).det *
            ((∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) *
              (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((r : ℚ) - (i : ℚ) + (t : ℚ)))) =
          (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, (((j : ℚ) - (d j : ℚ)) - ((i : ℚ) - (d i : ℚ)))) *
            (∏ i : Fin r, ∏ t ∈ Finset.range (d i), ((p : ℚ) - (i : ℚ) + (t : ℚ))) *
            (Matrix.vandermonde (fun col : Fin p ↦ ((a + col.1 : ℕ) : ℚ))).det := by
      rw [Matrix.det_vandermonde, Matrix.det_vandermonde]
      change (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, f₁ i j) * _ =
        _ * (∏ i : Fin p, ∏ j ∈ Finset.Ioi i, f₀ i j)
      rw [prod_Ioi_split_prefix hr f₁, prod_Ioi_split_prefix hr f₀,
        htail_eq, hprefix_eq, hprefix₀_eq, hcross₁, hcross₀]
      linear_combination (∏ i : Fin r, ∏ j ∈ Finset.Ioi i,
        (((j : ℚ) - (d j : ℚ)) - ((i : ℚ) - (d i : ℚ)))) *
        (∏ i ∈ Finset.univ.filter (fun c : Fin p ↦ r ≤ c.1), ∏ j ∈ Finset.Ioi i, f₀ i j) *
        (∏ i : Fin r, ∏ j ∈ Finset.Ioi i, ((j : ℚ) - (i : ℚ))) * htel
    rw [hfac, eq_comm, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hden1 hden2), eq_comm]
    linear_combination (∏ i : Fin r, ((a + i.1).descFactorial (d i) : ℚ)) *
      (∏ col : Fin p, (((a + col.1)! : ℚ)⁻¹)) * hv_rel

private lemma descFactorial_cast_rat (n d : ℕ) :
    (n.descFactorial d : ℚ) = ∏ t ∈ Finset.range d, ((n : ℚ) - t) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.descFactorial_succ, Finset.prod_range_succ, Nat.cast_mul, ih]
    rcases le_or_gt d n with h | h
    · push_cast [h]; ring
    · have h0 : (∏ t ∈ Finset.range d, ((n : ℚ) - t)) = 0 := by
        rw [← ih, Nat.descFactorial_of_lt h]; simp
      simp [h0]

private lemma ioi2_1 : Finset.Ioi (1 : Fin 2) = ∅ := by decide
private lemma ioi3_1 : Finset.Ioi (1 : Fin 3) = {2} := by decide
private lemma ioi3_2 : Finset.Ioi (2 : Fin 3) = ∅ := by decide

/-- Empty prefix-shift factor (`d : Fin 0 → ℕ`) equals `1`. -/
@[simp] theorem prefixShiftFactor_nil (d : Fin 0 → ℕ) (a p : ℕ) :
    prefixShiftFactor d a p = 1 := by simp [prefixShiftFactor_def]
/-- Prefix-shift factor for `d = ![1]`. -/
theorem prefixShiftFactor_one (a p : ℕ) : prefixShiftFactor ![1] a p = (a : ℚ) * p := by
  rw [prefixShiftFactor_def]; simp
/-- Prefix-shift factor for `d = ![2]`. -/
theorem prefixShiftFactor_two (a p : ℕ) :
    prefixShiftFactor ![2] a p = (1 / 2 : ℚ) * a * (a - 1) * p * (p + 1) := by
  rw [prefixShiftFactor_def]; simp_rw [descFactorial_cast_rat]
  simp [Finset.prod_range_succ]; norm_num; ring
/-- Prefix-shift factor for `d = ![3]`. -/
theorem prefixShiftFactor_three (a p : ℕ) :
    prefixShiftFactor ![3] a p = (1 / 6 : ℚ) * a * (a - 1) * (a - 2) * p * (p + 1) * (p + 2) := by
  rw [prefixShiftFactor_def]; simp_rw [descFactorial_cast_rat]
  simp [Finset.prod_range_succ]; norm_num; ring
/-- Prefix-shift factor for `d = ![4]`. -/
theorem prefixShiftFactor_four (a p : ℕ) : prefixShiftFactor ![4] a p =
    (1 / 24 : ℚ) * a * (a - 1) * (a - 2) * (a - 3) * p * (p + 1) * (p + 2) * (p + 3) := by
  rw [prefixShiftFactor_def]; simp_rw [descFactorial_cast_rat]
  simp [Finset.prod_range_succ]; norm_num; ring
/-- Prefix-shift factor for `d = ![1, 1]`. -/
theorem prefixShiftFactor_one_one (a p : ℕ) :
    prefixShiftFactor ![1, 1] a p = (1 / 2 : ℚ) * a * (a + 1) * p * (p - 1) := by
  rw [prefixShiftFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp [Fin.prod_univ_two, ioi2_1]; ring
/-- Prefix-shift factor for `d = ![2, 1]`. -/
theorem prefixShiftFactor_two_one (a p : ℕ) : prefixShiftFactor ![2, 1] a p =
    (1 / 3 : ℚ) * a * (a - 1) * (a + 1) * p * (p - 1) * (p + 1) := by
  rw [prefixShiftFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp_rw [descFactorial_cast_rat]
  simp [Fin.prod_univ_two, Finset.prod_range_succ, ioi2_1]; norm_num; ring
/-- Prefix-shift factor for `d = ![2, 2]`. -/
theorem prefixShiftFactor_two_two (a p : ℕ) : prefixShiftFactor ![2, 2] a p =
    (1 / 12 : ℚ) * a ^ 2 * (a - 1) * (a + 1) * p ^ 2 * (p - 1) * (p + 1) := by
  rw [prefixShiftFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp_rw [descFactorial_cast_rat]
  simp [Fin.prod_univ_two, Finset.prod_range_succ, ioi2_1]; norm_num; ring
/-- Prefix-shift factor for `d = ![3, 1]`. -/
theorem prefixShiftFactor_three_one (a p : ℕ) : prefixShiftFactor ![3, 1] a p =
    (1 / 8 : ℚ) * a * (a - 1) * (a - 2) * (a + 1) * p * (p - 1) * (p + 1) * (p + 2) := by
  rw [prefixShiftFactor_def, Fin.prod_univ_two, Fin.prod_univ_two]
  simp_rw [descFactorial_cast_rat]
  simp [Fin.prod_univ_two, Finset.prod_range_succ, ioi2_1]; norm_num; ring
/-- Prefix-shift factor for `d = ![1, 1, 1]`. -/
theorem prefixShiftFactor_one_one_one (a p : ℕ) : prefixShiftFactor ![1, 1, 1] a p =
    (1 / 6 : ℚ) * a * (a + 1) * (a + 2) * p * (p - 1) * (p - 2) := by
  rw [prefixShiftFactor_def]; simp [Fin.prod_univ_three, ioi3_1, ioi3_2]; norm_num; ring
/-- Prefix-shift factor for `d = ![2, 1, 1]`. -/
theorem prefixShiftFactor_two_one_one (a p : ℕ) : prefixShiftFactor ![2, 1, 1] a p =
    (1 / 8 : ℚ) * a * (a - 1) * (a + 1) * (a + 2) * p * (p - 2) * (p - 1) * (p + 1) := by
  rw [prefixShiftFactor_def]; simp_rw [descFactorial_cast_rat]
  simp [Fin.prod_univ_three, Finset.prod_range_succ, ioi3_1, ioi3_2]; norm_num; ring
/-- Prefix-shift factor for `d = ![1, 1, 1, 1]`. -/
theorem prefixShiftFactor_one_one_one_one (a p : ℕ) : prefixShiftFactor ![1, 1, 1, 1] a p =
    (1 / 24 : ℚ) * a * (a + 1) * (a + 2) * (a + 3) * p * (p - 3) * (p - 2) * (p - 1) := by
  rw [prefixShiftFactor_def]
  simp [Fin.prod_univ_four, Fin.prod_univ_three, show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide, show Finset.Ioi (3 : Fin 4) = ∅ by decide]
  norm_num; ring

end PrefixShift

/-! ### Master cutoff rectangular Hermite determinant theorems -/

section CutoffMaster

private lemma parity_col_perm_of_maps {p : ℕ} {ν : Fin (2 * p) → ℕ}
    (fE fO : Fin p → Fin (2 * p)) (hfE : StrictMono fE) (hfO : StrictMono fO)
    (hEmem : ∀ a : Fin p, fE a ∈ rectHermiteEvenCols p ν)
    (hOmem : ∀ a : Fin p, fO a ∈ rectHermiteOddCols p ν) (π : Equiv.Perm (Fin (2 * p)))
    (hπE : ∀ a : Fin p, π (rectHermiteRowEquiv p (Sum.inl a)) = fE a)
    (hπO : ∀ a : Fin p, π (rectHermiteRowEquiv p (Sum.inr a)) = fO a) :
    (rectHermiteEvenCols p ν).card = p ∧ ∀ he : (rectHermiteEvenCols p ν).card = p,
      ((rectHermiteEvenCols p ν).orderEmbOfFin he : Fin p → Fin (2 * p)) = fE ∧
        ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
            Fin p → Fin (2 * p)) = fO ∧ rectHermiteColPerm p ν he = π := by
  have hcE : p ≤ (rectHermiteEvenCols p ν).card := by
    have hsub : Finset.image fE Finset.univ ⊆ rectHermiteEvenCols p ν := fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩; exact hEmem a
    simpa [Finset.card_image_of_injective _ hfE.injective] using Finset.card_le_card hsub
  have hcO : p ≤ (rectHermiteOddCols p ν).card := by
    have hsub : Finset.image fO Finset.univ ⊆ rectHermiteOddCols p ν := fun _ hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨a, _, rfl⟩; exact hOmem a
    simpa [Finset.card_image_of_injective _ hfO.injective] using Finset.card_le_card hsub
  have he : (rectHermiteEvenCols p ν).card = p := by
    have := rectHermiteEvenCols_card_add_oddCols_card p ν; omega
  refine ⟨he, fun he' ↦ ?_⟩
  have hE := (Finset.orderEmbOfFin_unique he' hEmem hfE).symm
  have hO := (Finset.orderEmbOfFin_unique (rectHermiteOddCols_card_eq he') hOmem hfO).symm
  refine ⟨hE, hO, ?_⟩; ext j; obtain ⟨x, rfl⟩ := (rectHermiteRowEquiv p).surjective j
  rcases x with a | a
  · rw [rectHermiteColPerm_even, hE, hπE]
  · rw [rectHermiteColPerm_odd, hO, hπO]

private lemma strictMono_cutoff {q p : ℕ} (hq : q ≤ p) (f₀ : Fin q → Fin (2 * q))
    (hf₀ : StrictMono f₀) (δ : ℕ) (hδ : δ ≤ 1) :
    StrictMono (fun a : Fin p ↦
      (if h : a.1 < q then ⟨(f₀ ⟨a.1, h⟩).1,
        Nat.lt_of_lt_of_le (f₀ ⟨a.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
      else ⟨2 * a.1 + δ, by omega⟩ : Fin (2 * p))) := by
  intro a b hab; dsimp only; split_ifs with ha hb1 hb2
  · exact Fin.mk_lt_mk.mpr (hf₀ (Fin.mk_lt_mk.mpr hab))
  · have := (f₀ ⟨a.1, ha⟩).isLt; exact Fin.mk_lt_mk.mpr (by omega)
  · exact False.elim (ha ((Fin.lt_def.mp hab).trans hb2))
  · exact Fin.mk_lt_mk.mpr (by omega)

private lemma parity_cols_of_cutoff {q p : ℕ} (hq : q ≤ p) (ν₀ : ℕ → ℕ)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0) (fE₀ fO₀ : Fin q → Fin (2 * q))
    (hfE₀ : StrictMono fE₀) (hfO₀ : StrictMono fO₀)
    (hEmem₀ : ∀ a : Fin q, Even (((fE₀ a).1 : ℤ) - (ν₀ (fE₀ a).1 : ℤ)))
    (hOmem₀ : ∀ a : Fin q, ¬ Even (((fO₀ a).1 : ℤ) - (ν₀ (fO₀ a).1 : ℤ)))
    (τ : Equiv.Perm (Fin (2 * q)))
    (hτE : ∀ a : Fin q, τ ⟨2 * a.1, Nat.mul_lt_mul_of_pos_left a.isLt two_pos⟩ = fE₀ a)
    (hτO : ∀ a : Fin q, τ ⟨2 * a.1 + 1, Nat.lt_of_lt_of_le
      (Nat.lt_succ_self (2 * a.1 + 1)) (Nat.mul_le_mul_left 2 a.isLt)⟩ = fO₀ a) :
    (rectHermiteEvenCols p (fun k ↦ ν₀ k.1)).card = p ∧
      ∀ he : (rectHermiteEvenCols p (fun k ↦ ν₀ k.1)).card = p,
        ((rectHermiteEvenCols p (fun k ↦ ν₀ k.1)).orderEmbOfFin he : Fin p → Fin (2 * p)) =
            (fun a ↦ if h : a.1 < q then ⟨(fE₀ ⟨a.1, h⟩).1,
              Nat.lt_of_lt_of_le (fE₀ ⟨a.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
              else ⟨2 * a.1, by omega⟩) ∧
          ((rectHermiteOddCols p (fun k ↦ ν₀ k.1)).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
              Fin p → Fin (2 * p)) =
            (fun a ↦ if h : a.1 < q then ⟨(fO₀ ⟨a.1, h⟩).1,
              Nat.lt_of_lt_of_le (fO₀ ⟨a.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
              else ⟨2 * a.1 + 1, by omega⟩) ∧
          Equiv.Perm.sign (rectHermiteColPerm p (fun k ↦ ν₀ k.1) he) = Equiv.Perm.sign τ := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ ν₀ k.1
  let fE : Fin p → Fin (2 * p) := fun a ↦
    if h : a.1 < q then ⟨(fE₀ ⟨a.1, h⟩).1,
      Nat.lt_of_lt_of_le (fE₀ ⟨a.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
    else ⟨2 * a.1 + 0, by omega⟩
  let fO : Fin p → Fin (2 * p) := fun a ↦
    if h : a.1 < q then ⟨(fO₀ ⟨a.1, h⟩).1,
      Nat.lt_of_lt_of_le (fO₀ ⟨a.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
    else ⟨2 * a.1 + 1, by omega⟩
  let e : Fin (2 * q) ⊕ Fin (2 * (p - q)) ≃ Fin (2 * p) :=
    { toFun := Sum.elim (fun x ↦ ⟨x.1, by omega⟩) (fun y ↦ ⟨2 * q + y.1, by omega⟩)
      invFun := fun k ↦
        if h : k.1 < 2 * q then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - 2 * q, by omega⟩
      left_inv := fun x ↦ by rcases x with x | y <;> [simp [x.isLt]; simp]
      right_inv := fun k ↦ by by_cases h : k.1 < 2 * q <;> [simp [h]; (ext; simp [h]; omega)] }
  have hres := parity_col_perm_of_maps (ν := ν) fE fO (strictMono_cutoff hq fE₀ hfE₀ 0 (by omega))
    (strictMono_cutoff hq fO₀ hfO₀ 1 le_rfl)
    (fun a ↦ mem_rectHermiteEvenCols.mpr <| by
      dsimp only [fE, ν]; split_ifs with ha
      · simpa using hEmem₀ ⟨a.1, ha⟩
      · simp only [hge (2 * a.1 + 0) (by omega), Nat.cast_zero, sub_zero, Int.even_natCast]
        exact even_two_mul _)
    (fun a ↦ mem_rectHermiteOddCols.mpr <| by
      dsimp only [fO, ν]; split_ifs with ha
      · simpa using hOmem₀ ⟨a.1, ha⟩
      · simp only [hge (2 * a.1 + 1) (by omega), Nat.cast_zero, sub_zero, Int.even_natCast]
        exact Nat.not_even_iff_odd.mpr ⟨a.1, by simp⟩)
    (e.permCongr (Equiv.Perm.sumCongr τ 1))
    (fun a ↦ by
      simp only [Equiv.permCongr_apply]
      have hinl : (rectHermiteRowEquiv p (Sum.inl a)).1 = 2 * a.1 := rectHermiteRowEquiv_inl p a
      change e (Equiv.Perm.sumCongr τ 1 (if h : (rectHermiteRowEquiv p (Sum.inl a)).1 < 2 * q
        then Sum.inl ⟨(rectHermiteRowEquiv p (Sum.inl a)).1, h⟩
        else Sum.inr ⟨(rectHermiteRowEquiv p (Sum.inl a)).1 - 2 * q, by omega⟩)) = fE a
      simp_rw [hinl]
      dsimp only [e, fE]; by_cases ha : a.1 < q
      · have hq2 : 2 * a.1 < 2 * q := by omega
        simp only [hq2, ↓reduceDIte, Equiv.Perm.sumCongr_apply, Sum.map_inl, ha]
        exact Fin.ext (congrArg (@Fin.val (2 * q)) (hτE ⟨a.1, ha⟩))
      · have hq2 : ¬ 2 * a.1 < 2 * q := by omega
        simp only [hq2, ↓reduceDIte, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
          ha]; ext; simp; omega)
    (fun a ↦ by
      simp only [Equiv.permCongr_apply]
      have hinr : (rectHermiteRowEquiv p (Sum.inr a)).1 = 2 * a.1 + 1 :=
        rectHermiteRowEquiv_inr p a
      change e (Equiv.Perm.sumCongr τ 1 (if h : (rectHermiteRowEquiv p (Sum.inr a)).1 < 2 * q
        then Sum.inl ⟨(rectHermiteRowEquiv p (Sum.inr a)).1, h⟩
        else Sum.inr ⟨(rectHermiteRowEquiv p (Sum.inr a)).1 - 2 * q, by omega⟩)) = fO a
      simp_rw [hinr]
      dsimp only [e, fO]; by_cases ha : a.1 < q
      · have hq2 : 2 * a.1 + 1 < 2 * q := by omega
        simp only [hq2, ↓reduceDIte, Equiv.Perm.sumCongr_apply, Sum.map_inl, ha]
        exact Fin.ext (congrArg (@Fin.val (2 * q)) (hτO ⟨a.1, ha⟩))
      · have hq2 : ¬ 2 * a.1 + 1 < 2 * q := by omega
        simp only [hq2, ↓reduceDIte, Equiv.Perm.sumCongr_apply, Sum.map_inr, Equiv.Perm.one_apply,
          ha]; ext; simp; omega)
  refine ⟨hres.1, fun he ↦ ?_⟩; rcases hres.2 he with ⟨h1, h2, h3⟩
  exact ⟨h1, h2, by
    rw [h3, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_one, mul_one]⟩

private lemma cutoff_block_entry {q rX p δ rowOff : ℕ} (hq : q ≤ p) (hrX : rX ≤ q)
    (hδ : δ ≤ 1) (ν₀ : ℕ → ℕ) (fX : Fin q → Fin (2 * q)) (dX : Fin rX → ℕ)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0)
    (hsh : ∀ a : Fin q, ((fX a).1 : ℤ) - ν₀ (fX a).1 =
      2 * ((a.1 : ℤ) - if h : a.1 < rX then (dX ⟨a.1, h⟩ : ℤ) else 0) + δ)
    (N : ℕ) (a : ℤ) (hNrow : (N : ℤ) + δ - rowOff = 2 * a) (r c : Fin p) :
    ((N : ℤ) - (ν₀ (if h : c.1 < q then ⟨(fX ⟨c.1, h⟩).1,
        Nat.lt_of_lt_of_le (fX ⟨c.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
      else ⟨2 * c.1 + δ, by omega⟩ : Fin (2 * p)).1 : ℤ) - (2 * (r.1 : ℤ) + rowOff) +
      ((if h : c.1 < q then ⟨(fX ⟨c.1, h⟩).1,
          Nat.lt_of_lt_of_le (fX ⟨c.1, h⟩).isLt (Nat.mul_le_mul_left 2 hq)⟩
        else ⟨2 * c.1 + δ, by omega⟩ : Fin (2 * p)).1 : ℤ)) =
      2 * ((if h : c.1 < rX then a + c.1 - dX ⟨c.1, h⟩ else a + c.1) - r.1) := by
  split_ifs with hq' hc' hc' <;> dsimp only
  · have hs' := hsh ⟨c.1, hq'⟩; simp only [dite_eq_left hc'] at hs'; omega
  · have hs' := hsh ⟨c.1, hq'⟩; simp only [dite_eq_right hc'] at hs'; omega
  · exact False.elim (hq' (hc'.trans_le hrX))
  · rw [hge (2 * c.1 + δ) (by omega)]; omega

/-- Simultaneous even- and odd-`N` master cutoff evaluation. -/
theorem rectHermiteBoxDet_cutoff_pair {q rE rO p : ℕ} (hq : q ≤ p) (hrE : rE ≤ q)
    (hrO : rO ≤ q) (ν₀ : ℕ → ℕ) (fE₀ fO₀ : Fin q → Fin (2 * q)) (dE : Fin rE → ℕ)
    (dO : Fin rO → ℕ) (τ : Equiv.Perm (Fin (2 * q))) (s : ℚ) (hs : (Equiv.Perm.sign τ : ℚ) = s)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0)
    (hcond : StrictMono fE₀ ∧ StrictMono fO₀ ∧
      (∀ a : Fin q, ((fE₀ a).1 : ℤ) - ν₀ (fE₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rE then (dE ⟨a.1, h⟩ : ℤ) else 0)) ∧
      (∀ a : Fin q, ((fO₀ a).1 : ℤ) - ν₀ (fO₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rO then (dO ⟨a.1, h⟩ : ℤ) else 0) + 1) ∧
      (∀ a : Fin q, τ ⟨2 * a.1, Nat.mul_lt_mul_of_pos_left a.isLt two_pos⟩ = fE₀ a) ∧
      (∀ a : Fin q, τ ⟨2 * a.1 + 1, Nat.lt_of_lt_of_le
        (Nat.lt_succ_self (2 * a.1 + 1)) (Nat.mul_le_mul_left 2 a.isLt)⟩ = fO₀ a)) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ ν₀ k.1) =
        s * prefixShiftFactor dE m p * prefixShiftFactor dO m p * gueEvenBaseDet p m ∧
      rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν₀ k.1) =
        s * prefixShiftFactor dO (m + 1) p * prefixShiftFactor dE m p * gueOddBaseDet p m := by
  rcases hcond with ⟨hfE₀, hfO₀, hshE, hshO, hτE, hτO⟩
  rcases parity_cols_of_cutoff hq ν₀ hge fE₀ fO₀ hfE₀ hfO₀
      (fun a ↦ by rw [hshE a]; exact even_two_mul _)
      (fun a ↦ by rw [hshO a]; exact Int.not_even_iff_odd.mpr ⟨_, rfl⟩) τ hτE hτO with ⟨he, hd⟩
  rcases hd he with ⟨hEmbE, hEmbO, hsign⟩
  have hshE' (a : Fin q) : ((fE₀ a).1 : ℤ) - ν₀ (fE₀ a).1 =
      2 * ((a.1 : ℤ) - if h : a.1 < rE then (dE ⟨a.1, h⟩ : ℤ) else 0) + (0 : ℕ) := by
    simpa only [Nat.cast_zero, add_zero] using hshE a
  constructor
  · rw [rectHermiteBoxDet_even_eq_mul_block he, hsign, hs, hEmbE, hEmbO,
      rectHermite_submatrix_blockDet _ _
        (fun c ↦ if h : c.1 < rE then (m : ℤ) + c.1 - dE ⟨c.1, h⟩ else (m : ℤ) + c.1)
        (fun r c ↦ by
          simpa only [rectHermiteRowEquiv_inl, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
            add_zero] using
            cutoff_block_entry (δ := 0) (rowOff := 0) hq hrE (by omega) ν₀ fE₀ dE hge hshE'
              (2 * m) (m : ℤ) (by omega) r c),
      rectHermite_submatrix_blockDet _ _
        (fun c ↦ if h : c.1 < rO then (m : ℤ) + c.1 - dO ⟨c.1, h⟩ else (m : ℤ) + c.1)
        (fun r c ↦ by
          simpa only [rectHermiteRowEquiv_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one] using
            cutoff_block_entry (δ := 1) (rowOff := 1) hq hrO (by omega) ν₀ fO₀ dO hge hshO
              (2 * m) (m : ℤ) (by omega) r c),
      invEvenHalfFactorial_blockDet_prefix_shift rE m p (hrE.trans hq) dE,
      invEvenHalfFactorial_blockDet_prefix_shift rO m p (hrO.trans hq) dO,
      ← prod_div_sq_eq_gueEvenBaseDet]; ring
  · rw [rectHermiteBoxDet_odd_eq_mul_block he, hsign, hs, hEmbE, hEmbO,
      rectHermite_submatrix_blockDet _ _
        (fun c ↦ if h : c.1 < rO then ((m + 1 : ℕ) : ℤ) + c.1 - dO ⟨c.1, h⟩
          else ((m + 1 : ℕ) : ℤ) + c.1)
        (fun r c ↦ by
          simpa only [rectHermiteRowEquiv_inl, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_zero,
            add_zero] using
            cutoff_block_entry (δ := 1) (rowOff := 0) hq hrO (by omega) ν₀ fO₀ dO hge hshO
              (2 * m + 1) ((m + 1 : ℕ) : ℤ) (by omega) r c),
      rectHermite_submatrix_blockDet _ _
        (fun c ↦ if h : c.1 < rE then (m : ℤ) + c.1 - dE ⟨c.1, h⟩ else (m : ℤ) + c.1)
        (fun r c ↦ by
          simpa only [rectHermiteRowEquiv_inr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one, add_zero] using
            cutoff_block_entry (δ := 0) (rowOff := 1) hq hrE (by omega) ν₀ fE₀ dE hge hshE'
              (2 * m + 1) (m : ℤ) (by omega) r c),
      invEvenHalfFactorial_blockDet_prefix_shift rO (m + 1) p (hrO.trans hq) dO,
      prod_factorial_div_factorial_add_one,
      invEvenHalfFactorial_blockDet_prefix_shift rE m p (hrE.trans hq) dE,
      gueOddBaseDet_eq_mul_gueEvenBaseDet, ← prod_div_sq_eq_gueEvenBaseDet]; ring

/-- Master cutoff evaluation of `rectHermiteBoxDet (2 * m) p` for even `N = 2 * m`. -/
theorem rectHermiteBoxDet_even_of_cutoff {q rE rO p : ℕ} (hq : q ≤ p) (hrE : rE ≤ q)
    (hrO : rO ≤ q) (ν₀ : ℕ → ℕ) (fE₀ fO₀ : Fin q → Fin (2 * q)) (dE : Fin rE → ℕ)
    (dO : Fin rO → ℕ) (τ : Equiv.Perm (Fin (2 * q))) (s : ℚ) (hs : (Equiv.Perm.sign τ : ℚ) = s)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0)
    (hcond : StrictMono fE₀ ∧ StrictMono fO₀ ∧
      (∀ a : Fin q, ((fE₀ a).1 : ℤ) - ν₀ (fE₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rE then (dE ⟨a.1, h⟩ : ℤ) else 0)) ∧
      (∀ a : Fin q, ((fO₀ a).1 : ℤ) - ν₀ (fO₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rO then (dO ⟨a.1, h⟩ : ℤ) else 0) + 1) ∧
      (∀ a : Fin q, τ ⟨2 * a.1, Nat.mul_lt_mul_of_pos_left a.isLt two_pos⟩ = fE₀ a) ∧
      (∀ a : Fin q, τ ⟨2 * a.1 + 1, Nat.lt_of_lt_of_le
        (Nat.lt_succ_self (2 * a.1 + 1)) (Nat.mul_le_mul_left 2 a.isLt)⟩ = fO₀ a)) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ ν₀ k.1) =
      s * prefixShiftFactor dE m p * prefixShiftFactor dO m p * gueEvenBaseDet p m :=
  (rectHermiteBoxDet_cutoff_pair hq hrE hrO ν₀ fE₀ fO₀ dE dO τ s hs hge hcond m).1

/-- Master cutoff evaluation of `rectHermiteBoxDet (2 * m + 1) p` for odd `N = 2 * m + 1`. -/
theorem rectHermiteBoxDet_odd_of_cutoff {q rE rO p : ℕ} (hq : q ≤ p) (hrE : rE ≤ q)
    (hrO : rO ≤ q) (ν₀ : ℕ → ℕ) (fE₀ fO₀ : Fin q → Fin (2 * q)) (dE : Fin rE → ℕ)
    (dO : Fin rO → ℕ) (τ : Equiv.Perm (Fin (2 * q))) (s : ℚ) (hs : (Equiv.Perm.sign τ : ℚ) = s)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0)
    (hcond : StrictMono fE₀ ∧ StrictMono fO₀ ∧
      (∀ a : Fin q, ((fE₀ a).1 : ℤ) - ν₀ (fE₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rE then (dE ⟨a.1, h⟩ : ℤ) else 0)) ∧
      (∀ a : Fin q, ((fO₀ a).1 : ℤ) - ν₀ (fO₀ a).1 =
        2 * ((a.1 : ℤ) - if h : a.1 < rO then (dO ⟨a.1, h⟩ : ℤ) else 0) + 1) ∧
      (∀ a : Fin q, τ ⟨2 * a.1, Nat.mul_lt_mul_of_pos_left a.isLt two_pos⟩ = fE₀ a) ∧
      (∀ a : Fin q, τ ⟨2 * a.1 + 1, Nat.lt_of_lt_of_le
        (Nat.lt_succ_self (2 * a.1 + 1)) (Nat.mul_le_mul_left 2 a.isLt)⟩ = fO₀ a)) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν₀ k.1) =
      s * prefixShiftFactor dO (m + 1) p * prefixShiftFactor dE m p * gueOddBaseDet p m :=
  (rectHermiteBoxDet_cutoff_pair hq hrE hrO ν₀ fE₀ fO₀ dE dO τ s hs hge hcond m).2

/-- Cutoff parity-count vanishing criterion. -/
theorem parity_evenCols_card_ne_of_cutoff {q p : ℕ} (hq : q ≤ p) (N : ℕ) (ν₀ : ℕ → ℕ)
    (hge : ∀ k : ℕ, 2 * q ≤ k → ν₀ k = 0)
    (hne : (Finset.univ.filter fun k : Fin (2 * q) ↦ Even ((k.1 : ℤ) - (ν₀ k.1 : ℤ))).card ≠ q) :
    rectHermiteBoxDet N p (fun k ↦ ν₀ k.1) = 0 := by
  let ν : Fin (2 * p) → ℕ := fun k ↦ ν₀ k.1
  have hsplit := Finset.card_filter_add_card_filter_not (s := rectHermiteEvenCols p ν)
    (fun k : Fin (2 * p) ↦ k.1 < 2 * q)
  have hhead : ((rectHermiteEvenCols p ν).filter (fun k : Fin (2 * p) ↦ k.1 < 2 * q)).card =
      (Finset.univ.filter fun k : Fin (2 * q) ↦ Even ((k.1 : ℤ) - (ν₀ k.1 : ℤ))).card :=
    Finset.card_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        mem_rectHermiteEvenCols.mp (Finset.mem_filter.mp hk).1⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun b hb ↦ ⟨⟨b.1, by omega⟩,
        Finset.mem_filter.mpr ⟨mem_rectHermiteEvenCols.mpr (Finset.mem_filter.mp hb).2, b.isLt⟩,
        rfl⟩)
  have htail : ((rectHermiteEvenCols p ν).filter (fun k : Fin (2 * p) ↦ ¬ k.1 < 2 * q)).card =
      p - q := by
    rw [← Nat.card_Ico q p]; refine Finset.card_bij (fun k _ ↦ k.1 / 2) ?_ ?_ ?_
    · intro k hk; have hk2 : 2 * q ≤ k.1 := not_lt.mp (Finset.mem_filter.mp hk).2
      have hm := mem_rectHermiteEvenCols.mp (Finset.mem_filter.mp hk).1
      rw [show ν k = 0 from hge k.1 hk2, Nat.cast_zero, sub_zero, Int.even_natCast] at hm
      rcases hm with ⟨i, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a₁ ha₁ a₂ ha₂ h
      have h1 := mem_rectHermiteEvenCols.mp (Finset.mem_filter.mp ha₁).1
      have h2 := mem_rectHermiteEvenCols.mp (Finset.mem_filter.mp ha₂).1
      rw [show ν a₁ = 0 from hge a₁.1 (not_lt.mp (Finset.mem_filter.mp ha₁).2),
        Nat.cast_zero, sub_zero, Int.even_natCast] at h1
      rw [show ν a₂ = 0 from hge a₂.1 (not_lt.mp (Finset.mem_filter.mp ha₂).2),
        Nat.cast_zero, sub_zero, Int.even_natCast] at h2
      rcases h1 with ⟨_, _⟩; rcases h2 with ⟨_, _⟩; ext; omega
    · intro i hi; have hir := Finset.mem_Ico.mp hi
      refine ⟨⟨2 * i, by omega⟩, Finset.mem_filter.mpr ⟨mem_rectHermiteEvenCols.mpr ?_,
        by dsimp; omega⟩, by dsimp; omega⟩
      dsimp only [ν]; rw [hge (2 * i) (by omega), Nat.cast_zero, sub_zero, Int.even_natCast]
      exact even_two_mul _
  rw [hhead, htail] at hsplit; dsimp only [ν] at hsplit
  exact rectHermiteBoxDet_eq_zero_of_card_ne (by omega)

end CutoffMaster

/-! ### Bounded-part enumeration and Frobenius hook-dimension ratio -/

section PartitionEnum

/-- Fuel-based structural partition generator for decreasing lists of positive parts `≤ b`. -/
@[expose] def boundedPartsAux : ℕ → ℕ → ℕ → List (List ℕ)
  | _, 0, _ => [[]]
  | 0, _ + 1, _ => []
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, b + 1 =>
    boundedPartsAux fuel (n + 1) b ++
      if b + 1 ≤ n + 1 then (boundedPartsAux fuel (n + 1 - (b + 1)) (b + 1)).map ((b + 1) :: ·)
      else []

/-- Decreasingly sorted lists of positive integers summing to `n` with all parts `≤ b`. -/
@[expose] def boundedParts (n b : ℕ) : List (List ℕ) := boundedPartsAux (n + b + 1) n b

private lemma mem_boundedPartsAux_iff (fuel n b : ℕ) (hfuel : n + b < fuel) (w : List ℕ) :
    w ∈ boundedPartsAux fuel n b ↔ w.SortedGE ∧ (∀ x ∈ w, 0 < x ∧ x ≤ b) ∧ w.sum = n := by
  induction fuel generalizing n b w with
  | zero => omega
  | succ fuel ih =>
    cases n with
    | zero =>
      simp only [boundedPartsAux, List.mem_singleton]
      exact ⟨by rintro rfl; simp [List.sortedGE_nil], fun ⟨_, hp, hs⟩ ↦ by
        rcases w with _ | ⟨a, _⟩ <;> [rfl; (have := hp a (by simp); simp at hs; omega)]⟩
    | succ n =>
      cases b with
      | zero =>
        simp only [boundedPartsAux, List.not_mem_nil, false_iff, not_and]
        intro _ hp hs; rcases w with _ | ⟨a, _⟩ <;> [simp at hs; (have := hp a (by simp); omega)]
      | succ b =>
        simp only [boundedPartsAux, List.mem_append]; constructor
        · rintro (hl | hr)
          · rcases (ih (n + 1) b (by omega) w).mp hl with ⟨hs, hp, hsum⟩
            exact ⟨hs, fun x hx ↦ ⟨(hp x hx).1, (hp x hx).2.trans (Nat.le_succ b)⟩, hsum⟩
          · by_cases hbn : b + 1 ≤ n + 1 <;> simp only [hbn, ↓reduceIte] at hr
            · rcases List.mem_map.mp hr with ⟨t, ht, rfl⟩
              rcases (ih (n + 1 - (b + 1)) (b + 1) (by omega) t).mp ht with ⟨hs, hp, hsum⟩
              refine ⟨List.sortedGE_cons.mpr ⟨fun x hx ↦ (hp x hx).2, hs⟩, fun x hx ↦ ?_, ?_⟩
              · rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨by omega, le_rfl⟩
                · exact hp x hx'
              · simp [hsum]; omega
            · simp at hr
        · rintro ⟨hs, hp, hsum⟩; rcases w with _ | ⟨a, t⟩
          · simp at hsum
          · have ha := hp a (by simp); rcases Nat.lt_or_eq_of_le ha.2 with hlt | rfl
            · left; refine (ih (n + 1) b (by omega) (a :: t)).mpr ⟨hs, fun x hx ↦ ?_, hsum⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact ⟨ha.1, by omega⟩
              · have := (List.sortedGE_cons.mp hs).1 x hx'; exact ⟨(hp x hx).1, by omega⟩
            · right; have hbn : b + 1 ≤ n + 1 := by simp at hsum; omega
              simp only [hbn, ↓reduceIte]
              exact List.mem_map.mpr ⟨t, (ih (n + 1 - (b + 1)) (b + 1) (by omega) t).mpr
                ⟨(List.sortedGE_cons.mp hs).2, fun x hx ↦ hp x (by simp [hx]),
                  by simp at hsum; omega⟩, rfl⟩

private lemma nodup_boundedPartsAux (fuel n b : ℕ) (hfuel : n + b < fuel) :
    (boundedPartsAux fuel n b).Nodup := by
  induction fuel generalizing n b with
  | zero => omega
  | succ fuel ih =>
    cases n with | zero => simp [boundedPartsAux] | succ n => cases b with
    | zero => simp [boundedPartsAux]
    | succ b =>
      rw [boundedPartsAux, List.nodup_append]; refine ⟨ih (n + 1) b (by omega), ?_, ?_⟩
      · split_ifs
        · exact (ih (n + 1 - (b + 1)) (b + 1) (by omega)).map fun _ _ h ↦ (List.cons.inj h).2
        · exact List.nodup_nil
      · intro w hw1 w' hw2; by_cases hbn : b + 1 ≤ n + 1 <;> simp only [hbn, ↓reduceIte] at hw2
        · rcases List.mem_map.mp hw2 with ⟨t, _, rfl⟩; rintro rfl
          have hle := ((mem_boundedPartsAux_iff fuel (n + 1) b (by omega) _).mp hw1).2.1
            (b + 1) (by simp); omega
        · simp at hw2

/-- Structural hook numerator helper on a row-length list. -/
@[expose] def hookPairsAux (offset a : ℕ) : List ℕ → ℤ
  | [] => 1
  | b :: t => ((a : ℤ) - (b : ℤ) + (offset : ℤ)) * hookPairsAux (offset + 1) a t

/-- Frobenius Vandermonde numerator $\prod_{j < k} (w_j - w_k - j + k)$ on a list `w`. -/
@[expose] def listHookNum : List ℕ → ℤ
  | [] => 1
  | a :: t => hookPairsAux 1 a t * listHookNum t

/-- Frobenius hook factorial denominator $\prod_j (w_j + \mathrm{len}(w) - 1 - j)!$ on `w`. -/
@[expose] def listHookDen : List ℕ → ℕ
  | [] => 1
  | a :: t => (a + t.length)! * listHookDen t

private lemma prod_hookPairsAux (offset a : ℕ) (t : List ℕ) :
    (∏ k ∈ Finset.range t.length, ((a : ℚ) - (t.getD k 0 : ℚ) + ((offset + k : ℕ) : ℚ))) =
      (hookPairsAux offset a t : ℚ) := by
  induction t generalizing offset with
  | nil => simp [hookPairsAux]
  | cons b t ih =>
    rw [List.length_cons, Finset.prod_range_succ', hookPairsAux, Int.cast_mul]
    have h0 : ((a : ℚ) - ((b :: t).getD 0 0 : ℚ) + ((offset + 0 : ℕ) : ℚ)) =
        (((a : ℤ) - (b : ℤ) + (offset : ℤ) : ℤ) : ℚ) := by simp
    have hrest : (∏ k ∈ Finset.range t.length,
        ((a : ℚ) - ((b :: t).getD (k + 1) 0 : ℚ) + ((offset + (k + 1) : ℕ) : ℚ))) =
        (hookPairsAux (offset + 1) a t : ℚ) := by
      rw [← ih (offset + 1)]
      exact Finset.prod_congr rfl fun k _ ↦ by simp; ring
    rw [h0, hrest, mul_comm]

private lemma prod_listHookNum (w : List ℕ) :
    (∏ j ∈ Finset.range w.length, ∏ k ∈ Finset.Ico (j + 1) w.length,
      ((w.getD j 0 : ℚ) - w.getD k 0 - j + k)) = (listHookNum w : ℚ) := by
  induction w with
  | nil => simp [listHookNum]
  | cons a t ih =>
    rw [List.length_cons, Finset.prod_range_succ', listHookNum, Int.cast_mul, mul_comm]; congr 1
    · rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel, ← prod_hookPairsAux 1 a t]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [Nat.add_comm 1 k, List.getD_cons_succ]; simp
    · rw [← ih]; refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range,
        show t.length + 1 - (j + 1 + 1) = t.length - (j + 1) by omega]
      exact Finset.prod_congr rfl fun k _ ↦ by
        rw [show j + 1 + 1 + k = (j + 1 + k) + 1 by omega, List.getD_cons_succ,
          List.getD_cons_succ]
        push_cast; ring

private lemma prod_listHookDen (w : List ℕ) :
    (∏ j ∈ Finset.range w.length, ((w.getD j 0 + w.length - 1 - j).factorial : ℚ)) =
      (listHookDen w : ℚ) := by
  induction w with
  | nil => simp [listHookDen]
  | cons a t ih =>
    rw [List.length_cons, Finset.prod_range_succ', listHookDen, Nat.cast_mul,
      show ((a :: t).getD 0 0 + (t.length + 1) - 1 - 0).factorial = (a + t.length)! by simp,
      mul_comm _ (((a + t.length)! : ℚ))]
    congr 1; rw [← ih]; refine Finset.prod_congr rfl fun j _ ↦ by
      simp only [List.getD_cons_succ]; congr 2; omega

/-- Frobenius hook-dimension ratio $\dim V_\nu / |\nu|! = \mathrm{num}(w)/\mathrm{den}(w)$. -/
theorem finrank_spechtModule_div_factorial_ofRowLens (w : List ℕ) (hw : w.SortedGE)
    (hpos : ∀ x ∈ w, 0 < x) :
    (Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
        (TauCeti.shapePartition (YoungDiagram.ofRowLens w hw))) : ℚ) /
      ((YoungDiagram.ofRowLens w hw).card.factorial : ℚ) =
      (listHookNum w : ℚ) / (listHookDen w : ℚ) := by
  set D := YoungDiagram.ofRowLens w hw
  have hrl : D.rowLens = w := YoungDiagram.rowLens_ofRowLens_eq_self hpos
  have hparts : (TauCeti.shapePartition D).parts.card = w.length := by
    rw [← TauCeti.toPartition_eq_shapePartition, YoungDiagram.toPartition_parts, hrl,
      Multiset.coe_card]
  have hdim := Nat.Partition.cast_finrank_spechtModule_eq_factorial_mul_prod_div
    (TauCeti.shapePartition D) hparts.le
  have hof : YoungDiagram.ofPartition (TauCeti.shapePartition D) = D :=
    TauCeti.ofPartition_shapePartition D
  have hrow : ∀ j : ℕ, D.rowLen j = w.getD j 0 := fun j ↦ by rw [← YoungDiagram.getD_rowLens, hrl]
  simp only [hof, hrow] at hdim
  have hfac_ne : (D.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hdim, div_div, mul_comm (D.card.factorial : ℚ) _, mul_div_mul_right _ _ hfac_ne,
    prod_listHookNum, prod_listHookDen]

/-- Exact finite-sum reduction of `(rectangle r c).subdiagrams.filter (·.card = n)` to
`boundedParts n n`. -/
theorem sum_subdiagrams_filter_card_eq {R : Type*} [AddCommMonoid R]
    (r c n : ℕ) (f : YoungDiagram → R) :
    ∑ ν ∈ (YoungDiagram.rectangle r c).subdiagrams.filter (·.card = n), f ν =
      ((boundedParts n n).map (fun w ↦ if hw : w.SortedGE then
        if w.length ≤ r ∧ w.headD 0 ≤ c then f (YoungDiagram.ofRowLens w hw) else 0 else 0)
        ).sum := by
  classical
  let g : List ℕ → R := fun w ↦ if hw : w.SortedGE then
    if w.length ≤ r ∧ w.headD 0 ≤ c then f (YoungDiagram.ofRowLens w hw) else 0 else 0
  have hnodup : (boundedParts n n).Nodup := nodup_boundedPartsAux (n + n + 1) n n (by omega)
  have hmem_iff := mem_boundedPartsAux_iff (n + n + 1) n n (by omega)
  rw [← List.sum_toFinset g hnodup]
  have hfilter : ∑ w ∈ (boundedParts n n).toFinset, g w =
      ∑ w ∈ (boundedParts n n).toFinset.filter (fun w ↦ w.length ≤ r ∧ w.headD 0 ≤ c),
        if hw : w.SortedGE then f (YoungDiagram.ofRowLens w hw) else 0 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun w _ ↦ by dsimp only [g]; split_ifs <;> rfl
  rw [hfilter]; refine Finset.sum_bij (fun ν _ ↦ ν.rowLens) ?_ ?_ ?_ ?_
  · intro ν hν; rcases Finset.mem_filter.mp hν with ⟨hsub, hcard⟩
    have hle := YoungDiagram.mem_subdiagrams.mp hsub
    refine Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr ((hmem_iff _).mpr ⟨ν.rowLens_sorted,
        fun x hx ↦ ⟨ν.pos_of_mem_rowLens x hx, by
          have := List.le_sum_of_mem hx; rw [ν.sum_rowLens_eq_card, hcard] at this; exact this⟩,
        by rw [ν.sum_rowLens_eq_card, hcard]⟩),
      by rw [YoungDiagram.length_rowLens]
         exact (YoungDiagram.colLen_le_of_le hle 0).trans
           (YoungDiagram.colLen_zero_rectangle_le r c),
      by rcases hrl : ν.rowLens with _ | ⟨a, _⟩
         · simp
         · have h0 : ν.rowLen 0 = a := by
             have := ν.getD_rowLens 0; rw [hrl] at this; simpa using this.symm
           rw [← h0]; exact (YoungDiagram.rowLen_le_of_le hle 0).trans
             (by rw [YoungDiagram.rowLen_rectangle]; split_ifs <;> omega)⟩
  · intro ν₁ _ ν₂ _ h
    have hof : ∀ {l₁ l₂ : List ℕ} (h₁ : l₁.SortedGE) (h₂ : l₂.SortedGE),
        l₁ = l₂ → YoungDiagram.ofRowLens l₁ h₁ = YoungDiagram.ofRowLens l₂ h₂ := by
      rintro l _ h₁ h₂ rfl; rfl
    exact (ν₁.ofRowLens_to_rowLens_eq_self).symm.trans <|
      (hof ν₁.rowLens_sorted ν₂.rowLens_sorted h).trans ν₂.ofRowLens_to_rowLens_eq_self
  · intro w hw; rcases Finset.mem_filter.mp hw with ⟨hm, hlen, hhead⟩
    rcases (hmem_iff w).mp (List.mem_toFinset.mp hm) with ⟨hs, hpos, hsum⟩
    have hpos' : ∀ x ∈ w, 0 < x := fun x hx ↦ (hpos x hx).1
    refine ⟨YoungDiagram.ofRowLens w hs,
      Finset.mem_filter.mpr ⟨YoungDiagram.mem_subdiagrams.mpr ?_, ?_⟩,
      YoungDiagram.rowLens_ofRowLens_eq_self hpos'⟩
    · intro ⟨i, j⟩ hij
      rw [YoungDiagram.mem_ofRowLens] at hij; rcases hij with ⟨hi, hj⟩; dsimp only at hi hj
      rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.rowLen_rectangle,
        ite_eq_left (hi.trans_le hlen)]
      rcases w with _ | ⟨a, t⟩ <;> [simp at hi; rcases i with _ | i]
      · simp at hhead hj ⊢; omega
      · have hle := (List.sortedGE_cons.mp hs).1 _ (by simp : (a :: t)[i + 1] ∈ t)
        simp at hhead; omega
    · rw [← YoungDiagram.sum_rowLens_eq_card, YoungDiagram.rowLens_ofRowLens_eq_self hpos', hsum]
  · intro ν _; rw [dite_eq_left ν.rowLens_sorted]; simp [ν.ofRowLens_to_rowLens_eq_self]

/-- Helper evaluating one term of the `boundedParts` map sum for a partition `w`. -/
theorem boundedPart_eval_term {N p : ℕ} {w : List ℕ} {g : Fin (2 * p) → ℕ} (c : ℚ) {P : ℚ}
    (hval : w.length ≤ 2 * p → w.headD 0 ≤ N → rectHermiteBoxDet N p g = P)
    (hg : w.length ≤ 2 * p → ∀ k : Fin (2 * p), w.getD k.1 0 = g k)
    (hzero : ¬ (w.length ≤ 2 * p ∧ w.headD 0 ≤ N) → P = 0)
    (hw : w.SortedGE ∧ ∀ x ∈ w, 0 < x := by decide)
    (hc : (listHookNum w : ℚ) / (listHookDen w : ℚ) = c := by
      norm_num [listHookNum, listHookDen, hookPairsAux]) :
    (if hw' : w.SortedGE then
      if w.length ≤ 2 * p ∧ w.headD 0 ≤ N then
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
            (TauCeti.shapePartition (YoungDiagram.ofRowLens w hw'))) : ℚ) /
          ((YoungDiagram.ofRowLens w hw').card.factorial : ℚ)) *
          rectHermiteBoxDet N p (fun k ↦ (YoungDiagram.ofRowLens w hw').rowLen k)
      else 0
    else 0) = c * P := by
  by_cases hcond : w.length ≤ 2 * p ∧ w.headD 0 ≤ N
  · rw [dite_eq_left hw.1, ite_eq_left hcond]
    have hrow : (fun k : Fin (2 * p) ↦ (YoungDiagram.ofRowLens w hw.1).rowLen k) = g := by
      ext k; rw [← YoungDiagram.getD_rowLens, YoungDiagram.rowLens_ofRowLens_eq_self hw.2]
      exact hg hcond.1 k
    rw [finrank_spechtModule_div_factorial_ofRowLens w hw.1 hw.2, hc, hrow, hval hcond.1 hcond.2]
  · rw [dite_eq_left hw.1, ite_eq_right hcond, hzero hcond, mul_zero]

/-- Explicit list of all 11 partitions of weight 6 in `boundedParts 6 6`. -/
theorem boundedParts_six_eq : boundedParts 6 6 =
    [[1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1], [2, 2, 1, 1], [2, 2, 2], [3, 1, 1, 1], [3, 2, 1],
      [3, 3], [4, 1, 1], [4, 2], [5, 1], [6]] := by decide

end PartitionEnum

/-! ### Weight-6 evaluations for all 11 partitions of 6 -/

section WeightSix

private lemma six_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else 0) =
      (1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else 0) =
      (1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 6 else 0) ![0] ![1] ![3] ![] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_three, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
private lemma five_one_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m - 1) * (m + 1) * (p + 1) * (p + 2) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 0) (rO := 1) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 5 else if k = 1 then 1 else 0) ![1] ![0] ![] ![3] (Equiv.swap 0 1) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_three] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma four_two_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else 0) =
      (1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m - 1) * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else 0) =
      (1 / 2 : ℚ) * m * p ^ 2 * (m - 1) * (m + 1) * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 1) hp le_rfl le_rfl
    (fun k ↦ if k = 0 then 4 else if k = 1 then 2 else 0) ![0] ![1] ![2] ![1] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two, prefixShiftFactor_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma four_one_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 1 else 0) =
      -(1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 1 else 0) =
      -(1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 4 else if k < 3 then 1 else 0) ![0, 1] ![2, 3] ![2, 1] ![]
    (Equiv.swap 1 2) (-1) (by simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two_one, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
private lemma three_three_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m - 1) * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 1) hp le_rfl le_rfl
    (fun k ↦ if k < 2 then 3 else 0) ![1] ![0] ![1] ![2] (Equiv.swap 0 1) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one, prefixShiftFactor_two] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma three_one_three_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 1) * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 0) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 3 else if k < 4 then 1 else 0) ![1, 3] ![0, 2] ![] ![2, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_two_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma two_three_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 3 then 2 else 0) =
      (1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p - 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 3 then 2 else 0) =
      (1 / 2 : ℚ) * m * p ^ 2 * (m + 1) ^ 2 * (p - 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 1) hp le_rfl (by omega)
    (fun k ↦ if k < 3 then 2 else 0) ![0, 2] ![1, 3] ![1, 1] ![1] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one, prefixShiftFactor_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma two_two_one_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p - 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 2 : ℚ) * m * p ^ 2 * (m + 1) * (m + 2) * (p - 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 1) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k < 2 then 2 else if k < 4 then 1 else 0) ![0, 3] ![1, 2] ![1] ![1, 1]
    (Equiv.swap 2 3) (-1) (by simp [Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one, prefixShiftFactor_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩
private lemma two_one_four_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 5 then 1 else 0) =
      (1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 5 then 1 else 0) =
      (1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 3) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 2 else if k < 5 then 1 else 0) ![0, 1, 3] ![2, 4, 5] ![1, 1, 1] ![]
    (Equiv.swap 1 2 * Equiv.swap 3 4) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one_one, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩
private lemma one_six_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 6 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 6 then 1 else 0) =
      -(1 / 6 : ℚ) * p * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 0) (rO := 3) hp (by omega) le_rfl
    (fun k ↦ if k < 6 then 1 else 0) ![1, 3, 5] ![0, 2, 4] ![] ![1, 1, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
      Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_one_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

/-- Rectangular Hermite determinant for $\nu = (6)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_six_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else 0) =
      (1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueEvenBaseDet p m :=
  (six_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (6)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_six_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else 0) =
      (1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueOddBaseDet p m :=
  (six_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (5, 1)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_five_one_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m - 2) * (m - 1) * (p + 1) * (p + 2) * gueEvenBaseDet p m :=
  (five_one_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (5, 1)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_five_one_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m - 1) * (m + 1) * (p + 1) * (p + 2) * gueOddBaseDet p m :=
  (five_one_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (4, 2)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_two_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else 0) =
      (1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m - 1) * (p + 1) * gueEvenBaseDet p m :=
  (four_two_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (4, 2)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_two_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else 0) =
      (1 / 2 : ℚ) * m * p ^ 2 * (m - 1) * (m + 1) * (p + 1) * gueOddBaseDet p m :=
  (four_two_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (4, 1, 1)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 1 else 0) =
      -(1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueEvenBaseDet p m :=
  (four_one_one_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (4, 1, 1)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 1 else 0) =
      -(1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueOddBaseDet p m :=
  (four_one_one_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (3, 3)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_three_three_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m - 1) * (p + 1) * gueEvenBaseDet p m :=
  (three_three_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (3, 3)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_three_three_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p + 1) * gueOddBaseDet p m :=
  (three_three_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (3, 2, 1)$ and even $N = 2m$ ($2 \le p$): zero. -/
theorem rectHermiteBoxDet_three_two_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m)
    (fun k ↦ if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)
/-- Rectangular Hermite determinant for $\nu = (3, 2, 1)$ and odd $N = 2m + 1$ ($2 \le p$): zero.
-/
theorem rectHermiteBoxDet_three_two_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m + 1)
    (fun k ↦ if k = 0 then 3 else if k = 1 then 2 else if k = 2 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)
/-- Rectangular Hermite determinant for $\nu = (3, 1^3)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_one_three_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m * p * (m - 1) * (m + 1) * (p - 1) * (p + 1) * gueEvenBaseDet p m :=
  (three_one_three_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (3, 1^3)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_one_three_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 1) * (p + 1) * gueOddBaseDet p m :=
  (three_one_three_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (2^3)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_three_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 3 then 2 else 0) =
      (1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p - 1) * gueEvenBaseDet p m :=
  (two_three_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (2^3)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_three_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 3 then 2 else 0) =
      (1 / 2 : ℚ) * m * p ^ 2 * (m + 1) ^ 2 * (p - 1) * gueOddBaseDet p m :=
  (two_three_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (2^2, 1^2)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_two_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 2 : ℚ) * m ^ 2 * p ^ 2 * (m + 1) * (p - 1) * gueEvenBaseDet p m :=
  (two_two_one_one_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (2^2, 1^2)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_two_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 2 : ℚ) * m * p ^ 2 * (m + 1) * (m + 2) * (p - 1) * gueOddBaseDet p m :=
  (two_two_one_one_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (2, 1^4)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_one_four_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 5 then 1 else 0) =
      (1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueEvenBaseDet p m :=
  (two_one_four_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (2, 1^4)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_one_four_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 5 then 1 else 0) =
      (1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueOddBaseDet p m :=
  (two_one_four_pair hp m).2
/-- Rectangular Hermite determinant for $\nu = (1^6)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_one_six_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 6 then 1 else 0) =
      -(1 / 6 : ℚ) * m * p * (m + 1) * (m + 2) * (p - 2) * (p - 1) * gueEvenBaseDet p m :=
  (one_six_pair hp m).1
/-- Rectangular Hermite determinant for $\nu = (1^6)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_one_six_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 6 then 1 else 0) =
      -(1 / 6 : ℚ) * p * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * gueOddBaseDet p m :=
  (one_six_pair hp m).2

end WeightSix

/-! ### Weight-6 weighted sum over `(rectangle (2 * p) N).subdiagrams` -/

section WeightSixSum

/-- Weight-$6$ sum in the moment expansion for even $N = 2m$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_six_sum_even (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 6),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m) p (fun k ↦ ν.rowLen k) =
      -((m : ℚ) * (p : ℚ) * ((p : ℚ) - (m : ℚ)) / 90) * gueEvenBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_six_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1, 1, 1]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_one_six_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1, 1, 1]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 1, 1]) (1 / 80)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_two_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1, 1, 1]) (1 / 72)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 2, 1]) (1 / 45)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [3, 3]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 1, 1]) (1 / 72)
      (fun hl _ ↦ rectHermiteBoxDet_four_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2]) (1 / 80)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 1]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_five_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_six_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num)]; ring

/-- Weight-$6$ sum in the moment expansion for odd $N = 2m + 1$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_six_sum_odd (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 6),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν.rowLen k) =
      -((p : ℚ) * (2 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 - 3 * ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ) +
          (p : ℚ) ^ 2) / 720) * gueOddBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_six_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1, 1, 1]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_one_six_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1, 1, 1]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 1, 1]) (1 / 80)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_two_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1, 1, 1]) (1 / 72)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 2, 1]) (1 / 45)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [3, 3]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> simp),
    boundedPart_eval_term (w := [4, 1, 1]) (1 / 72)
      (fun hl _ ↦ rectHermiteBoxDet_four_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2]) (1 / 80)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 1]) (1 / 144)
      (fun hl _ ↦ rectHermiteBoxDet_five_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_six_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num)]; push_cast; ring

end WeightSixSum

end Papers.arxiv_2106_11743

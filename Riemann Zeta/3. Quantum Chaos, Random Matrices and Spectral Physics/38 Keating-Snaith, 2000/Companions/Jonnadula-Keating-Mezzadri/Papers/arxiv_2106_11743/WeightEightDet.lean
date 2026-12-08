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

public import Papers.arxiv_2106_11743.WeightSixDet

/-!
# Weight-8 and Low-Weight Rectangular Hermite Determinant Weighted Sums

This module completes the finite-weight rectangular Hermite determinant evaluations needed for the
moment expansion of GUE characteristic polynomials through $t^8$:
1. Exact enumeration of `boundedParts n n` for $n \in \{0, 2, 4, 8\}$ (all 22 partitions of $8$).
2. Exact evaluations `rectHermiteBoxDet_<shape>_{even,odd}` for all 22 partitions of weight $8$
   using the cutoff determinant theorem `Papers.arxiv_2106_11743.rectHermiteBoxDet_cutoff_pair`,
   shift-factor evaluations `prefixShiftFactor_*`, and `parity_evenCols_card_ne_of_cutoff`.
3. Exact weighted sums over `(YoungDiagram.rectangle (2 * p) N).subdiagrams.filter (·.card = w)`
   for $w \in \{0, 2, 4, 8\}$ at both even $N = 2m$ and odd $N = 2m + 1$, valid for all
   $m, p \in \mathbb{N}$.

All declarations are proved under standard Lean axioms.

## Source correspondence

* `moments_v7.tex`:
  - Section 4.2, eqs. (4.14)–(4.16) (`\label{eq:moments_t_exp}`, lines 527–538):
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_zero_sum_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_zero_sum_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_two_sum_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_two_sum_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_four_sum_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_four_sum_odd`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_eight_sum_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_weight_eight_sum_odd`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Explicit partition enumerations for weights 0, 2, 4, and 8 -/

section PartitionLists

/-- Explicit list of the unique empty partition in `boundedParts 0 0`. -/
theorem boundedParts_zero_eq : boundedParts 0 0 = [[]] := by decide

/-- Explicit list of the 2 partitions of weight 2 in `boundedParts 2 2`. -/
theorem boundedParts_two_eq : boundedParts 2 2 = [[1, 1], [2]] := by decide

/-- Explicit list of the 5 partitions of weight 4 in `boundedParts 4 4`. -/
theorem boundedParts_four_eq :
    boundedParts 4 4 = [[1, 1, 1, 1], [2, 1, 1], [2, 2], [3, 1], [4]] := by decide

/-- Explicit list of all 22 partitions of weight 8 in `boundedParts 8 8`. -/
theorem boundedParts_eight_eq : boundedParts 8 8 =
    [[1, 1, 1, 1, 1, 1, 1, 1], [2, 1, 1, 1, 1, 1, 1], [2, 2, 1, 1, 1, 1], [2, 2, 2, 1, 1],
      [2, 2, 2, 2], [3, 1, 1, 1, 1, 1], [3, 2, 1, 1, 1], [3, 2, 2, 1], [3, 3, 1, 1], [3, 3, 2],
      [4, 1, 1, 1, 1], [4, 2, 1, 1], [4, 2, 2], [4, 3, 1], [4, 4], [5, 1, 1, 1], [5, 2, 1],
      [5, 3], [6, 1, 1], [6, 2], [7, 1], [8]] := by decide

end PartitionLists

/-! ### Weight-8 evaluations for all 22 partitions of 8 -/

section WeightEight

private lemma eight_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 8 else 0) =
      (1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 8 else 0) =
      (1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 8 else 0) ![0] ![1] ![4] ![] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_four, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private lemma seven_one_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 7 else if k.1 = 1 then 1 else 0) =
      -(1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 7 else if k.1 = 1 then 1 else 0) =
      -(1 / 24 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * p * (p + 1) * (p + 2) * (p + 3) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 0) (rO := 1) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 7 else if k = 1 then 1 else 0) ![1] ![0] ![] ![4] (Equiv.swap 0 1) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_four] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma six_two_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else if k.1 = 1 then 2 else 0) =
      (1 / 6 : ℚ) * (m - 2) * (m - 1) * m ^ 2 * p ^ 2 * (p + 1) * (p + 2) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else if k.1 = 1 then 2 else 0) =
      (1 / 6 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * p ^ 2 * (p + 1) * (p + 2) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 1) hp le_rfl le_rfl
    (fun k ↦ if k = 0 then 6 else if k = 1 then 2 else 0) ![0] ![1] ![3] ![1] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_three, prefixShiftFactor_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma six_one_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else if k.1 < 3 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else if k.1 < 3 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 6 else if k < 3 then 1 else 0) ![0, 1] ![2, 3] ![3, 1] ![]
    (Equiv.swap 1 2) (-1) (by simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_three_one, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private lemma five_three_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 3 else 0) =
      -(1 / 6 : ℚ) * (m - 2) * (m - 1) * m ^ 2 * p ^ 2 * (p + 1) * (p + 2) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 3 else 0) =
      -(1 / 6 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * p ^ 2 * (p + 1) * (p + 2) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 1) hp le_rfl le_rfl
    (fun k ↦ if k = 0 then 5 else if k = 1 then 3 else 0) ![1] ![0] ![1] ![3] (Equiv.swap 0 1) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one, prefixShiftFactor_three] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma five_one_three_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 < 4 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 < 4 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 1) * p * (p + 1) * (p + 2) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 0) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 5 else if k < 4 then 1 else 0) ![1, 3] ![0, 2] ![] ![3, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_three_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma four_four_pair {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 4 else 0) =
      (1 / 4 : ℚ) * (m - 1) ^ 2 * m ^ 2 * p ^ 2 * (p + 1) ^ 2 * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 4 else 0) =
      (1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * p ^ 2 * (p + 1) ^ 2 * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 1) (rE := 1) (rO := 1) hp le_rfl le_rfl
    (fun k ↦ if k < 2 then 4 else 0) ![0] ![1] ![2] ![2] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma four_three_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 4 else if k = 1 then 3 else if k = 2 then 1 else 0)
    ![0, 1] ![2, 3] ![2, 2] ![] (Equiv.swap 1 2) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two_two, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private lemma four_two_two_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 2 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 2 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m * (m + 1) ^ 2 * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 1) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 4 else if k < 3 then 2 else 0) ![0, 2] ![1, 3] ![2, 1] ![1] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two_one, prefixShiftFactor_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma four_two_one_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 1) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 4 else if k = 1 then 2 else if k < 4 then 1 else 0)
    ![0, 3] ![1, 2] ![2] ![1, 1] (Equiv.swap 2 3) (-1)
    (by simp [Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two, prefixShiftFactor_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma four_one_four_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 5 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 5 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 3) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 4 else if k < 5 then 1 else 0) ![0, 1, 3] ![2, 4, 5] ![2, 1, 1] ![]
    (Equiv.swap 1 2 * Equiv.swap 3 4) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 6) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_two_one_one, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private lemma three_three_two_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else if k.1 = 2 then 2 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else if k.1 = 2 then 2 else 0) =
      -(1 / 4 : ℚ) * m ^ 2 * (m + 1) ^ 2 * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 1) hp le_rfl (by omega)
    (fun k ↦ if k < 2 then 3 else if k = 2 then 2 else 0) ![1, 2] ![0, 3] ![1, 1] ![2]
    (Equiv.swap 0 1) (-1) (by simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one, prefixShiftFactor_two] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma three_three_one_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 1) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k < 2 then 3 else if k < 4 then 1 else 0) ![1, 3] ![0, 2] ![1] ![2, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one, prefixShiftFactor_two_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma three_two_two_one_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 < 3 then 2 else if k.1 = 3 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 < 3 then 2 else if k.1 = 3 then 1 else 0) =
      -(1 / 12 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 0) (rO := 2) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 3 else if k < 3 then 2 else if k = 3 then 1 else 0)
    ![2, 3] ![0, 1] ![] ![2, 2]
    (Equiv.swap 0 2 * Equiv.swap 2 3 * Equiv.swap 3 1) (-1) (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 4) ≠ 1)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_two_two] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma three_one_five_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 6 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 6 then 1 else 0) =
      -(1 / 8 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * p * (p + 1) *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 0) (rO := 3) hp (by omega) le_rfl
    (fun k ↦ if k = 0 then 3 else if k < 6 then 1 else 0) ![1, 3, 5] ![0, 2, 4] ![] ![2, 1, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5) (-1) (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 6) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_two_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma two_four_pair {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 4 then 2 else 0) =
      (1 / 4 : ℚ) * m ^ 2 * (m + 1) ^ 2 * (p - 1) ^ 2 * p ^ 2 * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 4 then 2 else 0) =
      (1 / 4 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 1) ^ 2 * p ^ 2 * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 2) (rE := 2) (rO := 2) hp le_rfl le_rfl
    (fun k ↦ if k < 4 then 2 else 0) ![0, 2] ![1, 3] ![1, 1] ![1, 1] 1 1 (by simp)
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma two_three_one_one_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 3 then 2 else if k.1 < 5 then 1 else 0) =
      -(1 / 6 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 3 then 2 else if k.1 < 5 then 1 else 0) =
      -(1 / 6 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 3) (rO := 1) hp le_rfl (by omega)
    (fun k ↦ if k < 3 then 2 else if k < 5 then 1 else 0) ![0, 2, 3] ![1, 4, 5] ![1, 1, 1] ![1]
    (Equiv.swap 3 4) (-1) (by simp [Equiv.Perm.sign_swap (by decide : (3 : Fin 6) ≠ 4)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one_one, prefixShiftFactor_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma two_two_one_four_pair {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 6 then 1 else 0) =
      (1 / 6 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 6 then 1 else 0) =
      (1 / 6 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * p ^ 2 *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 3) (rE := 1) (rO := 3) hp (by omega) le_rfl
    (fun k ↦ if k < 2 then 2 else if k < 6 then 1 else 0) ![0, 3, 5] ![1, 2, 4] ![1] ![1, 1, 1]
    (Equiv.swap 2 3 * Equiv.swap 4 5) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (2 : Fin 6) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 6) ≠ 5)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one, prefixShiftFactor_one_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

private lemma two_one_six_pair {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 7 then 1 else 0) =
      -(1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 7 then 1 else 0) =
      -(1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 4) (rE := 4) (rO := 0) hp le_rfl (by omega)
    (fun k ↦ if k = 0 then 2 else if k < 7 then 1 else 0) ![0, 1, 3, 5] ![2, 4, 6, 7]
    ![1, 1, 1, 1] ![] (Equiv.swap 1 2 * Equiv.swap 3 4 * Equiv.swap 5 6) (-1) (by
      simp [Equiv.Perm.sign_swap (by decide : (1 : Fin 8) ≠ 2),
        Equiv.Perm.sign_swap (by decide : (3 : Fin 8) ≠ 4),
        Equiv.Perm.sign_swap (by decide : (5 : Fin 8) ≠ 6)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_one_one_one_one, prefixShiftFactor_nil] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; ring⟩

private lemma one_eight_pair {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 8 then 1 else 0) =
      (1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueEvenBaseDet p m ∧
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 8 then 1 else 0) =
      (1 / 24 : ℚ) * (m + 1) * (m + 2) * (m + 3) * (m + 4) * (p - 3) * (p - 2) * (p - 1) * p *
        gueOddBaseDet p m := by
  have h := rectHermiteBoxDet_cutoff_pair (q := 4) (rE := 0) (rO := 4) hp (by omega) le_rfl
    (fun k ↦ if k < 8 then 1 else 0) ![1, 3, 5, 7] ![0, 2, 4, 6] ![] ![1, 1, 1, 1]
    (Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 4 5 * Equiv.swap 6 7) 1 (by
      simp [Equiv.Perm.sign_swap (by decide : (0 : Fin 8) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 8) ≠ 3),
        Equiv.Perm.sign_swap (by decide : (4 : Fin 8) ≠ 5),
        Equiv.Perm.sign_swap (by decide : (6 : Fin 8) ≠ 7)])
    (fun _ _ ↦ by split_ifs <;> omega) (by decide) m
  simp only [prefixShiftFactor_nil, prefixShiftFactor_one_one_one_one] at h
  exact ⟨by rw [h.1]; ring, by rw [h.2]; push_cast; ring⟩

/-- Rectangular Hermite determinant for $\nu = (8)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_eight_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 8 else 0) =
      (1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueEvenBaseDet p m :=
  (eight_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (8)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_eight_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 8 else 0) =
      (1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueOddBaseDet p m :=
  (eight_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (7, 1)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_seven_one_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 7 else if k.1 = 1 then 1 else 0) =
      -(1 / 24 : ℚ) * (m - 3) * (m - 2) * (m - 1) * m * p * (p + 1) * (p + 2) * (p + 3) *
        gueEvenBaseDet p m :=
  (seven_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (7, 1)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_seven_one_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 7 else if k.1 = 1 then 1 else 0) =
      -(1 / 24 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * p * (p + 1) * (p + 2) * (p + 3) *
        gueOddBaseDet p m :=
  (seven_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (6, 2)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_six_two_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else if k.1 = 1 then 2 else 0) =
      (1 / 6 : ℚ) * (m - 2) * (m - 1) * m ^ 2 * p ^ 2 * (p + 1) * (p + 2) * gueEvenBaseDet p m :=
  (six_two_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (6, 2)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_six_two_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else if k.1 = 1 then 2 else 0) =
      (1 / 6 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * p ^ 2 * (p + 1) * (p + 2) *
        gueOddBaseDet p m :=
  (six_two_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (6, 1, 1)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_six_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 6 else if k.1 < 3 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueEvenBaseDet p m :=
  (six_one_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (6, 1, 1)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_six_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 6 else if k.1 < 3 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueOddBaseDet p m :=
  (six_one_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (5, 3)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_five_three_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 3 else 0) =
      -(1 / 6 : ℚ) * (m - 2) * (m - 1) * m ^ 2 * p ^ 2 * (p + 1) * (p + 2) * gueEvenBaseDet p m :=
  (five_three_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (5, 3)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_five_three_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 3 else 0) =
      -(1 / 6 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * p ^ 2 * (p + 1) * (p + 2) * gueOddBaseDet p m :=
  (five_three_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (5, 2, 1)$ and even $N = 2m$ ($2 \le p$): zero. -/
theorem rectHermiteBoxDet_five_two_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m)
    (fun k ↦ if k = 0 then 5 else if k = 1 then 2 else if k = 2 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)

/-- Rectangular Hermite determinant for $\nu = (5, 2, 1)$ and odd $N = 2m + 1$ ($2 \le p$): zero.
-/
theorem rectHermiteBoxDet_five_two_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 5 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m + 1)
    (fun k ↦ if k = 0 then 5 else if k = 1 then 2 else if k = 2 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)

/-- Rectangular Hermite determinant for $\nu = (5, 1^3)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_five_one_three_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 5 else if k.1 < 4 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 2) * (m - 1) * m * (m + 1) * (p - 1) * p * (p + 1) * (p + 2) *
        gueEvenBaseDet p m :=
  (five_one_three_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (5, 1^3)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_five_one_three_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 5 else if k.1 < 4 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 1) * p * (p + 1) * (p + 2) *
        gueOddBaseDet p m :=
  (five_one_three_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (4, 4)$ and even $N = 2m$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_four_even {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 4 else 0) =
      (1 / 4 : ℚ) * (m - 1) ^ 2 * m ^ 2 * p ^ 2 * (p + 1) ^ 2 * gueEvenBaseDet p m :=
  (four_four_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (4, 4)$ and odd $N = 2m + 1$ ($1 \le p$). -/
theorem rectHermiteBoxDet_four_four_odd {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 4 else 0) =
      (1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * p ^ 2 * (p + 1) ^ 2 * gueOddBaseDet p m :=
  (four_four_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (4, 3, 1)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_three_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) *
        gueEvenBaseDet p m :=
  (four_three_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (4, 3, 1)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_three_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m :=
  (four_three_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (4, 2, 2)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_two_two_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 2 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m :=
  (four_two_two_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (4, 2, 2)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_two_two_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 3 then 2 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m * (m + 1) ^ 2 * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m :=
  (four_two_two_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (4, 2, 1^2)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_two_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m :=
  (four_two_one_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (4, 2, 1^2)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_four_two_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 4 else if k.1 = 1 then 2 else if k.1 < 4 then 1 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m :=
  (four_two_one_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (4, 1^4)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_four_one_four_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 5 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueEvenBaseDet p m :=
  (four_one_four_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (4, 1^4)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_four_one_four_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 4 else if k.1 < 5 then 1 else 0) =
      (1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueOddBaseDet p m :=
  (four_one_four_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (3, 3, 2)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_three_two_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else if k.1 = 2 then 2 else 0) =
      -(1 / 4 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m :=
  (three_three_two_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (3, 3, 2)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_three_two_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else if k.1 = 2 then 2 else 0) =
      -(1 / 4 : ℚ) * m ^ 2 * (m + 1) ^ 2 * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m :=
  (three_three_two_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (3, 3, 1^2)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_three_one_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) * gueEvenBaseDet p m :=
  (three_three_one_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (3, 3, 1^2)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_three_one_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 3 else if k.1 < 4 then 1 else 0) =
      (1 / 3 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 1) * p ^ 2 * (p + 1) * gueOddBaseDet p m :=
  (three_three_one_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (3, 2, 2, 1)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_two_two_one_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 < 3 then 2 else if k.1 = 3 then 1 else 0) =
      -(1 / 12 : ℚ) * (m - 1) * m ^ 2 * (m + 1) * (p - 1) * p ^ 2 * (p + 1) *
        gueEvenBaseDet p m :=
  (three_two_two_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (3, 2, 2, 1)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_three_two_two_one_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 < 3 then 2 else if k.1 = 3 then 1 else 0) =
      -(1 / 12 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 1) * p ^ 2 * (p + 1) *
        gueOddBaseDet p m :=
  (three_two_two_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (3, 2, 1^3)$ and even $N = 2m$ ($3 \le p$): zero. -/
theorem rectHermiteBoxDet_three_two_one_three_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 2 else if k.1 < 5 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m)
    (fun k ↦ if k = 0 then 3 else if k = 1 then 2 else if k < 5 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)

/-- Rectangular Hermite determinant for $\nu = (3, 2, 1^3)$ and odd $N = 2m + 1$ ($3 \le p$): zero.
-/
theorem rectHermiteBoxDet_three_two_one_three_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p
        (fun k ↦ if k.1 = 0 then 3 else if k.1 = 1 then 2 else if k.1 < 5 then 1 else 0) = 0 :=
  parity_evenCols_card_ne_of_cutoff hp (2 * m + 1)
    (fun k ↦ if k = 0 then 3 else if k = 1 then 2 else if k < 5 then 1 else 0)
    (fun _ hk ↦ by split_ifs <;> omega) (by decide)

/-- Rectangular Hermite determinant for $\nu = (3, 1^5)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_three_one_five_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 6 then 1 else 0) =
      -(1 / 8 : ℚ) * (m - 1) * m * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p * (p + 1) *
        gueEvenBaseDet p m :=
  (three_one_five_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (3, 1^5)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_three_one_five_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 3 else if k.1 < 6 then 1 else 0) =
      -(1 / 8 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * p * (p + 1) *
        gueOddBaseDet p m :=
  (three_one_five_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (2^4)$ and even $N = 2m$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_four_even {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 4 then 2 else 0) =
      (1 / 4 : ℚ) * m ^ 2 * (m + 1) ^ 2 * (p - 1) ^ 2 * p ^ 2 * gueEvenBaseDet p m :=
  (two_four_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (2^4)$ and odd $N = 2m + 1$ ($2 \le p$). -/
theorem rectHermiteBoxDet_two_four_odd {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 4 then 2 else 0) =
      (1 / 4 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 1) ^ 2 * p ^ 2 * gueOddBaseDet p m :=
  (two_four_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (2^3, 1^2)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_three_one_one_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 3 then 2 else if k.1 < 5 then 1 else 0) =
      -(1 / 6 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueEvenBaseDet p m :=
  (two_three_one_one_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (2^3, 1^2)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_three_one_one_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 3 then 2 else if k.1 < 5 then 1 else 0) =
      -(1 / 6 : ℚ) * m * (m + 1) ^ 2 * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueOddBaseDet p m :=
  (two_three_one_one_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (2^2, 1^4)$ and even $N = 2m$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_two_one_four_even {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 6 then 1 else 0) =
      (1 / 6 : ℚ) * m ^ 2 * (m + 1) * (m + 2) * (p - 2) * (p - 1) * p ^ 2 * gueEvenBaseDet p m :=
  (two_two_one_four_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (2^2, 1^4)$ and odd $N = 2m + 1$ ($3 \le p$). -/
theorem rectHermiteBoxDet_two_two_one_four_odd {p : ℕ} (hp : 3 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 2 then 2 else if k.1 < 6 then 1 else 0) =
      (1 / 6 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 2) * (p - 1) * p ^ 2 *
        gueOddBaseDet p m :=
  (two_two_one_four_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (2, 1^6)$ and even $N = 2m$ ($4 \le p$). -/
theorem rectHermiteBoxDet_two_one_six_even {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 7 then 1 else 0) =
      -(1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueEvenBaseDet p m :=
  (two_one_six_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (2, 1^6)$ and odd $N = 2m + 1$ ($4 \le p$). -/
theorem rectHermiteBoxDet_two_one_six_odd {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 = 0 then 2 else if k.1 < 7 then 1 else 0) =
      -(1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueOddBaseDet p m :=
  (two_one_six_pair hp m).2

/-- Rectangular Hermite determinant for $\nu = (1^8)$ and even $N = 2m$ ($4 \le p$). -/
theorem rectHermiteBoxDet_one_eight_even {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m) p (fun k ↦ if k.1 < 8 then 1 else 0) =
      (1 / 24 : ℚ) * m * (m + 1) * (m + 2) * (m + 3) * (p - 3) * (p - 2) * (p - 1) * p *
        gueEvenBaseDet p m :=
  (one_eight_pair hp m).1

/-- Rectangular Hermite determinant for $\nu = (1^8)$ and odd $N = 2m + 1$ ($4 \le p$). -/
theorem rectHermiteBoxDet_one_eight_odd {p : ℕ} (hp : 4 ≤ p) (m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p (fun k ↦ if k.1 < 8 then 1 else 0) =
      (1 / 24 : ℚ) * (m + 1) * (m + 2) * (m + 3) * (m + 4) * (p - 3) * (p - 2) * (p - 1) * p *
        gueOddBaseDet p m :=
  (one_eight_pair hp m).2

end WeightEight

/-! ### Weight-8 weighted sums over `(rectangle (2 * p) N).subdiagrams` -/

section WeightEightSum

/-- Weight-$8$ sum in the moment expansion for even $N = 2m$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_eight_sum_even (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 8),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m) p (fun k ↦ ν.rowLen k) =
      ((2 * m : ℚ) * (p : ℚ) *
        (4 * (2 * m : ℚ) ^ 2 - 17 * (2 * m : ℚ) * (p : ℚ) + 16 * (p : ℚ) ^ 2 + 2) /
        40320) * gueEvenBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_eight_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1, 1, 1, 1, 1]) (1 / 40320)
      (fun hl _ ↦ rectHermiteBoxDet_one_eight_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ m = 0) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1, 1, 1, 1, 1]) (1 / 5760)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_six_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ m = 0) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 1, 1, 1, 1]) (1 / 2016)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_one_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2, 1, 1]) (1 / 1440)
      (fun hl _ ↦ rectHermiteBoxDet_two_three_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp; split_ifs <;> omega)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2, 2]) (1 / 2880)
      (fun hl _ ↦ rectHermiteBoxDet_two_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1, 1, 1, 1, 1]) (1 / 1920)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_five_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 2, 1, 1, 1]) (1 / 630)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_one_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [3, 2, 2, 1]) (1 / 576)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_two_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 3, 1, 1]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 3, 2]) (1 / 960)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 1, 1, 1, 1]) (1 / 1152)
      (fun hl _ ↦ rectHermiteBoxDet_four_one_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2, 1, 1]) (1 / 448)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2, 2]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 3, 1]) (1 / 576)
      (fun hl _ ↦ rectHermiteBoxDet_four_three_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 4]) (1 / 2880)
      (fun hl _ ↦ rectHermiteBoxDet_four_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 1, 1, 1]) (1 / 1152)
      (fun hl _ ↦ rectHermiteBoxDet_five_one_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 2, 1]) (1 / 630)
      (fun hl _ ↦ rectHermiteBoxDet_five_two_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [5, 3]) (1 / 1440)
      (fun hl _ ↦ rectHermiteBoxDet_five_three_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6, 1, 1]) (1 / 1920)
      (fun hl _ ↦ rectHermiteBoxDet_six_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6, 2]) (1 / 2016)
      (fun hl _ ↦ rectHermiteBoxDet_six_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [7, 1]) (1 / 5760)
      (fun hl _ ↦ rectHermiteBoxDet_seven_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [8]) (1 / 40320)
      (fun hl _ ↦ rectHermiteBoxDet_eight_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num)]
  ring

/-- Weight-$8$ sum in the moment expansion for odd $N = 2m + 1$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_eight_sum_odd (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 8),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν.rowLen k) =
      ((p : ℚ) *
        (-4 * ((2 * m + 1 : ℕ) : ℚ) ^ 3 + 15 * ((2 * m + 1 : ℕ) : ℚ) ^ 2 * (p : ℚ) -
          6 * ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ) ^ 2 - 2 * ((2 * m + 1 : ℕ) : ℚ) +
          (p : ℚ) ^ 3 - 4 * (p : ℚ)) / 40320) * gueOddBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_eight_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1, 1, 1, 1, 1]) (1 / 40320)
      (fun hl _ ↦ rectHermiteBoxDet_one_eight_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1, 1, 1, 1, 1]) (1 / 5760)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_six_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ m = 0) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 1, 1, 1, 1]) (1 / 2016)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_one_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2, 1, 1]) (1 / 1440)
      (fun hl _ ↦ rectHermiteBoxDet_two_three_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp; split_ifs <;> omega)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2, 2, 2]) (1 / 2880)
      (fun hl _ ↦ rectHermiteBoxDet_two_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1, 1, 1, 1, 1]) (1 / 1920)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_five_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 2, 1, 1, 1]) (1 / 630)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_one_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [3, 2, 2, 1]) (1 / 576)
      (fun hl _ ↦ rectHermiteBoxDet_three_two_two_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 3, 1, 1]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 3, 2]) (1 / 960)
      (fun hl _ ↦ rectHermiteBoxDet_three_three_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 1, 1, 1, 1]) (1 / 1152)
      (fun hl _ ↦ rectHermiteBoxDet_four_one_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ p = 2 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2, 1, 1]) (1 / 448)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 2, 2]) (1 / 720)
      (fun hl _ ↦ rectHermiteBoxDet_four_two_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 3, 1]) (1 / 576)
      (fun hl _ ↦ rectHermiteBoxDet_four_three_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4, 4]) (1 / 2880)
      (fun hl _ ↦ rectHermiteBoxDet_four_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 1, 1, 1]) (1 / 1152)
      (fun hl _ ↦ rectHermiteBoxDet_five_one_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [5, 2, 1]) (1 / 630)
      (fun hl _ ↦ rectHermiteBoxDet_five_two_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp) (fun _ ↦ rfl),
    boundedPart_eval_term (w := [5, 3]) (1 / 1440)
      (fun hl _ ↦ rectHermiteBoxDet_five_three_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6, 1, 1]) (1 / 1920)
      (fun hl _ ↦ rectHermiteBoxDet_six_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [6, 2]) (1 / 2016)
      (fun hl _ ↦ rectHermiteBoxDet_six_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [7, 1]) (1 / 5760)
      (fun hl _ ↦ rectHermiteBoxDet_seven_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2) with
        rfl | rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [8]) (1 / 40320)
      (fun hl _ ↦ rectHermiteBoxDet_eight_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with
        rfl | rfl | rfl | rfl | rfl <;> norm_num)]
  push_cast; ring

end WeightEightSum

/-! ### Low-weight ($w \in \{0, 2, 4\}$) weighted sums over `(rectangle (2 * p) N).subdiagrams` -/

section LowWeightSums

/-- Weight-$0$ sum in the moment expansion for even $N = 2m$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_zero_sum_even (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 0),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m) p (fun k ↦ ν.rowLen k) =
      gueEvenBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_zero_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := []) (g := 0) 1
      (fun _ _ ↦ rectHermiteBoxDet_zero_even p m)
      (fun _ _ ↦ rfl) (fun h ↦ by simp at h)]
  ring

/-- Weight-$0$ sum in the moment expansion for odd $N = 2m + 1$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_zero_sum_odd (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 0),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν.rowLen k) =
      gueOddBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_zero_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := []) (g := 0) 1
      (fun _ _ ↦ rectHermiteBoxDet_zero_odd p m)
      (fun _ _ ↦ rfl) (fun h ↦ by simp at h)]
  ring

/-- Weight-$2$ sum in the moment expansion for even $N = 2m$ (all $m, p \in \mathbb{N}$): zero. -/
theorem rectHermiteBoxDet_weight_two_sum_even (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 2),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m) p (fun k ↦ ν.rowLen k) = 0 := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_two_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1]) (1 / 2)
      (fun hl _ ↦ rectHermiteBoxDet_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2]) (1 / 2)
      (fun hl _ ↦ rectHermiteBoxDet_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num)]
  ring

/-- Weight-$2$ sum in the moment expansion for odd $N = 2m + 1$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_two_sum_odd (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 2),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν.rowLen k) =
      -((p : ℚ) / 2) * gueOddBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_two_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1]) (1 / 2)
      (fun hl _ ↦ rectHermiteBoxDet_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0) with rfl; norm_num),
    boundedPart_eval_term (w := [2]) (1 / 2)
      (fun hl _ ↦ rectHermiteBoxDet_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num)]
  ring

/-- Weight-$4$ sum in the moment expansion for even $N = 2m$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_four_sum_even (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m)).subdiagrams.filter (·.card = 4),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m) p (fun k ↦ ν.rowLen k) =
      ((2 * m : ℚ) * (p : ℚ) / 24) * gueEvenBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_four_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1]) (1 / 24)
      (fun hl _ ↦ rectHermiteBoxDet_one_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1]) (1 / 8)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2]) (1 / 12)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1]) (1 / 8)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4]) (1 / 24)
      (fun hl _ ↦ rectHermiteBoxDet_four_even (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num)]
  ring

/-- Weight-$4$ sum in the moment expansion for odd $N = 2m + 1$ (all $m, p \in \mathbb{N}$). -/
theorem rectHermiteBoxDet_weight_four_sum_odd (m p : ℕ) :
    ∑ ν ∈ (YoungDiagram.rectangle (2 * p) (2 * m + 1)).subdiagrams.filter (·.card = 4),
        ((Module.finrank ℚ (TauCeti.spechtModule (R := ℚ)
          (TauCeti.shapePartition ν)) : ℚ) / (ν.card.factorial : ℚ)) *
          rectHermiteBoxDet (2 * m + 1) p (fun k ↦ ν.rowLen k) =
      (((p : ℚ) ^ 2 - ((2 * m + 1 : ℕ) : ℚ) * (p : ℚ)) / 24) * gueOddBaseDet p m := by
  rw [sum_subdiagrams_filter_card_eq, boundedParts_four_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rw [boundedPart_eval_term (w := [1, 1, 1, 1]) (1 / 24)
      (fun hl _ ↦ rectHermiteBoxDet_one_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1) with rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 1, 1]) (1 / 8)
      (fun hl _ ↦ rectHermiteBoxDet_two_one_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ p = 1 ∨ m = 0) with
        rfl | rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [2, 2]) (1 / 12)
      (fun hl _ ↦ rectHermiteBoxDet_two_two_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [3, 1]) (1 / 8)
      (fun hl _ ↦ rectHermiteBoxDet_three_one_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | _ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0) with rfl | rfl <;> norm_num),
    boundedPart_eval_term (w := [4]) (1 / 24)
      (fun hl _ ↦ rectHermiteBoxDet_four_odd (by simp at hl; omega) m)
      (fun _ k ↦ by rcases k with ⟨_ | k, _⟩ <;> simp)
      (fun h ↦ by simp at h; rcases (by omega : p = 0 ∨ m = 0 ∨ m = 1) with
        rfl | rfl | rfl <;> norm_num)]
  push_cast; ring

end LowWeightSums

end Papers.arxiv_2106_11743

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

public import PaperLib.Combinatorics.SymmetricFunction.MultivariateMonic.Classical
public import PaperLib.RepresentationTheory.SymmetricGroup.JucysMurphy
public import Mathlib.LinearAlgebra.Vandermonde

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Hermite Rectangular Box Determinants and Factorial Ratio Identities

This module develops the combinatorics and determinantal structure of the Hermite rectangular
transition determinant $D_{(N^{2p})\nu}^{(H)}$ and the GUE characteristic-polynomial moment
constants $C_{(N^{2p})}(2p)\,D_{e/o}(N)$ at even and odd matrix dimensions $N$, together with
bridges to the canonical `MvPolynomial.hermiteTransDet` and `YoungDiagram.shiftedContentProd`
carriers.

Starting from the parity-supported reciprocal half-factorial
`Papers.arxiv_2106_11743.invEvenHalfFactorial`, we prove:
1. vanishing of `Papers.arxiv_2106_11743.rectHermiteBoxDet N p ν` whenever $\sum_k \nu_k$ is odd
   or the count of columns with even $k - \nu_k$ differs from $p$;
2. the two-block parity factorization
   `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_mul_block` into $p \times p$ blocks indexed by
   row parity and parity of $k - \nu_k$;
3. exact Vandermonde evaluation in the falling-factorial basis `descPochhammer` at $\nu = 0$,
   yielding `Papers.arxiv_2106_11743.gueEvenBaseDet p m` for $N = 2m$ and
   `Papers.arxiv_2106_11743.gueOddBaseDet p m` for $N = 2m + 1$ unconditionally for all
   $m, p \in \mathbb{N}$ (even when $m < p - 1$);
4. closed-form factorial ratio factorizations for
   `Papers.arxiv_2106_11743.rectContentProd (2 * m) (2 * p) *
   Papers.arxiv_2106_11743.gueEvenBaseDet p m` and
   `Papers.arxiv_2106_11743.rectContentProd (2 * m + 1) (2 * p) *
   Papers.arxiv_2106_11743.gueOddBaseDet p m` with the universal constant
   `Papers.arxiv_2106_11743.gueCenterConst p`;
5. exact bridges `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_hermiteTransDet` and
   `Papers.arxiv_2106_11743.rectContentProd_eq_shiftedContentProd` to
   `MvPolynomial.hermiteTransDet` and `YoungDiagram.shiftedContentProd` on
   `YoungDiagram.rectangle`.

All declarations are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2106_11743.invEvenHalfFactorial`,
  `Papers.arxiv_2106_11743.invEvenHalfFactorial_def`: parity- and sign-guarded reciprocal
  half-factorial on $\mathbb{Z}$.
* `Papers.arxiv_2106_11743.rectHermiteMatrix`, `Papers.arxiv_2106_11743.rectHermiteBoxDet`,
  `Papers.arxiv_2106_11743.rectHermiteEvenCols`, `Papers.arxiv_2106_11743.rectHermiteOddCols`,
  `Papers.arxiv_2106_11743.rectHermiteRowEquiv`, `Papers.arxiv_2106_11743.rectHermiteColPerm`:
  the $2p \times 2p$ Hermite rectangular determinant and its parity index decompositions.
* `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_zero_of_card_ne`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_zero_of_odd_sum`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_even_eq_mul_block`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_odd_eq_mul_block`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_mul_block`: vanishing criteria and two-block
  parity factorization.
* `Papers.arxiv_2106_11743.gueEvenBaseDet`, `Papers.arxiv_2106_11743.gueOddBaseDet`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_zero_even`,
  `Papers.arxiv_2106_11743.rectHermiteBoxDet_zero_odd`: exact evaluations at $\nu = 0$.
* `Papers.arxiv_2106_11743.gueCenterConst`, `Papers.arxiv_2106_11743.rectContentProd`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet`,
  `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet`: closed-form factorial ratios for
  $C_{(N^{2p})}(2p)\,D_{e/o}(N)$.
* `Papers.arxiv_2106_11743.rectHermiteBoxDet_eq_hermiteTransDet`,
  `Papers.arxiv_2106_11743.hermiteTransDet_rectangle_bot_even`,
  `Papers.arxiv_2106_11743.hermiteTransDet_rectangle_bot_odd`,
  `Papers.arxiv_2106_11743.rectContentProd_eq_shiftedContentProd`,
  `Papers.arxiv_2106_11743.cast_rectContentProd_eq_shiftedContentProd`: bridges to
  `MvPolynomial.hermiteTransDet` and `YoungDiagram.shiftedContentProd`.

## Source correspondence

* `moments_v7.tex`, Section 4.1:
  - Proposition 4.1 (`\label{eq:D_lambda0}`, lines 406–445):
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_zero_even`,
    `Papers.arxiv_2106_11743.rectHermiteBoxDet_zero_odd`,
    `Papers.arxiv_2106_11743.hermiteTransDet_rectangle_bot_even`,
    `Papers.arxiv_2106_11743.hermiteTransDet_rectangle_bot_odd`.
  - Definitions of $D_e(N)$ and $D_o(N)$ (`\label{eq:De_Do}`, lines 447–452):
    `Papers.arxiv_2106_11743.gueEvenBaseDet`, `Papers.arxiv_2106_11743.gueOddBaseDet`.
  - Factorial-ratio identities for $C_{(N^{2p})}(2p)\,D_{e/o}(N)$ and $\gamma_p$
    (`\label{eq:C_lambda_D}`, lines 462–471):
    `Papers.arxiv_2106_11743.gueCenterConst`, `Papers.arxiv_2106_11743.rectContentProd`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueEvenBaseDet`,
    `Papers.arxiv_2106_11743.rectContentProd_mul_gueOddBaseDet`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators Nat

namespace Papers.arxiv_2106_11743

/-! ### Parity-guarded reciprocal half-factorial -/

section HalfFactorial

/-- Reciprocal half-factorial on $\mathbb{Z}$, returning `((z / 2).toNat ! : ℚ)⁻¹` when `z` is
even and nonnegative, and `0` otherwise. -/
def invEvenHalfFactorial (z : ℤ) : ℚ :=
  if Even z ∧ 0 ≤ z then ((z / 2).toNat ! : ℚ)⁻¹ else 0

/-- Definitional unfolding of `Papers.arxiv_2106_11743.invEvenHalfFactorial`. -/
theorem invEvenHalfFactorial_def (z : ℤ) :
    invEvenHalfFactorial z =
      if Even z ∧ 0 ≤ z then ((z / 2).toNat ! : ℚ)⁻¹ else 0 := by rfl

@[simp]
theorem invEvenHalfFactorial_zero : invEvenHalfFactorial 0 = 1 := by
  simp [invEvenHalfFactorial_def]

@[simp]
theorem invEvenHalfFactorial_of_neg {z : ℤ} (hz : z < 0) :
    invEvenHalfFactorial z = 0 := by
  simp [invEvenHalfFactorial_def, not_le.mpr hz]

@[simp]
theorem invEvenHalfFactorial_of_odd {z : ℤ} (hz : Odd z) :
    invEvenHalfFactorial z = 0 := by
  simp [invEvenHalfFactorial_def, Int.not_even_iff_odd.mpr hz]

@[simp]
theorem invEvenHalfFactorial_two_mul_natCast (n : ℕ) :
    invEvenHalfFactorial (2 * (n : ℤ)) = (n ! : ℚ)⁻¹ := by
  simp [invEvenHalfFactorial_def]

/-- Value of `Papers.arxiv_2106_11743.invEvenHalfFactorial` at any odd integer `2 * z + 1`. -/
theorem invEvenHalfFactorial_two_mul_add_one (z : ℤ) :
    invEvenHalfFactorial (2 * z + 1) = 0 :=
  invEvenHalfFactorial_of_odd ⟨z, by ring⟩

/-- Evaluation of `Papers.arxiv_2106_11743.invEvenHalfFactorial` at a nonnegative even integer
`2 * z`. -/
theorem invEvenHalfFactorial_two_mul_of_nonneg {z : ℤ} (hz : 0 ≤ z) :
    invEvenHalfFactorial (2 * z) = (z.toNat ! : ℚ)⁻¹ := by
  lift z to ℕ using hz
  exact invEvenHalfFactorial_two_mul_natCast z

/-- Falling-factorial identity `invEvenHalfFactorial (2 * (u - a)) = u.descFactorial a / u !`,
holding unconditionally for all `u, a : ℕ` (including when `u < a`). -/
theorem invEvenHalfFactorial_two_mul_eq_descFactorial (u a : ℕ) :
    invEvenHalfFactorial (2 * ((u : ℤ) - (a : ℤ))) = (u.descFactorial a : ℚ) / (u ! : ℚ) := by
  rcases le_or_gt a u with ha | ha
  · have hsub : (u : ℤ) - (a : ℤ) = ((u - a : ℕ) : ℤ) := by omega
    rw [hsub, invEvenHalfFactorial_two_mul_natCast]
    have hfac : (u ! : ℚ) = ((u - a)! : ℚ) * (u.descFactorial a : ℚ) := by
      exact_mod_cast (Nat.factorial_mul_descFactorial ha).symm
    have hd_pos : (0 : ℚ) < (u.descFactorial a : ℚ) := by
      exact_mod_cast Nat.descFactorial_pos.mpr ha
    have hf_pos : (0 : ℚ) < ((u - a)! : ℚ) := by positivity
    rw [hfac]
    field_simp [hf_pos.ne', hd_pos.ne']
  · have hneg : 2 * ((u : ℤ) - (a : ℤ)) < 0 := by omega
    rw [invEvenHalfFactorial_of_neg hneg, Nat.descFactorial_of_lt ha, Nat.cast_zero, zero_div]

end HalfFactorial

/-! ### Hermite rectangular matrix and parity-block decomposition -/

section ParityBlock

/-- The $2p \times 2p$ rectangular Hermite transition matrix associated with `N`, `p`, and
column shifts `ν : Fin (2 * p) → ℕ`. -/
def rectHermiteMatrix (N p : ℕ) (ν : Fin (2 * p) → ℕ) :
    Matrix (Fin (2 * p)) (Fin (2 * p)) ℚ :=
  Matrix.of fun j k : Fin (2 * p) ↦
    invEvenHalfFactorial ((N : ℤ) - (ν k : ℤ) - (j : ℤ) + (k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.rectHermiteMatrix`. -/
theorem rectHermiteMatrix_def (N p : ℕ) (ν : Fin (2 * p) → ℕ) :
    rectHermiteMatrix N p ν =
      Matrix.of fun j k : Fin (2 * p) ↦
        invEvenHalfFactorial ((N : ℤ) - (ν k : ℤ) - (j : ℤ) + (k : ℤ)) := by rfl

@[simp]
theorem rectHermiteMatrix_apply (N p : ℕ) (ν : Fin (2 * p) → ℕ) (j k : Fin (2 * p)) :
    rectHermiteMatrix N p ν j k =
      invEvenHalfFactorial ((N : ℤ) - (ν k : ℤ) - (j : ℤ) + (k : ℤ)) := by rfl

/-- The $2p \times 2p$ rectangular Hermite determinant $D_{(N^{2p})\nu}^{(H)}$. -/
def rectHermiteBoxDet (N p : ℕ) (ν : Fin (2 * p) → ℕ) : ℚ :=
  (rectHermiteMatrix N p ν).det

/-- Definitional unfolding of `Papers.arxiv_2106_11743.rectHermiteBoxDet`. -/
theorem rectHermiteBoxDet_def (N p : ℕ) (ν : Fin (2 * p) → ℕ) :
    rectHermiteBoxDet N p ν =
      (Matrix.of fun j k : Fin (2 * p) ↦
        invEvenHalfFactorial ((N : ℤ) - (ν k : ℤ) - (j : ℤ) + (k : ℤ))).det := by rfl

@[simp]
theorem rectHermiteBoxDet_zero_dim (N : ℕ) (ν : Fin (2 * 0) → ℕ) :
    rectHermiteBoxDet N 0 ν = 1 := by
  simp [rectHermiteBoxDet_def]

/-- Columns `k : Fin (2 * p)` for which `k - ν k` is even. -/
def rectHermiteEvenCols (p : ℕ) (ν : Fin (2 * p) → ℕ) : Finset (Fin (2 * p)) :=
  Finset.univ.filter fun k : Fin (2 * p) ↦ Even ((k : ℤ) - (ν k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.rectHermiteEvenCols`. -/
theorem rectHermiteEvenCols_def (p : ℕ) (ν : Fin (2 * p) → ℕ) :
    rectHermiteEvenCols p ν =
      Finset.univ.filter fun k : Fin (2 * p) ↦ Even ((k : ℤ) - (ν k : ℤ)) := by rfl

/-- Columns `k : Fin (2 * p)` for which `k - ν k` is odd. -/
def rectHermiteOddCols (p : ℕ) (ν : Fin (2 * p) → ℕ) : Finset (Fin (2 * p)) :=
  Finset.univ.filter fun k : Fin (2 * p) ↦ ¬ Even ((k : ℤ) - (ν k : ℤ))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.rectHermiteOddCols`. -/
theorem rectHermiteOddCols_def (p : ℕ) (ν : Fin (2 * p) → ℕ) :
    rectHermiteOddCols p ν =
      Finset.univ.filter fun k : Fin (2 * p) ↦ ¬ Even ((k : ℤ) - (ν k : ℤ)) := by rfl

@[simp]
theorem mem_rectHermiteEvenCols {p : ℕ} {ν : Fin (2 * p) → ℕ} {k : Fin (2 * p)} :
    k ∈ rectHermiteEvenCols p ν ↔ Even ((k : ℤ) - (ν k : ℤ)) := by
  simp [rectHermiteEvenCols_def]

@[simp]
theorem mem_rectHermiteOddCols {p : ℕ} {ν : Fin (2 * p) → ℕ} {k : Fin (2 * p)} :
    k ∈ rectHermiteOddCols p ν ↔ ¬ Even ((k : ℤ) - (ν k : ℤ)) := by
  simp [rectHermiteOddCols_def]

/-- The even and odd column counts sum to `2 * p`. -/
theorem rectHermiteEvenCols_card_add_oddCols_card (p : ℕ) (ν : Fin (2 * p) → ℕ) :
    (rectHermiteEvenCols p ν).card + (rectHermiteOddCols p ν).card = 2 * p := by
  rw [rectHermiteEvenCols_def, rectHermiteOddCols_def,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

/-- When `rectHermiteEvenCols p ν` has cardinality `p`, so does `rectHermiteOddCols p ν`. -/
theorem rectHermiteOddCols_card_eq {p : ℕ} {ν : Fin (2 * p) → ℕ}
    (he : (rectHermiteEvenCols p ν).card = p) :
    (rectHermiteOddCols p ν).card = p := by
  have hsum := rectHermiteEvenCols_card_add_oddCols_card p ν
  omega

/-- Canonical equivalence `Fin p ⊕ Fin p ≃ Fin (2 * p)` splitting `Fin (2 * p)` into even indices
(`Sum.inl a ↦ 2 * a`) and odd indices (`Sum.inr a ↦ 2 * a + 1`). -/
def rectHermiteRowEquiv (p : ℕ) : Fin p ⊕ Fin p ≃ Fin (2 * p) where
  toFun := Sum.elim (fun a ↦ ⟨2 * a.1, by omega⟩) (fun a ↦ ⟨2 * a.1 + 1, by omega⟩)
  invFun j :=
    if j.1 % 2 = 0 then Sum.inl ⟨j.1 / 2, by have := j.isLt; omega⟩
    else Sum.inr ⟨j.1 / 2, by have := j.isLt; omega⟩
  left_inv x := by
    rcases x with a | a
    · have hmod : (2 * a.1) % 2 = 0 := by omega
      have hdiv : (2 * a.1) / 2 = a.1 := by omega
      simp [hmod, hdiv]
    · have hdiv : (2 * a.1 + 1) / 2 = a.1 := by omega
      simp [hdiv]
  right_inv j := by
    have hjlt := j.isLt
    by_cases hj : j.1 % 2 = 0
    · simp only [hj, ↓reduceIte, Sum.elim_inl, Fin.ext_iff]; omega
    · simp only [hj, ↓reduceIte, Sum.elim_inr, Fin.ext_iff]; omega

@[simp]
theorem rectHermiteRowEquiv_inl (p : ℕ) (a : Fin p) :
    (rectHermiteRowEquiv p (Sum.inl a) : ℕ) = 2 * a.1 := by rfl

@[simp]
theorem rectHermiteRowEquiv_inr (p : ℕ) (a : Fin p) :
    (rectHermiteRowEquiv p (Sum.inr a) : ℕ) = 2 * a.1 + 1 := by rfl

private lemma rectHermiteRowEquiv_eq_zero_cols (p : ℕ) :
    rectHermiteEvenCols p 0 = Finset.image (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a))
      Finset.univ := by
  ext k
  simp only [mem_rectHermiteEvenCols, Pi.zero_apply, Nat.cast_zero, sub_zero,
    Finset.mem_image, Finset.mem_univ, true_and, Int.even_natCast]
  constructor
  · rintro ⟨r, hr⟩
    have hk := k.isLt
    refine ⟨⟨k.1 / 2, by omega⟩, Fin.ext ?_⟩
    simp only [rectHermiteRowEquiv_inl]
    omega
  · rintro ⟨a, rfl⟩
    exact ⟨a.1, by rw [rectHermiteRowEquiv_inl]; omega⟩

private lemma rectHermiteEvenCols_zero_card (p : ℕ) :
    (rectHermiteEvenCols p 0).card = p := by
  rw [rectHermiteRowEquiv_eq_zero_cols, Finset.card_image_of_injective]
  · simp
  · intro a b h
    exact Sum.inl.inj ((rectHermiteRowEquiv p).injective h)

private noncomputable def rectHermiteColEquiv (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) : Fin p ⊕ Fin p ≃ Fin (2 * p) :=
  Equiv.ofBijective
    (Sum.elim ((rectHermiteEvenCols p ν).orderEmbOfFin he)
      ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he)))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      rintro (a | a) (b | b) h
      · exact congrArg Sum.inl (((rectHermiteEvenCols p ν).orderEmbOfFin he).injective h)
      · have ha := Finset.orderEmbOfFin_mem (rectHermiteEvenCols p ν) he a
        have hb := Finset.orderEmbOfFin_mem (rectHermiteOddCols p ν)
          (rectHermiteOddCols_card_eq he) b
        change ((rectHermiteEvenCols p ν).orderEmbOfFin he) a =
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he)) b at h
        rw [h] at ha
        exact absurd (mem_rectHermiteEvenCols.mp ha) (mem_rectHermiteOddCols.mp hb)
      · have ha := Finset.orderEmbOfFin_mem (rectHermiteOddCols p ν)
          (rectHermiteOddCols_card_eq he) a
        have hb := Finset.orderEmbOfFin_mem (rectHermiteEvenCols p ν) he b
        change ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he)) a =
          ((rectHermiteEvenCols p ν).orderEmbOfFin he) b at h
        rw [← h] at hb
        exact absurd (mem_rectHermiteEvenCols.mp hb) (mem_rectHermiteOddCols.mp ha)
      · exact congrArg Sum.inr
          (((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he)).injective h),
      by simp [Fintype.card_sum]; omega⟩)

/-- Column permutation sending `2 * a` to the `a`-th column with even `k - ν k` and `2 * a + 1`
to the `a`-th column with odd `k - ν k`, whenever both parity classes have cardinality `p`. -/
noncomputable def rectHermiteColPerm (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) : Equiv.Perm (Fin (2 * p)) :=
  (rectHermiteRowEquiv p).symm.trans (rectHermiteColEquiv p ν he)

private lemma rectHermiteColEquiv_inl (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) (a : Fin p) :
    rectHermiteColEquiv p ν he (Sum.inl a) = (rectHermiteEvenCols p ν).orderEmbOfFin he a := by
  simp [rectHermiteColEquiv]

private lemma rectHermiteColEquiv_inr (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) (a : Fin p) :
    rectHermiteColEquiv p ν he (Sum.inr a) =
      (rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) a := by
  simp [rectHermiteColEquiv]

/-- Action of `Papers.arxiv_2106_11743.rectHermiteColPerm` on even indices `2 * a`. -/
theorem rectHermiteColPerm_even (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) (a : Fin p) :
    rectHermiteColPerm p ν he (rectHermiteRowEquiv p (Sum.inl a)) =
      (rectHermiteEvenCols p ν).orderEmbOfFin he a := by
  simp [rectHermiteColPerm, rectHermiteColEquiv]

/-- Action of `Papers.arxiv_2106_11743.rectHermiteColPerm` on odd indices `2 * a + 1`. -/
theorem rectHermiteColPerm_odd (p : ℕ) (ν : Fin (2 * p) → ℕ)
    (he : (rectHermiteEvenCols p ν).card = p) (a : Fin p) :
    rectHermiteColPerm p ν he (rectHermiteRowEquiv p (Sum.inr a)) =
      (rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) a := by
  simp [rectHermiteColPerm, rectHermiteColEquiv]

private lemma rectHermiteMatrix_eq_zero_of_parity_ne {N p : ℕ} {ν : Fin (2 * p) → ℕ}
    {j k : Fin (2 * p)}
    (hpar : (Even (N : ℕ) ∧ ¬ (Even (j : ℕ) ↔ Even ((k : ℤ) - (ν k : ℤ)))) ∨
      (¬ Even (N : ℕ) ∧ (Even (j : ℕ) ↔ Even ((k : ℤ) - (ν k : ℤ))))) :
    rectHermiteMatrix N p ν j k = 0 := by
  rw [rectHermiteMatrix_apply]
  apply invEvenHalfFactorial_of_odd
  rw [← Int.not_even_iff_odd]
  intro hev
  have h1 : (N : ℤ) - (ν k : ℤ) - (j : ℤ) + (k : ℤ) =
      ((N : ℤ) - (j : ℤ)) + ((k : ℤ) - (ν k : ℤ)) := by ring
  rw [h1, Int.even_add, Int.even_sub] at hev
  have hN : Even (N : ℤ) ↔ Even (N : ℕ) := Int.even_natCast N
  have hj : Even (j : ℤ) ↔ Even (j : ℕ) := Int.even_natCast (j : ℕ)
  tauto

private lemma card_even_rows (p : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * p) ↦ Even (j : ℕ)).card = p := by
  have himg : Finset.univ.filter (fun j : Fin (2 * p) ↦ Even (j : ℕ)) =
      Finset.image (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a)) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨r, hr⟩
      have hj := j.isLt
      refine ⟨⟨j.1 / 2, by omega⟩, Fin.ext ?_⟩
      simp only [rectHermiteRowEquiv_inl]
      omega
    · rintro ⟨a, rfl⟩
      exact ⟨a.1, by rw [rectHermiteRowEquiv_inl]; omega⟩
  rw [himg, Finset.card_image_of_injective _ (fun a b hab ↦
    Sum.inl.inj ((rectHermiteRowEquiv p).injective hab)), Finset.card_univ, Fintype.card_fin]

private lemma card_odd_rows (p : ℕ) :
    (Finset.univ.filter fun j : Fin (2 * p) ↦ ¬ Even (j : ℕ)).card = p := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * p))))
    (fun j ↦ Even (j : ℕ))
  rw [card_even_rows, Finset.card_univ, Fintype.card_fin] at h
  omega

/-- Vanishing of `Papers.arxiv_2106_11743.rectHermiteBoxDet` whenever the count of columns `k`
with `k - ν k` even differs from `p`. -/
theorem rectHermiteBoxDet_eq_zero_of_card_ne {N p : ℕ} {ν : Fin (2 * p) → ℕ}
    (h : (rectHermiteEvenCols p ν).card ≠ p) : rectHermiteBoxDet N p ν = 0 := by
  rw [rectHermiteBoxDet_def, ← rectHermiteMatrix_def, ← Matrix.det_transpose, Matrix.det_apply]
  refine Finset.sum_eq_zero fun σ _ ↦ ?_
  by_cases hprod : (∏ j : Fin (2 * p), rectHermiteMatrix N p ν j (σ j)) = 0
  · simp only [Matrix.transpose_apply]
    rw [hprod, smul_zero]
  · exfalso
    have hentry : ∀ j : Fin (2 * p), rectHermiteMatrix N p ν j (σ j) ≠ 0 := by
      simpa [Finset.prod_eq_zero_iff] using hprod
    let sRow : Finset (Fin (2 * p)) :=
      Finset.univ.filter fun j : Fin (2 * p) ↦ Even (j : ℕ)
    rcases Nat.even_or_odd N with hNe | hNo
    · have hbij : Finset.image σ sRow = rectHermiteEvenCols p ν := by
        ext k
        simp only [Finset.mem_image, sRow, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_rectHermiteEvenCols]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_contra hk
          exact hentry j (rectHermiteMatrix_eq_zero_of_parity_ne (Or.inl ⟨hNe, by tauto⟩))
        · intro hk
          refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
          by_contra hj
          have hne := hentry (σ.symm k)
          rw [σ.apply_symm_apply] at hne
          exact hne (rectHermiteMatrix_eq_zero_of_parity_ne (Or.inl ⟨hNe, by tauto⟩))
      have hcard := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective _ σ.injective, card_even_rows] at hcard
      exact h hcard.symm
    · have hNe : ¬ Even (N : ℕ) := Nat.not_even_iff_odd.mpr hNo
      have hbij : Finset.image σ sRow = rectHermiteOddCols p ν := by
        ext k
        simp only [Finset.mem_image, sRow, Finset.mem_filter, Finset.mem_univ, true_and,
          mem_rectHermiteOddCols]
        constructor
        · rintro ⟨j, hj, rfl⟩
          by_contra hk
          exact hentry j (rectHermiteMatrix_eq_zero_of_parity_ne (Or.inr ⟨hNe, by tauto⟩))
        · intro hk
          refine ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩
          by_contra hj
          have hne := hentry (σ.symm k)
          rw [σ.apply_symm_apply] at hne
          exact hne (rectHermiteMatrix_eq_zero_of_parity_ne (Or.inr ⟨hNe, by tauto⟩))
      have hcard := congrArg Finset.card hbij
      rw [Finset.card_image_of_injective _ σ.injective, card_even_rows] at hcard
      have hsum := rectHermiteEvenCols_card_add_oddCols_card p ν
      omega

private lemma even_sum_iff_even_card_filter_not_even {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    Even (∑ k ∈ s, f k) ↔ Even (s.filter fun k ↦ ¬ Even (f k)).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Int.even_add, Finset.filter_insert]
    split_ifs with hfa
    · simpa [hfa] using ih
    · have hmem : a ∉ s.filter (fun k ↦ ¬ Even (f k)) := fun h ↦ ha (Finset.mem_filter.mp h).1
      rw [Finset.card_insert_of_notMem hmem, Nat.even_add_one]
      tauto

/-- Vanishing of `Papers.arxiv_2106_11743.rectHermiteBoxDet` whenever the total weight
`∑ k, ν k` is odd. -/
theorem rectHermiteBoxDet_eq_zero_of_odd_sum {N p : ℕ} {ν : Fin (2 * p) → ℕ}
    (hν : Odd (∑ k : Fin (2 * p), ν k)) : rectHermiteBoxDet N p ν = 0 := by
  by_cases he : (rectHermiteEvenCols p ν).card = p
  · exfalso
    have ho : (rectHermiteOddCols p ν).card = p := rectHermiteOddCols_card_eq he
    have h1 : Even (∑ k : Fin (2 * p), ((k : ℤ) - (ν k : ℤ))) ↔ Even p := by
      rw [even_sum_iff_even_card_filter_not_even, ← rectHermiteOddCols_def, ho]
    have h2 : Even (∑ k : Fin (2 * p), (k : ℤ)) ↔ Even p := by
      rw [even_sum_iff_even_card_filter_not_even]
      have hfil : Finset.univ.filter (fun k : Fin (2 * p) ↦ ¬ Even (k : ℤ)) =
          Finset.univ.filter (fun k : Fin (2 * p) ↦ ¬ Even (k : ℕ)) := by
        ext k; simp [Int.even_natCast]
      rw [hfil, card_odd_rows]
    have hdiff : Even (∑ k : Fin (2 * p), (ν k : ℤ)) := by
      have heq : ∑ k : Fin (2 * p), (ν k : ℤ) =
          (∑ k : Fin (2 * p), (k : ℤ)) - ∑ k : Fin (2 * p), ((k : ℤ) - (ν k : ℤ)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq, Int.even_sub]
      exact h2.trans h1.symm
    have hoddZ : Odd (∑ k : Fin (2 * p), (ν k : ℤ)) := by exact_mod_cast hν
    exact Int.not_even_iff_odd.mpr hoddZ hdiff
  · exact rectHermiteBoxDet_eq_zero_of_card_ne he

private lemma sign_sumComm_self (α : Type*) [Fintype α] [DecidableEq α] :
    Equiv.Perm.sign (Equiv.sumComm α α) = (-1 : ℤˣ) ^ Fintype.card α := by
  let e : α ⊕ α ≃ α × Bool :=
    { toFun := Sum.elim (fun a ↦ (a, false)) (fun a ↦ (a, true))
      invFun := fun x ↦ if x.2 then Sum.inr x.1 else Sum.inl x.1
      left_inv := fun x ↦ by rcases x with a | a <;> simp
      right_inv := fun x ↦ by rcases x with ⟨a, b⟩; cases b <;> simp }
  let τ : Equiv.Perm (α × Bool) := Equiv.prodCongrRight fun _ ↦ Equiv.swap false true
  have hsign : Equiv.Perm.sign (Equiv.sumComm α α) = Equiv.Perm.sign τ := by
    refine Equiv.Perm.sign_eq_sign_of_equiv (Equiv.sumComm α α) τ e fun x ↦ ?_
    rcases x with a | a <;> simp [e, τ]
  rw [hsign, Equiv.Perm.sign_prodCongrRight]
  simp

private lemma det_fromBlocks_zero_diag {R : Type*} [CommRing R] (p : ℕ)
    (A B : Matrix (Fin p) (Fin p) R) :
    (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) R) A B 0).det =
      (-1 : R) ^ p * A.det * B.det := by
  have hsub :
      (Matrix.fromBlocks (0 : Matrix (Fin p) (Fin p) R) A B 0).submatrix id
          (Equiv.sumComm (Fin p) (Fin p)) =
        Matrix.fromBlocks A 0 0 B := by
    ext (i | i) (j | j) <;> simp
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_permute', Matrix.det_fromBlocks_zero₁₂, sign_sumComm_self, Fintype.card_fin]
    at hdet
  have hpow : (((-1 : ℤˣ) ^ p : ℤˣ) : R) = (-1 : R) ^ p := by push_cast; rfl
  rw [hpow] at hdet
  have hmul := congrArg (fun x : R ↦ (-1 : R) ^ p * x) hdet
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at hmul
  rw [hmul]
  ring

private lemma rectHermite_submatrix_perm_eq {N p : ℕ} {ν : Fin (2 * p) → ℕ}
    (he : (rectHermiteEvenCols p ν).card = p) :
    (rectHermiteMatrix N p ν).submatrix (rectHermiteRowEquiv p) (rectHermiteColEquiv p ν he) =
      ((rectHermiteMatrix N p ν).submatrix id (rectHermiteColPerm p ν he)).submatrix
        (rectHermiteRowEquiv p) (rectHermiteRowEquiv p) := by
  ext x y
  rcases x with a | a <;> rcases y with b | b <;>
    simp [rectHermiteColPerm, rectHermiteColEquiv]

private lemma inv_sign_sq_mul {p : ℕ} {R : Type*} [CommRing R] (σ : Equiv.Perm (Fin (2 * p)))
    (x : R) :
    (Equiv.Perm.sign σ : R) * ((Equiv.Perm.sign σ : R) * x) = x := by
  rw [← mul_assoc]
  have hz : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have h1 : (Equiv.Perm.sign σ : R) * (Equiv.Perm.sign σ : R) = 1 := by
    rw [← Int.cast_mul, hz, Int.cast_one]
  rw [h1, one_mul]

/-- Even-$N$ two-block parity factorization of `Papers.arxiv_2106_11743.rectHermiteBoxDet`. -/
theorem rectHermiteBoxDet_even_eq_mul_block {m p : ℕ} {ν : Fin (2 * p) → ℕ}
    (he : (rectHermiteEvenCols p ν).card = p) :
    rectHermiteBoxDet (2 * m) p ν =
      (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) *
        ((rectHermiteMatrix (2 * m) p ν).submatrix
          (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a))
          ((rectHermiteEvenCols p ν).orderEmbOfFin he)).det *
        ((rectHermiteMatrix (2 * m) p ν).submatrix
          (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a))
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he))).det := by
  let eRow := rectHermiteRowEquiv p
  let eCol := rectHermiteColEquiv p ν he
  let M := rectHermiteMatrix (2 * m) p ν
  let B : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℚ := M.submatrix eRow eCol
  have hB12 : B.toBlocks₁₂ = 0 := by
    ext a b
    refine rectHermiteMatrix_eq_zero_of_parity_ne (Or.inl ⟨⟨m, by omega⟩, ?_⟩)
    have ha : Even (eRow (Sum.inl a) : ℕ) := ⟨a.1, by simp [eRow]; omega⟩
    have hb : ¬ Even ((eCol (Sum.inr b) : ℤ) - (ν (eCol (Sum.inr b)) : ℤ)) := by
      rw [← mem_rectHermiteOddCols]
      change rectHermiteColEquiv p ν he (Sum.inr b) ∈ rectHermiteOddCols p ν
      rw [rectHermiteColEquiv_inr]
      exact Finset.orderEmbOfFin_mem _ _ _
    tauto
  have hB21 : B.toBlocks₂₁ = 0 := by
    ext a b
    refine rectHermiteMatrix_eq_zero_of_parity_ne (Or.inl ⟨⟨m, by omega⟩, ?_⟩)
    have ha : ¬ Even (eRow (Sum.inr a) : ℕ) :=
      Nat.not_even_iff_odd.mpr ⟨a.1, by simp [eRow]⟩
    have hb : Even ((eCol (Sum.inl b) : ℤ) - (ν (eCol (Sum.inl b)) : ℤ)) := by
      rw [← mem_rectHermiteEvenCols]
      change rectHermiteColEquiv p ν he (Sum.inl b) ∈ rectHermiteEvenCols p ν
      rw [rectHermiteColEquiv_inl]
      exact Finset.orderEmbOfFin_mem _ _ _
    tauto
  have hB_eq : B = Matrix.fromBlocks B.toBlocks₁₁ 0 0 B.toBlocks₂₂ := by
    ext (a | a) (b | b)
    · rfl
    · exact congrFun (congrFun hB12 a) b
    · exact congrFun (congrFun hB21 a) b
    · rfl
  have hdetB : B.det = B.toBlocks₁₁.det * B.toBlocks₂₂.det := by
    conv_lhs => rw [hB_eq, Matrix.det_fromBlocks_zero₁₂]
  have hsub := rectHermite_submatrix_perm_eq (N := 2 * m) he
  change B = _ at hsub
  have hdetM : (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) * M.det = B.det := by
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rw [rectHermiteBoxDet_def, ← rectHermiteMatrix_def]
  change M.det = _
  rw [← inv_sign_sq_mul (rectHermiteColPerm p ν he) M.det, hdetM, hdetB, mul_assoc]
  rfl

/-- Odd-$N$ two-block parity factorization of `Papers.arxiv_2106_11743.rectHermiteBoxDet`. -/
theorem rectHermiteBoxDet_odd_eq_mul_block {m p : ℕ} {ν : Fin (2 * p) → ℕ}
    (he : (rectHermiteEvenCols p ν).card = p) :
    rectHermiteBoxDet (2 * m + 1) p ν =
      (-1 : ℚ) ^ p * (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) *
        ((rectHermiteMatrix (2 * m + 1) p ν).submatrix
          (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a))
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he))).det *
        ((rectHermiteMatrix (2 * m + 1) p ν).submatrix
          (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a))
          ((rectHermiteEvenCols p ν).orderEmbOfFin he)).det := by
  let eRow := rectHermiteRowEquiv p
  let eCol := rectHermiteColEquiv p ν he
  let M := rectHermiteMatrix (2 * m + 1) p ν
  let B : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℚ := M.submatrix eRow eCol
  have hNo : ¬ Even (2 * m + 1) := Nat.not_even_iff_odd.mpr ⟨m, rfl⟩
  have hB11 : B.toBlocks₁₁ = 0 := by
    ext a b
    refine rectHermiteMatrix_eq_zero_of_parity_ne (Or.inr ⟨hNo, ?_⟩)
    have ha : Even (eRow (Sum.inl a) : ℕ) := ⟨a.1, by simp [eRow]; omega⟩
    have hb : Even ((eCol (Sum.inl b) : ℤ) - (ν (eCol (Sum.inl b)) : ℤ)) := by
      rw [← mem_rectHermiteEvenCols]
      change rectHermiteColEquiv p ν he (Sum.inl b) ∈ rectHermiteEvenCols p ν
      rw [rectHermiteColEquiv_inl]
      exact Finset.orderEmbOfFin_mem _ _ _
    tauto
  have hB22 : B.toBlocks₂₂ = 0 := by
    ext a b
    refine rectHermiteMatrix_eq_zero_of_parity_ne (Or.inr ⟨hNo, ?_⟩)
    have ha : ¬ Even (eRow (Sum.inr a) : ℕ) :=
      Nat.not_even_iff_odd.mpr ⟨a.1, by simp [eRow]⟩
    have hb : ¬ Even ((eCol (Sum.inr b) : ℤ) - (ν (eCol (Sum.inr b)) : ℤ)) := by
      rw [← mem_rectHermiteOddCols]
      change rectHermiteColEquiv p ν he (Sum.inr b) ∈ rectHermiteOddCols p ν
      rw [rectHermiteColEquiv_inr]
      exact Finset.orderEmbOfFin_mem _ _ _
    tauto
  have hB_eq : B = Matrix.fromBlocks 0 B.toBlocks₁₂ B.toBlocks₂₁ 0 := by
    ext (a | a) (b | b)
    · exact congrFun (congrFun hB11 a) b
    · rfl
    · rfl
    · exact congrFun (congrFun hB22 a) b
  have hdetB : B.det = (-1 : ℚ) ^ p * B.toBlocks₁₂.det * B.toBlocks₂₁.det := by
    conv_lhs => rw [hB_eq, det_fromBlocks_zero_diag]
  have hsub := rectHermite_submatrix_perm_eq (N := 2 * m + 1) he
  change B = _ at hsub
  have hdetM : (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) * M.det = B.det := by
    rw [hsub, Matrix.det_submatrix_equiv_self, Matrix.det_permute']
  rw [rectHermiteBoxDet_def, ← rectHermiteMatrix_def]
  change M.det = _
  rw [← inv_sign_sq_mul (rectHermiteColPerm p ν he) M.det, hdetM, hdetB]
  change _ = (-1 : ℚ) ^ p * (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) *
      B.toBlocks₁₂.det * B.toBlocks₂₁.det
  ring

/-- General two-block parity factorization of `Papers.arxiv_2106_11743.rectHermiteBoxDet`:
vanishes when the even `k - ν k` column count differs from `p`, and otherwise splits into the
product of two $p \times p$ block determinants with explicit permutation and parity sign. -/
theorem rectHermiteBoxDet_eq_mul_block (N p : ℕ) (ν : Fin (2 * p) → ℕ) :
    rectHermiteBoxDet N p ν =
      if he : (rectHermiteEvenCols p ν).card = p then
        if Even N then
          (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) *
            ((rectHermiteMatrix N p ν).submatrix
              (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a))
              ((rectHermiteEvenCols p ν).orderEmbOfFin he)).det *
            ((rectHermiteMatrix N p ν).submatrix
              (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a))
              ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he))).det
        else
          (-1 : ℚ) ^ p * (Equiv.Perm.sign (rectHermiteColPerm p ν he) : ℚ) *
            ((rectHermiteMatrix N p ν).submatrix
              (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a))
              ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he))).det *
            ((rectHermiteMatrix N p ν).submatrix
              (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a))
              ((rectHermiteEvenCols p ν).orderEmbOfFin he)).det
      else 0 := by
  split_ifs with he hN
  · rcases hN with ⟨m, rfl⟩
    rw [← two_mul m]
    exact rectHermiteBoxDet_even_eq_mul_block he
  · rcases Nat.even_or_odd N with hNe | ⟨m, rfl⟩
    · exact absurd hNe hN
    · exact rectHermiteBoxDet_odd_eq_mul_block he
  · exact rectHermiteBoxDet_eq_zero_of_card_ne he

end ParityBlock

/-! ### Vandermonde block API and base $\nu = 0$ evaluations -/

section BaseEvaluation

/-- Column-vanishing criterion for $p \times p$ half-factorial blocks when some node $s_b < 0$. -/
theorem invEvenHalfFactorial_blockDet_of_neg {p : ℕ} {s : Fin p → ℤ}
    (hs : ∃ b : Fin p, s b < 0) :
    (Matrix.of fun a b : Fin p ↦ invEvenHalfFactorial (2 * (s b - (a : ℤ)))).det = 0 := by
  obtain ⟨b, hb⟩ := hs
  refine Matrix.det_eq_zero_of_column_eq_zero b fun a ↦ ?_
  rw [Matrix.of_apply]
  exact invEvenHalfFactorial_of_neg (by omega)

/-- Vandermonde factorization of $p \times p$ half-factorial blocks for nonnegative integer nodes
`u : Fin p → ℕ`. -/
theorem invEvenHalfFactorial_blockDet_of_nonneg {p : ℕ} {u : Fin p → ℕ} :
    (Matrix.of fun a b : Fin p ↦ invEvenHalfFactorial (2 * ((u b : ℤ) - (a : ℤ)))).det =
      (∏ b : Fin p, ((u b)! : ℚ)⁻¹) * (Matrix.vandermonde (fun b : Fin p ↦ (u b : ℚ))).det := by
  have hmat :
      Matrix.of (fun a b : Fin p ↦ invEvenHalfFactorial (2 * ((u b : ℤ) - (a : ℤ)))) =
        Matrix.of (fun a b : Fin p ↦
          ((u b)! : ℚ)⁻¹ * (descPochhammer ℚ (a : ℕ)).eval (u b : ℚ)) := by
    ext a b
    rw [Matrix.of_apply, Matrix.of_apply, invEvenHalfFactorial_two_mul_eq_descFactorial,
      descPochhammer_eval_eq_descFactorial, div_eq_inv_mul]
  rw [hmat]
  have hrow := Matrix.det_mul_row (fun b : Fin p ↦ ((u b)! : ℚ)⁻¹)
    (Matrix.of fun a b : Fin p ↦ (descPochhammer ℚ (a : ℕ)).eval (u b : ℚ))
  simp only [Matrix.of_apply] at hrow
  rw [hrow]
  congr 1
  rw [← Matrix.det_transpose]
  exact (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde (fun b : Fin p ↦ (u b : ℚ))
    (fun a : Fin p ↦ descPochhammer ℚ (a : ℕ))
    (fun a ↦ descPochhammer_natDegree ℚ (a : ℕ))
    (fun a ↦ monic_descPochhammer ℚ (a : ℕ))).symm

private lemma det_vandermonde_id_rat (p : ℕ) :
    (Matrix.vandermonde (fun b : Fin p ↦ (b : ℚ))).det = ∏ j ∈ Finset.range p, (j ! : ℚ) := by
  cases p with
  | zero => simp
  | succ n =>
    rw [Matrix.det_vandermonde_id_eq_superFactorial, ← Nat.prod_range_succ_factorial,
      Nat.cast_prod]

/-- Base $p \times p$ half-factorial block determinant at consecutive nodes
`a, a + 1, ..., a + p - 1`. -/
theorem invEvenHalfFactorial_blockDet_base (a p : ℕ) :
    (Matrix.of fun r c : Fin p ↦ invEvenHalfFactorial (2 * (((a + c.1 : ℕ) : ℤ) - r.1))).det =
      ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((a + j)! : ℚ)) := by
  rw [invEvenHalfFactorial_blockDet_of_nonneg]
  have hv : (Matrix.vandermonde (fun b : Fin p ↦ ((a + b.1 : ℕ) : ℚ))).det =
      (Matrix.vandermonde (fun b : Fin p ↦ (b : ℚ))).det := by
    have hfun : (fun b : Fin p ↦ ((a + b.1 : ℕ) : ℚ)) = fun b : Fin p ↦ (b : ℚ) + (a : ℚ) := by
      ext b; push_cast; ring
    rw [hfun, Matrix.det_vandermonde_add]
  rw [hv, det_vandermonde_id_rat, ← Fin.prod_univ_eq_prod_range (fun j ↦ (j ! : ℚ)) p,
    ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range (fun j ↦ ((j ! : ℚ) / ((a + j)! : ℚ))) p]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  ring

/-- Submatrix congruence identifying a $p \times p$ parity block of
`Papers.arxiv_2106_11743.rectHermiteMatrix` with a half-factorial block
`invEvenHalfFactorial (2 * (s c - r))`. -/
theorem rectHermite_submatrix_blockDet {N p : ℕ} {ν : Fin (2 * p) → ℕ}
    (row : Fin p → Fin (2 * p)) (col : Fin p → Fin (2 * p)) (s : Fin p → ℤ)
    (h : ∀ r c : Fin p,
      (N : ℤ) - (ν (col c) : ℤ) - (row r : ℤ) + (col c : ℤ) = 2 * (s c - (r : ℤ))) :
    ((rectHermiteMatrix N p ν).submatrix row col).det =
      (Matrix.of fun r c : Fin p ↦ invEvenHalfFactorial (2 * (s c - (r : ℤ)))).det := by
  congr 1; ext r c
  rw [Matrix.submatrix_apply, rectHermiteMatrix_apply, Matrix.of_apply, h r c]

/-- Even-dimensional base determinant $D_e(2m) = \prod_{j=0}^{p-1} \frac{j!^2}{(m+j)!^2}$. -/
def gueEvenBaseDet (p m : ℕ) : ℚ :=
  ∏ j ∈ Finset.range p, ((j ! : ℚ) ^ 2 / ((m + j)! : ℚ) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueEvenBaseDet`. -/
theorem gueEvenBaseDet_def (p m : ℕ) :
    gueEvenBaseDet p m =
      ∏ j ∈ Finset.range p, ((j ! : ℚ) ^ 2 / ((m + j)! : ℚ) ^ 2) := by rfl

@[simp]
theorem gueEvenBaseDet_zero (m : ℕ) : gueEvenBaseDet 0 m = 1 := by
  simp [gueEvenBaseDet_def]

/-- Strict positivity of `Papers.arxiv_2106_11743.gueEvenBaseDet p m` for all `p, m : ℕ`. -/
theorem gueEvenBaseDet_pos (p m : ℕ) : 0 < gueEvenBaseDet p m := by
  rw [gueEvenBaseDet_def]
  exact Finset.prod_pos fun _ _ ↦ by positivity

/-- Odd-dimensional base determinant
$D_o(2m+1) = (-1)^p \frac{m!}{(m+p)!} \prod_{j=0}^{p-1} \frac{j!^2}{(m+j)!^2}$. -/
def gueOddBaseDet (p m : ℕ) : ℚ :=
  (-1 : ℚ) ^ p * (m ! : ℚ) / ((m + p)! : ℚ) *
    ∏ j ∈ Finset.range p, ((j ! : ℚ) ^ 2 / ((m + j)! : ℚ) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueOddBaseDet`. -/
theorem gueOddBaseDet_def (p m : ℕ) :
    gueOddBaseDet p m =
      (-1 : ℚ) ^ p * (m ! : ℚ) / ((m + p)! : ℚ) *
        ∏ j ∈ Finset.range p, ((j ! : ℚ) ^ 2 / ((m + j)! : ℚ) ^ 2) := by rfl

@[simp]
theorem gueOddBaseDet_zero (m : ℕ) : gueOddBaseDet 0 m = 1 := by
  simp [gueOddBaseDet_def, Nat.factorial_ne_zero]

/-- Relation between `Papers.arxiv_2106_11743.gueOddBaseDet` and
`Papers.arxiv_2106_11743.gueEvenBaseDet`. -/
theorem gueOddBaseDet_eq_mul_gueEvenBaseDet (p m : ℕ) :
    gueOddBaseDet p m = (-1 : ℚ) ^ p * (m ! : ℚ) / ((m + p)! : ℚ) * gueEvenBaseDet p m := by
  rw [gueOddBaseDet_def, gueEvenBaseDet_def]

/-- Product-squaring identity relating the $p \times p$ base block determinant to
`Papers.arxiv_2106_11743.gueEvenBaseDet`. -/
theorem prod_div_sq_eq_gueEvenBaseDet (p m : ℕ) :
    (∏ j ∈ Finset.range p, ((j ! : ℚ) / ((m + j)! : ℚ))) *
        (∏ j ∈ Finset.range p, ((j ! : ℚ) / ((m + j)! : ℚ))) =
      gueEvenBaseDet p m := by
  rw [gueEvenBaseDet_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ by ring

/-- Factorial product shift $\prod_{j=0}^{p-1} \frac{j!}{(m+1+j)!} =
\frac{m!}{(m+p)!} \prod_{j=0}^{p-1} \frac{j!}{(m+j)!}$. -/
theorem prod_factorial_div_factorial_add_one (m p : ℕ) :
    ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((m + 1 + j)! : ℚ)) =
      ((m ! : ℚ) / ((m + p)! : ℚ)) * ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((m + j)! : ℚ)) := by
  rw [Finset.prod_div_distrib, Finset.prod_div_distrib]
  have hshift :
      (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * (m ! : ℚ) =
        ((m + p)! : ℚ) * ∏ j ∈ Finset.range p, ((m + j)! : ℚ) := by
    induction p with
    | zero => simp
    | succ p ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ]
      calc (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * ((m + 1 + p)! : ℚ) * (m ! : ℚ)
          = ((∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * (m ! : ℚ)) * ((m + 1 + p)! : ℚ) := by
              ring
        _ = (((m + p)! : ℚ) * ∏ j ∈ Finset.range p, ((m + j)! : ℚ)) * ((m + 1 + p)! : ℚ) := by
              rw [ih]
        _ = ((m + (p + 1))! : ℚ) *
              ((∏ j ∈ Finset.range p, ((m + j)! : ℚ)) * ((m + p)! : ℚ)) := by
              rw [show m + 1 + p = m + (p + 1) by omega]; ring
  have hne1 : (∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne2 : (∏ j ∈ Finset.range p, ((m + j)! : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hne3 : ((m + p)! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [div_mul_div_comm, div_eq_div_iff hne1 (mul_ne_zero hne3 hne2)]
  calc (∏ j ∈ Finset.range p, (j ! : ℚ)) * (((m + p)! : ℚ) * ∏ j ∈ Finset.range p, ((m + j)! : ℚ))
      = (∏ j ∈ Finset.range p, (j ! : ℚ)) *
          ((∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ)) * (m ! : ℚ)) := by rw [← hshift]
    _ = (m ! : ℚ) * (∏ j ∈ Finset.range p, (j ! : ℚ)) *
          ∏ j ∈ Finset.range p, ((m + 1 + j)! : ℚ) := by ring

/-- Column-parity specialization whenever `k - ν k` has the same parity as `k` for every column. -/
theorem rectHermite_parity_same_cols {p : ℕ} {ν : Fin (2 * p) → ℕ}
    (h : ∀ k : Fin (2 * p), Even ((k : ℤ) - (ν k : ℤ)) ↔ Even k.1) :
    (rectHermiteEvenCols p ν).card = p ∧
      ∀ he : (rectHermiteEvenCols p ν).card = p,
        ((rectHermiteEvenCols p ν).orderEmbOfFin he : Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a)) ∧
          ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
              Fin p → Fin (2 * p)) =
            (fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a)) ∧
          rectHermiteColPerm p ν he = 1 := by
  have hS_even : rectHermiteEvenCols p ν = rectHermiteEvenCols p 0 := by
    ext k; simp [mem_rectHermiteEvenCols, h k, Int.even_natCast]
  have hS_odd : rectHermiteOddCols p ν = rectHermiteOddCols p 0 := by
    ext k; simp [mem_rectHermiteOddCols, h k, Int.even_natCast]
  have hcard : (rectHermiteEvenCols p ν).card = p := by
    rw [hS_even, rectHermiteEvenCols_zero_card]
  refine ⟨hcard, fun he ↦ ?_⟩
  have hEmbE :
      ((rectHermiteEvenCols p ν).orderEmbOfFin he : Fin p → Fin (2 * p)) =
        fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inl a) := by
    refine (Finset.orderEmbOfFin_unique he (fun a ↦ ?_) (fun a b hab ↦ ?_)).symm
    · rw [hS_even, mem_rectHermiteEvenCols]
      exact ⟨a.1, by simp [rectHermiteRowEquiv_inl]; omega⟩
    · exact Fin.mk_lt_mk.mpr (by simpa [rectHermiteRowEquiv_inl] using Fin.mk_lt_mk.mp hab)
  have hEmbO :
      ((rectHermiteOddCols p ν).orderEmbOfFin (rectHermiteOddCols_card_eq he) :
          Fin p → Fin (2 * p)) =
        fun a : Fin p ↦ rectHermiteRowEquiv p (Sum.inr a) := by
    refine (Finset.orderEmbOfFin_unique (rectHermiteOddCols_card_eq he) (fun a ↦ ?_)
      (fun a b hab ↦ ?_)).symm
    · rw [hS_odd, mem_rectHermiteOddCols]
      exact Int.not_even_iff_odd.mpr ⟨a.1, by simp [rectHermiteRowEquiv_inr]⟩
    · exact Fin.mk_lt_mk.mpr (by simpa [rectHermiteRowEquiv_inr] using Fin.mk_lt_mk.mp hab)
  refine ⟨hEmbE, hEmbO, ?_⟩
  ext j
  obtain ⟨x, rfl⟩ := (rectHermiteRowEquiv p).surjective j
  rcases x with a | a
  · rw [rectHermiteColPerm_even, hEmbE]; rfl
  · rw [rectHermiteColPerm_odd, hEmbO]; rfl

/-- Exact evaluation of `Papers.arxiv_2106_11743.rectHermiteBoxDet` at $\nu = 0$ and even
$N = 2m$. -/
theorem rectHermiteBoxDet_zero_even (p m : ℕ) :
    rectHermiteBoxDet (2 * m) p 0 = gueEvenBaseDet p m := by
  have hpar := rectHermite_parity_same_cols (ν := (0 : Fin (2 * p) → ℕ)) fun k ↦ by
    simp [Int.even_natCast]
  rcases hpar with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_even_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, one_mul, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp; omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp; omega),
    invEvenHalfFactorial_blockDet_base, prod_div_sq_eq_gueEvenBaseDet]

/-- Exact evaluation of `Papers.arxiv_2106_11743.rectHermiteBoxDet` at $\nu = 0$ and odd
$N = 2m + 1$. -/
theorem rectHermiteBoxDet_zero_odd (p m : ℕ) :
    rectHermiteBoxDet (2 * m + 1) p 0 = gueOddBaseDet p m := by
  have hpar := rectHermite_parity_same_cols (ν := (0 : Fin (2 * p) → ℕ)) fun k ↦ by
    simp [Int.even_natCast]
  rcases hpar with ⟨he, hdata⟩
  rcases hdata he with ⟨hEmbE, hEmbO, hperm⟩
  rw [rectHermiteBoxDet_odd_eq_mul_block he, hperm, Equiv.Perm.sign_one, Units.val_one,
    Int.cast_one, mul_one, hEmbE, hEmbO]
  rw [rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + 1 + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp; omega),
    rectHermite_submatrix_blockDet _ _ (fun c ↦ ((m + c.1 : ℕ) : ℤ))
      (fun r c ↦ by simp; omega),
    invEvenHalfFactorial_blockDet_base, invEvenHalfFactorial_blockDet_base,
    prod_factorial_div_factorial_add_one, gueOddBaseDet_eq_mul_gueEvenBaseDet,
    ← prod_div_sq_eq_gueEvenBaseDet]
  ring

end BaseEvaluation

/-! ### Closed-form factorial ratios for $C_{(N^{2p})}(2p)\,D_{e/o}(N)$ -/

section ContentRatio

/-- Universal constant $\gamma_p = \prod_{j=0}^{p-1} \frac{j!}{(p+j)!}$. -/
def gueCenterConst (p : ℕ) : ℚ :=
  ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((p + j)! : ℚ))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.gueCenterConst`. -/
theorem gueCenterConst_def (p : ℕ) :
    gueCenterConst p = ∏ j ∈ Finset.range p, ((j ! : ℚ) / ((p + j)! : ℚ)) := by rfl

@[simp]
theorem gueCenterConst_zero : gueCenterConst 0 = 1 := by
  simp [gueCenterConst_def]

/-- Strict positivity of `Papers.arxiv_2106_11743.gueCenterConst p` for every `p : ℕ`. -/
theorem gueCenterConst_pos (p : ℕ) : 0 < gueCenterConst p := by
  rw [gueCenterConst_def]
  exact Finset.prod_pos fun _ _ ↦ by positivity

/-- Rectangular partition content product $C_{(N^q)}(q) = \prod_{j=0}^{q-1} \frac{(N+j)!}{j!}$. -/
def rectContentProd (N q : ℕ) : ℚ :=
  ∏ j ∈ Finset.range q, (((N + j)! : ℚ) / (j ! : ℚ))

/-- Definitional unfolding of `Papers.arxiv_2106_11743.rectContentProd`. -/
theorem rectContentProd_def (N q : ℕ) :
    rectContentProd N q = ∏ j ∈ Finset.range q, (((N + j)! : ℚ) / (j ! : ℚ)) := by rfl

@[simp]
theorem rectContentProd_zero_right (N : ℕ) : rectContentProd N 0 = 1 := by
  simp [rectContentProd_def]

/-- Strict positivity of `Papers.arxiv_2106_11743.rectContentProd N q` for all `N, q : ℕ`. -/
theorem rectContentProd_pos (N q : ℕ) : 0 < rectContentProd N q := by
  rw [rectContentProd_def]
  exact Finset.prod_pos fun _ _ ↦ by positivity

private lemma rectContentProd_two_mul (N p : ℕ) :
    rectContentProd N (2 * p) =
      (∏ j ∈ Finset.range p, (((N + j)! : ℚ) / (j ! : ℚ))) *
        ∏ j ∈ Finset.range p, (((N + p + j)! : ℚ) / ((p + j)! : ℚ)) := by
  rw [rectContentProd_def, two_mul, Finset.prod_range_add]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by rw [add_assoc]

/-- Exact factorial-ratio factorization of $C_{((2m)^{2p})}(2p)\,D_e(2m)$. -/
theorem rectContentProd_mul_gueEvenBaseDet (p m : ℕ) :
    rectContentProd (2 * m) (2 * p) * gueEvenBaseDet p m =
      gueCenterConst p *
        ∏ j ∈ Finset.range p,
          (((2 * m + j)! : ℚ) * ((2 * m + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2) := by
  rw [rectContentProd_two_mul, gueEvenBaseDet_def, gueCenterConst_def,
    mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  have hj : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

/-- Exact factorial-ratio factorization of $C_{((2m+1)^{2p})}(2p)\,D_o(2m+1)$. -/
theorem rectContentProd_mul_gueOddBaseDet (p m : ℕ) :
    rectContentProd (2 * m + 1) (2 * p) * gueOddBaseDet p m =
      (-1 : ℚ) ^ p * ((m ! : ℚ) / ((m + p)! : ℚ)) * gueCenterConst p *
        ∏ j ∈ Finset.range p,
          (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2) := by
  rw [gueOddBaseDet_eq_mul_gueEvenBaseDet, rectContentProd_two_mul, gueEvenBaseDet_def,
    gueCenterConst_def]
  have hprod :
      ((∏ j ∈ Finset.range p, (((2 * m + 1 + j)! : ℚ) / (j ! : ℚ))) *
          ∏ j ∈ Finset.range p, (((2 * m + 1 + p + j)! : ℚ) / ((p + j)! : ℚ))) *
          ∏ j ∈ Finset.range p, ((j ! : ℚ) ^ 2 / ((m + j)! : ℚ) ^ 2) =
        (∏ j ∈ Finset.range p, ((j ! : ℚ) / ((p + j)! : ℚ))) *
          ∏ j ∈ Finset.range p,
            (((2 * m + 1 + j)! : ℚ) * ((2 * m + 1 + p + j)! : ℚ) / ((m + j)! : ℚ) ^ 2) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (j ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  linear_combination ((-1 : ℚ) ^ p * (m ! : ℚ) / ((m + p)! : ℚ)) * hprod

end ContentRatio

/-! ### Bridges to `MvPolynomial.hermiteTransDet` and `YoungDiagram.shiftedContentProd` -/

section CanonicalBridges

private lemma colLen_rectangle_le (q N : ℕ) :
    (YoungDiagram.rectangle q N).colLen 0 ≤ q := by
  by_contra hgt
  have hmem : (q, 0) ∈ YoungDiagram.rectangle q N :=
    YoungDiagram.mem_iff_lt_colLen.mpr (Nat.lt_of_not_ge hgt)
  simp at hmem

/-- Exact identification of `Papers.arxiv_2106_11743.rectHermiteBoxDet` with the canonical
Hermite transition determinant `MvPolynomial.hermiteTransDet` on the rectangular Young diagram
`YoungDiagram.rectangle (2 * p) N`. -/
theorem rectHermiteBoxDet_eq_hermiteTransDet (N p : ℕ) (ν : YoungDiagram) :
    rectHermiteBoxDet N p (fun k : Fin (2 * p) ↦ ν.rowLen k) =
      MvPolynomial.hermiteTransDet (YoungDiagram.rectangle (2 * p) N) ν (2 * p) := by
  rw [rectHermiteBoxDet_def, MvPolynomial.hermiteTransDet_def]
  congr 1
  ext j k
  have hj : (YoungDiagram.rectangle (2 * p) N).rowLen j = N := by
    simp [YoungDiagram.rowLen_rectangle, j.isLt]
  simp only [Matrix.of_apply, invEvenHalfFactorial_def, hj]
  generalize hz_eq : (N : ℤ) - (ν.rowLen k : ℤ) - (j : ℤ) + (k : ℤ) = z
  by_cases hz : 0 ≤ z
  · have hle : (ν.rowLen k : ℤ) - (k : ℤ) ≤ (N : ℤ) - (j : ℤ) := by omega
    lift z to ℕ using hz
    have hdiv : ((z : ℤ) / 2).toNat = z / 2 := by omega
    simp [Int.even_natCast, hle, hdiv]
  · have hnle : ¬ ((ν.rowLen k : ℤ) - (k : ℤ) ≤ (N : ℤ) - (j : ℤ)) := by omega
    simp [hz, hnle]

/-- Exact evaluation of `MvPolynomial.hermiteTransDet` at the empty subdiagram `⊥` for the
even-width rectangular Young diagram `YoungDiagram.rectangle (2 * p) (2 * m)`. -/
theorem hermiteTransDet_rectangle_bot_even (p m : ℕ) :
    MvPolynomial.hermiteTransDet (YoungDiagram.rectangle (2 * p) (2 * m)) ⊥ (2 * p) =
      gueEvenBaseDet p m := by
  rw [← rectHermiteBoxDet_eq_hermiteTransDet]
  simpa [Pi.zero_def] using rectHermiteBoxDet_zero_even p m

/-- Exact evaluation of `MvPolynomial.hermiteTransDet` at the empty subdiagram `⊥` for the
odd-width rectangular Young diagram `YoungDiagram.rectangle (2 * p) (2 * m + 1)`. -/
theorem hermiteTransDet_rectangle_bot_odd (p m : ℕ) :
    MvPolynomial.hermiteTransDet (YoungDiagram.rectangle (2 * p) (2 * m + 1)) ⊥ (2 * p) =
      gueOddBaseDet p m := by
  rw [← rectHermiteBoxDet_eq_hermiteTransDet]
  simpa [Pi.zero_def] using rectHermiteBoxDet_zero_odd p m

/-- Exact identification of `Papers.arxiv_2106_11743.rectContentProd N q` over `ℚ` with the
canonical shifted content product `(YoungDiagram.rectangle q N).shiftedContentProd q`. -/
theorem rectContentProd_eq_shiftedContentProd (N q : ℕ) :
    rectContentProd N q = ((YoungDiagram.rectangle q N).shiftedContentProd q : ℚ) := by
  rw [YoungDiagram.cast_shiftedContentProd_eq_prod_fin (colLen_rectangle_le q N)]
  have hrev :
      (∏ j : Fin q,
          (Nat.factorial ((YoungDiagram.rectangle q N).rowLen j + q - 1 - j) : ℚ) /
            (Nat.factorial (q - 1 - j) : ℚ)) =
        ∏ j : Fin q, (((N + (Fin.revPerm j).1)! : ℚ) / ((Fin.revPerm j).1 ! : ℚ)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hj : (YoungDiagram.rectangle q N).rowLen j = N := by
      simp [YoungDiagram.rowLen_rectangle, j.isLt]
    have h1 : N + q - 1 - j.1 = N + (Fin.revPerm j).1 := by
      have := j.isLt; simp [Fin.revPerm_apply, Fin.val_rev]; omega
    have h2 : q - 1 - j.1 = (Fin.revPerm j).1 := by
      simp [Fin.revPerm_apply, Fin.val_rev]; omega
    rw [hj, h1, h2]
  rw [hrev, Equiv.prod_comp Fin.revPerm (fun j : Fin q ↦ (((N + j.1)! : ℚ) / (j.1 ! : ℚ))),
    Fin.prod_univ_eq_prod_range (fun j : ℕ ↦ (((N + j)! : ℚ) / (j ! : ℚ))) q,
    ← rectContentProd_def]

/-- Real-cast identification of `Papers.arxiv_2106_11743.rectContentProd N q` with
`(YoungDiagram.rectangle q N).shiftedContentProd q`. -/
theorem cast_rectContentProd_eq_shiftedContentProd (N q : ℕ) :
    (rectContentProd N q : ℝ) =
      ((YoungDiagram.rectangle q N).shiftedContentProd q : ℝ) := by
  exact_mod_cast rectContentProd_eq_shiftedContentProd N q

end CanonicalBridges

end Papers.arxiv_2106_11743

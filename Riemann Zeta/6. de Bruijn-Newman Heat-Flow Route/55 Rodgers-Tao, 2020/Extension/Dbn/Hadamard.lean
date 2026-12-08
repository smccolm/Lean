/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Lemma
public import Mathlib.Tactic.TypeStar

/-!
# Hadamard factorization in genus zero (milestone A6)

Derived from `hadamard_factorization_of_order` (PNT+; the code is in `vendor/`).

An entire function `g` of order at most `1/2` with `g(0) ≠ 0` satisfies
`g(w) = e^c ∏_p (1 − w/a_p)`, with the product converging locally uniformly; the partial products
over a sequence of finite sets tending to `atTop` are polynomials whose zeros are zeros of `g`.
-/

@[expose] public section

open Complex Complex.Hadamard Set Filter Topology Polynomial

noncomputable section

namespace DBN

/-- Composing a locally uniform limit with a sequence of indices. -/
lemma TendstoLocallyUniformlyOn.comp_seq {ι α β : Type*} [TopologicalSpace α] [UniformSpace β]
    {F : ι → α → β} {f : α → β} {p : Filter ι} {s : Set α}
    (h : TendstoLocallyUniformlyOn F f p s) {u : ℕ → ι} (hu : Tendsto u atTop p) :
    TendstoLocallyUniformlyOn (fun n ↦ F (u n)) f atTop s := by
  intro U hU x hx
  obtain ⟨t, ht, hev⟩ := h U hU x hx
  exact ⟨t, ht, hu.eventually hev⟩

/-- The index set of the zeros (counted with multiplicity) is countable. -/
lemma countable_divisorZeroIndex₀ (g : ℂ → ℂ) : Countable (divisorZeroIndex₀ g univ) := by
  set D := MeromorphicOn.divisor g (univ : Set ℂ)
  have hS : D.support.Countable := MeromorphicOn.divisor_support_countable g univ
  have := hS.to_subtype
  let F : divisorZeroIndex₀ g univ → Σ z : D.support, Fin (Int.toNat (D z)) :=
    fun p ↦ ⟨⟨p.1.1, divisorZeroIndex₀_val_mem_divisor_support' p⟩, p.1.2⟩
  refine Function.Injective.countable (f := F) ?_
  rintro ⟨⟨z, i⟩, hz⟩ ⟨⟨w, j⟩, hw⟩ h
  simp only [F, Sigma.mk.injEq, Subtype.mk.injEq] at h
  obtain ⟨rfl, hij⟩ := h
  simp only [heq_eq_eq] at hij
  subst hij
  rfl

/-- **A6: Hadamard in genus zero.** -/
theorem hadamard_genus_zero' {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ w : ℂ, ‖g w‖ ≤ Real.exp (C * (1 + ‖w‖) ^ (1 / 2 + ε)))
    (h0 : g 0 ≠ 0) :
    ∃ Q : ℕ → Polynomial ℂ, (∀ n w, (Q n).eval w = 0 → g w = 0) ∧
      TendstoLocallyUniformly (fun n w ↦ (Q n).eval w) g atTop := by
  have horder : EntireOfOrderAtMost (1 / 2) g := ⟨hg, hgrowth⟩
  have hnot : ∃ z, g z ≠ 0 := ⟨0, h0⟩
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  obtain ⟨P, hdeg, hfac⟩ := hadamard_factorization_of_order (by norm_num) hnot horder
  rw [hfl] at hdeg hfac
  have hP : P = C (P.coeff 0) := eq_C_of_degree_le_zero (by simpa using hdeg)
  have hord : analyticOrderNatAt g 0 = 0 := by
    have : analyticOrderAt g 0 = 0 :=
      (analyticOrderAt_eq_zero (f := g) (z₀ := 0)).mpr (Or.inr h0)
    simp [analyticOrderNatAt, this]
  set c := Complex.exp (P.coeff 0) with hc
  have hfac' : ∀ z, g z = c * divisorCanonicalProduct 0 g univ z := by
    intro z
    rw [hfac z, hP, eval_C, hord, pow_zero, mul_one]
  have hsum := horder.summable_norm_inv_pow_divisorZeroIndex₀ (by norm_num) hnot
  rw [hfl] at hsum
  have hprod := hasProdLocallyUniformlyOn_divisorCanonicalProduct_univ 0 g hsum
  -- A sequence of finite sets tending to `atTop`.
  have := countable_divisorZeroIndex₀ g
  obtain ⟨s, hs⟩ := Filter.exists_seq_tendsto
    (atTop : Filter (Finset (divisorZeroIndex₀ g univ)))
  have hseq := (TendstoLocallyUniformlyOn.comp_seq hprod hs)
  rw [tendstoLocallyUniformlyOn_univ] at hseq
  -- The polynomials.
  let a : divisorZeroIndex₀ g univ → ℂ := fun p ↦ divisorZeroIndex₀Val p
  refine ⟨fun n ↦ C c * ∏ p ∈ s n, (1 - C (a p)⁻¹ * X), ?_, ?_⟩
  · intro n w hw
    simp only [eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X] at hw
    rcases mul_eq_zero.mp hw with hc0 | hprod0
    · exact absurd hc0 (Complex.exp_ne_zero _)
    · obtain ⟨p, -, hp⟩ := Finset.prod_eq_zero_iff.mp hprod0
      have hap : a p ≠ 0 := divisorZeroIndex₀_val_ne_zero p
      have hw' : w = a p := by
        have := sub_eq_zero.mp hp
        field_simp at this
        linear_combination -this
      rw [hfac' w, hw']
      simp [a, divisorCanonicalProduct_eq_zero_at_index 0 g hsum p]
  · have hlim := (uniformContinuous_const_smul c).comp_tendstoLocallyUniformly hseq
    have e1 : (fun n w ↦ (C c * ∏ p ∈ s n, (1 - C (a p)⁻¹ * X)).eval w) =
        fun n ↦ (fun z : ℂ ↦ c • z) ∘
          (fun w ↦ ∏ p ∈ s n, weierstrassFactor 0 (w / divisorZeroIndex₀Val p)) := by
      funext n w
      simp only [Function.comp_apply, eval_mul, eval_C, eval_prod, eval_sub, eval_one, eval_X,
        smul_eq_mul, weierstrassFactor_zero]
      congr! 1
      refine Finset.prod_congr rfl (fun p _ ↦ ?_)
      simp only [a]
      ring
    rw [e1]
    refine (hlim.congr (fun n w ↦ rfl)).congr_right (fun w ↦ ?_)
    rw [Function.comp_apply, hfac' w, smul_eq_mul]

end DBN

/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
module

public import Dbn.Xi
public import Dbn.DeBruijn
public import Dbn.RiemannMellin
public import Dbn.Growth
public import Dbn.Hadamard

/-!
# Part A: the Riemann hypothesis and `Λ ≤ 0`

Riemann (1859), Pólya (1927), de Bruijn (1950):

* `onlyRealZeros_H_of_riemannHypothesis`: RH implies that `H_t` has only real zeros for every
  `t ≥ 0`;
* `riemannHypothesis_iff`: **RH ↔ (∀ t > 0, H_t has only real zeros)**, that is, the classical
  equivalence RH ↔ Λ ≤ 0, in a form that does not depend on the `sInf` convention.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology

noncomputable section

namespace DBN

/-! ## The steps of Part A -/

-- A1. `Φ_pos` (Φ > 0 on [0, ∞)) and `summable_φterm`: proved in `Dbn/Basic.lean`.

-- A1. `differentiable_H` (H_t is entire) and `H_zero_pos` (H_t(0) > 0): proved in
-- `Dbn/PhiDecay.lean`, by means of the admissible kernels of `Dbn/Kernel.lean`.

/-- A3. Riemann's identity: `H_0(z) = ξ((1 + iz)/2)/8`. Proved in `Dbn/Riemann.lean`,
`Dbn/KernelIBP.lean`, and `Dbn/RiemannMellin.lean`. -/
theorem H_zero_eq_xi (z : ℂ) : H 0 z = riemannXi ((1 + I * z) / 2) / 8 :=
  H_zero_eq_riemannXi z

-- A4. `riemannZeta_eq_zero_of_riemannXi_eq_zero`: proved in `Dbn/Xi.lean`.

/-- A4. RH implies that `H_0` has only real zeros. -/
theorem onlyRealZeros_H_zero (hRH : RiemannHypothesis) : OnlyRealZeros (H 0) := by
  intro z hz
  rw [H_zero_eq_xi] at hz
  have hxi : riemannXi ((1 + I * z) / 2) = 0 := by
    simpa using hz
  obtain ⟨h1, h2, h3⟩ := riemannZeta_eq_zero_of_riemannXi_eq_zero hxi
  have hre := hRH _ h1 h2 h3
  have : ((1 + I * z) / 2).re = 1 / 2 - z.im / 2 := by
    simp [Complex.add_re, Complex.mul_re]
    ring
  linarith [this ▸ hre]

-- A5. Hurwitz, `onlyRealZeros_of_tendstoLocallyUniformly`: proved in `Dbn/Hurwitz.lean`.

/-- A6: **Hadamard in genus zero.** An entire function of order at most `1/2` with `g(0) ≠ 0` is
a locally uniform limit of polynomials whose zeros are zeros of `g` (the partial products of
`e^c ∏ (1 − w/a_n)`). Proved in `Dbn/Hadamard.lean` from `hadamard_factorization_of_order` in
PNT+ (the code is in `vendor/`). -/
theorem hadamard_genus_zero {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hgrowth : ∀ ε : ℝ, 0 < ε → ∃ C > 0, ∀ w : ℂ, ‖g w‖ ≤ Real.exp (C * (1 + ‖w‖) ^ (1 / 2 + ε)))
    (h0 : g 0 ≠ 0) :
    ∃ Q : ℕ → Polynomial ℂ, (∀ n w, (Q n).eval w = 0 → g w = 0) ∧
      TendstoLocallyUniformly (fun n w ↦ (Q n).eval w) g atTop :=
  hadamard_genus_zero' hg hgrowth h0

/-- A6 for `H_0`: via `G(w) = H_0(√w)` (`Dbn/Growth.lean`: `G` is entire of order at most
`1/2`, `G(0) ≠ 0`, and its zeros are real and positive under RH) and the substitution `w = z²`. -/
theorem H_zero_approx_by_polynomials (h : OnlyRealZeros (H 0)) : IsRealRootedLimit (H 0) := by
  obtain ⟨Q, hQ, hlim⟩ := hadamard_genus_zero differentiable_G (fun ε hε ↦ growth_G hε)
    G_zero_ne_zero
  exact isRealRootedLimit_H_zero_of_G (fun n w hw ↦ G_zero_pos h (hQ n w hw)) hlim

-- A7. Laguerre, `onlyRealZeros_sub_smul_derivative_two`: proved in `Dbn/Laguerre.lean`.

/-- A8. De Bruijn (via Pólya's universal factors, `e^{tu²} = lim (1 + tu²/n)^n`): if `H_0` has
only real zeros, then so does `H_t` for every `t ≥ 0`. Proved from A6 in `Dbn/DeBruijn.lean`. -/
theorem deBruijn {t : ℝ} (ht : 0 ≤ t) (h : OnlyRealZeros (H 0)) : OnlyRealZeros (H t) :=
  deBruijn_of_isRealRootedLimit ht (H_zero_approx_by_polynomials h)

/-! ## RH implies Λ ≤ 0 -/

/-- **Part A.** RH implies that `H_t` has only real zeros for every `t ≥ 0`. -/
theorem onlyRealZeros_H_of_riemannHypothesis (hRH : RiemannHypothesis) {t : ℝ} (ht : 0 ≤ t) :
    OnlyRealZeros (H t) :=
  deBruijn ht (onlyRealZeros_H_zero hRH)

/-! ## The converse: Λ ≤ 0 implies RH -/

/-- `H_{1/(n+1)} → H_0` locally uniformly. -/
theorem tendstoLocallyUniformly_H_inv_succ :
    TendstoLocallyUniformly (fun n : ℕ ↦ H (1 / ((n : ℝ) + 1))) (H 0) atTop := by
  have hle : ∀ (s : ℝ) (u : ℝ), 0 ≤ s → s ≤ 1 → 0 < u →
      |Real.exp (s * u ^ 2) * Φ u| ≤ |Real.exp (1 * u ^ 2) * Φ u| := by
    intro s u hs0 hs1 hu
    have hΦ := Φ_pos hu.le
    rw [abs_of_pos (mul_pos (Real.exp_pos _) hΦ), abs_of_pos (mul_pos (Real.exp_pos _) hΦ)]
    gcongr
  have hm : ∀ s : ℝ, Measurable (fun u ↦ Real.exp (s * u ^ 2) * Φ u) :=
    fun s ↦ (admissible_expSq_Φ s).1
  simp only [H_eq_cosT]
  refine tendstoLocallyUniformly_cosT (admissible_expSq_Φ 1) (fun n ↦ hm _) (hm 0)
    (fun n u hu ↦ hle _ u (by positivity) ?_ hu) ?_
  · rw [div_le_one (by positivity)]
    linarith [n.cast_nonneg (α := ℝ)]
  · intro u _
    have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := ((h1.mul_const (u ^ 2)).rexp).mul_const (Φ u)
    simpa using h2

/-- Nontrivial zeros of `ζ` are zeros of `ξ` (the converse of A4). -/
theorem riemannXi_eq_zero_of_riemannZeta_eq_zero {s : ℂ} (hζ : riemannZeta s = 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : riemannXi s = 0 := by
  have h0 : s ≠ 0 := by
    rintro rfl
    rw [riemannZeta_zero] at hζ
    norm_num at hζ
  have hΓ : Gammaℝ s ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    rcases n with _ | n
    · exact h0 (by simpa using hn)
    · exact htriv ⟨n, by rw [hn]; push_cast; ring⟩
  have hΛ : completedRiemannZeta s = 0 := by
    rw [riemannZeta_def_of_ne_zero h0, div_eq_zero_iff] at hζ
    exact hζ.resolve_right hΓ
  rw [riemannXi_eq_mul_completedRiemannZeta h0 h1, hΛ, mul_zero]

/-- If `H_0` has only real zeros, then RH holds. -/
theorem riemannHypothesis_of_onlyRealZeros_H_zero (h : OnlyRealZeros (H 0)) :
    RiemannHypothesis := by
  intro s hζ htriv h1
  have hxi := riemannXi_eq_zero_of_riemannZeta_eq_zero hζ htriv h1
  set z : ℂ := -I * (2 * s - 1) with hz
  have hs : (1 + I * z) / 2 = s := by
    rw [hz]
    ring_nf
    rw [I_sq]
    ring
  have hH : H 0 z = 0 := by
    rw [H_zero_eq_xi, hs, hxi, zero_div]
  have him := h z hH
  have : z.im = 1 - 2 * s.re := by
    rw [hz]
    simp [Complex.mul_im, Complex.sub_re, Complex.mul_re]
  linarith

/-- **RH ↔ `H_0` has only real zeros.** -/
theorem riemannHypothesis_iff_onlyRealZeros_H_zero : RiemannHypothesis ↔ OnlyRealZeros (H 0) :=
  ⟨onlyRealZeros_H_zero, riemannHypothesis_of_onlyRealZeros_H_zero⟩

/-- **RH ↔ Λ ≤ 0**, in a form without `sInf`: RH holds if and only if `H_t` has only real zeros
for every `t > 0`. -/
theorem riemannHypothesis_iff : RiemannHypothesis ↔ ∀ t : ℝ, 0 < t → OnlyRealZeros (H t) := by
  constructor
  · intro hRH t ht
    exact onlyRealZeros_H_of_riemannHypothesis hRH ht.le
  · intro h
    apply riemannHypothesis_of_onlyRealZeros_H_zero
    exact onlyRealZeros_of_tendstoLocallyUniformly (fun n ↦ differentiable_H _)
      (fun n ↦ h _ (by positivity)) tendstoLocallyUniformly_H_inv_succ (H_ne_zero 0)

end DBN

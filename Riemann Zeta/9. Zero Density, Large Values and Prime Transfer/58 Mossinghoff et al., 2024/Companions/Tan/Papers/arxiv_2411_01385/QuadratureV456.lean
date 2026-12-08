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

public import Papers.arxiv_2411_01385.ArestovBounds
public import Papers.arxiv_2411_01385.DualCerts

import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Certified Degree-6 Dual Chains and Exact 2-Node Gauss–Chebyshev Extremal Family

This module formalizes the certified degree-6 Chebyshev dual certificate chain `dualChain_n6`
and its `L = 34.899226` outer splits `dualChain_n6_outerL` / `dualChain_n6_outerR`, together
with the exact 2-node Gauss–Chebyshev quadrature family, derivative monotonicity of the
envelope `quadFpk`, and `exists_exact_quadrature_extremal` establishing `VConst 4 = VConst 5 =
VConst 6`.

## Main declarations

* `normalizedCosinePolySet_cheb_ratio_ge`, `dualChain_n6`, `checkDualChain_n6`,
  `exists_exact_quadrature_extremal`.

## Source correspondence

* `arXiv:2411.01385v2`, Sections 4.2, 5, and 6 (lines 1053--1617): exact 2-node extremal
  polynomial for $V_4 = V_5 = V_6$ and Chebyshev dual lower-bound verification.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_01385

open Filter Set
open scoped Topology BigOperators Polynomial

/-- Reusable soundness bridge converting a verified `checkDualChain` certificate into a lower bound
on `(f 0 - 1) / (√a - 1)^2` for every `f ∈ normalizedCosinePolySet n a`. -/
theorem normalizedCosinePolySet_cheb_ratio_ge {n : ℕ} (hn : 1 ≤ n) {a : ℝ} {f : ℝ → ℝ}
    {L a_lo a_hi : RatPair} {dropped kept : List ℕ}
    {certs : List (RatPair × RatPair × List RatPair × List RatPair)}
    (hcheck : checkDualChain L dropped kept a_lo a_hi certs = true)
    (hcov : ∀ k ∈ Finset.Icc 2 n, k ∈ dropped ∨ k ∈ kept)
    (ha : a ∈ Set.Icc (ratPairVal a_lo) (ratPairVal a_hi))
    (hf : f ∈ normalizedCosinePolySet n a) :
    ratPairVal L ≤ (f 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
  obtain ⟨hf_set, hc0, hc1⟩ := mem_normalizedCosinePolySet_iff.mp hf
  obtain ⟨hpoly, hcoeff, _, _, hnn⟩ := mem_cosinePolySet_iff.mp hf_set
  have hsum : f 0 - 1 = ∑ k ∈ Finset.Icc 1 n, cosineCoeff k f := by
    rw [← hc0]; exact hpoly.eval_zero_sub_cosineCoeff_zero
  rw [hsum]
  refine ratio_ge_of_chebyshevDualChain hn hcheck ha hc0 hc1
    (fun k hk ↦ (hcov k hk).imp id Or.inl)
    (fun k _ ↦ by
      rcases le_or_gt k n with hkn | hnk
      · exact hcoeff k hkn
      · rw [hpoly.cosineCoeff_eq_zero_of_gt hnk])
    fun t ht ↦ ?_
  have hval : (∑ k ∈ Finset.range (n + 1),
      cosineCoeff k f * (Polynomial.Chebyshev.T ℝ k).eval t) = f (Real.arccos t) := by
    rw [hpoly.eq_sum_cosineCoeff (Real.arccos t)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht]
  rw [hval]
  exact hnn (Real.arccos t)

/-- Certified 7-piece Chebyshev dual chain covering `a ∈ [1.5597515, 1.8231801]` at
`L = 34.89922585`. -/
def dualChain_n6 : List (RatPair × RatPair × List RatPair × List RatPair) := [
  ((12489001, 10000000), (12815463, 10000000),
    [(-4737, 5000), (-9449, 10000), (-3917, 10000), (-973, 2500)],
    [(191317454725923199682869915299933, 80862219096106220084558859250000),
     (7356600850062482917152958202083, 3354101403932424640901712625000),
     (5329540110483331962417006393528411, 1694431045604771248135528823375000),
     (608751, 1000000)]),
  ((12815463, 10000000), (13053329, 10000000),
    [(-91646713, 100000000), (-11455839, 12500000), (-5852757, 20000000)],
    [(31510018565729139500020848772950212500000000000000,
      7031847311287676205948850060069921443373981629583),
     (10360320235253915793963561877466851554296875000000000,
      5737987314030652596113487467108479099072597609289127),
     (5198715744284745158535683072928562971923227900000000000000,
      1316001652485616142266032237093862572893201189092851988323)]),
  ((1305163, 1000000), (13057893, 10000000),
    [(-1825403, 2000000), (-91270149, 100000000), (-5540211, 20000000)],
    [(2555096346853183881498119451123863486000000000000,
      837984030564058433353671237686060300038593415427),
     (247394592691894369378827602315039375000000000000000,
      69133681433998770072730493137723992302907218474283),
     (3545066951628871936794169744145385765568823000000000000000,
      878953112555520808927312325533764910096555549475490216777)]),
  ((13057889, 10000000), (6529059, 5000000),
    [(-91260889, 100000000), (-11407611, 12500000), (-27661551, 100000000)],
    [(705528097595876305667616621948380000000000000000,
      938840026349291871543456446094166470067653588971),
     (8718699327565710198493984754903270944609375000000000,
      1481489538285079078394690660607585700135533689861187),
     (190121423102938776886799594920589520017754580000000000000000,
      47110876944428342331776214364712564153443226475934402547103)]),
  ((816131, 625000), (102054, 78125),
    [(-3650151, 4000000), (-45626887, 50000000), (-27631173, 100000000)],
    [(140600580273355657746556942270747102408000000000000,
      33795315940305483255917534543101451275588570215951),
     (2853233555864927101382563939210209718750000000000000,
      1149040723910126305370477529836671437281710513228267),
     (8681039173207352573754107334796485466225375000000000000000,
      2150145901738995579303422189139460937027712643009934308551)]),
  ((6530873, 5000000), (6636069, 5000000),
    [(-22743123, 25000000), (-90972491, 100000000), (-206287, 781250)],
    [(86786496981476409006785320570710000000000000000,
      30912707574221417873501882336104649247938839153),
     (1229148879805830072959883040752128000000000000000,
      297939615053362444916667549030278303050898805261),
     (1799772092840967655402908355251251518429726989746093750,
      437211190170441666430518878156932865533738400881449189)]),
  ((6636069, 5000000), (13502519, 10000000),
    [(-1, 1), (-50923, 62500), (-162453, 200000), (-151439, 1000000)],
    [(12396007800307185153726351924790898326888607449,
      4242926892499982066591314420152130126953125000),
     (27031, 15625),
     (768330584039736724095460680016487307264, 148029276644237777933878393005232421875),
     (16618011413876405237570187178318751744, 3823379338459943250747818027597046875)])
]

/-- Certified `checkDualChain` verification for `dualChain_n6` at lower threshold
`34.89922585`. -/
theorem checkDualChain_n6 :
    checkDualChain (3489922585, 100000000) [2, 3, 4] [5, 6]
      (15597515, 10000000) (18231801, 10000000) dualChain_n6 = true := by
  decide

private def dualChain_n6_outerL :
    List (RatPair × RatPair × List RatPair × List RatPair) :=
  match dualChain_n6 with
  | c0 :: c1 :: c2 :: _ =>
    [c0, c1, ((1305164, 1000000), (1305788, 1000000), c2.2.2.1, c2.2.2.2)]
  | _ => []

private def dualChain_n6_outerR :
    List (RatPair × RatPair × List RatPair × List RatPair) :=
  match dualChain_n6 with
  | _ :: _ :: _ :: _ :: c4 :: c5 :: c6 :: _ =>
    [((1305811, 1000000), (130629, 100000), c4.2.2.1, c4.2.2.2),
     (c5.1, (1327213, 1000000), c5.2.2.1, c5.2.2.2),
     ((1327213, 1000000), c6.2.1, c6.2.2.1, c6.2.2.2)]
  | _ => []

private theorem checkDualChain_n6_outerL :
    checkDualChain (34899226, 1000000) [2, 3, 4] [5, 6]
      (15597515, 10000000) (170508, 100000) dualChain_n6_outerL = true := by
  decide

private theorem checkDualChain_n6_outerR :
    checkDualChain (34899226, 1000000) [2, 3, 4] [5, 6]
      (170515, 100000) (18231801, 10000000) dualChain_n6_outerR = true := by
  decide

private noncomputable def quadP (s : ℝ) : ℝ :=
  (-(s + 2) + Real.sqrt (5 * s ^ 2 + 4 * s + 1)) / 4

private noncomputable def quadD (s : ℝ) : ℝ :=
  -4 * quadP s * s + 2 * quadP s - 2 * s ^ 2 + 3 / 2

private noncomputable def quadN0 (s : ℝ) : ℝ :=
  -4 * quadP s + 4 * s ^ 2 - 2 * s - 3

private noncomputable def quadN1 (s : ℝ) : ℝ :=
  4 * quadP s * s - 2 * quadP s - 1

private noncomputable def quadC0 (s : ℝ) : ℝ :=
  (quadP s) ^ 2 + quadP s + s ^ 2 / 2 + 3 / 8

private noncomputable def quadC1 (s : ℝ) : ℝ :=
  -2 * quadP s * s - 3 * s / 2

private noncomputable def quadHNum (s : ℝ) : ℝ :=
  (quadD s - quadN1 s) ^ 2 * quadC1 s - (quadN0 s) ^ 2 * quadC0 s

private noncomputable def quadDen (s : ℝ) : ℝ :=
  quadD s * (quadN0 s - (quadD s - quadN1 s))

private noncomputable def quadFpk (s : ℝ) : ℝ :=
  (quadD s - quadN1 s) * quadN0 s / quadDen s

private noncomputable def quadUpk (s : ℝ) : ℝ :=
  quadN0 s / (quadD s - quadN1 s)

private lemma quadP_eq_quad {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    16 * (quadP s) ^ 2 + 8 * (s + 2) * quadP s - 4 * s ^ 2 + 3 = 0 := by
  have hd1 : 0 ≤ 5 * s ^ 2 + 4 * s + 1 := by nlinarith [hs.1, hs.2]
  have hsq : Real.sqrt (5 * s ^ 2 + 4 * s + 1) ^ 2 = 5 * s ^ 2 + 4 * s + 1 := Real.sq_sqrt hd1
  dsimp only [quadP]
  linear_combination hsq

private lemma quadP_bounds {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    (251 / 1000 : ℝ) < quadP s ∧ quadP s < 254 / 1000 := by
  have hlo : (1816 / 1000 : ℝ) < Real.sqrt (5 * s ^ 2 + 4 * s + 1) :=
    Real.lt_sqrt_of_sq_lt (by nlinarith [hs.1, hs.2])
  have hhi : Real.sqrt (5 * s ^ 2 + 4 * s + 1) < 1823 / 1000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith [hs.1, hs.2])
  have hs_lo := hs.1; have hs_hi := hs.2
  dsimp only [quadP]; constructor <;> linarith

private lemma quad_pos_on_Icc {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    0 < 4 * quadP s + s + 2 ∧ 0 < quadD s ∧ 0 < quadN0 s ∧
    0 < quadD s - quadN1 s ∧ 0 < quadN0 s - (quadD s - quadN1 s) ∧
    0 < quadDen s ∧ 0 < 1 + s + 2 * quadP s := by
  obtain ⟨hp_lo, hp_hi⟩ := quadP_bounds hs
  have hs_lo := hs.1; have hs_hi := hs.2
  have hq' : 0 < 4 * quadP s + s + 2 := by linarith
  have hD : 0 < quadD s := by dsimp only [quadD]; nlinarith
  have hN0 : 0 < quadN0 s := by dsimp only [quadN0]; nlinarith
  have hA : 0 < quadD s - quadN1 s := by dsimp only [quadD, quadN1]; nlinarith
  have hBA : 0 < quadN0 s - (quadD s - quadN1 s) := by
    dsimp only [quadN0, quadD, quadN1]; nlinarith
  have hDen : 0 < quadDen s := mul_pos hD hBA
  have hlin : 0 < 1 + s + 2 * quadP s := by linarith
  exact ⟨hq', hD, hN0, hA, hBA, hDen, hlin⟩

private lemma quadP_hasDerivAt {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    HasDerivAt quadP ((s - quadP s) / (4 * quadP s + s + 2)) s := by
  have hrad_pos : 0 < 5 * s ^ 2 + 4 * s + 1 := by nlinarith [hs.1, hs.2]
  have hrad : HasDerivAt (fun x : ℝ ↦ 5 * x ^ 2 + 4 * x + 1) (10 * s + 4) s := by
    have h1 := (((hasDerivAt_pow 2 s).const_mul 5).fun_add
      ((hasDerivAt_id' s).const_mul 4)).add_const 1
    exact h1.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hsqrt := hrad.sqrt hrad_pos.ne'
  have hlin := ((hasDerivAt_id' s).add_const 2).neg
  have hq' : 4 * quadP s + s + 2 = Real.sqrt (5 * s ^ 2 + 4 * s + 1) := by
    dsimp only [quadP]; ring
  have hq_pos : 0 < 4 * quadP s + s + 2 := (quad_pos_on_Icc hs).1
  have hcomb : HasDerivAt quadP
      ((-1 + (10 * s + 4) / (2 * Real.sqrt (5 * s ^ 2 + 4 * s + 1))) / 4) s :=
    (hlin.fun_add hsqrt).div_const 4
  refine hcomb.congr_deriv ?_
  rw [← hq']; field_simp [hq_pos.ne']; ring

private lemma quadParts_hasDerivAt {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    let p := quadP s
    let p' := (s - p) / (4 * p + s + 2)
    HasDerivAt quadD (-4 * (p' * s + p) + 2 * p' - 4 * s) s ∧
    HasDerivAt quadN0 (-4 * p' + 8 * s - 2) s ∧
    HasDerivAt quadN1 (4 * (p' * s + p) - 2 * p') s ∧
    HasDerivAt quadC0 (2 * p * p' + p' + s) s ∧
    HasDerivAt quadC1 (-2 * (p' * s + p) - 3 / 2) s := by
  intro p p'
  have hp : HasDerivAt quadP p' s := quadP_hasDerivAt hs
  have hD : HasDerivAt quadD (-4 * (p' * s + p) + 2 * p' - 4 * s) s := by
    have h1 := ((hp.const_mul (-4)).fun_mul (hasDerivAt_id' s)).fun_add (hp.const_mul 2)
    have h2 := (h1.fun_sub ((hasDerivAt_pow 2 s).const_mul 2)).add_const (3 / 2)
    exact h2.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hN0 : HasDerivAt quadN0 (-4 * p' + 8 * s - 2) s := by
    have h1 := ((hp.const_mul (-4)).fun_add ((hasDerivAt_pow 2 s).const_mul 4)).fun_sub
      ((hasDerivAt_id' s).const_mul 2)
    exact (h1.sub_const 3).congr_deriv
      (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hN1 : HasDerivAt quadN1 (4 * (p' * s + p) - 2 * p') s := by
    have h1 := ((hp.const_mul 4).fun_mul (hasDerivAt_id' s)).fun_sub (hp.const_mul 2)
    exact (h1.sub_const 1).congr_deriv (by ring)
  have hC0 : HasDerivAt quadC0 (2 * p * p' + p' + s) s := by
    have h1 := (((hp.pow 2).fun_add hp).fun_add
      ((hasDerivAt_pow 2 s).div_const 2)).add_const (3 / 8)
    exact h1.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
  have hC1 : HasDerivAt quadC1 (-2 * (p' * s + p) - 3 / 2) s := by
    have h1 := ((hp.const_mul (-2)).fun_mul (hasDerivAt_id' s)).fun_sub
      (((hasDerivAt_id' s).const_mul 3).div_const 2)
    exact h1.congr_deriv (by ring)
  exact ⟨hD, hN0, hN1, hC0, hC1⟩

private lemma quadHNum_deriv_alg {s p q p' : ℝ}
    (hQ : 16 * p ^ 2 + 8 * (s + 2) * p - 4 * s ^ 2 + 3 = 0)
    (hq : q = 4 * p + s + 2) (hp' : q * p' = s - p) :
    let D := -4 * p * s + 2 * p - 2 * s ^ 2 + 3 / 2
    let N0 := -4 * p + 4 * s ^ 2 - 2 * s - 3
    let N1 := 4 * p * s - 2 * p - 1
    let C0 := p ^ 2 + p + s ^ 2 / 2 + 3 / 8
    let C1 := -2 * p * s - 3 * s / 2
    let dD := -4 * (p' * s + p) + 2 * p' - 4 * s
    let dN0 := -4 * p' + 8 * s - 2
    let dN1 := 4 * (p' * s + p) - 2 * p'
    let dC0 := 2 * p * p' + p' + s
    let dC1 := -2 * (p' * s + p) - 3 / 2
    q * (2 * (D - N1) * (dD - dN1) * C1 + (D - N1) ^ 2 * dC1 -
        (2 * N0 * dN0 * C0 + N0 ^ 2 * dC0)) =
      -15 / 2 - 375 / 8 * s - 151 / 2 * s ^ 2 + 163 * s ^ 3 + 356 * s ^ 4 -
        94 * s ^ 5 - 264 * s ^ 6 +
      p * (-10 - 52 * s - 72 * s ^ 2 + 240 * s ^ 3 + 320 * s ^ 4 - 96 * s ^ 5) := by
  intro D N0 N1 C0 C1 dD dN0 dN1 dC0 dC1
  have hqdD : q * dD = (-4 * s + 2) * (s - p) + (4 * p + s + 2) * (-4 * p - 4 * s) := by
    dsimp only [dD]; linear_combination (-4 * s + 2) * hp' + (-4 * p - 4 * s) * hq
  have hqdN0 : q * dN0 = (-4) * (s - p) + (4 * p + s + 2) * (8 * s - 2) := by
    dsimp only [dN0]; linear_combination (-4) * hp' + (8 * s - 2) * hq
  have hqdN1 : q * dN1 = (4 * s - 2) * (s - p) + (4 * p + s + 2) * (4 * p) := by
    dsimp only [dN1]; linear_combination (4 * s - 2) * hp' + (4 * p) * hq
  have hqdC0 : q * dC0 = (2 * p + 1) * (s - p) + (4 * p + s + 2) * s := by
    dsimp only [dC0]; linear_combination (2 * p + 1) * hp' + s * hq
  have hqdC1 : q * dC1 = (-2 * s) * (s - p) + (4 * p + s + 2) * (-2 * p - 3 / 2) := by
    dsimp only [dC1]; linear_combination (-2 * s) * hp' + (-2 * p - 3 / 2) * hq
  have hdist : q * (2 * (D - N1) * (dD - dN1) * C1 + (D - N1) ^ 2 * dC1 -
      (2 * N0 * dN0 * C0 + N0 ^ 2 * dC0)) =
      2 * (D - N1) * (q * dD - q * dN1) * C1 + (D - N1) ^ 2 * (q * dC1) -
        (2 * N0 * (q * dN0) * C0 + N0 ^ 2 * (q * dC0)) := by ring
  rw [hdist, hqdD, hqdN0, hqdN1, hqdC0, hqdC1]
  dsimp only [D, N0, N1, C0, C1]
  linear_combination (-27 / 4 + 9 * s + 28 * s ^ 2 + 10 * s ^ 3 - 52 * s ^ 4 - 27 / 2 * p +
    76 * p * s - 38 * p * s ^ 2 - 32 * p * s ^ 3 - 8 * p ^ 2 + 80 * p ^ 2 * s -
    96 * p ^ 2 * s ^ 2) * hQ

private lemma quadFpk_deriv_alg {s p q p' : ℝ}
    (hQ : 16 * p ^ 2 + 8 * (s + 2) * p - 4 * s ^ 2 + 3 = 0)
    (hq : q = 4 * p + s + 2) (hp' : q * p' = s - p) :
    let D := -4 * p * s + 2 * p - 2 * s ^ 2 + 3 / 2
    let N0 := -4 * p + 4 * s ^ 2 - 2 * s - 3
    let N1 := 4 * p * s - 2 * p - 1
    let C0 := p ^ 2 + p + s ^ 2 / 2 + 3 / 8
    let C1 := -2 * p * s - 3 * s / 2
    let Den := D * (N0 - (D - N1))
    let dD := -4 * (p' * s + p) + 2 * p' - 4 * s
    let dN0 := -4 * p' + 8 * s - 2
    let dN1 := 4 * (p' * s + p) - 2 * p'
    q * (((dD - dN1) * N0 + (D - N1) * dN0) * Den -
        (D - N1) * N0 * (dD * (N0 - (D - N1)) + D * (dN0 - (dD - dN1)))) =
      -8 * (1 + s + 2 * p) * ((D - N1) ^ 2 * C1 - N0 ^ 2 * C0) := by
  intro D N0 N1 C0 C1 Den dD dN0 dN1
  have hqdD : q * dD = (-4 * s + 2) * (s - p) + (4 * p + s + 2) * (-4 * p - 4 * s) := by
    dsimp only [dD]; linear_combination (-4 * s + 2) * hp' + (-4 * p - 4 * s) * hq
  have hqdN0 : q * dN0 = (-4) * (s - p) + (4 * p + s + 2) * (8 * s - 2) := by
    dsimp only [dN0]; linear_combination (-4) * hp' + (8 * s - 2) * hq
  have hqdN1 : q * dN1 = (4 * s - 2) * (s - p) + (4 * p + s + 2) * (4 * p) := by
    dsimp only [dN1]; linear_combination (4 * s - 2) * hp' + (4 * p) * hq
  have hdist : q * (((dD - dN1) * N0 + (D - N1) * dN0) * Den -
        (D - N1) * N0 * (dD * (N0 - (D - N1)) + D * (dN0 - (dD - dN1)))) =
      (((q * dD - q * dN1) * N0 + (D - N1) * (q * dN0)) * Den -
        (D - N1) * N0 * ((q * dD) * (N0 - (D - N1)) +
          D * ((q * dN0) - (q * dD - q * dN1)))) := by ring
  rw [hdist, hqdD, hqdN0, hqdN1]
  dsimp only [D, N0, N1, C0, C1, Den]
  linear_combination (7 / 2 - 51 / 4 * s + 31 * s ^ 2 - 18 * s ^ 3 - 40 * s ^ 4 + 52 * s ^ 5 -
    16 * s ^ 6 + 32 * p - 120 * p * s + 164 * p * s ^ 2 - 128 * p * s ^ 3 -
    96 * p * s ^ 4 + 128 * p * s ^ 5 + 72 * p ^ 2 - 320 * p ^ 2 * s + 320 * p ^ 2 * s ^ 2 -
    320 * p ^ 2 * s ^ 3 + 256 * p ^ 2 * s ^ 4 + 48 * p ^ 3 - 256 * p ^ 3 * s +
    256 * p ^ 3 * s ^ 2) * hQ

private lemma quadHNum_poly_neg {s p : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000))
    (hp : (251 / 1000 : ℝ) < p ∧ p < 254 / 1000) :
    -15 / 2 - 375 / 8 * s - 151 / 2 * s ^ 2 + 163 * s ^ 3 + 356 * s ^ 4 -
        94 * s ^ 5 - 264 * s ^ 6 +
      p * (-10 - 52 * s - 72 * s ^ 2 + 240 * s ^ 3 + 320 * s ^ 4 - 96 * s ^ 5) < 0 := by
  have hs_lo := hs.1; have hs_hi := hs.2
  have hp_lo := hp.1; have hp_hi := hp.2
  have h0_5 : (219 : ℝ) ≤ -94 - 264 * s := by linarith only [hs_hi]
  have h0_5' : -94 - 264 * s ≤ 221 := by linarith only [hs_lo]
  have h0_4 : (93 : ℝ) ≤ 356 + s * (-94 - 264 * s) := by nlinarith only [hs_lo, hs_hi, h0_5']
  have h0_4' : 356 + s * (-94 - 264 * s) ≤ 96 := by nlinarith only [hs_lo, hs_hi, h0_5]
  have h0_3 : (49 : ℝ) ≤ 163 + s * (356 + s * (-94 - 264 * s)) := by
    nlinarith only [hs_lo, hs_hi, h0_4']
  have h0_3' : 163 + s * (356 + s * (-94 - 264 * s)) ≤ 52 := by
    nlinarith only [hs_lo, hs_hi, h0_4]
  have h0_2 : (-138 : ℝ) ≤ -151 / 2 + s * (163 + s * (356 + s * (-94 - 264 * s))) := by
    nlinarith only [hs_lo, hs_hi, h0_3']
  have h0_2' : -151 / 2 + s * (163 + s * (356 + s * (-94 - 264 * s))) ≤ -133 := by
    nlinarith only [hs_lo, hs_hi, h0_3]
  have h0_1 : (111 : ℝ) ≤
      -375 / 8 + s * (-151 / 2 + s * (163 + s * (356 + s * (-94 - 264 * s)))) := by
    nlinarith only [hs_lo, hs_hi, h0_2']
  have h0_0 : -15 / 2 - 375 / 8 * s - 151 / 2 * s ^ 2 + 163 * s ^ 3 + 356 * s ^ 4 -
      94 * s ^ 5 - 264 * s ^ 6 ≤ -139 := by
    have heq : -15 / 2 - 375 / 8 * s - 151 / 2 * s ^ 2 + 163 * s ^ 3 + 356 * s ^ 4 -
        94 * s ^ 5 - 264 * s ^ 6 =
        -15 / 2 + s * (-375 / 8 + s * (-151 / 2 + s * (163 +
          s * (356 + s * (-94 - 264 * s))))) := by
      ring
    rw [heq]; nlinarith only [hs_lo, hs_hi, h0_1]
  have h1_4 : (433 : ℝ) ≤ 320 - 96 * s := by linarith only [hs_hi]
  have h1_4' : 320 - 96 * s ≤ 435 := by linarith only [hs_lo]
  have h1_3 : (-278 : ℝ) ≤ 240 + s * (320 - 96 * s) := by nlinarith only [hs_lo, hs_hi, h1_4']
  have h1_3' : 240 + s * (320 - 96 * s) ≤ -275 := by nlinarith only [hs_lo, hs_hi, h1_4]
  have h1_2 : (255 : ℝ) ≤ -72 + s * (240 + s * (320 - 96 * s)) := by
    nlinarith only [hs_lo, hs_hi, h1_3']
  have h1_2' : -72 + s * (240 + s * (320 - 96 * s)) ≤ 258 := by
    nlinarith only [hs_lo, hs_hi, h1_3]
  have h1_1 : (-360 : ℝ) ≤ -52 + s * (-72 + s * (240 + s * (320 - 96 * s))) := by
    nlinarith only [hs_lo, hs_hi, h1_2']
  have h1_0 : -10 - 52 * s - 72 * s ^ 2 + 240 * s ^ 3 + 320 * s ^ 4 - 96 * s ^ 5 ≤ 419 := by
    have heq : -10 - 52 * s - 72 * s ^ 2 + 240 * s ^ 3 + 320 * s ^ 4 - 96 * s ^ 5 =
        -10 + s * (-52 + s * (-72 + s * (240 + s * (320 - 96 * s)))) := by ring
    rw [heq]; nlinarith only [hs_lo, hs_hi, h1_1]
  nlinarith only [hp_lo, hp_hi, h0_0, h1_0]

private lemma quadHNum_deriv_neg {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    DifferentiableAt ℝ quadHNum s ∧ deriv quadHNum s < 0 := by
  obtain ⟨hD, hN0, hN1, hC0, hC1⟩ := quadParts_hasDerivAt hs
  have hH : HasDerivAt quadHNum
      (2 * (quadD s - quadN1 s) *
          ((-4 * ((s - quadP s) / (4 * quadP s + s + 2) * s + quadP s) +
              2 * ((s - quadP s) / (4 * quadP s + s + 2)) - 4 * s) -
            (4 * ((s - quadP s) / (4 * quadP s + s + 2) * s + quadP s) -
              2 * ((s - quadP s) / (4 * quadP s + s + 2)))) * quadC1 s +
        (quadD s - quadN1 s) ^ 2 *
          (-2 * ((s - quadP s) / (4 * quadP s + s + 2) * s + quadP s) - 3 / 2) -
        (2 * quadN0 s * (-4 * ((s - quadP s) / (4 * quadP s + s + 2)) + 8 * s - 2) * quadC0 s +
          quadN0 s ^ 2 * (2 * quadP s * ((s - quadP s) / (4 * quadP s + s + 2)) +
            ((s - quadP s) / (4 * quadP s + s + 2)) + s))) s := by
    have hraw := (((hD.fun_sub hN1).pow 2).fun_mul hC1).fun_sub ((hN0.pow 2).fun_mul hC0)
    exact hraw.congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; rfl)
  have hdiff := hH.differentiableAt
  have hderiv := hH.deriv
  clear hD hN0 hN1 hC0 hC1 hH
  have hq_pos : 0 < 4 * quadP s + s + 2 := (quad_pos_on_Icc hs).1
  have hp'_eq : (4 * quadP s + s + 2) * ((s - quadP s) / (4 * quadP s + s + 2)) = s - quadP s := by
    field_simp [hq_pos.ne']
  have hmul := quadHNum_deriv_alg (quadP_eq_quad hs) rfl hp'_eq
  have hneg := quadHNum_poly_neg hs (quadP_bounds hs)
  have hprod_neg : (4 * quadP s + s + 2) * deriv quadHNum s < 0 := by
    rw [hderiv]
    dsimp only [quadD, quadN0, quadN1, quadC0, quadC1]
    rw [hmul]
    exact hneg
  refine ⟨hdiff, ?_⟩
  by_contra! hdH0
  have : 0 ≤ (4 * quadP s + s + 2) * deriv quadHNum s := mul_nonneg hq_pos.le hdH0
  linarith only [hprod_neg, this]

private lemma quadFpk_hasDerivAt {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    DifferentiableAt ℝ quadFpk s ∧
      (4 * quadP s + s + 2) * quadDen s ^ 2 * deriv quadFpk s =
        -8 * (1 + s + 2 * quadP s) * quadHNum s := by
  obtain ⟨hq_pos, _, _, _, _, hDen_pos, _⟩ := quad_pos_on_Icc hs
  obtain ⟨hD, hN0, hN1, _, _⟩ := quadParts_hasDerivAt hs
  have hA := hD.fun_sub hN1
  have hNum := hA.fun_mul hN0
  have hDen : HasDerivAt quadDen _ s := hD.fun_mul (hN0.fun_sub hA)
  have hF : HasDerivAt quadFpk _ s := hNum.fun_div hDen hDen_pos.ne'
  have hdiff := hF.differentiableAt
  have hderiv := hF.deriv
  clear hD hN0 hN1 hA hNum hDen hF
  have hp'_eq : (4 * quadP s + s + 2) * ((s - quadP s) / (4 * quadP s + s + 2)) = s - quadP s := by
    field_simp [hq_pos.ne']
  have halg := quadFpk_deriv_alg (quadP_eq_quad hs) rfl hp'_eq
  refine ⟨hdiff, ?_⟩
  rw [hderiv]
  rw [mul_assoc, mul_div_cancel₀ _ (sq_pos_of_pos hDen_pos).ne']
  dsimp only [quadHNum, quadDen, quadD, quadN0, quadN1, quadC0, quadC1]
  exact halg

private lemma quadHNum_left_pos : 0 < quadHNum (-119 / 100) := by
  have hlo : (18222 / 10000 : ℝ) < Real.sqrt (5 * (-119 / 100 : ℝ) ^ 2 + 4 * (-119 / 100) + 1) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt (5 * (-119 / 100 : ℝ) ^ 2 + 4 * (-119 / 100) + 1) < 18223 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp_lo : (25305 / 100000 : ℝ) < quadP (-119 / 100) := by dsimp only [quadP]; linarith
  have hp_hi : quadP (-119 / 100) < 253075 / 1000000 := by dsimp only [quadP]; linarith
  have hA : (3089 / 1000 : ℝ) < quadD (-119 / 100) - quadN1 (-119 / 100) := by
    dsimp only [quadD, quadN1]; linarith
  have hB : quadN0 (-119 / 100) < 40322 / 10000 := by dsimp only [quadN0]; linarith
  have hB0 : 0 < quadN0 (-119 / 100) := by dsimp only [quadN0]; linarith
  have hc1 : (23872 / 10000 : ℝ) < quadC1 (-119 / 100) := by dsimp only [quadC1]; linarith
  have hc0 : quadC0 (-119 / 100) < 14002 / 10000 := by dsimp only [quadC0]; nlinarith
  dsimp only [quadHNum]
  nlinarith

private lemma quadHNum_right_neg : quadHNum (-1188 / 1000) < 0 := by
  have hlo : (18178 / 10000 : ℝ) <
      Real.sqrt (5 * (-1188 / 1000 : ℝ) ^ 2 + 4 * (-1188 / 1000) + 1) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hhi : Real.sqrt (5 * (-1188 / 1000 : ℝ) ^ 2 + 4 * (-1188 / 1000) + 1) < 18179 / 10000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hp_lo : (25145 / 100000 : ℝ) < quadP (-1188 / 1000) := by dsimp only [quadP]; linarith
  have hp_hi : quadP (-1188 / 1000) < 251475 / 1000000 := by dsimp only [quadP]; linarith
  have hA : quadD (-1188 / 1000) - quadN1 (-1188 / 1000) < 30735 / 10000 := by
    dsimp only [quadD, quadN1]; linarith
  have hA0 : 0 < quadD (-1188 / 1000) - quadN1 (-1188 / 1000) := by
    dsimp only [quadD, quadN1]; linarith
  have hB : (40153 / 10000 : ℝ) < quadN0 (-1188 / 1000) := by dsimp only [quadN0]; linarith
  have hc1 : quadC1 (-1188 / 1000) < 23796 / 10000 := by dsimp only [quadC1]; linarith
  have hc10 : 0 < quadC1 (-1188 / 1000) := by dsimp only [quadC1]; linarith
  have hc0 : (13953 / 10000 : ℝ) < quadC0 (-1188 / 1000) := by dsimp only [quadC0]; nlinarith
  dsimp only [quadHNum]
  nlinarith

private lemma quad_m118923_bounds :
    0 < quadHNum (-118923 / 100000) ∧ quadFpk (-118923 / 100000) < 34899226 / 1000000 := by
  let s0 : ℝ := -118923 / 100000
  have hs0_eq : s0 = -118923 / 100000 := rfl
  have hlo : (11378467817 / 6250000000 : ℝ) < Real.sqrt (5 * s0 ^ 2 + 4 * s0 + 1) :=
    Real.lt_sqrt_of_sq_lt (by rw [hs0_eq]; norm_num)
  have hhi : Real.sqrt (5 * s0 ^ 2 + 4 * s0 + 1) < 182055485073 / 100000000000 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by rw [hs0_eq]; norm_num)
  let p_lo : ℝ := (-(s0 + 2) + 11378467817 / 6250000000) / 4
  let p_hi : ℝ := (-(s0 + 2) + 182055485073 / 100000000000) / 4
  have hp_lo : p_lo < quadP s0 := by dsimp only [p_lo, quadP]; linarith
  have hp_hi : quadP s0 < p_hi := by dsimp only [p_hi, quadP]; linarith
  have hp_lo_num : (25244621 / 100000000 : ℝ) < p_lo := by dsimp only [p_lo, s0]; norm_num
  have hp_hi_num : p_hi < 25244622 / 100000000 := by dsimp only [p_hi, s0]; norm_num
  have hp_lo' : (25244621 / 100000000 : ℝ) < quadP s0 := hp_lo_num.trans hp_lo
  have hp_hi' : quadP s0 < 25244622 / 100000000 := hp_hi.trans hp_hi_num
  have hHs : 0 < quadHNum s0 := by
    have hA : (30829817 / 10000000 : ℝ) < quadD s0 - quadN1 s0 := by
      dsimp only [quadD, quadN1]; rw [hs0_eq] at hp_lo' ⊢; linarith
    have hB : quadN0 s0 < 40257472 / 10000000 := by
      dsimp only [quadN0]; rw [hs0_eq] at hp_lo' ⊢; linarith
    have hB0 : 0 < quadN0 s0 := by
      dsimp only [quadN0]; rw [hs0_eq] at hp_hi' ⊢; linarith
    have hc1 : (2384278 / 1000000 : ℝ) < quadC1 s0 := by
      dsimp only [quadC1]; rw [hs0_eq] at hp_lo' ⊢; linarith
    have hc0 : quadC0 s0 < 1398310 / 1000000 := by
      dsimp only [quadC0]; rw [hs0_eq] at hp_lo' hp_hi' ⊢; nlinarith only [hp_lo', hp_hi']
    have hc0_pos : 0 < quadC0 s0 := by
      dsimp only [quadC0]; rw [hs0_eq] at hp_lo' ⊢; nlinarith only [hp_lo']
    have hA2 : (30829817 / 10000000 : ℝ) ^ 2 < (quadD s0 - quadN1 s0) ^ 2 :=
      pow_lt_pow_left₀ hA (by norm_num) (by norm_num)
    have hB2 : quadN0 s0 ^ 2 < (40257472 / 10000000 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hB hB0.le (by norm_num)
    have hterm1 : (30829817 / 10000000 : ℝ) ^ 2 * (2384278 / 1000000) <
        (quadD s0 - quadN1 s0) ^ 2 * quadC1 s0 :=
      mul_lt_mul'' hA2 hc1 (by positivity) (by norm_num)
    have hterm2 : quadN0 s0 ^ 2 * quadC0 s0 <
        (40257472 / 10000000 : ℝ) ^ 2 * (1398310 / 1000000) :=
      mul_lt_mul'' hB2 hc0 (sq_nonneg _) hc0_pos.le
    have hnum_cmp : (40257472 / 10000000 : ℝ) ^ 2 * (1398310 / 1000000) <
        (30829817 / 10000000 : ℝ) ^ 2 * (2384278 / 1000000) := by norm_num
    dsimp only [quadHNum]
    exact sub_pos.mpr (hterm2.trans (hnum_cmp.trans hterm1))
  have hF : quadFpk s0 < 34899226 / 1000000 := by
    have hs0_mem : s0 ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000) := by
      rw [hs0_eq]; constructor <;> norm_num
    obtain ⟨_, hD_pos, hN0_pos, hA_pos, hBA_pos, hDen_pos, _⟩ := quad_pos_on_Icc hs0_mem
    dsimp only [quadFpk]
    rw [div_lt_iff₀ hDen_pos]
    dsimp only [quadDen]
    have hA_hi : quadD s0 - quadN1 s0 < (-8 * s0 + 4) * p_hi - 2 * s0 ^ 2 + 5 / 2 := by
      have hs_coeff : (0 : ℝ) < -8 * s0 + 4 := by rw [hs0_eq]; norm_num
      have hmul : (-8 * s0 + 4) * quadP s0 < (-8 * s0 + 4) * p_hi :=
        mul_lt_mul_of_pos_left hp_hi hs_coeff
      calc quadD s0 - quadN1 s0
          = (-8 * s0 + 4) * quadP s0 - 2 * s0 ^ 2 + 5 / 2 := by
              dsimp only [quadD, quadN1]; ring
        _ < (-8 * s0 + 4) * p_hi - 2 * s0 ^ 2 + 5 / 2 := by
              simpa only [add_lt_add_iff_right, sub_lt_sub_iff_right] using hmul
    have hB_hi : quadN0 s0 < -4 * p_lo + 4 * s0 ^ 2 - 2 * s0 - 3 := by
      dsimp only [quadN0]; linarith only [hp_lo]
    have hD_lo : (-4 * s0 + 2) * p_lo - 2 * s0 ^ 2 + 3 / 2 < quadD s0 := by
      have hs_coeff : (0 : ℝ) < -4 * s0 + 2 := by rw [hs0_eq]; norm_num
      have hmul : (-4 * s0 + 2) * p_lo < (-4 * s0 + 2) * quadP s0 :=
        mul_lt_mul_of_pos_left hp_lo hs_coeff
      calc (-4 * s0 + 2) * p_lo - 2 * s0 ^ 2 + 3 / 2
          < (-4 * s0 + 2) * quadP s0 - 2 * s0 ^ 2 + 3 / 2 := by
              simpa only [add_lt_add_iff_right, sub_lt_sub_iff_right] using hmul
        _ = quadD s0 := by dsimp only [quadD]; ring
    have hBA_lo : (8 * s0 - 8) * p_hi + 6 * s0 ^ 2 - 2 * s0 - 11 / 2 <
        quadN0 s0 - (quadD s0 - quadN1 s0) := by
      have hs_coeff : 8 * s0 - 8 < 0 := by rw [hs0_eq]; norm_num
      have hmul : (8 * s0 - 8) * p_hi < (8 * s0 - 8) * quadP s0 :=
        mul_lt_mul_of_neg_left hp_hi hs_coeff
      calc (8 * s0 - 8) * p_hi + 6 * s0 ^ 2 - 2 * s0 - 11 / 2
          < (8 * s0 - 8) * quadP s0 + 6 * s0 ^ 2 - 2 * s0 - 11 / 2 := by
              simpa only [sub_lt_sub_iff_right, add_lt_add_iff_right] using hmul
        _ = quadN0 s0 - (quadD s0 - quadN1 s0) := by
              dsimp only [quadN0, quadD, quadN1]; ring
    have hD_lo_pos : 0 < (-4 * s0 + 2) * p_lo - 2 * s0 ^ 2 + 3 / 2 := by
      dsimp only [p_lo, s0]; norm_num
    have hBA_lo_pos : 0 < (8 * s0 - 8) * p_hi + 6 * s0 ^ 2 - 2 * s0 - 11 / 2 := by
      dsimp only [p_hi, s0]; norm_num
    have hnum_lt : (quadD s0 - quadN1 s0) * quadN0 s0 <
        ((-8 * s0 + 4) * p_hi - 2 * s0 ^ 2 + 5 / 2) * (-4 * p_lo + 4 * s0 ^ 2 - 2 * s0 - 3) :=
      mul_lt_mul'' hA_hi hB_hi hA_pos.le hN0_pos.le
    have hden_gt : ((-4 * s0 + 2) * p_lo - 2 * s0 ^ 2 + 3 / 2) *
        ((8 * s0 - 8) * p_hi + 6 * s0 ^ 2 - 2 * s0 - 11 / 2) <
        quadD s0 * (quadN0 s0 - (quadD s0 - quadN1 s0)) :=
      mul_lt_mul'' hD_lo hBA_lo hD_lo_pos.le hBA_lo_pos.le
    have hrat : ((-8 * s0 + 4) * p_hi - 2 * s0 ^ 2 + 5 / 2) *
        (-4 * p_lo + 4 * s0 ^ 2 - 2 * s0 - 3) <
        (34899226 / 1000000 : ℝ) * (((-4 * s0 + 2) * p_lo - 2 * s0 ^ 2 + 3 / 2) *
          ((8 * s0 - 8) * p_hi + 6 * s0 ^ 2 - 2 * s0 - 11 / 2)) := by
      dsimp only [s0, p_lo, p_hi]; norm_num
    nlinarith only [hnum_lt, hden_gt, hrat]
  exact ⟨hHs, hF⟩

private lemma quadUpk_endpoints :
    quadUpk (-119 / 100) ≤ Real.sqrt (170508 / 100000) ∧
      Real.sqrt (170515 / 100000) ≤ quadUpk (-1188 / 1000) := by
  constructor
  · have hlo : (18222 / 10000 : ℝ) < Real.sqrt (5 * (-119 / 100 : ℝ) ^ 2 + 4 * (-119 / 100) + 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : Real.sqrt (5 * (-119 / 100 : ℝ) ^ 2 + 4 * (-119 / 100) + 1) < 18223 / 10000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hp_lo : (25305 / 100000 : ℝ) < quadP (-119 / 100) := by dsimp only [quadP]; linarith
    have hp_hi : quadP (-119 / 100) < 253075 / 1000000 := by dsimp only [quadP]; linarith
    have hA : (3089 / 1000 : ℝ) < quadD (-119 / 100) - quadN1 (-119 / 100) := by
      dsimp only [quadD, quadN1]; linarith
    have hB : quadN0 (-119 / 100) < 40323 / 10000 := by dsimp only [quadN0]; linarith
    have hs_lt : (40323 / 10000 : ℝ) / (3089 / 1000) < Real.sqrt (170508 / 100000) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hdiv : quadUpk (-119 / 100) ≤ (40323 / 10000 : ℝ) / (3089 / 1000) := by
      dsimp only [quadUpk]; rw [div_le_div_iff₀ (by linarith) (by norm_num)]; nlinarith
    exact hdiv.trans hs_lt.le
  · have hlo : (18178 / 10000 : ℝ) <
        Real.sqrt (5 * (-1188 / 1000 : ℝ) ^ 2 + 4 * (-1188 / 1000) + 1) :=
      Real.lt_sqrt_of_sq_lt (by norm_num)
    have hhi : Real.sqrt (5 * (-1188 / 1000 : ℝ) ^ 2 + 4 * (-1188 / 1000) + 1) < 18179 / 10000 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hp_lo : (25145 / 100000 : ℝ) < quadP (-1188 / 1000) := by dsimp only [quadP]; linarith
    have hp_hi : quadP (-1188 / 1000) < 251475 / 1000000 := by dsimp only [quadP]; linarith
    have hA : quadD (-1188 / 1000) - quadN1 (-1188 / 1000) < 30735 / 10000 := by
      dsimp only [quadD, quadN1]; linarith
    have hA0 : 0 < quadD (-1188 / 1000) - quadN1 (-1188 / 1000) := by
      dsimp only [quadD, quadN1]; linarith
    have hB : (40153 / 10000 : ℝ) < quadN0 (-1188 / 1000) := by dsimp only [quadN0]; linarith
    have hs_lt : Real.sqrt (170515 / 100000) < (40153 / 10000 : ℝ) / (30735 / 10000) :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hdiv : (40153 / 10000 : ℝ) / (30735 / 10000) ≤ quadUpk (-1188 / 1000) := by
      dsimp only [quadUpk]; rw [div_le_div_iff₀ (by norm_num) hA0]; nlinarith
    exact hs_lt.le.trans hdiv

private lemma eval_T_explicit (t : ℝ) :
    (Polynomial.Chebyshev.T ℝ 0).eval t = 1 ∧
    (Polynomial.Chebyshev.T ℝ 1).eval t = t ∧
    (Polynomial.Chebyshev.T ℝ 2).eval t = 2 * t ^ 2 - 1 ∧
    (Polynomial.Chebyshev.T ℝ 3).eval t = 4 * t ^ 3 - 3 * t ∧
    (Polynomial.Chebyshev.T ℝ 4).eval t = 8 * t ^ 4 - 8 * t ^ 2 + 1 ∧
    (Polynomial.Chebyshev.T ℝ 5).eval t = 16 * t ^ 5 - 20 * t ^ 3 + 5 * t ∧
    (Polynomial.Chebyshev.T ℝ 6).eval t = 32 * t ^ 6 - 48 * t ^ 4 + 18 * t ^ 2 - 1 := by
  have h0 : (Polynomial.Chebyshev.T ℝ 0).eval t = 1 := by simp
  have h1 : (Polynomial.Chebyshev.T ℝ 1).eval t = t := by simp
  have hstep : ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ)).eval t =
      2 * t * (Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ)).eval t -
        (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t := fun k ↦ by
    have hr := Polynomial.Chebyshev.T_add_two ℝ (k : ℤ)
    have hcast : ((k + 2 : ℕ) : ℤ) = (k : ℤ) + 2 := by push_cast; rfl
    have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
    rw [hcast, hcast1, hr]
    simp
  have h2 : (Polynomial.Chebyshev.T ℝ 2).eval t = 2 * t ^ 2 - 1 := by
    have := hstep 0; norm_num at this; linarith
  have h3 : (Polynomial.Chebyshev.T ℝ 3).eval t = 4 * t ^ 3 - 3 * t := by
    have := hstep 1; norm_num at this; rw [h2] at this; linarith
  have h4 : (Polynomial.Chebyshev.T ℝ 4).eval t = 8 * t ^ 4 - 8 * t ^ 2 + 1 := by
    have := hstep 2; norm_num at this; rw [h3, h2] at this; linarith
  have h5 : (Polynomial.Chebyshev.T ℝ 5).eval t = 16 * t ^ 5 - 20 * t ^ 3 + 5 * t := by
    have := hstep 3; norm_num at this; rw [h4, h3] at this; linarith
  have h6 : (Polynomial.Chebyshev.T ℝ 6).eval t = 32 * t ^ 6 - 48 * t ^ 4 + 18 * t ^ 2 - 1 := by
    have := hstep 4; norm_num at this; rw [h5, h4] at this; linarith
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

private lemma hvStar_alg {A B c0 c1 sc0 sc1 : ℝ} (hs0 : sc0 ^ 2 = c0) (hs1 : sc1 ^ 2 = c1)
    (hsqrt : A * sc1 = B * sc0) :
    (A * c1 - B * c0) * (B - A) = A * B * (sc1 - sc0) ^ 2 := by
  calc (A * c1 - B * c0) * (B - A)
      = ((A * sc1) * sc1 - (B * sc0) * sc0) * (B - A) := by rw [← hs0, ← hs1]; ring
    _ = ((B * sc0) * sc1 - (B * sc0) * sc0) * (B - A) := by rw [hsqrt]
    _ = B * (B * sc0 - A * sc0) * (sc1 - sc0) := by ring
    _ = B * (A * sc1 - A * sc0) * (sc1 - sc0) := by rw [hsqrt]
    _ = A * B * (sc1 - sc0) ^ 2 := by ring

private lemma quad_moments_alg {s p D N0 N1 : ℝ}
    (hQ : 16 * p ^ 2 + 8 * (s + 2) * p - 4 * s ^ 2 + 3 = 0)
    (hDraw : 8 * p ^ 2 + 10 * p - 4 * s ^ 2 + 3 = D)
    (hDeq : D = -4 * p * s + 2 * p - 2 * s ^ 2 + 3 / 2)
    (hN0 : N0 = -4 * p + 4 * s ^ 2 - 2 * s - 3)
    (hN1 : N1 = 4 * p * s - 2 * p - 1) :
    ((2 * s) * N1 + (-2 * p - 1) * N0 = D) ∧
    ((-4 * p + 4 * s ^ 2 - 3) * N1 + (-4 * p * s) * N0 = D) ∧
    ((-16 * p * s + 8 * s ^ 3 - 8 * s) * N1 +
      (8 * p ^ 2 - 8 * p * s ^ 2 + 8 * p + 1) * N0 = D) ∧
    ((16 * p ^ 2 - 48 * p * s ^ 2 + 20 * p + 16 * s ^ 4 - 20 * s ^ 2 + 5) * N1 +
      (32 * p ^ 2 * s - 16 * p * s ^ 3 + 20 * p * s) * N0 - D =
      -16 * p * s ^ 2 + 4 * p * s - 2 * p - 4 * s ^ 3 + 4 * s ^ 2 + 3 * s - 2) ∧
    ((96 * p ^ 2 * s - 128 * p * s ^ 3 + 96 * p * s + 32 * s ^ 5 - 48 * s ^ 3 + 18 * s) * N1 +
      (-32 * p ^ 3 + 96 * p ^ 2 * s ^ 2 - 48 * p ^ 2 - 32 * p * s ^ 4 + 48 * p * s ^ 2 -
        18 * p - 1) * N0 - D =
      -32 * p * s ^ 3 - 8 * p * s ^ 2 + 8 * p * s - 6 * p - 8 * s ^ 4 + 4 * s ^ 3 +
        12 * s ^ 2 - s - 9 / 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hN0, hN1]; linear_combination hDraw
  · rw [hN0, hN1]; linear_combination hDraw
  · rw [hN0, hN1]; linear_combination hDraw + (-2 - 2 * p + 2 * s) * hQ
  · rw [hDeq, hN0, hN1]; linear_combination (-4 * p * s - 2 * p + 4 * s ^ 2 - s - 3 / 2) * hQ
  · rw [hDeq, hN0, hN1]
    linear_combination (2 + 10 * p + 8 * p ^ 2 - 5 * s - 12 * s * p - 2 * s ^ 2 -
      8 * s ^ 2 * p + 8 * s ^ 3) * hQ

private lemma quad_extremal_at {s : ℝ} (hs : s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :
    (∀ (g : ℝ → ℝ),
      IsCosinePoly 6 g → (∀ φ : ℝ, 0 ≤ g φ) →
      cosineCoeff 0 g = 1 → cosineCoeff 1 g = quadUpk s ^ 2 →
      0 ≤ cosineCoeff 5 g → 0 ≤ cosineCoeff 6 g →
      quadFpk s ≤ (g 0 - 1) / (Real.sqrt (quadUpk s ^ 2) - 1) ^ 2) ∧
    (quadHNum s = 0 →
      ∃ fStar ∈ cosinePolySet 4,
        vFunctional fStar = quadFpk s ∧
        cosineCoeff 1 fStar / cosineCoeff 0 fStar ∈
          Set.Icc (16456659 / 10000000 : ℝ) (fejerBound 4)) := by
  have hs_lo := hs.1; have hs_hi := hs.2
  obtain ⟨p, hp_def⟩ : ∃ p : ℝ, p = quadP s := ⟨_, rfl⟩
  have hQ : 16 * p ^ 2 + 8 * (s + 2) * p - 4 * s ^ 2 + 3 = 0 := hp_def ▸ quadP_eq_quad hs
  obtain ⟨hp_lo, hp_hi⟩ := hp_def ▸ quadP_bounds hs
  obtain ⟨r, hr_def⟩ : ∃ r : ℝ, r = Real.sqrt (s ^ 2 - 4 * p) := ⟨_, rfl⟩
  have hr_lo : (628 / 1000 : ℝ) < r := by
    rw [hr_def]; exact Real.lt_sqrt_of_sq_lt (by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi])
  have hr_hi : r < 643 / 1000 := by
    rw [hr_def]
    exact (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi])
  have hr_sq : r ^ 2 = s ^ 2 - 4 * p := by
    rw [hr_def]; exact Real.sq_sqrt (by nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi])
  obtain ⟨t₁, ht₁_def⟩ : ∃ t₁ : ℝ, t₁ = (s - r) / 2 := ⟨_, rfl⟩
  obtain ⟨t₂, ht₂_def⟩ : ∃ t₂ : ℝ, t₂ = (s + r) / 2 := ⟨_, rfl⟩
  have ht₁_lo : (-93 / 100 : ℝ) < t₁ := by rw [ht₁_def]; linarith only [hs_lo, hr_hi]
  have ht₁_hi : t₁ < -89 / 100 := by rw [ht₁_def]; linarith only [hs_hi, hr_lo]
  have ht₂_lo : (-30 / 100 : ℝ) < t₂ := by rw [ht₂_def]; linarith only [hs_lo, hr_lo]
  have ht₂_hi : t₂ < -26 / 100 := by rw [ht₂_def]; linarith only [hs_hi, hr_hi]
  have ht₁_mem : t₁ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [ht₁_lo], by linarith only [ht₁_hi]⟩
  have ht₂_mem : t₂ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith only [ht₂_lo], by linarith only [ht₂_hi]⟩
  have hsum_t : t₁ + t₂ = s := by rw [ht₁_def, ht₂_def]; ring
  have hprod_t : t₁ * t₂ = p := by rw [ht₁_def, ht₂_def]; linear_combination (-1 / 4 : ℝ) * hr_sq
  have hdiff_t : t₂ - t₁ = r := by rw [ht₁_def, ht₂_def]; ring
  have ht₁_sq : t₁ ^ 2 = s * t₁ - p := by linear_combination t₁ * hsum_t - hprod_t
  have ht₂_sq : t₂ ^ 2 = s * t₂ - p := by linear_combination t₂ * hsum_t - hprod_t
  obtain ⟨D, hD_def⟩ : ∃ D : ℝ, D = quadD s := ⟨_, rfl⟩
  obtain ⟨N0, hN0_def⟩ : ∃ N0 : ℝ, N0 = quadN0 s := ⟨_, rfl⟩
  obtain ⟨N1, hN1_def⟩ : ∃ N1 : ℝ, N1 = quadN1 s := ⟨_, rfl⟩
  have hD_eq : D = -4 * p * s + 2 * p - 2 * s ^ 2 + 3 / 2 := by rw [hD_def, hp_def]; rfl
  have hN0_eq : N0 = -4 * p + 4 * s ^ 2 - 2 * s - 3 := by rw [hN0_def, hp_def]; rfl
  have hN1_eq : N1 = 4 * p * s - 2 * p - 1 := by rw [hN1_def, hp_def]; rfl
  have hD_raw : 8 * p ^ 2 + 10 * p - 4 * s ^ 2 + 3 = D := by
    rw [hD_eq]; linear_combination (1 / 2 : ℝ) * hQ
  obtain ⟨_, hD_pos_q, hN0_pos_q, hDN1_pos_q, hBgtA_pos_q, hDen_pos_q, _⟩ := quad_pos_on_Icc hs
  have hD_pos : 0 < D := hD_def ▸ hD_pos_q
  have hN0_pos : 0 < N0 := hN0_def ▸ hN0_pos_q
  have hDN1_pos : 0 < D - N1 := by rw [hD_def, hN1_def]; exact hDN1_pos_q
  have hBgtA_num : 0 < N0 - (D - N1) := by rw [hD_def, hN0_def, hN1_def]; exact hBgtA_pos_q
  have hdet_pos : 0 < r * D := mul_pos (by linarith only [hr_lo]) hD_pos
  obtain ⟨w₁, hw₁_def⟩ : ∃ w₁ : ℝ, w₁ = (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) / (r * D) :=
    ⟨_, rfl⟩
  obtain ⟨w₂, hw₂_def⟩ : ∃ w₂ : ℝ, w₂ = -(4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) / (r * D) :=
    ⟨_, rfl⟩
  have hw₁_pos : 0 < w₁ := by
    rw [hw₁_def]; refine div_pos ?_ hdet_pos
    have hfac : 4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1 = (t₂ - 1) * (4 * t₂ ^ 2 + 2 * t₂ - 1) := by
      ring
    rw [hfac]
    exact mul_pos_of_neg_of_neg (by linarith only [ht₂_hi]) (by nlinarith only [ht₂_lo, ht₂_hi])
  have hw₂_pos : 0 < w₂ := by
    rw [hw₂_def]; refine div_pos ?_ hdet_pos
    have hfac : -(4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) =
        (1 - t₁) * (4 * t₁ ^ 2 + 2 * t₁ - 1) := by ring
    rw [hfac]
    exact mul_pos (by linarith only [ht₁_hi]) (by nlinarith only [ht₁_lo, ht₁_hi])
  let m : ℕ → ℝ := fun k ↦
    w₁ * (Polynomial.Chebyshev.T ℝ k).eval t₁ + w₂ * (Polynomial.Chebyshev.T ℝ k).eval t₂
  obtain ⟨hT10, hT11, _, _, _, _, _⟩ := eval_T_explicit t₁
  obtain ⟨hT20, hT21, _, _, _, _, _⟩ := eval_T_explicit t₂
  have hm0 : m 0 = N0 / D := by
    dsimp only [m]; simp only [Nat.cast_zero]; rw [hT10, hT20, hw₁_def, hw₂_def]
    have hnum : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) -
        (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) =
        (t₂ - t₁) * (4 * ((t₁ + t₂) ^ 2 - t₁ * t₂) - 2 * (t₁ + t₂) - 3) := by ring
    have hnum' : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) -
        (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) = r * N0 := by
      rw [hnum, hdiff_t, hsum_t, hprod_t, hN0_eq]; ring
    have hsum_w : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) / (r * D) * 1 +
        (-(4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1)) / (r * D) * 1 =
        ((4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) -
          (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1)) / (r * D) := by ring
    rw [hsum_w, hnum', mul_div_mul_left _ _ (by linarith only [hr_lo] : r ≠ 0)]
  have hm1 : m 1 = N1 / D := by
    dsimp only [m]; simp only [Nat.cast_one]; rw [hT11, hT21, hw₁_def, hw₂_def]
    have hnum : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) * t₁ -
        (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) * t₂ =
        (t₂ - t₁) * (4 * (t₁ * t₂) * (t₁ + t₂) - 2 * (t₁ * t₂) - 1) := by ring
    have hnum' : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) * t₁ -
        (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) * t₂ = r * N1 := by
      rw [hnum, hdiff_t, hsum_t, hprod_t, hN1_eq]
    have hsum_w : (4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) / (r * D) * t₁ +
        (-(4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1)) / (r * D) * t₂ =
        ((4 * t₂ ^ 3 - 2 * t₂ ^ 2 - 3 * t₂ + 1) * t₁ -
          (4 * t₁ ^ 3 - 2 * t₁ ^ 2 - 3 * t₁ + 1) * t₂) / (r * D) := by ring
    rw [hsum_w, hnum', mul_div_mul_left _ _ (by linarith only [hr_lo] : r ≠ 0)]
  have hm_lin : ∀ (k : ℕ) (α β : ℝ),
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t₁ = α * t₁ + β →
      (Polynomial.Chebyshev.T ℝ (k : ℤ)).eval t₂ = α * t₂ + β →
      m k = α * m 1 + β * m 0 := fun k α β h1 h2 ↦ by
    dsimp only [m]; simp only [Nat.cast_zero, Nat.cast_one]
    rw [h1, h2, hT11, hT21, hT10, hT20]; ring
  have hT_red : ∀ t : ℝ, t ^ 2 = s * t - p →
      (Polynomial.Chebyshev.T ℝ 2).eval t = (2 * s) * t + (-2 * p - 1) ∧
      (Polynomial.Chebyshev.T ℝ 3).eval t = (-4 * p + 4 * s ^ 2 - 3) * t + (-4 * p * s) ∧
      (Polynomial.Chebyshev.T ℝ 4).eval t =
        (-16 * p * s + 8 * s ^ 3 - 8 * s) * t + (8 * p ^ 2 - 8 * p * s ^ 2 + 8 * p + 1) ∧
      (Polynomial.Chebyshev.T ℝ 5).eval t =
        (16 * p ^ 2 - 48 * p * s ^ 2 + 20 * p + 16 * s ^ 4 - 20 * s ^ 2 + 5) * t +
          (32 * p ^ 2 * s - 16 * p * s ^ 3 + 20 * p * s) ∧
      (Polynomial.Chebyshev.T ℝ 6).eval t =
        (96 * p ^ 2 * s - 128 * p * s ^ 3 + 96 * p * s + 32 * s ^ 5 - 48 * s ^ 3 + 18 * s) * t +
          (-32 * p ^ 3 + 96 * p ^ 2 * s ^ 2 - 48 * p ^ 2 - 32 * p * s ^ 4 +
            48 * p * s ^ 2 - 18 * p - 1) := fun t ht ↦ by
    obtain ⟨_, _, e2, e3, e4, e5, e6⟩ := eval_T_explicit t
    refine ⟨by linear_combination e2 + 2 * ht,
      by linear_combination e3 + (4 * t + 4 * s) * ht,
      by linear_combination e4 + (8 * t ^ 2 + 8 * s * t + 8 * s ^ 2 - 8 * p - 8) * ht,
      by linear_combination e5 +
        (16 * t ^ 3 + 16 * s * t ^ 2 + (16 * s ^ 2 - 16 * p - 20) * t +
          (16 * s ^ 3 - 32 * p * s - 20 * s)) * ht,
      by linear_combination e6 +
        (32 * t ^ 4 + 32 * s * t ^ 3 + (32 * s ^ 2 - 32 * p - 48) * t ^ 2 +
          (32 * s ^ 3 - 64 * p * s - 48 * s) * t +
          (32 * s ^ 4 - 96 * p * s ^ 2 + 32 * p ^ 2 - 48 * s ^ 2 + 48 * p + 18)) * ht⟩
  obtain ⟨r12, r13, r14, r15, r16⟩ := hT_red t₁ ht₁_sq
  obtain ⟨r22, r23, r24, r25, r26⟩ := hT_red t₂ ht₂_sq
  obtain ⟨hq2, hq3, hq4, hq5, hq6⟩ := quad_moments_alg hQ hD_raw hD_eq hN0_eq hN1_eq
  have hm2 : m 2 = 1 := by
    rw [hm_lin 2 _ _ r12 r22, hm1, hm0,
      show (2 * s) * (N1 / D) + (-2 * p - 1) * (N0 / D) =
        ((2 * s) * N1 + (-2 * p - 1) * N0) / D by ring, hq2, div_self hD_pos.ne']
  have hm3 : m 3 = 1 := by
    rw [hm_lin 3 _ _ r13 r23, hm1, hm0,
      show (-4 * p + 4 * s ^ 2 - 3) * (N1 / D) + (-4 * p * s) * (N0 / D) =
        ((-4 * p + 4 * s ^ 2 - 3) * N1 + (-4 * p * s) * N0) / D by ring, hq3, div_self hD_pos.ne']
  have hm4 : m 4 = 1 := by
    rw [hm_lin 4 _ _ r14 r24, hm1, hm0,
      show (-16 * p * s + 8 * s ^ 3 - 8 * s) * (N1 / D) +
        (8 * p ^ 2 - 8 * p * s ^ 2 + 8 * p + 1) * (N0 / D) =
        ((-16 * p * s + 8 * s ^ 3 - 8 * s) * N1 +
          (8 * p ^ 2 - 8 * p * s ^ 2 + 8 * p + 1) * N0) / D by ring, hq4, div_self hD_pos.ne']
  have hm5_le : m 5 ≤ 1 := by
    rw [hm_lin 5 _ _ r15 r25, hm1, hm0, ← sub_nonpos]
    have hfrac : ((16 * p ^ 2 - 48 * p * s ^ 2 + 20 * p + 16 * s ^ 4 - 20 * s ^ 2 + 5) *
        (N1 / D) + (32 * p ^ 2 * s - 16 * p * s ^ 3 + 20 * p * s) * (N0 / D)) - 1 =
        (-16 * p * s ^ 2 + 4 * p * s - 2 * p - 4 * s ^ 3 + 4 * s ^ 2 + 3 * s - 2) / D := by
      calc _ = ((16 * p ^ 2 - 48 * p * s ^ 2 + 20 * p + 16 * s ^ 4 - 20 * s ^ 2 + 5) * N1 +
              (32 * p ^ 2 * s - 16 * p * s ^ 3 + 20 * p * s) * N0 - D) / D := by
            field_simp [hD_pos.ne']
        _ = _ := by rw [hq5]
    rw [hfrac]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD_pos.le
    have hs2_lo : (141 / 100 : ℝ) ≤ s ^ 2 := by nlinarith only [hs_lo, hs_hi]
    have hs2_hi : s ^ 2 ≤ 142 / 100 := by nlinarith only [hs_lo, hs_hi]
    nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi, hs2_lo, hs2_hi]
  have hm6_le : m 6 ≤ 1 := by
    rw [hm_lin 6 _ _ r16 r26, hm1, hm0, ← sub_nonpos]
    have hfrac : ((96 * p ^ 2 * s - 128 * p * s ^ 3 + 96 * p * s + 32 * s ^ 5 - 48 * s ^ 3 +
        18 * s) * (N1 / D) + (-32 * p ^ 3 + 96 * p ^ 2 * s ^ 2 - 48 * p ^ 2 - 32 * p * s ^ 4 +
        48 * p * s ^ 2 - 18 * p - 1) * (N0 / D)) - 1 =
        (-32 * p * s ^ 3 - 8 * p * s ^ 2 + 8 * p * s - 6 * p - 8 * s ^ 4 + 4 * s ^ 3 +
          12 * s ^ 2 - s - 9 / 2) / D := by
      calc _ = ((96 * p ^ 2 * s - 128 * p * s ^ 3 + 96 * p * s + 32 * s ^ 5 - 48 * s ^ 3 +
                18 * s) * N1 + (-32 * p ^ 3 + 96 * p ^ 2 * s ^ 2 - 48 * p ^ 2 - 32 * p * s ^ 4 +
                48 * p * s ^ 2 - 18 * p - 1) * N0 - D) / D := by
            field_simp [hD_pos.ne']
        _ = _ := by rw [hq6]
    rw [hfrac]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hD_pos.le
    have hs2_lo : (141 / 100 : ℝ) ≤ s ^ 2 := by nlinarith only [hs_lo, hs_hi]
    have hs2_hi : s ^ 2 ≤ 142 / 100 := by nlinarith only [hs_lo, hs_hi]
    have hs3_lo : (-169 / 100 : ℝ) ≤ s ^ 3 := by nlinarith only [hs_lo, hs_hi, hs2_lo, hs2_hi]
    have hs3_hi : s ^ 3 ≤ -167 / 100 := by nlinarith only [hs_lo, hs_hi, hs2_lo, hs2_hi]
    nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi, hs2_lo, hs2_hi, hs3_lo, hs3_hi]
  obtain ⟨A, hA_def⟩ : ∃ A : ℝ, A = 1 - m 1 := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℝ, B = m 0 := ⟨_, rfl⟩
  have hA_eq : A = (D - N1) / D := by rw [hA_def, hm1]; field_simp [hD_pos.ne']
  have hB_eq : B = N0 / D := by rw [hB_def, hm0]
  have hA_pos : 0 < A := by rw [hA_eq]; exact div_pos hDN1_pos hD_pos
  have hB_pos : 0 < B := by rw [hB_eq]; exact div_pos hN0_pos hD_pos
  have hBA_pos : 0 < B - A := by
    rw [hA_eq, hB_eq, ← sub_div]; exact div_pos hBgtA_num hD_pos
  have hFpk_eq : quadFpk s = A * B / (B - A) := by
    dsimp only [quadFpk, quadDen]
    rw [hA_eq, hB_eq, ← hD_def, ← hN0_def, ← hN1_def]
    field_simp [hD_pos.ne', hBgtA_num.ne']
  have hUpk_eq : quadUpk s = B / A := by
    dsimp only [quadUpk]
    rw [hA_eq, hB_eq, ← hD_def, ← hN0_def, ← hN1_def]
    field_simp [hD_pos.ne', hDN1_pos.ne']
  constructor
  · intro g hg_poly hg_nn hg0 hg1 hg5 hg6
    have hquad_nn : 0 ≤ w₁ * g (Real.arccos t₁) + w₂ * g (Real.arccos t₂) :=
      add_nonneg (mul_nonneg hw₁_pos.le (hg_nn _)) (mul_nonneg hw₂_pos.le (hg_nn _))
    have hquad_exp : w₁ * g (Real.arccos t₁) + w₂ * g (Real.arccos t₂) =
        ∑ k ∈ Finset.range 7, cosineCoeff k g * m k := by
      rw [hg_poly.eq_sum_cosineCoeff (Real.arccos t₁), hg_poly.eq_sum_cosineCoeff (Real.arccos t₂),
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [m]
      rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht₁_mem,
        Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht₂_mem]
      ring
    rw [hquad_exp, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hg0, hg1, one_mul, hm2, hm3, hm4, mul_one, mul_one, mul_one] at hquad_nn
    have h5_le : cosineCoeff 5 g * m 5 ≤ cosineCoeff 5 g := by nlinarith only [hg5, hm5_le]
    have h6_le : cosineCoeff 6 g * m 6 ≤ cosineCoeff 6 g := by nlinarith only [hg6, hm6_le]
    have hg_sum : g 0 - 1 = quadUpk s ^ 2 + cosineCoeff 2 g + cosineCoeff 3 g +
        cosineCoeff 4 g + cosineCoeff 5 g + cosineCoeff 6 g := by
      have h0 := hg_poly.eval_zero_sub_cosineCoeff_zero
      rw [hg0, show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton, hg1] at h0
      linarith only [h0]
    have hlin : A * quadUpk s ^ 2 - B ≤ g 0 - 1 := by
      rw [hA_def, hB_def]; linarith only [hquad_nn, h5_le, h6_le, hg_sum]
    have hUpk_gt1 : 1 < quadUpk s := by rw [hUpk_eq, one_lt_div hA_pos]; linarith
    have hsqrt_u : Real.sqrt (quadUpk s ^ 2) = quadUpk s :=
      Real.sqrt_sq (by linarith only [hUpk_gt1])
    have hden : 0 < (Real.sqrt (quadUpk s ^ 2) - 1) ^ 2 :=
      sq_pos_of_pos (by rw [hsqrt_u]; linarith only [hUpk_gt1])
    have hAB_eq : quadFpk s = (A * quadUpk s ^ 2 - B) / (Real.sqrt (quadUpk s ^ 2) - 1) ^ 2 := by
      rw [hFpk_eq, hsqrt_u, div_eq_div_iff hBA_pos.ne' (by rw [← hsqrt_u]; exact hden.ne')]
      have h := hvStar_alg (A := A) (B := B) (c0 := 1) (c1 := quadUpk s ^ 2)
        (sc0 := 1) (sc1 := quadUpk s) (one_pow 2) rfl (by rw [hUpk_eq]; field_simp [hA_pos.ne'])
      simpa only [mul_one] using h.symm
    rw [hAB_eq]
    exact div_le_div_of_nonneg_right hlin hden.le
  · intro hHs
    let fStar : ℝ → ℝ := fun φ ↦ (Real.cos φ ^ 2 - s * Real.cos φ + p) ^ 2
    let cvec : Fin 5 → ℝ := ![quadC0 s, quadC1 s, p + s ^ 2 / 2 + 1 / 2, -s / 2, 1 / 8]
    have hfStar_trig : ∀ φ : ℝ, fStar φ = trigCosinePoly 4 cvec φ := fun φ ↦ by
      rw [trigCosinePoly_apply, Fin.sum_univ_five]
      simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
        show (3 : Fin 5).val = 3 from rfl, show (4 : Fin 5).val = 4 from rfl,
        Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, Nat.cast_one, one_mul, Nat.cast_ofNat,
        cvec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      have hc2 : Real.cos (2 * φ) = 2 * Real.cos φ ^ 2 - 1 := Real.cos_two_mul φ
      have hc3 : Real.cos (3 * φ) = 4 * Real.cos φ ^ 3 - 3 * Real.cos φ := Real.cos_three_mul φ
      have hc4 : Real.cos (4 * φ) = 8 * Real.cos φ ^ 4 - 8 * Real.cos φ ^ 2 + 1 := by
        rw [show (4 : ℝ) * φ = 2 * (2 * φ) by ring, Real.cos_two_mul, Real.cos_two_mul]; ring
      dsimp only [fStar, quadC0, quadC1]; rw [hc2, hc3, hc4, hp_def]; ring
    have hfStar_eq : fStar = trigCosinePoly 4 cvec := funext hfStar_trig
    have hc0_eq : cosineCoeff 0 fStar = quadC0 s := by
      rw [hfStar_eq, cosineCoeff_trigCosinePoly_lt (by omega)]; rfl
    have hc1_eq : cosineCoeff 1 fStar = quadC1 s := by
      rw [hfStar_eq, cosineCoeff_trigCosinePoly_lt (by omega)]; rfl
    have hc2_eq : cosineCoeff 2 fStar = p + s ^ 2 / 2 + 1 / 2 := by
      rw [hfStar_eq, cosineCoeff_trigCosinePoly_lt (by omega)]; rfl
    have hc3_eq : cosineCoeff 3 fStar = -s / 2 := by
      rw [hfStar_eq, cosineCoeff_trigCosinePoly_lt (by omega)]; rfl
    have hc4_eq : cosineCoeff 4 fStar = 1 / 8 := by
      rw [hfStar_eq, cosineCoeff_trigCosinePoly_lt (by omega)]; rfl
    have hc0_pos : 0 < cosineCoeff 0 fStar := by
      rw [hc0_eq]; change 0 < quadP s ^ 2 + quadP s + s ^ 2 / 2 + 3 / 8
      rw [← hp_def]; nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
    have hc0_lt_c1 : cosineCoeff 0 fStar < cosineCoeff 1 fStar := by
      rw [hc0_eq, hc1_eq]
      change quadP s ^ 2 + quadP s + s ^ 2 / 2 + 3 / 8 < -2 * quadP s * s - 3 * s / 2
      rw [← hp_def]; nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
    have hfStar_mem : fStar ∈ cosinePolySet 4 := by
      rw [mem_cosinePolySet_iff]
      refine ⟨isCosinePoly_iff.mpr ⟨cvec, hfStar_trig⟩, fun k hk ↦ ?_,
        hc0_pos, hc0_lt_c1, fun φ ↦ sq_nonneg _⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) with rfl | rfl | rfl | rfl | rfl
      · exact hc0_pos.le
      · linarith only [hc0_pos, hc0_lt_c1]
      · rw [hc2_eq]; nlinarith only [hs_lo, hs_hi, hp_lo]
      · rw [hc3_eq]; linarith only [hs_hi]
      · rw [hc4_eq]; norm_num
    have hroot_eq : A ^ 2 * cosineCoeff 1 fStar = B ^ 2 * cosineCoeff 0 fStar := by
      rw [hA_eq, hB_eq, hc0_eq, hc1_eq]
      field_simp [hD_pos.ne']
      rw [hD_def, hN0_def, hN1_def]
      dsimp only [quadHNum] at hHs; linarith only [hHs]
    have hsqrt_rel : A * Real.sqrt (cosineCoeff 1 fStar) = B * Real.sqrt (cosineCoeff 0 fStar) := by
      have hsq : (A * Real.sqrt (cosineCoeff 1 fStar)) ^ 2 =
          (B * Real.sqrt (cosineCoeff 0 fStar)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (hc0_pos.trans hc0_lt_c1).le, Real.sq_sqrt hc0_pos.le,
          hroot_eq]
      nlinarith only [hsq, mul_nonneg hA_pos.le (Real.sqrt_nonneg (cosineCoeff 1 fStar)),
        mul_nonneg hB_pos.le (Real.sqrt_nonneg (cosineCoeff 0 fStar))]
    have hfStar_quad_zero :
        w₁ * fStar (Real.arccos t₁) + w₂ * fStar (Real.arccos t₂) = 0 := by
      dsimp only [fStar]
      rw [Real.cos_arccos ht₁_mem.1 ht₁_mem.2, Real.cos_arccos ht₂_mem.1 ht₂_mem.2,
        show t₁ ^ 2 - s * t₁ + p = 0 by linarith only [ht₁_sq],
        show t₂ ^ 2 - s * t₂ + p = 0 by linarith only [ht₂_sq]]
      ring
    have hfStar_sum :
        fStar 0 - cosineCoeff 0 fStar = A * cosineCoeff 1 fStar - B * cosineCoeff 0 fStar := by
      have hpoly4 : IsCosinePoly 4 fStar := (mem_cosinePolySet_iff.mp hfStar_mem).1
      have hquad_exp : w₁ * fStar (Real.arccos t₁) + w₂ * fStar (Real.arccos t₂) =
          ∑ k ∈ Finset.range 5, cosineCoeff k fStar * m k := by
        rw [hpoly4.eq_sum_cosineCoeff (Real.arccos t₁),
          hpoly4.eq_sum_cosineCoeff (Real.arccos t₂),
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        dsimp only [m]
        rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht₁_mem,
          Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht₂_mem]
        ring
      rw [hfStar_quad_zero, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_one, hm2, hm3, hm4] at hquad_exp
      have h0 := hpoly4.eval_zero_sub_cosineCoeff_zero
      rw [show Finset.Icc 1 4 = {1, 2, 3, 4} by decide, Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton] at h0
      rw [hA_def, hB_def]; linarith only [h0, hquad_exp]
    have hvStar : vFunctional fStar = quadFpk s := by
      rw [hFpk_eq, vFunctional_def, hfStar_sum]
      have hden_pos : 0 < (Real.sqrt (cosineCoeff 1 fStar) - Real.sqrt (cosineCoeff 0 fStar)) ^ 2 :=
        sq_pos_of_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hc0_pos.le hc0_lt_c1))
      rw [div_eq_div_iff hden_pos.ne' hBA_pos.ne']
      exact hvStar_alg (Real.sq_sqrt hc0_pos.le)
        (Real.sq_sqrt (hc0_pos.trans hc0_lt_c1).le) hsqrt_rel
    have haStar_mem : cosineCoeff 1 fStar / cosineCoeff 0 fStar ∈
        Set.Icc (16456659 / 10000000 : ℝ) (fejerBound 4) := by
      rw [hc0_eq, hc1_eq]
      refine ⟨(le_div_iff₀ (by rw [← hc0_eq]; exact hc0_pos)).mpr ?_,
        (div_le_iff₀ (by rw [← hc0_eq]; exact hc0_pos)).mpr ?_⟩
      · change (16456659 / 10000000 : ℝ) * (quadP s ^ 2 + quadP s + s ^ 2 / 2 + 3 / 8) ≤
          -2 * quadP s * s - 3 * s / 2
        rw [← hp_def]; nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi]
      · have hf4 : (17320508 / 10000000 : ℝ) < fejerBound 4 := fejerBound_four_bounds.1
        change -2 * quadP s * s - 3 * s / 2 ≤
          fejerBound 4 * (quadP s ^ 2 + quadP s + s ^ 2 / 2 + 3 / 8)
        rw [← hp_def]; nlinarith only [hs_lo, hs_hi, hp_lo, hp_hi, hf4]
    exact ⟨fStar, hfStar_mem, hvStar, haStar_mem⟩

/-- Exact 2-node Gauss–Chebyshev quadrature primal-dual extremal witness for $V_4 = V_5 = V_6$. -/
theorem exists_exact_quadrature_extremal :
    ∃ (fStar : ℝ → ℝ) (LStar aStar : ℝ),
      fStar ∈ cosinePolySet 4 ∧
      aStar = cosineCoeff 1 fStar / cosineCoeff 0 fStar ∧
      aStar ∈ Set.Icc (16456659 / 10000000 : ℝ) (fejerBound 4) ∧
      vFunctional fStar = LStar ∧
      ∀ (a : ℝ) (g : ℝ → ℝ),
        a ∈ Set.Icc (15597515 / 10000000 : ℝ) (18231801 / 10000000) →
        IsCosinePoly 6 g → (∀ φ : ℝ, 0 ≤ g φ) →
        cosineCoeff 0 g = 1 → cosineCoeff 1 g = a →
        0 ≤ cosineCoeff 5 g → 0 ≤ cosineCoeff 6 g →
        LStar ≤ (g 0 - 1) / (Real.sqrt a - 1) ^ 2 := by
  have hcontP : Continuous quadP := by
    change Continuous (fun x ↦ (-(x + 2) + Real.sqrt (5 * x ^ 2 + 4 * x + 1)) / 4); fun_prop
  have hcontD : Continuous quadD := by
    change Continuous (fun x ↦ -4 * quadP x * x + 2 * quadP x - 2 * x ^ 2 + 3 / 2); fun_prop
  have hcontN0 : Continuous quadN0 := by
    change Continuous (fun x ↦ -4 * quadP x + 4 * x ^ 2 - 2 * x - 3); fun_prop
  have hcontN1 : Continuous quadN1 := by
    change Continuous (fun x ↦ 4 * quadP x * x - 2 * quadP x - 1); fun_prop
  have hcontC0 : Continuous quadC0 := by
    change Continuous (fun x ↦ (quadP x) ^ 2 + quadP x + x ^ 2 / 2 + 3 / 8); fun_prop
  have hcontC1 : Continuous quadC1 := by
    change Continuous (fun x ↦ -2 * quadP x * x - 3 * x / 2); fun_prop
  have hcontH : ContinuousOn quadHNum (Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) := by
    change ContinuousOn
      (fun x ↦ (quadD x - quadN1 x) ^ 2 * quadC1 x - (quadN0 x) ^ 2 * quadC0 x) _
    exact (((hcontD.sub hcontN1).pow 2).mul hcontC1 |>.sub
      ((hcontN0.pow 2).mul hcontC0)).continuousOn
  have hcontUpk : ContinuousOn quadUpk (Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :=
    (hcontN0.continuousOn).div (hcontD.sub hcontN1).continuousOn
      fun x hx ↦ (quad_pos_on_Icc hx).2.2.2.1.ne'
  have hcontFpk : ContinuousOn quadFpk (Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :=
    ((hcontD.sub hcontN1).continuousOn.mul hcontN0.continuousOn).div
      (hcontD.continuousOn.mul (hcontN0.sub (hcontD.sub hcontN1)).continuousOn)
      fun x hx ↦ (quad_pos_on_Icc hx).2.2.2.2.2.1.ne'
  obtain ⟨sStar, hsStar, hHsStar⟩ := intermediate_value_Icc'
    (by norm_num : (-119 / 100 : ℝ) ≤ -1188 / 1000)
    hcontH ⟨quadHNum_right_neg.le, quadHNum_left_pos.le⟩
  have hAntiH : StrictAntiOn quadHNum (Set.Icc (-119 / 100 : ℝ) (-1188 / 1000)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) hcontH
      fun x hx ↦ (quadHNum_deriv_neg (interior_subset hx)).2
  have hFpk_le_all : ∀ s ∈ Set.Icc (-119 / 100 : ℝ) (-1188 / 1000), quadFpk sStar ≤ quadFpk s := by
    intro s hs
    rcases le_total s sStar with hss | hss
    · have hAntiF : AntitoneOn quadFpk (Set.Icc (-119 / 100 : ℝ) sStar) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
          (hcontFpk.mono (Set.Icc_subset_Icc_right hsStar.2)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · exact (quadFpk_hasDerivAt
            (Set.Icc_subset_Icc_right hsStar.2 (interior_subset hx))).1.differentiableWithinAt
        · have hxI := Set.Icc_subset_Icc_right hsStar.2 (interior_subset hx)
          obtain ⟨_, hmul⟩ := quadFpk_hasDerivAt hxI
          have hHx : 0 ≤ quadHNum x := by
            rcases eq_or_lt_of_le (interior_subset hx).2 with rfl | hlt
            · exact hHsStar.ge
            · exact hHsStar ▸ (hAntiH hxI hsStar hlt).le
          have hq_pos := (quad_pos_on_Icc hxI).1
          have hDen_pos := (quad_pos_on_Icc hxI).2.2.2.2.2.1
          have hlin_pos := (quad_pos_on_Icc hxI).2.2.2.2.2.2
          have hprod : (4 * quadP x + x + 2) * quadDen x ^ 2 * deriv quadFpk x ≤ 0 := by
            rw [hmul]; nlinarith
          exact nonpos_of_mul_nonpos_right hprod (mul_pos hq_pos (sq_pos_of_pos hDen_pos))
      exact hAntiF ⟨hs.1, hss⟩ ⟨hsStar.1, le_rfl⟩ hss
    · have hMonoF : MonotoneOn quadFpk (Set.Icc sStar (-1188 / 1000)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (hcontFpk.mono (Set.Icc_subset_Icc_left hsStar.1)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        · exact (quadFpk_hasDerivAt
            (Set.Icc_subset_Icc_left hsStar.1 (interior_subset hx))).1.differentiableWithinAt
        · have hxI := Set.Icc_subset_Icc_left hsStar.1 (interior_subset hx)
          obtain ⟨_, hmul⟩ := quadFpk_hasDerivAt hxI
          have hHx : quadHNum x ≤ 0 := by
            rcases eq_or_lt_of_le (interior_subset hx).1 with hEq | hlt
            · rw [← hEq, hHsStar]
            · exact hHsStar ▸ (hAntiH hsStar hxI hlt).le
          have hq_pos := (quad_pos_on_Icc hxI).1
          have hDen_pos := (quad_pos_on_Icc hxI).2.2.2.2.2.1
          have hlin_pos := (quad_pos_on_Icc hxI).2.2.2.2.2.2
          have hprod : 0 ≤ (4 * quadP x + x + 2) * quadDen x ^ 2 * deriv quadFpk x := by
            rw [hmul]; nlinarith
          exact nonneg_of_mul_nonneg_right hprod (mul_pos hq_pos (sq_pos_of_pos hDen_pos))
      exact hMonoF ⟨le_rfl, hsStar.2⟩ ⟨hss, hs.2⟩ hss
  have hLStar_lt : quadFpk sStar < 34899226 / 1000000 := by
    obtain ⟨_, hF0⟩ := quad_m118923_bounds
    exact (hFpk_le_all (-118923 / 100000) ⟨by norm_num, by norm_num⟩).trans_lt hF0
  obtain ⟨fStar, hfStar_mem, hvStar, haStar_mem⟩ := (quad_extremal_at hsStar).2 hHsStar
  refine ⟨fStar, quadFpk sStar, cosineCoeff 1 fStar / cosineCoeff 0 fStar,
    hfStar_mem, rfl, haStar_mem, hvStar, ?_⟩
  intro a g ha hg_poly hg_nn hg0 hg1 hg5 hg6
  have hc_cov : ∀ k ∈ Finset.Icc 2 6, k ∈ ([2, 3, 4] : List ℕ) ∨
      k ∈ ([5, 6] : List ℕ) ∨ cosineCoeff k g = 0 := fun k hk ↦ by
    have := Finset.mem_Icc.mp hk
    rcases (by omega : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6) with
      rfl | rfl | rfl | rfl | rfl <;> simp
  have hc_kept : ∀ k ∈ ([5, 6] : List ℕ), 0 ≤ cosineCoeff k g := fun k hk ↦ by
    rcases List.mem_cons.mp hk with rfl | hk'
    · exact hg5
    · rw [List.mem_singleton.mp hk']; exact hg6
  have hc_poly : ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      0 ≤ ∑ k ∈ Finset.range 7, cosineCoeff k g * (Polynomial.Chebyshev.T ℝ k).eval t := by
    intro t ht
    have hval : (∑ k ∈ Finset.range 7,
        cosineCoeff k g * (Polynomial.Chebyshev.T ℝ k).eval t) = g (Real.arccos t) := by
      rw [hg_poly.eq_sum_cosineCoeff (Real.arccos t)]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Polynomial.Chebyshev.eval_T_eq_cos_arccos k ht]
    rw [hval]; exact hg_nn (Real.arccos t)
  have hsum : g 0 - 1 = ∑ k ∈ Finset.Icc 1 6, cosineCoeff k g := by
    rw [← hg0]; exact hg_poly.eval_zero_sub_cosineCoeff_zero
  rcases le_or_gt a (170508 / 100000 : ℝ) with haL | haL
  · have hchain := ratio_ge_of_chebyshevDualChain (n := 6) (by norm_num)
      checkDualChain_n6_outerL (a := a) (c := fun k ↦ cosineCoeff k g)
      ⟨by simpa [ratPairVal_mk] using ha.1, by simpa [ratPairVal_mk] using haL⟩
      hg0 hg1 hc_cov hc_kept hc_poly
    rw [ratPairVal_mk, ← hsum] at hchain
    linarith [hLStar_lt, hchain]
  · rcases le_or_gt (170515 / 100000 : ℝ) a with haR | haR
    · have hchain := ratio_ge_of_chebyshevDualChain (n := 6) (by norm_num)
        checkDualChain_n6_outerR (a := a) (c := fun k ↦ cosineCoeff k g)
        ⟨by simpa [ratPairVal_mk] using haR, by simpa [ratPairVal_mk] using ha.2⟩
        hg0 hg1 hc_cov hc_kept hc_poly
      rw [ratPairVal_mk, ← hsum] at hchain
      linarith [hLStar_lt, hchain]
    · have hu_mem : Real.sqrt a ∈ Set.Icc (quadUpk (-119 / 100)) (quadUpk (-1188 / 1000)) :=
        ⟨quadUpk_endpoints.1.trans (Real.sqrt_le_sqrt (by linarith)),
          (Real.sqrt_le_sqrt (by linarith)).trans quadUpk_endpoints.2⟩
      obtain ⟨s, hs, hus⟩ := intermediate_value_Icc
        (by norm_num : (-119 / 100 : ℝ) ≤ -1188 / 1000) hcontUpk hu_mem
      have ha_eq : a = quadUpk s ^ 2 := by
        rw [hus, Real.sq_sqrt (by linarith [ha.1])]
      rw [ha_eq] at hg1 ⊢
      exact (hFpk_le_all s hs).trans ((quad_extremal_at hs).1 g hg_poly hg_nn hg0 hg1 hg5 hg6)

end Papers.arxiv_2411_01385

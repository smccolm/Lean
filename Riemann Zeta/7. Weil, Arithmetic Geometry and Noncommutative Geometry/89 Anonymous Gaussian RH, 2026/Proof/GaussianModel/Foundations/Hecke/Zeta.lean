import GaussianModel.Foundations.Hecke.Characters
import GaussianModel.Foundations.Hecke.Landau
import GaussianModel.Foundations.Hecke.Poles

set_option backward.isDefEq.respectTransparency false

namespace GaussianFoundations.HeckeCharacters₂
open NumberField Complex Filter Topology Statement Ideles

theorem idelic (rh : Statement.RiemannHypothesis) : IdelicRiemannHypothesis := fun K _ _ χ ϖ hϖ => by
  obtain ⟨ψ, same, unram⟩ := exists_hecke _ (pull_diag χ)
  obtain ⟨m, τ, E, h⟩ := ψ.exists_E
  refine ⟨E, m, τ, h.mild.1, h.le, h.riemannHypothesis_iff_ne_zero.1 (rh K ψ), fun s l => ?_⟩
  rw [h.eq l, mul_div_cancel_left₀ _ (Hecke.den_ne l.ne')]
  refine ((hasProd_subtype_iff_of_mulSupport_subset fun v n => ?_).2 (ψ.hasProd l)).congr_fun fun v => ?_
  · exact (unram v).2 (by_contra fun k => n (by simp [ψ.term_apply, ψ.eq_zero _ k]))
  · rw [Function.comp_apply, ψ.term_apply, ← same v _ ((unram v).1 v.2) (hϖ v)]
    rfl

theorem series_rat {s : ℂ} (h : 1 < s.re) : (1 : Hecke ℚ).series s = riemannZeta s := by
  have norm (n : ℕ) : (Ideal.span {(n : 𝓞 ℚ)}).absNorm = n := by
    rw [Ideal.absNorm_span_singleton, ← map_natCast (algebraMap ℤ _), Algebra.norm_algebraMap, RingOfIntegers.rank]; simp
  rw [zeta_eq_tsum_one_div_nat_cpow h, Hecke.series, ← (Function.LeftInverse.injective norm).tsum_eq fun 𝔞 _ => ?_]
  · refine tsum_congr fun n => ?_
    rw [Hecke.term_apply, norm]
    rcases eq_or_ne n 0 with rfl | z
    · simp [zero_cpow (ne_zero_of_one_lt_re h)]
    · rw [Hecke.one_χ (by simpa)]
  · let e := Rat.ringOfIntegersEquiv.symm
    refine ⟨(𝔞.comap e).absNorm, .trans ?_ (Ideal.map_comap_of_surjective e e.surjective 𝔞)⟩
    conv_rhs => rw [← Int.ideal_span_absNorm_eq_self (𝔞.comap e), Ideal.map_span, Set.image_singleton, map_natCast]

theorem zeta (rh : (1 : Hecke ℚ).RiemannHypothesisForCharacter) : _root_.RiemannHypothesis := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke ℚ).exists_E
  have right (s : ℂ) (n : s ≠ 1) (z : riemannZeta s = 0) : s.re ≤ 1 / 2 := not_lt.1 fun l => h.riemannHypothesis_iff_ne_zero.1 rh s l <| by
    have d : DifferentiableOn ℂ (fun s => (s - τ * I - 1) ^ m * riemannZeta s) {1}ᶜ :=
      .mul (by fun_prop) fun _ n => (differentiableAt_riemannZeta n).differentiableWithinAt
    refine ((h.mild.1.differentiableOn.analyticOnNhd isOpen_ne).eqOn_of_preconnected_of_eventuallyEq (d.analyticOnNhd isOpen_ne)
      (isConnected_compl_singleton_of_one_lt_rank (by simp) _).2 (z₀ := 2) (by simp) ?_ n).trans (by simp [z])
    filter_upwards [continuous_re.continuousAt.eventually (lt_mem_nhds (show 1 < re 2 by simp))] with s l
    rw [h.eq l, series_rat l]
  refine fun s z trivial n => (right s n z).antisymm ?_
  have s0 : s ≠ 0 := by rintro rfl; simp [riemannZeta_zero] at z
  rw [riemannZeta_def_of_ne_zero s0, div_eq_zero_iff, Gammaℝ_eq_zero_iff] at z
  obtain z | ⟨_ | k, rfl⟩ := z
  · have := right (1 - s) (by simpa) (by rw [riemannZeta_def_of_ne_zero (sub_ne_zero.2 n.symm), completedRiemannZeta_one_sub, z, zero_div])
    rw [sub_re, one_re] at this
    linarith
  · simp at s0
  · exact (trivial ⟨k, by simp⟩).elim

open MeasureTheory Set in
theorem residue_rat (σ : ℝ) (mem : σ ∈ Ioo (1 / 2) 1) : (1 : Hecke ℚ).residue σ = 0 := by
  obtain ⟨m, τ, E, h⟩ := (1 : Hecke ℚ).exists_E
  let x (n : ℕ) := Real.log (n + 1)
  have mono : StrictMono x := fun a b l => by dsimp only [x]; gcongr
  let U := ⋃ n, Ioc (x (2 * n)) (x (2 * n + 1))
  have sub : U ⊆ Ioi (x 0) := iUnion_subset fun n _ k => (mono.monotone (Nat.zero_le _)).trans_lt k.1
  have c : Converges (volume.restrict U) id 1 0 := fun s l => by
    simpa [IntegrableOn] using (integrableOn_exp_mul_complex_Ioi (a := -s) (by simpa) _).mono_set sub
  have eq (s : ℂ) (l : 1 < s.re) : s * laplace (volume.restrict U) id 1 s = (1 - 2 * exp (-s * Real.log 2)) * riemannZeta s := by
    let f (n) := exp (-s * x n)
    have Z : HasSum f (riemannZeta s) := by
      have := (hasSum_nat_add_iff' 1).2 (LSeriesHasSum_one l)
      simpa [f, x, exp_neg, cpow_def_of_ne_zero (Nat.cast_add_one_ne_zero _), ofReal_log (Nat.cast_add_one_pos _).le, mul_comm] using this
    have O : HasSum (fun n => f (2 * n + 1)) _ := (Z.mul_left (exp (-s * Real.log 2))).congr_fun fun n => by
      simp only [f, x]; rw [← exp_add, ← mul_add, ← ofReal_add, ← Real.log_mul two_ne_zero (by positivity)]; push_cast; ring_nf
    obtain ⟨a, A : HasSum (fun n => f (2 * n)) a⟩ := Z.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))
    have S := (hasSum_integral_iUnion (fun _ => measurableSet_Ioc)
      (mono.monotone.pairwise_disjoint_on_Ioc_succ.comp_of_injective (mul_right_injective₀ two_ne_zero)) (c s (by linarith))).mul_left s
    refine (S.unique ((A.sub O).congr_fun fun n => ?_)).trans (by linear_combination (A.even_add_odd O).unique Z)
    have := ne_zero_of_one_lt_re l
    simp only [id, Pi.one_apply, mul_one, Order.succ_eq_add_one]
    rw [← intervalIntegral.integral_of_le (mono (lt_add_one _)).le, integral_exp_mul_complex (neg_ne_zero.2 this)]
    simp only [f]; field_simp; ring
  have p : 0 < σ := one_half_pos.trans mem.1
  have := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq (z₀ := 2) (g := fun s => (1 - 2 * exp (-s * Real.log 2)) * E s)
    (f := fun s => (s - τ * I - 1) ^ m * s * laplace (volume.restrict U) id 1 s) (fun s l => .mul (by fun_prop) (c.analyticAt measurable_id s l))
    (fun s _ => .mul (by fun_prop) (h.mild.1.analyticAt s)) (convex_halfSpace_re_gt 0).isPreconnected (two_pos (α := ℝ))
    ((eventually_re (β := 1) (by simp)).mono fun s l => by dsimp only; rw [mul_assoc, eq s l, h.eq l, series_rat l]; ring) (x := σ) p
  refine (h.res_eq_zero (s := σ) mem.1 mem.2).2 (right_ne_zero_of_mul (this.symm.trans_ne
    (mul_ne_zero (mul_ne_zero (Hecke.den_ne mem.2.ne) (ofReal_ne_zero.2 p.ne')) ((laplace_ofReal 1 σ).trans_ne ?_))))
  have : NeZero (volume U) := ⟨fun z => by simpa [mono.le_iff_le, sub_nonpos] using measure_iUnion_null_iff.1 z 0⟩
  simpa using (integral_exp_pos ((integrableOn_exp_mul_Ioi (neg_neg_of_pos p) _).mono_set sub)).ne'

end GaussianFoundations.HeckeCharacters₂

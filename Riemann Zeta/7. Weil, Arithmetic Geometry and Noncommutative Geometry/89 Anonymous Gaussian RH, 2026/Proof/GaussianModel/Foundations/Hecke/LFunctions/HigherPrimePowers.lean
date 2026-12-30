-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Hecke.LFunctions.Continuation

noncomputable section
namespace GaussianFoundations.HeckeCharacters₂
open Complex Filter Topology Set Asymptotics

variable {F G : ℂ → ℂ} {s : ℂ}

theorem germ (f : MeromorphicOn F {s | 1 / 2 < s.re}) (g : MeromorphicOn G {s | 1 / 2 < s.re}) (e : ∀ s : ℂ, 2 < s.re → F s = G s)
    (l : 1 / 2 < s.re) : F =ᶠ[𝓝[≠] s] G := by
  by_contra n
  refine (f.sub g).meromorphicOrderAt_ne_top_of_isPreconnected (y := 3) (convex_halfSpace_re_gt _).isPreconnected l (by norm_num) ?_ ?_
  · simpa only [ne_eq, meromorphicOrderAt_eq_top_iff, Pi.sub_apply, sub_eq_zero, EventuallyEq] using n
  · exact meromorphicOrderAt_eq_top_iff.2 (eventually_of_mem (nhdsWithin_le_nhds ((isOpen_re 2).mem_nhds (by norm_num)))
      fun s l => sub_eq_zero.2 (e s l))

/-- `if n.Prime then Real.log n * a n else 0`, as used in `Statement.Hecke.summable_primed`, `Statement.Hecke.rest_le`. -/
def primed (a : ℕ → ℂ) (n : ℕ) : ℂ := if n.Prime then Real.log n * a n else 0

end GaussianFoundations.HeckeCharacters₂

namespace GaussianFoundations.Statement.Hecke
open NumberField Complex Filter Topology HeckeCharacters₂

variable {K : Type} [Field K] [NumberField K] {ψ φ : Hecke K} {m : ℕ} {τ : ℝ} {E : ℂ → ℂ}

theorem rest_le (ψ : Hecke K) {ε : ℝ} (h : 0 < ε) (x : ℕ) :
    ∑ n ∈ Finset.Icc 1 x, ‖(ψ.mangoldt - primed ψ.coeff) n‖ ≤ 2 / ε * Module.finrank ℚ K * (x : ℝ) ^ (1 / 2 + ε) := by
  obtain rfl | pos := x.eq_zero_or_pos
  · simp only [Finset.Icc_eq_empty_of_lt Nat.one_pos, Finset.sum_empty]; positivity
  calc _ ≤ (Chebyshev.psi x - Chebyshev.theta x) * Module.finrank ℚ K := by
        rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, Finset.sum_mul, Finset.sum_filter]
        refine Finset.sum_le_sum fun n _ => ?_
        rw [Pi.sub_apply, primed]; split_ifs with p
        · rw [ψ.mangoldt_prime p]; simp
        · rw [sub_zero]; exact ψ.norm_mangoldt n
    _ ≤ 2 * √x * (x ^ ε / ε) * Module.finrank ℚ K := by
        gcongr; refine (le_abs_self _).trans ((Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (mod_cast pos)).trans ?_)
        gcongr; exact Real.log_natCast_le_rpow_div x h
    _ = _ := by rw [Real.rpow_add (by positivity), Real.sqrt_eq_rpow]; ring

theorem summable_rest (ψ : Hecke K) (s : ℂ) (l : 1 / 2 < s.re) : LSeriesSummable (ψ.mangoldt - primed ψ.coeff) s :=
  LSeriesSummable_of_sum_norm_bigO (r := 1 / 2 + (s.re - 1 / 2) / 2) (Asymptotics.isBigO_of_le' _ fun x => by
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact ψ.rest_le (by linarith) x) (by linarith) (by linarith)

theorem summable_primed (ψ : Hecke K) (s : ℂ) (l : 1 < s.re) : LSeriesSummable (primed ψ.coeff) s := by
  simpa using (ψ.summable_mangoldt l).sub (ψ.summable_rest s (by linarith))

theorem IsPoleClearedLFunction.riemannHypothesis_iff_ne_zero (h : ψ.IsPoleClearedLFunction m τ E) : ψ.RiemannHypothesisForCharacter ↔ ∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0 := by
  refine ⟨fun ⟨L, k, z⟩ s l => ?_, fun z => ⟨_, h.isL, fun s l n => div_ne_zero (z s l) (h.den_ne n)⟩⟩
  by_cases n : ψ.IsPower (s - 1)
  · exact (h.of_power n).2
  have := germ (k.meromorphic.mono_set (Set.subset_univ _)) (h.isL.meromorphic.mono_set (Set.subset_univ _))
    (fun s l => (k.hasSum s (one_lt_two.trans l)).unique (h.isL.hasSum s (one_lt_two.trans l))) l
  rw [(k.analytic s n).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE (h.isL.analytic s n).continuousAt] at this
  exact left_ne_zero_of_mul (this.eq_of_nhds ▸ z s l n)

theorem eventually_coprime (ψ : Hecke K) : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ 𝔞 : Ideal (𝓞 K), 𝔞.absNorm = p → IsCoprime 𝔞 ψ.𝔪 := by
  filter_upwards [eventually_gt_atTop ψ.𝔪.absNorm]
  rintro _ l p 𝔞 rfl
  have ⟨_, _, e⟩ := (Nat.coprime_of_lt_prime ψ.absNorm_pos.ne' l p).cast (R := 𝓞 K)
  exact Ideal.isCoprime_iff_exists.2 ⟨_, 𝔞.mul_mem_left _ 𝔞.absNorm_mem, _, ψ.𝔪.mul_mem_left _ ψ.𝔪.absNorm_mem, e⟩

end GaussianFoundations.Statement.Hecke

import GaussianModel.Foundations.Orbits.ClosedOrbits
import GaussianModel.Foundations.Orbits.Congruence
import GaussianModel.Foundations.Orbits.ExactReturn

namespace GaussianFoundations.Orbits.Lipschitz
open Places Filter Topology MeasureTheory
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} [IsMulCommutative Z] {π : Primes Z} {d : PrimeDivisors L π.P} {c : Curve L Z}
  [MovingDivisors c] [Fibres c] (l : Lipschitz d c.A) (lie : Z.Lie)
include l lie

theorem tendsto_periodic (M : ℝ) :
    Tendsto (fun p => above d p {v | ¬∃ τ, M < Z.pos τ ∧ c.stab v = .zpowers τ ∧ π.cls p ∈ c.stab v}) cofinite (𝓝 0) := by
  refine Orbits.tendsto_periodic lie (fun p e => by simpa [e] using π.pos_pos p) (fun u ne => ?_) (fun r r₀ _ pos => ?_) M
  · have p := dist_pos.2 (c.injective.ne ne)
    refine ⟨_, c.continuous.tendsto u (Metric.closedBall_mem_nhds _ (half_pos p)),
      tendsto_nhds_bot_mono' (l.tendsto_dist (c.alg_code u) (c.alg_code 1) (half_lt_self p)) fun _ => measure_mono ?_⟩
    intro v ⟨z, m, s⟩
    rw [Set.mem_ofPred_eq, ← c.mem_stab.1 s _ (c.alg_code 1), c.tr_code, one_mul, dist_comm]
    exact ((val v).dist_le ..).trans m
  · obtain ⟨K, δ, e, _, δ₀, near, _⟩ := c.exists_near_recurrence r₀
    obtain ⟨ε, _, pos, le⟩ := ENNReal.lt_iff_exists_real_btwn.1 pos
    filter_upwards [l.mean_le e (mul_pos δ₀ (ENNReal.ofReal_pos.1 pos))] with p k j
    refine le_trans (measure_mono fun v n => ?_) ((markov (integrable_dist ..) (fun _ => dist_nonneg) δ₀ (k (j + 1) (by simp))).trans le.le)
    exact le_of_not_ge (α := ℝ) fun h => n (by simpa [dist_comm] using near v 1 (π.cls p ^ (j + 1)) (by rwa [c.tr_one, dist_comm]))

theorem exists_periodic (M : ℝ) : ∀ᶠ p in cofinite, ∃ v : c.Periodic, M < Z.pos v.period ∧ π.cls p ∈ Subgroup.zpowers v.period := by
  filter_upwards [(l.tendsto_periodic lie (max M 0)).eventually_ne zero_ne_one] with p n
  by_contra no
  refine n (.trans (congrArg _ (Set.eq_univ_of_forall ?_)) measure_univ)
  exact fun v ⟨τ, a, b, m⟩ => no ⟨⟨v, τ, (max_lt_iff.1 a).2, b⟩, (max_lt_iff.1 a).1, b ▸ m⟩

end GaussianFoundations.Orbits.Lipschitz

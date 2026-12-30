-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Defs.Code

noncomputable section
namespace GaussianFoundations.Primes
open Filter Topology Set
variable {Z : Flow} (π : Primes Z)

/-- `Z.pos (π.cls p) / Z.exp (π.cls p)`, as used in `Primes.weight_pos`, `Primes.exists_window`. -/
def weight (p : π.P) : ℝ := Z.pos (π.cls p) / Z.exp (π.cls p)

theorem weight_pos (p) : 0 < π.weight p := div_pos (π.pos_pos p) (Z.exp_pos _)

theorem finite_pos_le (a : ℝ) : {p | Z.pos (π.cls p) ≤ a}.Finite := by simpa using π.tendsto_pos.eventually_gt_atTop a

theorem eventually_large {Q : π.P → Prop} (h : ∀ᶠ p in cofinite, Q p) (r : ℝ) :
    ∀ᶠ z in comap Z.pos atTop, ∀ p, dist (π.cls p) z ≤ r → Q p := by
  have := (eventually_cofinite.1 h).eventually_all.2 fun p _ => eventually_gt_atTop (Z.pos (π.cls p) + r)
  filter_upwards [tendsto_comap.eventually this] with z hz p hp
  by_contra n
  linarith [hz p n, (abs_le.1 ((Z.abs_pos_sub_le _ _).trans hp)).1]

theorem exists_window {r : ℝ} (hr : 0 < r) : ∃ c > 0, ∀ᶠ z in comap Z.pos atTop,
    ∃ s : Finset π.P, (∀ p ∈ s, dist (π.cls p) z ≤ r) ∧ c ≤ ∑ p ∈ s, π.weight p := by
  let f (z : Z) := max 0 (r - dist z 1)
  have fc : Continuous f := by fun_prop
  have f0 z (h : r < dist z 1) : f z = 0 := max_eq_left (by linarith)
  have fs : HasCompactSupport f := .intro (isCompact_closedBall 1 r) fun z h => f0 z (by simpa using h)
  have fp : 0 < ∫ z, f z := fc.integral_pos_of_hasCompactSupport_nonneg_nonzero fs (fun _ => le_max_left ..) (x := 1) (by simpa [f])
  refine ⟨(∫ z, f z) / 2 / r, by positivity, ?_⟩
  filter_upwards [(π.equidistributed f fc fs).eventually_const_le (half_lt_self fp)] with z hz
  have fin : {p | dist (π.cls p) z ≤ r}.Finite := (π.finite_pos_le (Z.pos z + r)).subset fun p hp => by
    have := (abs_le.1 ((Z.abs_pos_sub_le _ _).trans hp)).2
    change Z.pos _ ≤ _; linarith
  refine ⟨fin.toFinset, by simp, ?_⟩
  rw [tsum_eq_sum (s := fin.toFinset) fun p hp => by rw [f0 _ (by rw [← dist_mul_right _ _ z]; simpa using hp), mul_zero]] at hz
  rw [div_le_iff₀ hr, Finset.sum_mul]
  exact hz.trans (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (by simp [f, hr.le]) (π.weight_pos p).le)

end GaussianFoundations.Primes

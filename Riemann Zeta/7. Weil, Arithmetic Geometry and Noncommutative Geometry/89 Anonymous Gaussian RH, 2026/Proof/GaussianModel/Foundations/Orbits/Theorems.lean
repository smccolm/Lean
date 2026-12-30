-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Orbits.Bezout
import GaussianModel.Foundations.Orbits.Primes
import GaussianModel.Foundations.Orbits.Converse

namespace GaussianFoundations.Curve
open Filter Topology Orbits
variable {Z : Flow} [IsMulCommutative Z] {L : Lin} [World L] [Sheaves L] [Places L] {c : Curve L Z} [MovingDivisors c] [Fibres c]
  {ψ : Z → ℝ} {π : Primes Z} {d : PrimeDivisors L π.P}

theorem exists_orbit (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) :
    ∀ᶠ p in cofinite, ∃ γ : c.Orbit, 1 < Z.pos γ.period ∧ ∃ k : ℕ, π.cls p = γ.period ^ k :=
  (l.exists_periodic lie 1).mono fun p ⟨v, a, m⟩ => ⟨⟦v⟧, by rw [v.period_mk]; exact ⟨a, exists_pow (π.pos_pos p) v.pos m⟩⟩

variable [RegularDivisors L] [Graphs c] [GraphBoxes c]

theorem IsBump.orbits_le (b : c.IsBump ψ) (lip : c.Lipschitz) : ∃ C, ∀ᶠ z in comap Z.pos atTop,
    ∃ t ≤ (∫ σ, ψ σ) ^ 2 * Z.exp z + C * √(Z.exp z), HasSum (fun γ : c.Orbit => Z.pos γ.period * corr ψ (γ.period * z⁻¹)) t :=
  (b.crossings lip).sum_le.imp fun _ h => h.mono fun z h =>
    have n (γ : c.Orbit) : 0 ≤ Z.pos γ.period * corr ψ (γ.period * z⁻¹) := mul_nonneg γ.out.pos.le (corr_nonneg_of_nonneg b.nonneg _)
    ⟨_, Real.tsum_le_of_sum_le n h, (summable_of_sum_le n h).hasSum⟩

theorem IsBump.weil (b : c.IsBump ψ) (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent) : π.Weil ψ :=
  (b.crossings lip).primes_le i (exists_orbit l lie)

variable [GraphHeights c]

omit [IsMulCommutative Z] [Fibres c] in
variable (c) in
omit [RegularDivisors L] in
theorem exists_isBump {V : Set Z} (v : V ∈ 𝓝 1) : ∃ ψ, c.IsBump ψ ∧ tsupport ψ ⊆ V :=
  (c.exists_bump v).imp fun _ ⟨p, k, s, pos, e, t⟩ => ⟨⟨p, k, pos, e, _, t⟩, s⟩

variable (lip : c.Lipschitz) (l : Orbits.Lipschitz d c.A) (lie : Z.Lie) (i : π.Independent)
include lip l lie i

theorem weilInequality : π.WeilInequality := fun _ v =>
  (c.exists_isBump v).imp fun _ ⟨b, s⟩ => ⟨b.continuous, b.compact, b.nonneg, s, b.pos, b.balanced, b.weil lip l lie i⟩

theorem good_primes (rh : π.Riemann) : Sparse (Z.pos <| π.cls ·) {p | ¬∃ γ : c.Orbit, Good Orbit.period p γ} ∧
    Sparse (Z.pos <| Orbit.period ·) {γ : c.Orbit | 1 < Z.pos γ.period ∧ ¬∃ p : π.P, Good Orbit.period p γ} :=
  let ⟨_, b, _⟩ := c.exists_isBump univ_mem
  (b.crossings lip).good (by rw [integral_exp_mul_corr b.continuous b.compact, b.balanced, sq]) rh i (exists_orbit l lie)

end GaussianFoundations.Curve

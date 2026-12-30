import GaussianModel.Foundations.Statement.CriticalLine
import GaussianModel.Foundations.Hecke.Main

noncomputable section
namespace GaussianFoundations.Statement
open NumberField Complex ComplexConjugate
variable {K : Type} [Field K] [NumberField K]

namespace Hecke

theorem completed_eq (ψ : Hecke K) (s : ℂ) : ψ.completed s = ψ.factor s * ψ.series s := by
  have : ψ.level ≠ 0 := mul_ne_zero (by simp [discr_ne_zero]) ψ.absNorm_pos.ne'
  refine congr($(?_) * $(Finset.prod_congr rfl fun v _ => ?_) * _)
  · rw [← level, cpow_def_of_ne_zero (by simpa), natCast_log]; ring_nf
  · by_cases r : v.IsReal
    · simp [gammaAt, shift, order, InfinitePlace.mult, r, add_sub_assoc]
    · simp [gammaAt, shift, order, InfinitePlace.mult, r, Finset.prod_range_succ, ← add_assoc, Gammaℝ_mul_Gammaℝ_add_one]

theorem IsXi.re_eq {ψ : Hecke K} {m τ ξ} (h : ψ.IsXi m τ ξ) (rh : ψ.RiemannHypothesisForCharacter) {s} (z : ξ s = 0) : s.re = 1 / 2 := by
  obtain ⟨E, e, k⟩ := h.exists_E
  have le {s} (z : ξ s = 0) : s.re ≤ 1 / 2 := not_lt.1 fun l =>
    mul_ne_zero (pow_ne_zero m (ne_zero_of_re_pos (s := s - τ * I) (by simp; linarith))) (e.riemannHypothesis_iff_ne_zero.1 rh s l) (by rw [k, z, zero_div])
  obtain ⟨ε, symm⟩ := h.symm
  have := le (s := 1 - conj s) (by rw [symm]; simp [z])
  rw [sub_re, one_re, conj_re] at this
  linarith [le z]

end Hecke

theorem RiemannHypothesis.criticalLine (rh : RiemannHypothesis) : CriticalLine K where
  primitive ψ := by
    obtain ⟨_, ⟨φ, c, rfl⟩, m⟩ := wellFounded_gt.has_min (Hecke.𝔪 '' {φ | ψ.ComesFrom φ}) ⟨_, ψ, ⟨le_rfl, fun _ _ => rfl⟩, rfl⟩
    exact ⟨φ, c, fun θ d => (d.1.eq_of_not_lt (m _ ⟨θ, ⟨c.1.trans d.1, fun 𝔞 h =>
      (d.2 𝔞 (h.of_isCoprime_of_dvd_right (Ideal.dvd_iff_le.2 c.1))).trans (c.2 𝔞 h)⟩, rfl⟩)).symm⟩
  completed ψ p := by
    obtain ⟨m, τ, ξ, h⟩ := ψ.exists_xi fun 𝔫 l H => by
      obtain ⟨φ, rfl, -, -, e⟩ := ψ.exists_extension l H
      exact (p φ ⟨l, e⟩).le
    obtain ⟨ε, symm⟩ := h.symm
    refine ⟨ξ, ε, h.entire, ?_, symm, fun _ => h.re_eq (rh K ψ)⟩
    obtain rfl | rfl := Nat.le_one_iff_eq_zero_or_eq_one.1 h.le
    exacts [.inl fun s l => by simp [h.eq l, ψ.completed_eq], .inr ⟨_, (h.power one_ne_zero).1, fun s l => by simp [h.eq l, ψ.completed_eq]⟩]
  strip ψ := by
    obtain ⟨φ, p, le, -, -, same⟩ := ψ.exists_primitive
    obtain ⟨m, τ, ξ, h⟩ := φ.exists_xi p
    obtain ⟨E, e, k⟩ := h.exists_E
    have e' := e.induces ⟨le, same⟩
    refine ⟨_, e'.isL, fun s l n z => h.re_eq (rh K φ) ?_⟩
    have z : E s = 0 := (mul_eq_zero.1 ((div_eq_zero_iff.1 z).resolve_right (e'.den_ne n))).resolve_left <|
      Finset.prod_ne_zero_iff.2 fun v _ z => (φ.norm_term_lt l v).ne (by simp [← sub_eq_zero.1 z])
    simpa [z, φ.factor_ne_zero l] using (k s).symm

end GaussianFoundations.Statement

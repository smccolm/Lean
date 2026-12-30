-- Modified for node 89 on 2026-12-30. See CHANGES.md for the source and local edits.
import GaussianModel.Foundations.Theta.FaithfulCodes

noncomputable section
namespace GaussianFoundations.Theta
open NumberField mixedEmbedding Rat.HeightOneSpectrum
open Ideles hiding Class
open scoped Classical

theorem pnorm_rat (v : Place ℚ) : pnorm v = primesEquiv v := by
  rw [pnorm, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact (Nat.card_congr ((Ideal.quotientEquiv _ _ (Rat.IsIntegralClosure.intEquiv _) (span_natGenerator v)).trans
    (Int.quotientSpanNatEquivZMod _)).toEquiv).trans (Nat.card_zmod _)

/-- Construction for rational used in `Theta.pos_ratPrimes`, `Theta.pnorm_ratPrimes`. -/
def ratPrimes : Nat.Primes ≃ DegOne ℚ :=
  primesEquiv.symm.trans (Equiv.subtypeUnivEquiv fun v => pnorm_rat v ▸ (primesEquiv v).2).symm

@[simp] theorem pnorm_ratPrimes (p) : pnorm (ratPrimes p).1 = p := by rw [pnorm_rat]; simp [ratPrimes]

variable {Z : Flow} (q : Onto ℚ Z)

theorem pos_ratPrimes [PrimeFacts ℚ] (p : Nat.Primes) : Z.pos ((primes q ratPrimes).cls p) = Real.log p := by simp

include q in
theorem finite_ker (lie : Z.Lie) : Finite Z.ker := by
  obtain ⟨N, n, level⟩ := q.exists_level lie
  suffices DiscreteTopology Z.ker from finite_of_compact_of_discrete
  have d : Continuous fun c => dist (toFlow ℚ 1) (toFlow ℚ c) := by fun_prop
  have o := q.map.toMonoidHom.isOpenMap_of_sigmaCompact q.surjective q.map.continuous _
    (isOpen_lt ((d.const_mul 3).const_mul (N : ℝ)) (continuous_const (y := 1)))
  refine discreteTopology_of_isOpen_singleton_one ⟨_, o, Set.eq_singleton_iff_unique_mem.2 ⟨⟨1, by simp, map_one _⟩, ?_⟩⟩
  rintro ⟨_, zero⟩ ⟨c, l, rfl⟩
  rw [Set.mem_ofPred] at l
  replace zero : pos c = 0 := (q.pos_map c).symm.trans zero
  obtain ⟨y, u, m, e, near, -⟩ := exists_archIdele n l.le
  suffices y = 1 from Subtype.ext (level c ⟨u, m, by simp [e, this]⟩)
  have one : inorm (archIdele y * u) = 1 := by rw [inorm_eq_exp, ← mul_one (QuotientGroup.mk _), ← e, zero]; simp
  have real (w : InfinitePlace ℚ) : w.IsReal := IsTotallyReal.isReal w
  refine Units.ext (Prod.ext (funext fun w => ?_) (funext fun w => (InfinitePlace.not_isReal_iff_isComplex.2 w.2 (real w)).elim))
  rw [map_mul, inorm_of_level m, inorm_eq, mixedEmbedding.norm_apply, Fintype.prod_subsingleton _ w.1, normAtPlace_apply_of_isReal w.2] at one
  have h : |y.1.1 w - 1| ≤ _ := ((norm_le_pi_norm _ w).trans (norm_fst_le _)).trans near
  grw [← Nat.one_le_cast.2 n.pos] at l
  exact ((abs_eq zero_le_one).1 (by simpa using one)).resolve_right fun e : y.1.1 w = -1 => by linarith [(abs_le.1 h).1]

end GaussianFoundations.Theta

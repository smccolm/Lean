import OAI.NumberTheory.Langlands.HeckeLFunctions.ZerosAndOpenStrip
import OAI.NumberTheory.Langlands.HeckeChar.Specialize

/-!
# Node 91 · Spectral multiplicity for the Riemann zeta function

Both endpoint statements concern Mathlib's `riemannZeta`. The order is taken on a
punctured neighborhood so the divisor statement also applies at the pole.
-/

open OAI.NumberTheory.Langlands
open FundamentalCurve HeckeLFunctions HeckeChar
open scoped ED.Standard Classical Topology

namespace Riemann91

/-- Identify the meromorphic order even at the excluded point of `zeta_L_eq`. -/
theorem order_eq (hc : (zeta ℚ).HasContinuation) (s : ℂ) :
    meromorphicOrderAt riemannZeta s = ((zeta ℚ).L.ord s : WithTop ℤ) := by
  rw [← MerUnits.meromorphicOrderAt_eq]
  apply meromorphicOrderAt_congr
  have eq := (zeta_L_eq hc).symm
  by_cases hs : s = 1
  · subst s
    filter_upwards [self_mem_nhdsWithin] with z hz using eq hz
  · exact (eq.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds hs)).filter_mono
      nhdsWithin_le_nhds

attribute [local instance] HaveHarmonic.proved HaveTower.proved

/-- One valid tower realizes all the ordinates at once. For the trivial rational
character its finite eigenspaces give the multiplicities on the line. The same
spaces give the signed divisor on the whole plane, including trivial corrections. -/
theorem spectral :
    ∃ (B : Base) (b : B.Valid),
      letI := b
      ∃ (T : Tower B) (v : T.Valid),
        letI := v
        let H := T.harmonic.toHilbRep
        let ι := ClosureHom.of (algebraMap ℚ ℚ)
        let E := (1 : HeckeChar ℚ).eigenspace H ι
        (∀ t : ℝ, FiniteDimensional ℂ (E t) ∧
          meromorphicOrderAt riemannZeta (1 / 2 + Complex.I * t) =
            ((Module.finrank ℂ (E t) : ℤ) : WithTop ℤ)) ∧
        (∀ s : ℂ, meromorphicOrderAt riemannZeta s =
          ((EulerData.signedSpectrum (fun t => Module.finrank ℂ (E t))
            (fun t => if t = 0 then 1 else 0) s + zeta.trivialOrder ℚ s : ℤ) : WithTop ℤ)) := by
  obtain ⟨B, b⟩ := HaveBase.valid
  obtain ⟨T, v⟩ := HaveTower.valid B
  have h := (T.spectralPackage.field (ClosureHom.of (algebraMap ℚ ℚ))).hecke
    (1 : HeckeChar ℚ) (isUnitary_of_isOfFinOrder _ .one)
  refine ⟨B, b, T, v, ?_, ?_⟩
  · intro t
    refine ⟨h.finite t, (order_eq h.continuation _).trans ?_⟩
    exact congrArg (fun n : ℤ => (n : WithTop ℤ)) (h.central t)
  · intro s
    exact (order_eq h.continuation s).trans
      (congrArg (fun n : ℤ => (n : WithTop ℤ)) (h.zeta_divisor s))

/-- The classical Riemann hypothesis through the spectral proof. -/
theorem riemann : RiemannHypothesis := riemannHypothesis_spectral

end Riemann91

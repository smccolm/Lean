import Dubon2026.HeckePrimeLinear

/-! The good-prime coefficient identity on the original normalized primitive form.
This is the Fourier hypothesis in the Gamma0 Ramanujan–Petersson theorem. -/

namespace Dubon2026

/-- A primitive form supplies the good-prime recurrence on every Fourier index
with its actual prime coefficient as eigenvalue. -/
theorem primitiveCuspForm_goodPrime_fourierIdentity {N : ℕ} [NeZero N] {k : ℤ}
    (f : PrimitiveCuspForm N k) (p : ℕ) (hp : p.Prime) (hN : ¬p ∣ N) (n : ℕ) :
    cuspCoefficients f.toCuspForm (p * n) +
        (if p ∣ n then (p : ℂ) ^ (k - 1) * cuspCoefficients f.toCuspForm (n / p) else 0) =
      cuspCoefficients f.toCuspForm p * cuspCoefficients f.toCuspForm n := by
  have cop : p.Coprime N := hp.coprime_iff_not_dvd.mpr hN
  have h := cusp_hecke_eigenfunction_coefficients f.toCuspForm p
    (cuspCoefficients f.toCuspForm p)
    (cuspHeckeEigenform_normalized_action f.toCuspForm f.normalized f.isEigen hp.pos cop) n
  rw [classicalHeckeCoefficient_prime N k hp] at h
  have divisors : (p.Coprime N ∧ p ∣ n) ↔ p ∣ n := ⟨And.right, fun hn => ⟨cop, hn⟩⟩
  simpa only [divisors] using h

#print axioms primitiveCuspForm_goodPrime_fourierIdentity

end Dubon2026

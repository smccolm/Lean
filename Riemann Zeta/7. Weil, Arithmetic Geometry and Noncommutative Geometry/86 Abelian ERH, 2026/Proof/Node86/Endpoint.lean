import Main  -- leanprover-community/riemann-hypothesis: `LFunction_eq_zero_re`
import GroundTheory.GlobalFields.TateThesis.DedekindZetaContinuation  -- same repository
-- same repository: `UpperTheory.V.CF.kwHom`, the Kronecker–Weber theorem
import Development.AutomorphicArithmetic.AutomorphicVarieties.GaloisLibrary.ClassFieldRamification.KwHom
import AbelianERH
import Node86.DirichletSpecification

/-!
# ERH for abelian fields, with GRH and Kronecker–Weber supplied by riemann-hypothesis

The node 86 default build imports this file and audits its declarations.

* `abelianERH` closes both hypotheses of `abelianERH_of_GRH` in one line: `DirichletLZerosOnLine`
  with riemann-hypothesis's `LFunction_eq_zero_re` (its GRH claim), and `KroneckerWeberStatement`
  with its `UpperTheory.V.CF.kwHom` (Kronecker–Weber, a known theorem, no RH involved).
* `kroneckerWeber` alone is tier U₀.
* `cyclotomicERH` closes the hypothesis `DirichletLZerosOnLine` of `cyclotomicERH_of_GRH` with
  `LFunction_eq_zero_re`, in one line.
* `isDedekindZeta_continuedDedekindZeta` shows that `ERH.ExtendedRiemannHypothesis K` is not
  vacuous: the Tate-thesis continuation `GroundTheory.Global.continuedDedekindZeta K` of that
  repository is an `ERH.IsDedekindZeta K`. It uses no RH or GRH claim.
* `cyclotomic_continuedDedekindZeta_zero` combines the two for that continuation.

Nothing is copied from riemann-hypothesis (it has no licence); only its theorems are used.
-/

namespace AbelianERH.Unconditional

open AbelianERH

/-- The Tate-thesis continuation of `ζ_K` is a Dedekind zeta function in the sense of
formal-conjectures, for every number field `K`. -/
theorem isDedekindZeta_continuedDedekindZeta (K : Type*) [Field K] [NumberField K] :
    ERH.IsDedekindZeta K (GroundTheory.Global.continuedDedekindZeta K) :=
  ⟨GroundTheory.Global.differentiableOn_continuedDedekindZeta K,
    fun _ hs => GroundTheory.Global.continuedDedekindZeta_eq K hs⟩

/-- The Kronecker–Weber theorem, from riemann-hypothesis's class field theory. -/
theorem kroneckerWeber : KroneckerWeberStatement := UpperTheory.V.CF.kwHom

/-- ERH for every finite abelian extension of `ℚ`, given the Lean proof of GRH in
riemann-hypothesis (and its Kronecker–Weber theorem). -/
theorem abelianERH : AbelianERHStatement :=
  abelianERH_of_GRH LFunction_eq_zero_re UpperTheory.V.CF.kwHom

/-- The zeros of the continued `ζ_K` of an abelian field `K` in the critical strip lie on
`Re s = 1/2`. -/
theorem abelian_continuedDedekindZeta_zero (K : Type) [Field K] [NumberField K]
    [IsAbelianGalois ℚ K] (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hs : GroundTheory.Global.continuedDedekindZeta K s = 0) : s.re = 1 / 2 :=
  abelianERH K _ (isDedekindZeta_continuedDedekindZeta K) s h0 h1 hs

/-- ERH for every cyclotomic field, given the Lean proof of GRH in riemann-hypothesis. -/
theorem cyclotomicERH : CyclotomicERHStatement :=
  cyclotomicERH_of_GRH LFunction_eq_zero_re

/-- The zeros of the continued `ζ_{ℚ(ζ_N)}` in the critical strip lie on `Re s = 1/2`. -/
theorem cyclotomic_continuedDedekindZeta_zero (N : ℕ) [NeZero N] (K : Type) [Field K]
    [NumberField K] [IsCyclotomicExtension {N} ℚ K] (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hs : GroundTheory.Global.continuedDedekindZeta K s = 0) : s.re = 1 / 2 :=
  cyclotomicERH N K _ (isDedekindZeta_continuedDedekindZeta K) s h0 h1 hs

end AbelianERH.Unconditional

namespace Node86Verification

open AbelianERH.Unconditional

/-- The proposition exported by the community project is exactly the independent specification. -/
theorem dirichletInputType : _root_.DirichletLZerosOnLine = DirichletZeroLocation := rfl

/-- The actual imported theorem inhabits that independently specified proposition. -/
theorem dirichletInput : DirichletZeroLocation := _root_.LFunction_eq_zero_re

/-- Check the field hypotheses and target without relying on the project's ERH abbreviation. -/
theorem strip (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (Z : ℂ → ℂ) (hhol : DifferentiableOn ℂ Z {1}ᶜ)
    (hseries : ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s)
    (s : ℂ) (hl : 0 < s.re) (hr : s.re < 1) (hz : Z s = 0) : s.re = 1 / 2 :=
  abelianERH K Z ⟨hhol, hseries⟩ s hl hr hz

/-- There exists an actual continuation with this property. -/
theorem witness (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K] :
    ∃ Z : ℂ → ℂ, (DifferentiableOn ℂ Z {1}ᶜ ∧
      ∀ s : ℂ, 1 < s.re → Z s = NumberField.dedekindZeta K s) ∧
      ∀ s : ℂ, 0 < s.re → s.re < 1 → Z s = 0 → s.re = 1 / 2 :=
  ⟨GroundTheory.Global.continuedDedekindZeta K, isDedekindZeta_continuedDedekindZeta K,
    fun s hl hr hz => abelian_continuedDedekindZeta_zero K s hl hr hz⟩

-- Each guard fails the run if the advertised theorem accepts the altered type.
example (K : Type) [Field K] [NumberField K] : True := by
  fail_if_success have _h : ERH.ExtendedRiemannHypothesis K := abelianERH K
  trivial

example (K : Type) [Field K] [NumberField K] [IsAbelianGalois ℚ K]
    (s : ℂ) (hl : 0 < s.re) (hr : s.re < 1)
    (hz : GroundTheory.Global.continuedDedekindZeta K s = 0) : s.re = 1 / 2 := by
  fail_if_success have _h : s.re = 1 / 3 := abelian_continuedDedekindZeta_zero K s hl hr hz
  exact abelian_continuedDedekindZeta_zero K s hl hr hz

end Node86Verification

namespace Node86Verification

local instance : IsCyclotomicExtension {(4 : ℕ)} ℚ (CyclotomicField 4 ℚ) := by
  have : NeZero ((4 : ℕ) : ℚ) := ⟨by norm_num⟩
  exact CyclotomicField.isCyclotomicExtension 4 ℚ

local instance : IsAbelianGalois ℚ (CyclotomicField 4 ℚ) :=
  IsCyclotomicExtension.isAbelianGalois {(4 : ℕ)} ℚ (CyclotomicField 4 ℚ)

/-- The fourth cyclotomic field is a degree-two extension of the rationals. -/
theorem fourthCyclotomicDegree : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := calc
  _ = Nat.totient 4 := IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
    (Polynomial.cyclotomic.irreducible_rat (show 0 < 4 by decide))
  _ = 2 := by decide

/-- Apply the abelian theorem to this specific field, with no field-class premises. -/
theorem fourthCyclotomicSpecialization :
    ERH.ExtendedRiemannHypothesis (CyclotomicField 4 ℚ) :=
  AbelianERH.Unconditional.abelianERH (CyclotomicField 4 ℚ)

end Node86Verification

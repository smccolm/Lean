import GaussianModel.Foundations.RiemannHypothesisAndCodes
import Lean.Util.CollectAxioms

/-! Node 89 checks the five results against the original propositions and their expanded forms. -/

open GaussianFoundations

example : _root_.RiemannHypothesis := Main.riemann
example : Statement.RiemannHypothesis := Main.hecke
example : Statement.IdelicRiemannHypothesis ∧ Statement.SameCharacters := Main.hecke_ideles
example (K : Type) [Field K] [NumberField K] : Statement.CriticalLine K := Main.hecke_line K
example : Statement.PrimeSums := Main.primeSums

namespace GaussianFoundations.Statement
open NumberField Complex Filter ComplexConjugate

example : ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1),
    s.re = 1 / 2 := Main.riemann

example : ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K),
  ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 1 / 2 < s.re → ¬ψ.IsPower (s - 1) → L s ≠ 0 :=
  Main.hecke

example : ∀ (K : Type) [Field K] [NumberField K] (ψ : Hecke K), (∀ s, ¬ψ.IsPower s) → ∀ ε > (0 : ℝ),
  (fun x : ℝ => ∑ᶠ (𝔭 : Ideal (𝓞 K)) (_ : 𝔭.IsMaximal ∧ 𝔭.absNorm ≤ x), ψ.χ 𝔭) =O[atTop] fun x => x ^ (1 / 2 + ε) :=
  Main.primeSums

open IsDedekindDomain IdeleClassGroup

example : ∀ (K : Type) [Field K] [NumberField K] (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle)
    (ϖ : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ), (∀ v, Valued.v (ϖ v).val = WithZero.exp (-1 : ℤ)) →
    ∃ (E : ℂ → ℂ) (m : ℕ) (τ : ℝ), Differentiable ℂ E ∧ m ≤ 1 ∧ (∀ s : ℂ, 1 / 2 < s.re → E s ≠ 0) ∧ ∀ s : ℂ, 1 < s.re →
      HasProd (fun v : {v | ∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1} =>
        (1 - χ (ofAdicCompletion (𝓞 K) K v (ϖ v)) / (v.val.asIdeal.absNorm : ℂ) ^ s)⁻¹) (E s / (s - τ * I - 1) ^ m) :=
  Main.hecke_ideles.1

example : ∀ (K : Type) [Field K] [NumberField K],
  let Same (χ : IdeleClassGroup (𝓞 K) K →ₜ* Circle) (ψ : Hecke K) := ∀ v ϖ, IsCoprime v.asIdeal ψ.𝔪 →
    Valued.v ϖ.val = WithZero.exp (-1 : ℤ) → χ (ofAdicCompletion (𝓞 K) K v ϖ) = ψ.χ v.asIdeal
  (∀ χ, ∃ ψ, Same χ ψ ∧ ∀ v, (∀ u, Valued.v u.val = 1 → χ (ofAdicCompletion (𝓞 K) K v u) = 1) → IsCoprime v.asIdeal ψ.𝔪) ∧
    (∀ ψ, ∃! χ, Same χ ψ) ∧
    ∀ χ ψ, Same χ ψ → (ψ.Radial ↔ ∀ w u, w.IsComplex → ‖u.val‖ = 1 → χ (ofCompletion (𝓞 K) K w u) = 1) :=
  Main.hecke_ideles.2

example (K : Type) [Field K] [NumberField K] (ψ : Hecke K) : ∃ φ, ψ.ComesFrom φ ∧ φ.IsPrimitive :=
  (Main.hecke_line K).primitive ψ

example (K : Type) [Field K] [NumberField K] (ψ : Hecke K) : ψ.IsPrimitive → ∃ (ξ : ℂ → ℂ) (ε : ℂ), Differentiable ℂ ξ ∧
    ((∀ s, 1 < s.re → ξ s = ψ.completed s) ∨ ∃ a, ψ.IsPower a ∧ ∀ s, 1 < s.re → ξ s = (s - a) * (s - a - 1) * ψ.completed s) ∧
    (∀ s, ξ s = ε * conj (ξ (1 - conj s))) ∧ ∀ s, ξ s = 0 → s.re = 1 / 2 :=
  (Main.hecke_line K).completed ψ

example (K : Type) [Field K] [NumberField K] (ψ : Hecke K) : ∃ L, ψ.IsHeckeLFunction L ∧ ∀ s : ℂ, 0 < s.re → ¬ψ.IsPower (s - 1) → L s = 0 → s.re = 1 / 2 :=
  (Main.hecke_line K).strip ψ

end GaussianFoundations.Statement

#print axioms GaussianFoundations.Main.riemann
#print axioms GaussianFoundations.Main.hecke
#print axioms GaussianFoundations.Main.hecke_ideles
#print axioms GaussianFoundations.Main.hecke_line
#print axioms GaussianFoundations.Main.primeSums

open Lean Elab Command in
/-- Inspect every constant of the imported proof and check key direct proof dependencies. -/
elab "auditNode89" : command => do
  let env ← getEnv
  let mut modules := #[]
  let mut records := #[]
  let mut thms : Nat := 0
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`GaussianModel).isPrefixOf mod do continue
    modules := modules.push mod.toString
    for decl in env.header.moduleData[i]!.constNames do
      let some info := env.find? decl | throwError "missing {decl} in {mod}"
      if let .axiomInfo _ := info then throwError "postulate in {mod}: {decl}"
      if let .thmInfo _ := info then thms := thms + 1
      let axs ← collectAxioms decl
      for ax in axs do
        unless allowed.contains ax do throwError "unexpected dependency of {decl}: {ax}"
      records := records.push s!"{mod}\t{decl}\t{axs}"
  unless modules.size == 649 && thms != 0 do
    throwError "unexpected coverage: {modules.size} modules, {thms} theorems"
  let join := `GaussianFoundations.Join.weilBound
  let hecke := `GaussianFoundations.WeilBound.riemannHypothesis
  let classical := `GaussianFoundations.WeilBound.zeta
  let idelic := `GaussianFoundations.WeilBound.idelic
  let prime := `GaussianFoundations.WeilBound.primeSums
  for (consumer, inputs) in #[
      (`GaussianFoundations.Main.riemann, #[join, classical]),
      (`GaussianFoundations.Main.hecke, #[join, hecke]),
      (`GaussianFoundations.Main.hecke_ideles, #[join, idelic, `GaussianFoundations.sameCharacters]),
      (`GaussianFoundations.Main.hecke_line, #[`GaussianFoundations.Main.hecke,
        `GaussianFoundations.Statement.RiemannHypothesis.criticalLine]),
      (`GaussianFoundations.Main.primeSums, #[join, prime]),
      (join, #[`GaussianFoundations.Theta.weilBound]),
      (classical, #[`GaussianFoundations.WeilBound.dirichlet, `GaussianFoundations.HeckeCharacters₂.zeta]),
      (hecke, #[`GaussianFoundations.HeckeCharacters₂.riemannHypothesis]),
      (idelic, #[hecke, `GaussianFoundations.HeckeCharacters₂.idelic]),
      (`GaussianFoundations.sameCharacters, #[`GaussianFoundations.HeckeCharacters₂.sameCharacters]),
      (prime, #[hecke, `GaussianFoundations.Statement.Hecke.primeSums])] do
    let some (.thmInfo info) := env.find? consumer | throwError "missing theorem {consumer}"
    for input in inputs do
      unless info.value.getUsedConstants.contains input do
        throwError "missing direct dependency from {consumer} to {input}"
      logInfo m!"Verified direct proof dependency: {consumer} uses {input}"
  IO.FS.writeFile ".lake/modules.txt" (String.intercalate "\n" modules.toList ++ "\n")
  IO.FS.writeFile ".lake/axioms.tsv" (String.intercalate "\n" records.toList ++ "\n")
  logInfo m!"Node 89: {modules.size} modules, {records.size} constants, {thms} theorems audited"

set_option maxHeartbeats 0 in
auditNode89

set_option maxHeartbeats 0 in
#lint in GaussianModel

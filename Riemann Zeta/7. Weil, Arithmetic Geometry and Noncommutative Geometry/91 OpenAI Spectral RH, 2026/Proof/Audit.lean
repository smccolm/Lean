import OAI.Riemann91
import Mathlib
import Lean.Util.CollectAxioms

/-! Node 91 checks the Riemann statements, the action on each eigenspace and the proof terms. -/

open OAI.NumberTheory.Langlands
open OAI.Analysis.Langlands FundamentalCurve HeckeLFunctions HeckeChar GlobalLanglandsGroup
open scoped ED.Standard Classical

example : _root_.RiemannHypothesis := Riemann91.riemann

example : ∀ (s : ℂ) (_ : riemannZeta s = 0) (_ : ¬∃ n : ℕ, s = -2 * (n + 1)) (_ : s ≠ 1),
    s.re = 1 / 2 := Riemann91.riemann

example (h : (zeta ℚ).HasContinuation) (s : ℂ) :
    meromorphicOrderAt riemannZeta s = ((zeta ℚ).L.ord s : WithTop ℤ) :=
  Riemann91.order_eq h s

example {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasPicard K]
    (H : HilbRep (TimeGroup K)) (t : ℝ) (x : H) :
    let ι := ClosureHom.of (algebraMap ℚ ℚ)
    x ∈ (1 : HeckeChar ℚ).eigenspace H ι t ↔
      ∀ z : ZF K ι, H.ρ (ZF.subtype K ι z) x = timeChar (-t) z.1 • x :=
  mem_zeta_eigenspace H (ClosureHom.of (algebraMap ℚ ℚ)) t x

section
attribute [local instance] HaveHarmonic.proved HaveTower.proved

example :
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
            (fun t => if t = 0 then 1 else 0) s + zeta.trivialOrder ℚ s : ℤ) : WithTop ℤ)) :=
  Riemann91.spectral

end

#print axioms Riemann91.spectral
#print axioms Riemann91.order_eq
#print axioms Riemann91.riemann
#print axioms OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_spectral
#print axioms OAI.NumberTheory.Langlands.HeckeLFunctions.hecke_analytic
#print axioms OAI.NumberTheory.Langlands.HeckeChar.Law.zeta_divisor
#print axioms OAI.NumberTheory.Langlands.HeckeChar.mem_zeta_eigenspace

open Lean Elab Command in
/-- Inspect every constant of the imported proof and check key direct proof dependencies. -/
elab "auditNode91" : command => do
  let env ← getEnv
  let mut modules := #[]
  let mut records := #[]
  let mut thms : Nat := 0
  let allowed := #[`propext, `Quot.sound, `Classical.choice]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`OAI).isPrefixOf mod do continue
    modules := modules.push mod.toString
    for decl in env.header.moduleData[i]!.constNames do
      let some info := env.find? decl | throwError "missing {decl} in {mod}"
      if let .axiomInfo _ := info then throwError "postulate in {mod}: {decl}"
      if let .thmInfo _ := info then thms := thms + 1
      let axs ← collectAxioms decl
      for ax in axs do
        unless allowed.contains ax do throwError "unexpected dependency of {decl}: {ax}"
      records := records.push s!"{mod}\t{decl}\t{axs}"
  unless modules.size == 13810 && thms != 0 do
    throwError "unexpected coverage: {modules.size} modules, {thms} theorems"
  for (consumer, inputs) in #[
      (`Riemann91.riemann, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_spectral]),
      (`Riemann91.order_eq, #[
        `meromorphicOrderAt_congr,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.zeta_L_eq,
        `OAI.NumberTheory.Langlands.MerUnits.meromorphicOrderAt_eq]),
      (`Riemann91.spectral, #[
        `Riemann91.order_eq,
        `OAI.NumberTheory.Langlands.FundamentalCurve.Tower.spectralPackage,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.FieldReport.hecke,
        `OAI.NumberTheory.Langlands.HeckeChar.Law.central,
        `OAI.NumberTheory.Langlands.HeckeChar.Law.finite,
        `OAI.NumberTheory.Langlands.HeckeChar.Law.zeta_divisor,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.proved,
        `OAI.NumberTheory.Langlands.FundamentalCurve.HaveTower.proved,
        `OAI.NumberTheory.Langlands.ArithmeticIntersections.haveBase]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_spectral, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_of_grh,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.heckeGRH_and_OpenStrip]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.riemannHypothesis_of_grh, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.zeta_L_eq,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.zeta.ord_L]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.heckeGRH_and_OpenStrip, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.hecke_analytic]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.hecke_analytic, #[
        `OAI.NumberTheory.Langlands.FundamentalCurve.Tower.spectralPackage,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.FieldReport.hecke,
        `OAI.NumberTheory.Langlands.HeckeLFunctions.HaveHarmonic.proved,
        `OAI.NumberTheory.Langlands.FundamentalCurve.HaveTower.proved,
        `OAI.NumberTheory.Langlands.ArithmeticIntersections.haveBase]),
      (`OAI.NumberTheory.Langlands.FundamentalCurve.Tower.spectralPackage, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.tower_package,
        `OAI.NumberTheory.Langlands.EulerData.determinantEta]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.tower_package, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.package]),
      (`OAI.NumberTheory.Langlands.HeckeLFunctions.package, #[
        `OAI.NumberTheory.Langlands.HeckeChar.law]),
      (`OAI.NumberTheory.Langlands.HeckeChar.Law.zeta_divisor, #[
        `OAI.NumberTheory.Langlands.HeckeLFunctions.zeta.ord_L,
        `OAI.NumberTheory.Langlands.HeckeChar.pure_one])] do
    let some (.thmInfo info) := env.find? consumer | throwError "missing theorem {consumer}"
    for input in inputs do
      unless info.value.getUsedConstants.contains input do
        throwError "missing direct dependency from {consumer} to {input}"
      logInfo m!"Verified direct proof dependency: {consumer} uses {input}"
  IO.FS.writeFile ".lake/modules.txt" (String.intercalate "\n" modules.toList ++ "\n")
  IO.FS.writeFile ".lake/axioms.tsv" (String.intercalate "\n" records.toList ++ "\n")
  logInfo m!"Node 91: {modules.size} modules, {records.size} constants, {thms} theorems audited"

set_option maxHeartbeats 0 in
auditNode91

set_option maxHeartbeats 0 in
#lint in OAI

import Node86.Endpoint
import Lean.Util.CollectAxioms

open Lean Elab Command in
/-- Inspect every theorem in every imported node-owned module, including generated theorems. -/
elab "auditNode86" : command => do
  let env ← getEnv
  let imports := env.header.moduleNames.map toString
  IO.FS.writeFile ".lake/node86-imports.txt" (String.intercalate "\n" imports.toList ++ "\n")
  let mut checked := #[]
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`AbelianERH).isPrefixOf mod || (`Node86).isPrefixOf mod do continue
    logInfo m!"NODE86_MODULE {mod}"
    for decl in env.header.moduleData[i]!.constNames do
      let some (.thmInfo _) := env.find? decl | continue
      let axs ← collectAxioms decl
      for ax in axs do
        unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
          throwError "node 86 theorem {decl} depends on disallowed axiom {ax}"
      checked := checked.push decl
      logInfo m!"NODE86_THEOREM {decl} {axs}"
  for required in #[`AbelianERH.Unconditional.kroneckerWeber,
      `AbelianERH.Unconditional.abelianERH, `AbelianERH.Unconditional.cyclotomicERH,
      `AbelianERH.Unconditional.isDedekindZeta_continuedDedekindZeta,
      `AbelianERH.Unconditional.abelian_continuedDedekindZeta_zero,
      `AbelianERH.Unconditional.cyclotomic_continuedDedekindZeta_zero,
      `Node86Verification.strip, `Node86Verification.witness,
      `Node86Verification.dirichletInput, `Node86Verification.dirichletInputType,
      `Node86Verification.fourthCyclotomicDegree, `Node86Verification.fourthCyclotomicSpecialization] do
    unless checked.contains required do throwError "missing node 86 theorem {required}"
  logInfo m!"NODE86_AUDITED {checked.size}"

auditNode86

#lint in AbelianERH
#lint in Node86

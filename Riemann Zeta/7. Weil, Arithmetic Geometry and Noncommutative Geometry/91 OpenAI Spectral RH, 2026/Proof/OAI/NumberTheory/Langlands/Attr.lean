-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.AbelConcrete

public section

namespace OAI.NumberTheory.Langlands

/-- Basic simplifications for linear element chases in PP models. -/
public meta initialize ppChaseExt : Lean.Meta.SimpExtension ←
  Lean.Meta.registerSimpAttr `ppChase "Simplifications for PP element chases"
/-- Simplification attribute for the PP rules. -/
syntax (name := Parser.Attr.ppChase) "ppChase" (Lean.Parser.Tactic.simpPre <|> Lean.Parser.Tactic.simpPost)? unicode(" ←", " <-")? (prio)? : attr
/-- Simplification procedures for the PP rules. -/
public meta initialize ppChaseProcExt : Lean.Meta.Simp.SimprocExtension ←
  Lean.Meta.Simp.registerSimprocAttr `ppChase_proc "Simplification procedures for PP element chases" none

end OAI.NumberTheory.Langlands

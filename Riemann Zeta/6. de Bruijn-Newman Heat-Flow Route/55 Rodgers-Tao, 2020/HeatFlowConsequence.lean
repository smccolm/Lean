module

public import Dbn
public import Main

@[expose] public section

namespace Roadmap.HeatFlow

theorem deBruijnNewmanConstant_eq_zero : DBN.deBruijnNewmanConstant = 0 :=
  DBN.deBruijnNewmanConstant_eq_zero riemannHypothesis

theorem onlyRealZeros_iff (t : ℝ) : DBN.OnlyRealZeros (DBN.H t) ↔ 0 ≤ t :=
  DBN.onlyRealZeros_H_iff riemannHypothesis t

#print axioms deBruijnNewmanConstant_eq_zero
#print axioms onlyRealZeros_iff

end Roadmap.HeatFlow

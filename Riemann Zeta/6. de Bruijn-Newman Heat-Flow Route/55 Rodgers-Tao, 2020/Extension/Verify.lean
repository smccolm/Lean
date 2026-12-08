/-
Copyright (c) 2026 Sebastião de Abreu Cavalcante. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sebastião de Abreu Cavalcante
-/
import Dbn

/-
Prints the main statements, the definitions they use, two theorems showing that these
definitions do not rely on Mathlib's junk values, and the axioms on which each proof depends.
Run `lake env lean Verify.lean` after `lake build`. For each theorem the only axioms listed
should be the three standard ones: `propext`, `Classical.choice`, and `Quot.sound`.
-/

-- The main theorems
#check @DBN.riemannHypothesis_iff
#check @DBN.newman_conjecture_infinite
#check @DBN.newman_conjecture
#check @DBN.onlyRealZeros_H_iff
#check @DBN.deBruijnNewmanConstant_eq_zero

-- The definitions they depend on
#print DBN.Φ
#print DBN.H
#print DBN.OnlyRealZeros
#print DBN.deBruijnNewmanConstant
#print RiemannHypothesis

-- The series in the definition of `Φ` is summable and the integrand in the definition of `H` is
-- integrable, so neither `∑'` nor the integral takes the value `0` that it would otherwise take
#check @DBN.summable_Φ_series
#check @DBN.integrableOn_H_integrand

-- Axioms
#print axioms DBN.riemannHypothesis_iff
#print axioms DBN.newman_conjecture_infinite
#print axioms DBN.newman_conjecture
#print axioms DBN.onlyRealZeros_H_iff
#print axioms DBN.deBruijnNewmanConstant_eq_zero
#print axioms DBN.summable_Φ_series
#print axioms DBN.integrableOn_H_integrand

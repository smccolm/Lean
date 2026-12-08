import Dbn
import Dbn.BDefs
import Dbn.Basic
import Dbn.Bohr
import Dbn.DeBruijn
import Dbn.Defs
import Dbn.Digamma
import Dbn.Dobner
import Dbn.DobnerAux
import Dbn.EvenSqrt
import Dbn.Ft
import Dbn.FtZero
import Dbn.GammaFactor
import Dbn.Growth
import Dbn.Hadamard
import Dbn.Hurwitz
import Dbn.Kernel
import Dbn.KernelIBP
import Dbn.Laguerre
import Dbn.MainTheorem
import Dbn.PartA
import Dbn.PartB
import Dbn.PhiDecay
import Dbn.RealRootedLimit
import Dbn.Riemann
import Dbn.RiemannMellin
import Dbn.Xi
import Dbn.XiGauss
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.BorelCaratheodory
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanBound
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanInverseFactorBound
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanMajorantBound
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanProductBound
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorComplement
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorIndex
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorPartialProductFactor
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientConvergence
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientRemovable
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorUnits
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly.Growth
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.LocallyUniformLimit
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Norm
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Growth
import PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.WeierstrassFactor
import PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorHolomorphic
import PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorSupport
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Exp
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth
import PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog
import PrimeNumberTheoremAnd.Mathlib.Topology.MetricSpace.Annulus
import Lean.Util.CollectAxioms

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules : Array Name := #[`Dbn,
    `Dbn.BDefs,
    `Dbn.Basic,
    `Dbn.Bohr,
    `Dbn.DeBruijn,
    `Dbn.Defs,
    `Dbn.Digamma,
    `Dbn.Dobner,
    `Dbn.DobnerAux,
    `Dbn.EvenSqrt,
    `Dbn.Ft,
    `Dbn.FtZero,
    `Dbn.GammaFactor,
    `Dbn.Growth,
    `Dbn.Hadamard,
    `Dbn.Hurwitz,
    `Dbn.Kernel,
    `Dbn.KernelIBP,
    `Dbn.Laguerre,
    `Dbn.MainTheorem,
    `Dbn.PartA,
    `Dbn.PartB,
    `Dbn.PhiDecay,
    `Dbn.RealRootedLimit,
    `Dbn.Riemann,
    `Dbn.RiemannMellin,
    `Dbn.Xi,
    `Dbn.XiGauss,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.AbsMax,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.BorelCaratheodory,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CanonicalProduct,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanInverseFactorBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanMajorantBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.CartanProductBound,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Divisor,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorComplement,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorConvergence,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorFiber,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorIndex,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorPartialProductFactor,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientConvergence,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorQuotientRemovable,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.DivisorUnits,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ExpPoly.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Order,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.HadamardFactorization.Summability,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.LocallyUniformLimit,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.Norm,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Basic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.ValueDistribution.LogCounting.Growth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Complex.WeierstrassFactor,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorHolomorphic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.Meromorphic.DivisorSupport,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Complex.LogBounds,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Exp,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.Dyadic,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.ExpGrowth,
    `PrimeNumberTheoremAnd.Mathlib.Analysis.SpecialFunctions.Log.PosLog,
    `PrimeNumberTheoremAnd.Mathlib.Topology.MetricSpace.Annulus]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if modules.contains env.header.modules[idx.toNat]!.module then
        let axioms ← collectAxioms name
        for ax in axioms do
          unless allowed.contains ax do
            throwError "Forbidden axiom {ax} in {name}"
        total := total + 1
        if info.isTheorem then theorems := theorems + 1
  unless theorems > 0 do throwError "No local theorems audited"
  logInfo m!"PASS: {total} declarations, {theorems} theorems, {modules.size} imported modules"

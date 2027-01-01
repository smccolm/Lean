-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.CovDefs
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Positive cores of metered machines

`Green`: a spread subsystem with
positive definite charge matrix. The basic meter formula for such
systems predicts strictly positive rank, equal to a determinant up to
known factors. Given such a core, systems over it have matrices
relative to its covariance. All in shifted coordinates.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Matrix

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}

namespace Meter

variable (L : Meter M P) {A : Shape}

/-- In blueprint core, `tags` denotes `fun i => L.spread (c.lab i).stamp`. See `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Meter.fare`. -/
def tags (c : Loom P A) := fun i => L.spread (c.lab i).stamp

/-- In blueprint core, `AllSpread` denotes `∀ i, L.tags c i = true`. See `FundamentalCurve.Var.Arc.At.add`, `FundamentalCurve.Var.Arc.span_of`. -/
def AllSpread (c : Loom P A) := ∀ i, L.tags c i = true

/-- In blueprint core, `Individual` denotes `(∀ i, L.tags c i = false) ∧ (∀ i, L.Static (c.lab i).stamp)`. See `FundamentalCurve.Var.Facet.crop`, `FundamentalCurve.Var.Facet.duplex`. -/
def Individual (c : Loom P A) :=
  (∀ i, L.tags c i = false) ∧ (∀ i, L.Static (c.lab i).stamp)

/-- Conditions for blueprint core with fields `spread`, `pd`. See `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Facet.fare`. -/
structure Green (m : Machine P) : Prop where
  spread : L.AllSpread m.pins
  pd : M.BasePD (L.queries m.pins)

/-- In blueprint core, `cov` denotes `M.fullCov (L.queries m.pins)`. See `FundamentalCurve.Var.Facet.run`, `FundamentalCurve.Var.Facet.fare`. -/
def cov (m : Machine P) := M.fullCov (L.queries m.pins)

/-- In blueprint core, `sheetOver` denotes `L.diag c - (L.queries c)ᴴ * X * L.queries c`. See `FundamentalCurve.Var.Meter.gems_attach`, `FundamentalCurve.Var.Facet.run`. -/
def sheetOver (c : Loom P A) (X : M.Sq A.pos) : M.Sq c.pos :=
  L.diag c - (L.queries c)ᴴ * X * L.queries c

end Meter

variable [Tensor N] [Abel N] [Measured N]

/-- In blueprint core, `total` denotes `rk (S.rel m)`. See `FundamentalCurve.Var.Scene.rk_link`, `FundamentalCurve.Var.Scene.total_iso`. -/
def Scene.total (S : Scene P) (m : Machine P) : ℝ := rk (S.rel m)

namespace Meter

variable (L : Meter M P) (S : Scene P)

/-- In blueprint core, `defect` denotes `rk (S.link m c ⊓ (m.amb ◁ₐ (L.batch c u).map).pull ⊥)`. See `FundamentalCurve.Var.Meter.pay_bound`, `FundamentalCurve.Var.Meter.pay_swing`. -/
def defect (m : Machine P) (c : Loom P m.A) (u : c.pos → Portion M) :=
  rk (S.link m c ⊓ (m.amb ◁ₐ (L.batch c u).map).pull ⊥)

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

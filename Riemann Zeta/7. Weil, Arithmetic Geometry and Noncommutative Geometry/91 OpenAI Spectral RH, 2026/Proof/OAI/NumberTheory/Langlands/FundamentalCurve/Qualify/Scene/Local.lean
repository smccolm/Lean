-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene.Seen
import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight.Gap

/-!
# Distance at a gate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


open _root_.MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R}
variable {D : R.wires.SubRightAct (TimeGroup G)}
variable {C : R.N} {L : ℝ} {t : Tape P L} {v : Sight P D}

variable (s : Scene t C v) (Z : Gate L) {A : R.N}

/-- In local, `depth` denotes `delay Z.1.profile`. See `FundamentalCurve.Qualify.Scene.δ_zero`, `FundamentalCurve.Qualify.Scene.tick_rk`. -/
abbrev depth (Z : Gate L) : TimeGroup G → ℝ := delay Z.1.profile

/-- In local, `here` denotes `v.atDepth (depth Z z) z e`. See `FundamentalCurve.Qualify.Scene.δ_zero`, `FundamentalCurve.Qualify.Scene.tick_rk`. -/
abbrev here (_s : Scene t C v) (Z : Gate L) (z : TimeGroup G) (e : Expr D A) :=
  v.atDepth (depth Z z) z e

/-- In local, `noise` denotes `dist (s.here Z z e) (s.here Z z d) / scale z`. See `FundamentalCurve.Qualify.Scene.δ_eq`, `FundamentalCurve.Qualify.Scene.δ_field`. -/
def noise (e d : Expr D A) (z : TimeGroup G) :=
  dist (s.here Z z e) (s.here Z z d) / scale z

variable (e d : Expr D A)

theorem noise_eq (z) : s.noise Z e d z =
    v.gapAt Z.1.profile e d z + v.gapAt Z.1.profile d e z := by
  rw [noise, Sight.gapAt, Sight.gapAt, ← add_div]
  rfl

theorem integrable : Integrable (s.noise Z e d) (kappa G) := by
  rw [funext (s.noise_eq Z e d)]
  exact (v.intGap ..).add (v.intGap ..)

theorem δ_eq : s.δ Z e d = t.mult * ∫ z, s.noise Z e d z ∂kappa G := by
  simp only [noise_eq, integral_add (v.intGap ..) (v.intGap ..)]
  rfl

theorem δ_zero (h : ∀ z, s.here Z z e = s.here Z z d) : s.δ Z e d = 0 := by
  rw [δ_eq]
  simp [noise, h]

/-- In local, `tick` denotes `.leaf (.step g)`. See `FundamentalCurve.Qualify.Scene.low`, `FundamentalCurve.Qualify.Scene.δ_tick`. -/
def tick (D : R.wires.SubRightAct (TimeGroup G)) (A : R.N) (g : Profile G) :
    Expr D A := .leaf (.step g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scene

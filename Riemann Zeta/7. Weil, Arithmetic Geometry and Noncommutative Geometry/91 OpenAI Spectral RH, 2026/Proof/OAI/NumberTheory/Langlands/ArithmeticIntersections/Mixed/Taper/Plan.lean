-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Request

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

open scoped NNReal

/-- Linear taper parameters: age slope `c`, index slope `b`,
fixed index at unit score `t`. Plans specify static factors for trials.
The moving age and its slope are separate, in the request.
Final trials have plan 0; staircase trial uses plan `stair S t`
and its projection uses the dropped plan. -/
structure Taper where
  /-- Field of `Taper` with type `ℝ`. See `ArithmeticIntersections.Mixed.Taper.age`, `ArithmeticIntersections.Mixed.Taper.fee`. -/
  c : ℝ
  /-- Field of `Taper` with type `ℝ`. See `ArithmeticIntersections.Mixed.Taper.fee`, `ArithmeticIntersections.Mixed.Taper.filled`. -/
  t : ℝ
  /-- Field of `Taper` with type `ℝ`. See `ArithmeticIntersections.Mixed.Taper.fee`, `ArithmeticIntersections.Mixed.Taper.filled`. -/
  b : ℝ

namespace Taper

instance : Zero Taper := ⟨⟨0, 0, 0⟩⟩

/-- Stairs: static factors die at `S` (>1). Set t=0 for no index. -/
def stair (S : ℕ) (t : ℝ) : Taper :=
  ⟨(S:ℝ)⁻¹, t, t / ((S:ℝ)-1)⟩

variable {F : GField} (u : Taper) (r : Request F)

/-- Projected plan through s=1. -/
def dropped : Taper := {u with t := 0}

/-- Keep index term, static taper fully filled. Common upper bound on [0,1]. -/
def filled : Taper := {u with c := 0}

/-- In plan, `age` denotes `(1-s*u.c).toNNReal`. See `ArithmeticIntersections.Mixed.Taper.base`, `ArithmeticIntersections.Mixed.Taper.mass`. -/
def age (s : ℝ) : ℝ≥0 := (1-s*u.c).toNNReal

/-- In plan, `indexAt` denotes `max (u.t + (1-s)*u.b) 0`. See `ArithmeticIntersections.Mixed.Taper.mass`, `ArithmeticIntersections.Mixed.Taper.index`. -/
def indexAt (s : ℝ) : ℝ := max (u.t + (1-s)*u.b) 0

/-- In plan, `base` denotes `u.age s • r.A`. See `ArithmeticIntersections.Mixed.Taper.piece`. -/
def base (s : ℝ) : Profile F.G := u.age s • r.A

/-- In plan, `piece` denotes `u.base r s + r.leg p k h s`. See `ArithmeticIntersections.Mixed.Hub.level`. -/
def piece (p : ℕ) (k : ℤ) (h : F.G) (s : ℝ) : Profile F.G :=
  u.base r s + r.leg p k h s

/-- Nominal level rank. -/
def mass (s : ℝ) : ℝ :=
  u.indexAt s + (u.age s : ℝ) * r.A.mass + max (r.a-r.b*s) 0 * r.area

/-- On projected dropped plan, d₁ fee for replacing by zero plan.
Also covers nonzero t. -/
def fee : ℝ := u.t + u.b/2 + u.c * r.A.mass/2

/-- Fitting plan through all scores. -/
structure Fits (p : ℕ) (w : ℝ) : Prop extends r.Fits p w where
  age_slope_nonneg : 0 ≤ u.c
  age_slope_le : u.c ≤ 1
  fixed_nonneg : 0 ≤ u.t
  index_slope_nonneg : 0 ≤ u.b
  extra_slack : u.t + u.b + (r.A.mass + r.a * r.area) < w

end Taper

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

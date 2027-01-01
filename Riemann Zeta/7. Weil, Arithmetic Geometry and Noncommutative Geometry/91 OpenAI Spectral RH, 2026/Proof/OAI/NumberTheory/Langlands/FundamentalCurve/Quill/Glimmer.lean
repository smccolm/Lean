-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Name
public import OAI.NumberTheory.Langlands.FundamentalCurve.Quill.Pigment

/-! # A glimmer of clarity -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Quill

open ArithmeticIntersections Arith Simulation
open scoped Ac

variable {R : Arith} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
  (q : Quill R C) (x : Point R)

/-- In glimmer, `answer` denotes `(q.truth x).cut (q.sign a)`. See `FundamentalCurve.Quill.stiff`, `FundamentalCurve.Quill.charge_u`. -/
abbrev answer (a : q.D) := (q.truth x).cut (q.sign a)
/-- In glimmer, `face` denotes `gap (q.answer x a) ((q.film x).sub u)`. See `FundamentalCurve.Quill.stiff`, `FundamentalCurve.Quill.pushback`. -/
abbrev face (a : q.D) (u : Sb (q.P a)) :=
  gap (q.answer x a) ((q.film x).sub u)

/-- A pigment from a right exact functor, with an ink supply. The functor's
output sizes nearly see the value on the fixed test M; and on all objects
are controlled by the points in a region A. Across that region the answer
on c is nearly constant when tested against old cuts. Also the pigment on
a fixed page d is close to a plain cylinder. -/
structure Glimmer (M : R.C) (c d : q.D) (ε : ℝ) where
  /-- Field of `Glimmer` with type `ℝ`. -/
  μ : ℝ
  pos : 0 < μ
  /-- Field of `Glimmer` with type `Set (Point R)`. -/
  A : Set (Point R)
  /-- Field of `Glimmer` with type `AF R.C x.rep.D`. -/
  F : AF R.C x.rep.D
  right : F.RightExact
  /-- Field of `Glimmer` with type `q.Pigment (q.film x)`. -/
  p : q.Pigment (q.film x)
  fromF : p.L = q.U.seq F
  /-- Field of `Glimmer` with type `ℝ`. -/
  ρ : ℝ
  cost : 0 < ρ
  /-- Field of `Glimmer` with type `Supply p ρ`. -/
  supply : Supply p ρ
  upper (Y r) : (∀ z ∈ A, z Y ≤ r) → len x.rep.D (F Y) ≤ μ * r
  lower : μ * (x M - ε) ≤ len x.rep.D (F M)
  near : ∀ z ∈ A, ∀ u, q.face x c u ≤ q.face z c u + ε
  error : dist (p.e d).range ((tRight p.B).sub (q.answer x d)) ≤ μ * ε

/-- In glimmer, `Glimmers` denotes `∀ (c d : q.D) (ε : ℝ), 0 < ε → Nonempty (Glimmer q x M c d ε)`. See `FundamentalCurve.Quill.Glimmers.returns`. -/
def Glimmers (M : R.C) : Prop :=
  ∀ (c d : q.D) (ε : ℝ), 0 < ε → Nonempty (Glimmer q x M c d ε)

end OAI.NumberTheory.Langlands.FundamentalCurve.Quill

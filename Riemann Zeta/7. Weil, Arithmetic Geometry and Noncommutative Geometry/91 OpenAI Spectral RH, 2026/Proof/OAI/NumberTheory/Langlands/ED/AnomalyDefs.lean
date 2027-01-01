-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ED.AmbientDefs

/-!
# Algebraic tests for the quaternionic structure: definitions

We make our auxiliary phase choice once per arithmetic category (equipped
with scalars). Since levels share an ambient category we can keep this phase
across levels by performing all anomaly calculations there.

For a vertical test we require neutral bundles and that rank is affine. Important examples will come
from slot renewal. Directly from pencils we will build alternating forms with
a norm bound. These forms are eventually responsible for a quaternionic
structure; this is an alternative to obtaining tests by reduction geometry.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ED

open ArithmeticIntersections
open scoped Classical

variable [Division] {R : Arith} {d e : Type} [Fintype d] [Fintype e]

/-- Hermitian pairing for vertical tests, from rank (linear first, no normalization). -/
def vgram (D : Set (Width d)) (A : Diagram d R.B) (x y : d → ℂ) : ℂ :=
  dxy x y (euler brank D A) 0

/-- The anomaly isolates the holomorphic part of a mixed quadratic.
It is measured at width zero. -/
def anomaly (P : Matrix (d ⊕ e) (d ⊕ e) ℂ → ℂ)
    (x y : d → ℂ) (u v : e → ℂ) : ℂ :=
  -dxy (leftRow x) (rightRow u) (dxy (leftRow y) (rightRow v) P) 0

namespace Scalar

open CategoryTheory.Langlands

/-- External product abbreviation. -/
abbrev prod (s : Scalar R) (D : Set (Width d)) (E : Set (Width e))
    (A : Diagram d R.B) (B : Diagram e R.B) : Diagram (d ⊕ e) R.B :=
  box s.target (tensorBi R.B) D E A B

/-- Vertical test conditions. -/
structure Vertical (s : Scalar R) (D : Set (Width d)) (A : Diagram d R.B) : Prop where
  pencil : IsPencil s.target D A
  upper : Upper D
  zero : 0 ∈ D
  neutral : ∀ W ∈ D, Arith.Bundle.Neutral (R := R) (A W)
  affine : ∃ L : Matrix d d ℂ →ₗ[ℂ] ℂ,
    ∀ W, euler brank D A W = euler brank D A 0 + L W

/-- Vertical-vertical anomaly from product rank. -/
def anomalyVV (s : Scalar R) (D : Set (Width d)) (E : Set (Width e))
    (A : Diagram d R.B) (B : Diagram e R.B) (x y : d → ℂ) (u v : e → ℂ) : ℂ :=
  anomaly (euler brank (joint D E) (s.prod D E A B)) x y u v

/-- Vertical-horizontal anomaly from product degree, normalized by horizontal rank. -/
def anomalyVH (s : Scalar R) (D : Set (Width d))
    (A : Diagram d R.B) (B : Diagram e R.B) (x y : d → ℂ) (u v : e → ℂ) : ℂ :=
  anomaly (euler bdeg (joint D Set.univ) (s.prod D Set.univ A B)) x y u v /
    brank (B 0)

/-- An anchor vertical pair with positive diagonal anomaly. -/
structure Anchor (s : Scalar R) where
  /-- Field of `Anchor` with type `Type`. See `ED.Scalar.Anchor.norm`, `ED.Scalar.homega`. -/
  d : Type
  [fin : Fintype d]
  /-- Field of `Anchor` with type `Set (Width d)`. See `ED.Scalar.Anchor.norm`, `ED.Scalar.homega`. -/
  D : Set (Width d)
  /-- Field of `Anchor` with type `Diagram d R.B`. See `ED.Scalar.Anchor.norm`, `ED.Scalar.homega`. -/
  A : Diagram d R.B
  /-- Field of `Anchor` with type `d → ℂ`. See `ED.Scalar.Anchor.norm`, `ED.Scalar.homega`. -/
  x : d → ℂ
  /-- Field of `Anchor` with type `d → ℂ`. See `ED.Scalar.Anchor.norm`, `ED.Scalar.homega`. -/
  y : d → ℂ
  vertical : s.Vertical D A
  pos : 0 < (s.anomalyVV D D A A x y x y).re

attribute [instance] Anchor.fin

/-- Normalizing factor for an anchor. -/
def Anchor.norm {s : Scalar R} (c : s.Anchor) : ℝ :=
  Real.sqrt (s.anomalyVV c.D c.D c.A c.A c.x c.y c.x c.y).re

/-- Second form on vertical tests. -/
def vomega (s : Scalar R) (D : Set (Width d))
    (A : Diagram d R.B) (x y : d → ℂ) : ℂ :=
  if h : Nonempty s.Anchor then
    let c := Classical.choice h
    star (s.anomalyVV c.D D c.A A c.x c.y x y) / c.norm
  else 0

/-- Second form on horizontal families. -/
def homega (s : Scalar R) (A : Diagram d R.B) (x y : d → ℂ) : ℂ :=
  if h : Nonempty s.Anchor then
    let c := Classical.choice h
    star (s.anomalyVH c.D c.A A c.x c.y x y) / c.norm
  else 0

end Scalar
end OAI.NumberTheory.Langlands.ED

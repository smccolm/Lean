-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.Mover

/-!
# Cylinder intersections

Vertical and horizontal cuts sharing a common wire. This module defines the
inputs for the main estimate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.ED.Mix

open ArithmeticIntersections Arith
open scoped Ac

section

variable {C : Ac} [SemTensor C] [Abel C] {X P Y : C}

/-- Extending the left cut to the common cylinder. -/
def ahead (A : Sb (X ⊗ₒ P)) (Y : C) : Sb ((X ⊗ₒ P) ⊗ₒ Y) :=
  (tRight Y).sub A

/-- Extending the right cut. -/
def behind (X : C) (B : Sb (P ⊗ₒ Y)) : Sb ((X ⊗ₒ P) ⊗ₒ Y) :=
  (tAssoc _ _ _).inv.push ((tLeft X).sub B)

/-- Intersection of the two cylinders. -/
def together (A : Sb (X ⊗ₒ P)) (B : Sb (P ⊗ₒ Y)) :=
  ahead A Y ⊓ behind X B

end

variable {W : Ac.{0}} [Tensor W] {R S : Arith}

/-- Data for cylinder with fields including `X`, `P`. See `ED.Mix.rate`, `ED.Mix.marker`. -/
structure Cylinder (F : TFun W R.B) (G : TFun W S.B) where
  /-- Field of `Cylinder` with type `R.Bundle`. See `ED.Mix.Cylinder.cut_switch`, `ED.Mix.Cylinder.dist_switch`. -/
  X : R.Bundle
  /-- Field of `Cylinder` with type `W`. See `ED.Mix.Cylinder.window_lift`, `ED.Mix.Cylinder.above`. -/
  P : W
  /-- Field of `Cylinder` with type `S.Bundle`. See `ED.Mix.Cylinder.window_lift`, `ED.Mix.Cylinder.patch`. -/
  Y : S.Bundle
  /-- Field of `Cylinder` with type `(X.tensor (F.bundle P)).Cut`. See `ED.Mix.Cylinder.above`, `ED.Mix.Cylinder.patch`. -/
  A : (X.tensor (F.bundle P)).Cut
  /-- Field of `Cylinder` with type `((G.bundle P).tensor Y).Cut`. See `ED.Mix.Cylinder.window_lift`, `ED.Mix.Cylinder.patch`. -/
  B : ((G.bundle P).tensor Y).Cut

variable {F : TFun W R.B} {G : TFun W S.B} {m : AddMap R S}

/-- In cylinder, `carry` denotes `(M.gen X P).push (m.g.sub a)`. See `ED.Mix.carry_seq`, `ED.Mix.boardAhead`. -/
def carry (M : m.Mover F G) (X : R.Bundle) (P : W) (a : (X.tensor (F.bundle P)).Cut) :
    ((m.bundle X).tensor (G.bundle P)).Cut :=
  (M.gen X P).push (m.g.sub a)

/-- A cut in an ambient bundle, our output type. -/
structure Patch (R : Arith) where
  /-- Field of `Patch` with type `R.Bundle`. See `ED.Mix.rate`, `ED.Mix.marker`. -/
  V : R.Bundle
  /-- Field of `Patch` with type `V.Cut`. See `ED.Mix.marker`, `ED.Mix.Forecast.run`. -/
  u : V.Cut

namespace Patch

variable (X : Patch R)

/-- In cylinder, `rank` denotes `R.rank X.u.obj`. See `ED.Mix.Patch.nonneg`, `ED.Mix.Patch.Match.rank`. -/
def rank : ℝ := R.rank X.u.obj
/-- In cylinder, `d` denotes `X.V.d X.u`. See `ED.Mix.Patch.Match.d`, `ED.Mix.Patch.uniform_compare`. -/
def d : EReal := X.V.d X.u

/-- Equality of patched bundles up to isomorphism. -/
def Match (Y : Patch R) : Prop :=
  ∃ i : IsoA X.V.inB Y.V.inB, (R.gen.map i.hom).push X.u = Y.u

end Patch

/-- Move the left-cut then intersect cylinders. -/
def Cylinder.patch (D : Cylinder F G) (M : m.Mover F G) : Patch S where
  V := ((m.bundle D.X).tensor (G.bundle D.P)).tensor D.Y
  u := together (carry M D.X D.P D.A) D.B

end OAI.NumberTheory.Langlands.ED.Mix

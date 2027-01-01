-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Gram.API
public import OAI.NumberTheory.Langlands.WireSys.OfCategory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Framed
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Corner

/-!
# Measured cube and frames
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram MeasureTheory
open scoped Ac


/-- In cube, `Two` denotes `Pair d`. See `FundamentalCurve.Vistas.refFee`, `FundamentalCurve.Vistas.selfFee`. -/
abbrev Two (d : ℕ) := Pair d
/-- In cube, `Three` denotes `Fin d ⊕ Two d`. See `FundamentalCurve.Vistas.Scene.read12`, `FundamentalCurve.Vistas.Scene.read13`. -/
abbrev Three (d : ℕ) := Fin d ⊕ Two d
/-- In cube, `Four` denotes `Two d ⊕ Two d`. See `FundamentalCurve.Vistas.refFee`, `FundamentalCurve.Vistas.slotFee`. -/
abbrev Four (d : ℕ) := Two d ⊕ Two d

/-- In cube, `e12` denotes `.sumMap (.refl _) .inl`. See `FundamentalCurve.Vistas.Scene.read12`. -/
def e12 (d) : Two d ↪ Three d := .sumMap (.refl _) .inl
/-- In cube, `e13` denotes `.sumMap (.refl _) .inr`. See `FundamentalCurve.Vistas.Scene.read13`. -/
def e13 (d) : Two d ↪ Three d := .sumMap (.refl _) .inr
/-- In cube, `e24` denotes `.sumMap .inr .inr`. See `FundamentalCurve.Vistas.crossFee`, `FundamentalCurve.Vistas.Scene.read24`. -/
def e24 (d) : Two d ↪ Four d := .sumMap .inr .inr

variable {C : Ac} [Tensor C] [Abel C] [Measured C] [TensorMeasured C]
  {A : Type}

/-- In cube, `Tape` denotes `(WireSys.ofCategory C).Label B Y`. See `FundamentalCurve.Vistas.rect`, `FundamentalCurve.Vistas.On.tensor`. -/
abbrev Tape (B : C) (Y : Type) [MeasurableSpace Y] :=
  (WireSys.ofCategory C).Label B Y

/-- Cube of physical meters reading the measured Gram experiment. -/
structure Cube (d : ℕ) [NeZero d] (D : Data A) (B : C) where
  /-- Field of `Cube` with type `Tape B (D.W (Fin d))`. See `FundamentalCurve.Vistas.Scene.pair`, `FundamentalCurve.Vistas.Scene.quad`. -/
  one : Tape B (D.W (Fin d))
  /-- Field of `Cube` with type `Tape (B ⊗ₒ B) (D.W (Two d))`. See `FundamentalCurve.Vistas.Scene.pair`, `FundamentalCurve.Vistas.Scene.edgeRead`. -/
  two : Tape (B ⊗ₒ B) (D.W (Two d))
  /-- Field of `Cube` with type `Tape (B ⊗ₒ B ⊗ₒ B) (D.W (Three d))`. See `FundamentalCurve.Vistas.Scene.read12`, `FundamentalCurve.Vistas.Scene.read13`. -/
  three : Tape (B ⊗ₒ B ⊗ₒ B) (D.W (Three d))
  /-- Field of `Cube` with type `Tape ((B ⊗ₒ B) ⊗ₒ (B ⊗ₒ B)) (D.W (Four d))`. See `FundamentalCurve.Vistas.Scene.quad`, `FundamentalCurve.Vistas.Scene.readL`. -/
  four : Tape ((B ⊗ₒ B) ⊗ₒ (B ⊗ₒ B)) (D.W (Four d))

variable {d : ℕ} [NeZero d] {D : Data A} {B : C}

/-- Cube marginals. No composition of the pullbacks assumed. -/
structure Cube.Valid (g : Cube d D B) : Prop where
  one : g.one.law = D.law (Fin d)
  two : g.two.law = D.law (Two d)
  three : g.three.law = D.law (Three d)
  four : g.four.law = D.law (Four d)
  l : g.two.Read (g.one.cyl B) (D.pull .inl)
  r : g.two.Read (g.one.lcyl B) (D.pull .inr)

  tl : g.three.Read (g.one.cyl _) (D.pull .inl)
  t12 : g.three.Read (g.two.cyl12 B) (D.pull (e12 d))
  t23 : g.three.Read (g.two.lcyl B) (D.pull .inr)
  t13 : g.three.Read (g.two.cyl13 B) (D.pull (e13 d))
  fl : g.four.Read (g.two.cyl _) (D.pull .inl)
  fr : g.four.Read (g.two.lcyl _) (D.pull .inr)
  f24 : g.four.Read (Spec.edge24 g.two B B) (D.pull (e24 d))

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

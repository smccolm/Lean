-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tests
public import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.Chart.ChartOps

/-!
Split chart and its filtered background.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle
open scoped Matrix.Norms.Elementwise

/-- Data for scene with fields including `obj`, `lat`. See `FundamentalCurve.Reactor.Emb.d`, `FundamentalCurve.Reactor.summer`. -/
structure Plate where
  /-- Field of `Plate` with type `Type`. See `FundamentalCurve.Reactor.Plate.vault`, `FundamentalCurve.Reactor.Emb.d`. -/
  obj : Type
  [lat : CompleteLattice obj]
  [rk : Ranked obj]
  [ok : CutOK obj]
  /-- Field of `Plate` with type `Chart obj (Fin 2)`. See `FundamentalCurve.Reactor.Plate.vault`, `FundamentalCurve.Reactor.Emb.d`. -/
  c : Chart obj (Fin 2)

attribute [instance] Plate.lat Plate.rk Plate.ok

/-- Constructor spelling out the lattice. -/
abbrev Plate.of (L : Type) [CompleteLattice L] [Ranked L] [CutOK L] (c : Chart L (Fin 2)) :
    Plate := ⟨L, c⟩

/-- Embed the first plate as an initial interval of the second. -/
structure Emb (P Q : Plate) (f : P.obj → Q.obj) : Prop where
  mono : Monotone f
  rank : ∀ x, rk (f x) = rk x
  inf : ∀ x y, f (x ⊓ y) = f x ⊓ f y
  onto : ∀ y ≤ f ⊤, ∃ x, f x = y
  reg : ∀ x, Q.c.reg (f x) ↔ P.c.reg x
  degree : ∀ x, P.c.reg x → Q.c.deg (f x) = P.c.deg x

/-- X and Z embedded in the ambient L, and a regular grade F of Z. -/
structure Scene where
  /-- Field of `Scene` with type `Plate`. See `FundamentalCurve.Reactor.Scene.Valid.double`, `FundamentalCurve.Reactor.Patch.sealX`. -/
  X : Plate
  /-- Field of `Scene` with type `Plate`. See `FundamentalCurve.Reactor.Scene.Valid.double`, `FundamentalCurve.Reactor.Launch.ker`. -/
  Z : Plate
  /-- Field of `Scene` with type `Plate`. See `FundamentalCurve.Reactor.Scene.Valid.double`, `FundamentalCurve.Reactor.Launch.ker`. -/
  L : Plate
  /-- Field of `Scene` with type `X.obj → L.obj`. See `FundamentalCurve.Reactor.Scene.Valid.double`, `FundamentalCurve.Reactor.Scene.x`. -/
  iX : X.obj → L.obj
  /-- Field of `Scene` with type `Z.obj → L.obj`. See `FundamentalCurve.Reactor.Scene.Valid.double`, `FundamentalCurve.Reactor.Launch.ker`. -/
  iZ : Z.obj → L.obj
  /-- Field of `Scene` with type `ℕ`. See `FundamentalCurve.Reactor.Engine.high`, `FundamentalCurve.Reactor.Engine.double`. -/
  n : ℕ
  /-- Field of `Scene` with type `FlagChain Z.obj n`. See `FundamentalCurve.Reactor.Engine.high`, `FundamentalCurve.Reactor.Engine.double`. -/
  F : FlagChain Z.obj n
  regular : Z.c.IsGrade F

namespace Scene

variable (s : Scene)

/-- In scene, `x` denotes `s.iX ⊤`. See `FundamentalCurve.Reactor.Launch.ker`, `FundamentalCurve.Reactor.Launch.full`. -/
abbrev x : s.L.obj := s.iX ⊤
/-- In scene, `z` denotes `s.iZ ⊤`. See `FundamentalCurve.Reactor.Launch.full`, `FundamentalCurve.Reactor.Patch.strict`. -/
abbrev z : s.L.obj := s.iZ ⊤

/-- Lattice of the associated graded of Z. -/
abbrev graded := ∀ a, s.F.Cell a

/-- In scene, `chart` denotes `s.Z.c.grade s.F s.regular`. See `FundamentalCurve.Reactor.Engine.double`, `FundamentalCurve.Reactor.Witness`. -/
abbrev chart : Chart s.graded (Fin 2) := s.Z.c.grade s.F s.regular

/-- In scene, `gr` denotes `fun a => RankIcc.cut (s.F.le a) u`. See `FundamentalCurve.Reactor.arrive`, `FundamentalCurve.Reactor.Engine.Trip.spur`. -/
def gr (u : s.Z.obj) : s.graded :=
  fun a => RankIcc.cut (s.F.le a) u

/-- Valid splitting and grading. -/
structure Valid : Prop where
  embX : Emb s.X s.L s.iX
  embZ : Emb s.Z s.L s.iZ
  inf : s.x ⊓ s.z = ⊥
  sup : s.x ⊔ s.z = ⊤
  strict : s.L.c.deg ⊤ = s.X.c.deg ⊤ + s.Z.c.deg ⊤
  grade_size : 0 < s.n

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

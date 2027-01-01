-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bill
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.SceneFilm
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork.Apron

/-! # Finite-stage interpolation criterion

For P1 joint Jensen in the raw model. A `Kit` specifies aprons using
template-testable states, harmonic scores and blurred literal matrices.
A panel port need not itself be the slot holding the literal matrix:
it suffices to have cheap compression to the wire of this matrix,
per label, with cheap sections. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

open scoped Ac
open Measurements Template Reel OC BLine

variable {p : ℕ} [Fact p.Prime] {D : Ac.{0}} [Tensor D]

/-- Finite-stage scene and reader on a category `D`. -/
structure CameraEye (p : ℕ) [Fact p.Prime] (D : Ac.{0}) [Tensor D] where
  /-- Field of `CameraEye` with type `Type`. See `ArithmeticIntersections.Patchwork.CameraEye.Known.sup`, `ArithmeticIntersections.Patchwork.CameraEye.Known.iSup`. -/
  N : Type
  /-- Field of `CameraEye` with type `D → Prop`. See `ArithmeticIntersections.Patchwork.CameraEye.pre_le`, `ArithmeticIntersections.Patchwork.CameraEye.Good.port`. -/
  ok : D → Prop
  /-- Field of `CameraEye` with type `Scene D (RayStar N) ok`. See `ArithmeticIntersections.Patchwork.CameraEye.Known.sup`, `ArithmeticIntersections.Patchwork.CameraEye.Known.iSup`. -/
  q : Scene D (RayStar N) ok
  /-- Field of `CameraEye` with type `Finset (Book N)`. See `ArithmeticIntersections.Patchwork.Camera.steadyAtom`, `ArithmeticIntersections.Patchwork.Camera.ink_basicKit`. -/
  w : Finset (Book N)
  /-- Field of `CameraEye` with type `OC.Scale`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.token_price`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.recipe_price`. -/
  s : OC.Scale
  /-- Field of `CameraEye` with type `Incarnation s D (QpBar p)`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.token_price`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.recipe_price`. -/
  I : Incarnation s D (QpBar p)
  /-- Field of `CameraEye` with type `Oscillator.Frame s`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.valid_recipe`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.Valid.informed_panel`. -/
  f : Oscillator.Frame s
  /-- Field of `CameraEye` with type `Literal.Reader s (QpBar p) N q.data`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.valid_recipe`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.Valid.informed_panel`. -/
  r : Literal.Reader s (QpBar p) N q.data
  /-- Field of `CameraEye` with type `Reserve f r`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.valid_recipe`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.Valid.informed_panel`. -/
  cash : Reserve f r

namespace CameraEye

variable (E : CameraEye p D)

/-- In flash, `canvas` denotes `E.q.canvas E.w`. See `ArithmeticIntersections.Patchwork.CameraEye.pre_le`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.chain`. -/
@[instance_reducible] def canvas := E.q.canvas E.w

/-- Conditions for flash with fields `lawful`, `tuned`. See `ArithmeticIntersections.Patchwork.CameraEye.pre_le`, `ArithmeticIntersections.Patchwork.CameraEye.Good.port`. -/
structure Good : Prop where
  lawful : (E.q.tariff E.w).Lawful
  tuned : Tuned E.I E.cash

/-- Common frame family. Colors are just boolean: whether to apply the frame or not. -/
structure Flash where
  /-- Field of `Flash` with type `Wire E.s`. See `ArithmeticIntersections.Patchwork.CameraEye.Flash.port`, `ArithmeticIntersections.Patchwork.CameraEye.Flash.prod`. -/
  W : Wire E.s
  /-- Field of `Flash` with type `Prints E.I W`. See `ArithmeticIntersections.Patchwork.CameraEye.Flash.prod`, `ArithmeticIntersections.Patchwork.CameraEye.Flash.Shows`. -/
  prints : Prints E.I W

variable {E}

/-- In flash, `port` denotes `E.I.obj g.W`. See `ArithmeticIntersections.Patchwork.CameraEye.Good.port`, `ArithmeticIntersections.Patchwork.Camera.Bright.snapshot`. -/
abbrev Flash.port (g : E.Flash) := E.I.obj g.W

/-- In flash, `Shows` denotes `Template.Shows E.I S U g.W g.prints`. -/
abbrev Flash.Shows (g : E.Flash) (S : StudyOf p) (U : Region p) :=
  Template.Shows E.I S U g.W g.prints

variable (g : E.Flash)

/-- Data for flash with fields including `X`, `state`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.ink_sum`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan_post`. -/
structure Kit (A : Space D) where
  /-- Field of `Kit` with type `Space D`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan_post`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan_combine`. -/
  X : Space D
  /-- Field of `Kit` with type `Ground p → State E.q.data X.abc`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.panel`. -/
  state : Ground p → State E.q.data X.abc
  /-- Field of `Kit` with type `Ground p → X.abc → ℝ`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.prod`. -/
  score : Ground p → X.abc → ℝ
  /-- Field of `Kit` with type `X.abc → Bool`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.flag`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`. -/
  color : X.abc → Bool
  /-- Field of `Kit` with type `X.abc → Mor X.port g.port`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`. -/
  toPort : X.abc → Mor X.port g.port
  /-- Field of `Kit` with type `X.abc → Mor g.port X.port`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.prod`. -/
  back : X.abc → Mor g.port X.port
  /-- Field of `Kit` with type `X.abc → A.abc → Mor g.port A.port`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.post`. -/
  foot : X.abc → A.abc → Mor g.port A.port

namespace Kit

variable {g} {A : Space D} (k : Kit g A)

/-- In flash, `flag` denotes `if k.color i then m else aid _`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.still`. -/
def flag (i : k.X.abc) (m : Mor g.port g.port) :
    Mor g.port g.port :=
  if k.color i then m else aid _

/-- In flash, `panel` denotes `.of E.canvas k.X (k.score z) (k.state z)`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.interpolate`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.token_price`. -/
@[instance_reducible] def panel (z : Ground p) : Panel E.canvas :=
  .of E.canvas k.X (k.score z) (k.state z)

/-- In flash, `fan` denotes `fun i j => k.toPort i ≫ₐ k.flag i m ≫ₐ k.foot i j`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan_post`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.fan_combine`. -/
def fan (m : Mor g.port g.port) : Mat k.X A :=
  fun i j => k.toPort i ≫ₐ k.flag i m ≫ₐ k.foot i j

/-- In flash, `apron` denotes `⟨k.panel z, k.fan m⟩`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.ink_still`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.apron_post`. -/
@[instance_reducible] def apron (z : Ground p) (m : Mor g.port g.port) :
    Apron E.canvas A :=
  ⟨k.panel z, k.fan m⟩

/-- In flash, `ink` denotes `k.apron z '' g.prints z`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.ink_sum`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.ink_post`. -/
def ink (z : Ground p) : Set (Apron E.canvas A) :=
  k.apron z '' g.prints z

/-- In flash, `Active` denotes `∀ i, k.color i = true`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.ink_prod`, `ArithmeticIntersections.Patchwork.Camera.IsAtom`. -/
def Active := ∀ i, k.color i = true

/-- Conditions for flash with fields including `shows`, `ok`. See `ArithmeticIntersections.Patchwork.CameraEye.Kit.Valid.mono`, `ArithmeticIntersections.Patchwork.CameraEye.Kit.Valid.post`. -/
structure Valid (S : StudyOf p) (U : Region p) : Prop where
  shows : g.Shows S U
  ok : E.ok k.X.port
  cheap (i) : E.canvas.allows (k.toPort i) 0
  cheap' (i) : E.canvas.allows (k.back i) 0
  retract (i) : k.back i ≫ₐ k.toPort i = aid _
  harmonic (i) : HarmOn U (fun z => k.score z i)
  informed : E.cash.Informed S U (fun z => (k.state z).val)

end Kit
end CameraEye

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Patchwork

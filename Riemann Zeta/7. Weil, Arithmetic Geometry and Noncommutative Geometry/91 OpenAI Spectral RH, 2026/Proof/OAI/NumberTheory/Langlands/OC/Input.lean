-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.OCRealization
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithNeutral

/-!
# Expression trees on a register (Paper 1 existence)

Only biproducts of equal grades are permitted. The recursor
`Syntax.ind` computes definitionally with the constructors.

# Matrix actions on expression bundles

For Paper 1 existence, in extending integral graph data to all coordinates.

# The input of ordinary coordinates for existence

For Paper 1, Theorem `exist:prescribed`. This is
the input to the "integral graphs to arbitrary coordinates" step
following the realization theorem quoted there.

We ask for fewer properties than stated there (e.g., no prior generic
rank law for matrices). Generic realizations of integral matrices
must compose, tensor and satisfy the height bound. Scalar matrices
give arrows invertible generically when nonzero, and at a single
measured finite place satisfy the calibration law: graph specializes
to the first axis for a width bounded by scalar depth.

We only require these properties for integral matrices with bounds
at **all** indices, not just along the ultrafilter.

# Existence over one field (interface)

For Paper 1 `exist:prescribed`: the step from integral graphs with one
measured finite place to ordinary data over a given number field.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC


/-- Syntax tree in the construction of input. See `OC.Input.tensor`, `OC.Input.frac_tensor`. -/
inductive SyntaxTree : ℕ → Type
  | unit : SyntaxTree 0
  | reg : SyntaxTree 1
  | bip {j k} (x : SyntaxTree j) (y : SyntaxTree k) (h : j = k) : SyntaxTree (max j k)
  | tensor {j k} (x : SyntaxTree j) (y : SyntaxTree k) : SyntaxTree (j + k)

/-- Data for input with fields `grade`, `tree`. See `OC.Input.den`, `OC.Input.raw`. -/
structure Syntax where
  /-- Field of `Syntax` with type `ℕ`. See `OC.Syntax.room`, `OC.Syntax.card_basis`. -/
  grade : ℕ
  /-- Field of `Syntax` with type `SyntaxTree grade`. See `OC.Input.tensor`, `OC.Input.frac_tensor`. -/
  tree : SyntaxTree grade

namespace Syntax

/-- In input, `unit` denotes `⟨_,.unit⟩`. See `OC.Input.Host.lUnit`, `OC.Input.Host.rUnit`. -/
abbrev unit : Syntax := ⟨_,.unit⟩
/-- In input, `reg` denotes `⟨_,.reg⟩`. See `OC.Syntax.ind`, `ArithmeticIntersections.Sep.Song.reg`. -/
abbrev reg : Syntax := ⟨_,.reg⟩

/-- In input, `bip` denotes `⟨_, .bip x.tree y.tree h⟩`. See `ArithmeticIntersections.Sep.Read.Parsed.reads_fst`, `ArithmeticIntersections.Sep.Read.Parsed.reads_snd`. -/
abbrev bip (x y : Syntax) (h : x.grade = y.grade) : Syntax :=
  ⟨_, .bip x.tree y.tree h⟩

/-- In input, `tensor` denotes `⟨_, .tensor x.tree y.tree⟩`. See `OC.Input.tensor`, `OC.Input.frac_lUnit`. -/
abbrev tensor (x y : Syntax) : Syntax :=
  ⟨_, .tensor x.tree y.tree⟩

universe u

/-- Construction for input used in `OC.Syntax.bundle`, `OC.Syntax.spaceRaw`. -/
@[elab_as_elim]
abbrev ind {motive : Syntax → Sort u}
    (unit : motive .unit) (reg : motive .reg)
    (bip : ∀ x y h, motive x → motive y → motive (.bip x y h))
    (tensor : ∀ x y, motive x → motive y → motive (.tensor x y))
    (x) : motive x :=
  x.tree.rec (motive := fun _ t ↦ motive ⟨_,t⟩) unit reg
    (fun t u h ↦ bip ⟨_,t⟩ ⟨_,u⟩ h)
    (fun t u ↦ tensor ⟨_,t⟩ ⟨_,u⟩)

/-- In input, `spaceRaw` denotes `ind (.unit s) (.reg s) (fun _ _ _ ↦ Space.bip) (fun _ _ ↦ Space.tensor) x`. See `OC.Syntax.spaceRaw_grade`, `OC.Input.raw`. -/
abbrev spaceRaw (x : Syntax) (s : Scale) : Space s :=
  ind (.unit s) (.reg s) (fun _ _ _ ↦ Space.bip) (fun _ _ ↦ Space.tensor) x

lemma spaceRaw_grade (x : Syntax) (s : Scale) : (x.spaceRaw s).grade = x.grade := by
  induction x using ind with
  | unit | reg => rfl
  | bip _ _ _ hx hy => exact congrArg₂ max hx hy
  | tensor _ _ hx hy => exact congrArg₂ (· + ·) hx hy

/-- Evaluation in `Space`. Grade definitionally `x.grade`, commutes
definitionally with all the constructors. -/
abbrev space (x : Syntax) (s : Scale) : Space s where
  grade := x.grade
  basis := (x.spaceRaw s).basis
  fintype := (x.spaceRaw s).fintype
  bound := by rw [← spaceRaw_grade x s]; exact (x.spaceRaw s).bound

open ArithmeticIntersections

/-- Evaluation in bundles. -/
abbrev bundle (x : Syntax) {R : Arith} (B : R.Bundle) : R.Bundle :=
  ind R.unit B (fun _ _ _ a b ↦ a.bip b) (fun _ _ a b ↦ a.tensor b) x

end Syntax
end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections
open scoped Ac

/-- Data for input with fields `reg`, `map`. See `OC.SyntaxAction.obj`, `OC.Input.toSyntaxAction`. -/
structure SyntaxAction (s : Scale) (F : Type) (R : Arith) where
  /-- Field of `SyntaxAction` with type `R.Bundle`. See `OC.Input.smul`, `OC.Input.tensor`. -/
  reg : R.Bundle
  /-- Field of `SyntaxAction` with type `Syntax) :`. See `OC.Input.smul`, `OC.Input.agree`. -/
  map (A B : Syntax) :
    Mat (A.space s) (B.space s) F → Mor (A.bundle reg).gen (B.bundle reg).gen

variable {s : Scale} {F : Type} {R : Arith}

namespace SyntaxAction

variable (d : SyntaxAction s F R)

/-- In input, `obj` denotes `A.bundle d.reg`. See `OC.Input.smul`, `OC.Input.agree`. -/
abbrev obj (A : Syntax) := A.bundle d.reg

/-- Functoriality for a designated class of matrices (here applied to
integral and to admissible matrices). -/
structure Law [Semiring F] (ok : ∀ {X Y : Space s}, Mat X Y F → Prop) : Prop where
  congr {A B M N} : ok M → ok N → (∀ᶠ i in s.U, M i = N i) → d.map A B M = d.map A B N
  id (A) : d.map A A (.id _) = aid _
  add {A B M N} : ok M → ok N → d.map A B (M + N) = d.map A B M + d.map A B N
  seq {A B C M N} : ok M → ok N →
    d.map A C (M.seq N) = d.map A B M ≫ₐ d.map B C N
  tensor {A B A' B' M N} : ok M → ok N →
    d.map (.tensor A A') (.tensor B B') (M.tensor N) = d.map A B M ⊗ₐ d.map A' B' N
  braid (A B) : d.map (.tensor A B) (.tensor B A) (.braid _ _) =
    (tBraid (d.obj A).gen (d.obj B).gen).hom
  assoc (A B C) : d.map (.tensor (.tensor A B) C) (.tensor A (.tensor B C)) (.assoc _ _ _) =
    (tAssoc (d.obj A).gen (d.obj B).gen (d.obj C).gen).hom
  lUnit (A) : d.map (.tensor .unit A) A (.lUnit _) = (tLUnit (d.obj A).gen).hom
  rUnit (A) : d.map (.tensor A .unit) A (.rUnit _) = (tRUnit (d.obj A).gen).hom
  fst (A B h) : d.map (.bip A B h) A (.fst _ _) = bip.fst
  snd (A B h) : d.map (.bip A B h) B (.snd _ _) = bip.snd

end SyntaxAction
end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections _root_.NumberField

namespace Mat

variable {s : Scale} {F : LField} {X Y : Space s}

/-- Same-grade integral matrices under an archimedean size bound. -/
structure Under (M : Mat X Y F) (b : ℝ) : Prop where
  grade : X.grade = Y.grade
  nonneg : 0 ≤ b
  finite (i) (v : FinPlace F) (y x) : v.toPlace.abv (M i y x) ≤ 1
  infinite (i) (v : InfinitePlace F) (y x) : v (M i y x) ≤ Real.exp (b * s.K i)

/-- Integral and bounded. -/
def Integral (M : Mat X Y F) : Prop := ∃ b : ℝ, M.Under b

end Mat

/-- Data for input with fields including `v`, `place`. See `OC.Input.den`, `OC.Input.two`. -/
structure Input (s : Scale) (F : LField) (R : Arith) extends SyntaxAction s F R where
  /-- Field of `Input` with type `FinPlace F`. See `OC.Input.pole`. -/
  v : FinPlace F
  /-- Field of `Input` with type `R.Place`. See `OC.Input.pole_deg`, `OC.Input.data_pole`. -/
  place : R.Place
  weight : place.weight = v.toPlace.weight
  neutral : reg.Neutral
  rank : reg.rank = 1
  law : toSyntaxAction.Law Mat.Integral
  height {A B : Syntax} {M b} (h : Mat.Under M b) :
    ((-(A.bundle reg).rank * b : ℝ) : EReal) ≤
      ((A.bundle reg).bip (B.bundle reg)).d (map A B M).graph
  nonzero (z : s.ι → F) (h : (Mat.scalar z).Integral) (hne : ∀ᶠ i in s.U, z i ≠ 0) :
    (map .unit .unit (.scalar z)).IsIso
  calibrate (z : s.ι → F) (h : (Mat.scalar z).Integral) (t : ℝ) (ht : 0 < t)
      (bound : ∀ i, v.toPlace.abv (z i) ≤ Real.exp (-t * s.K i)) :
    place.spRat 0 t (R.unit.bip R.unit) (map .unit .unit (.scalar z)).graph =
      place.spRat 0 t (R.unit.bip R.unit) (Mor.graph 0)

end OAI.NumberTheory.Langlands.OC

namespace OAI.NumberTheory.Langlands.OC


open ArithmeticIntersections

/-- Conditions for input with fields `realize`. See `OC.fromInput`, `ArithmeticIntersections.Sep.Spin.field`. -/
class FromInput : Prop where
  realize {s : Scale} {F : LField} {R : Arith} [R.NeutralTensor] (i : Input s F R) :
    ∃ d : Data s R, d.Good F ∧ ∀ t, d.twist (.single s i.v.toPlace t) = i.place.twist t

end OAI.NumberTheory.Langlands.OC

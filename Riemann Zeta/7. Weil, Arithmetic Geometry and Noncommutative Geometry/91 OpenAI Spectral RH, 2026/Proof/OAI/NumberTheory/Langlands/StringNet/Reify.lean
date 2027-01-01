-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.NumberTheory.Langlands.StringNet.Under

/-!
# String tactic internals: reified form

Both sides inhabit one program. Objects carry *plans* for decomposition into
tensor/TFun expressions over atomic objects. They needn't be syntactically
explicit in input arrows. While parsing we solve first-order unification
constraints for these plans:

* morphism heads force constructors;
* composition, root equality and gate sharing force equalities.

This way the two sides (and each intermediate seam) interpret edge labels
consistently despite object aliases. Finally we fill any remaining *scalar*
pieces visible syntactically.
-/

public meta section

namespace OAI.NumberTheory.Langlands.StringNet.Reify

open Lean Meta

/-! Category and scoped-functor metadata. -/

/-- Data for reify with fields `u`, `val`. See `StringNet.Reify.cut`, `StringNet.Reify.clean`. -/
structure Cat where
  /-- Field of `Cat` with type `Level`. See `StringNet.Reify.Cat.semi`, `StringNet.Reify.Cat.listHead`. -/
  u : Level
  /-- Field of `Cat` with type `Expr`. See `StringNet.Reify.Cat.semi`, `StringNet.Reify.Cat.semiHead`. -/
  val : Expr
  /-- Field of `Cat` with type `Expr`. See `StringNet.Reify.Cat.semi`, `StringNet.Reify.Cat.tensorHead`. -/
  inst : Expr
  deriving Inhabited, BEq

/-- Construction for reify used in `StringNet.Reify.Cat.semiHead`, `StringNet.Reify.Fn.semiHead`. -/
def Cat.semi (c : Cat) : Expr :=
  mkApp2 (mkConst ``Tensor.toSemTensor [c.u]) c.val c.inst

/-- In reify, `tensorHead` denotes `mkApp2 (mkConst name [c.u]) c.val c.inst`. See `StringNet.Reify.Cat.one`, `StringNet.Reify.Cat.listHead`. -/
def Cat.tensorHead (c : Cat) (name : Name) : Expr :=
  mkApp2 (mkConst name [c.u]) c.val c.inst

/-- In reify, `semiHead` denotes `mkApp2 (mkConst name [c.u]) c.val c.semi`. See `StringNet.Reify.Cat.pair`, `StringNet.Reify.move`. -/
def Cat.semiHead (c : Cat) (name : Name) : Expr :=
  mkApp2 (mkConst name [c.u]) c.val c.semi

/-- In reify, `arrowHead` denotes `mkApp (mkConst name [c.u]) c.val`. See `StringNet.Reify.Cat.proj`, `StringNet.Reify.arrowProof`. -/
def Cat.arrowHead (c : Cat) (name : Name) : Expr :=
  mkApp (mkConst name [c.u]) c.val

/-- Construction for reify used in `StringNet.Reify.one`, `StringNet.Reify.Fn.one`. -/
def Cat.one (c : Cat) : Expr := c.tensorHead ``tUnit

/-- Construction for reify used in `StringNet.Reify.pair`, `StringNet.Reify.Fn.pair`. -/
def Cat.pair (c : Cat) (x y : Expr) : Expr := mkApp2 (c.semiHead ``SemTensor.tObj) x y

/-- Project the isomorphism.arrow, using endpoints in *base* orientation. -/
def Cat.proj (c : Cat) (x y a : Expr) (rev : Bool) : Expr :=
  mkApp3 (c.arrowHead (if rev then ``IsoA.inv else ``IsoA.hom)) x y a

/-- Data for reify with fields `src`, `tgt`. See `StringNet.Reify.map`, `StringNet.Reify.one`. -/
structure Fn where
  /-- Field of `Fn` with type `Cat`. See `StringNet.Reify.Fn.one`, `StringNet.Reify.Fn.pre`. -/
  src : Cat
  /-- Field of `Fn` with type `Cat`. See `StringNet.Reify.Fn.pre`, `StringNet.Reify.Fn.head`. -/
  tgt : Cat
  /-- Field of `Fn` with type `Expr`. See `StringNet.Reify.Fn.pre`, `StringNet.Reify.Fn.push`. -/
  val : Expr
  deriving Inhabited, BEq

namespace Fn

/-- Construction for reify used in `StringNet.Reify.reify`. -/
def root (c : Cat) : Fn := ⟨c, c, c.tensorHead ``TFun.id⟩

/-- Append inner functor to a stack. -/
def push (s f : Fn) : Fn :=
  ⟨f.src, s.tgt, mkAppN (mkConst ``TFun.seq [f.src.u, s.src.u, s.tgt.u])
    #[f.src.val, s.src.val, s.tgt.val, f.src.inst, s.src.inst, s.tgt.inst, f.val, s.val]⟩

private def head (f : Fn) (name : Name) : Expr :=
  mkApp2 (mkConst name [f.src.u, f.tgt.u]) f.src.val f.tgt.val

/-- In reify, `tensorHead` denotes `mkApp3 (f.head name) f.src.inst f.tgt.inst f.val`. See `StringNet.Reify.Fn.st`, `StringNet.Reify.move`. -/
def tensorHead (f : Fn) (name : Name) : Expr :=
  mkApp3 (f.head name) f.src.inst f.tgt.inst f.val

/-- Construction for reify used in `StringNet.Reify.Fn.semiHead`, `StringNet.Reify.structuralOrAtom`. -/
def st (f : Fn) : Expr := f.tensorHead ``TFun.toSTFun

/-- In reify, `semiHead` denotes `mkApp3 (f.head name) f.src.semi f.tgt.semi f.st`. See `StringNet.Reify.Fn.af`, `StringNet.Reify.move`. -/
def semiHead (f : Fn) (name : Name) : Expr :=
  mkApp3 (f.head name) f.src.semi f.tgt.semi f.st

/-- Construction for reify used in `StringNet.Reify.Fn.map`, `StringNet.Reify.Fn.obj`. -/
def af (f : Fn) : Expr := f.semiHead ``STFun.toAF

/-- Construction for reify used in `StringNet.Reify.Fn.wrap`, `StringNet.Reify.mapVar`. -/
def obj (f : Fn) (x : Expr) : Expr := mkApp2 (f.head ``AF.obj) f.af x

/-- Construction for reify in terms of `StringNet.Reify.Fn`, `StringNet.Reify.Fn.af`. -/
def map (f : Fn) (x y g : Expr) : Expr := mkApp4 (f.head ``AF.map) f.af x y g

end Fn

/-! Program form -/

/-- Construction for reify used in `StringNet.Reify.map`, `StringNet.Reify.one`. -/
abbrev Var := Nat      -- plan variable
/-- In reify, `InstrId` denotes `Nat`. See `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
abbrev InstrId := Nat
/-- Construction for reify used in `StringNet.Reify.clean`, `StringNet.Reify.graph`. -/
abbrev Color := Nat    -- atom index

/-- Split in the construction of reify. See `StringNet.Reify.fresh`, `StringNet.Reify.finish`. -/
inductive Split
  | hole
  | one
  | pair (x y : Var)
  | map (f : Fn) (x : Var)
  deriving Inhabited

/-- Data for reify with fields `scope`, `raw`. See `StringNet.Reify.pair`, `StringNet.Reify.shape`. -/
structure Shape where
  /-- Field of `Shape` with type `Fn`. See `StringNet.Reify.pair`, `StringNet.Reify.clean`. -/
  scope : Fn
  /-- Field of `Shape` with type `Expr`. See `StringNet.Reify.pair`, `StringNet.Reify.finish`. -/
  raw : Expr
  /-- Field of `Shape` with type `Split`. See `StringNet.Reify.finish`. -/
  split : Split
  deriving Inhabited

/-- Data for reify with fields `size`, `arity`. See `StringNet.Reify.clean`, `StringNet.Reify.prove`. -/
structure Plan extends Shape where
  /-- Field of `Plan` specifying size for reify. -/
  size : Nat  -- unfolded nodes
  /-- Field of `Plan` used in `StringNet.Reify.move`, `StringNet.Reify.clean`. -/
  arity : Nat -- wires
  deriving Inhabited

/-- Structural in the construction of reify. See `StringNet.Reify.move`, `StringNet.Reify.viaIso`. -/
inductive Structural
  | assoc (x y z : Var)
  | braid (x y : Var)
  | lunit (x : Var)
  | runit (x : Var)
  | mul (f : Fn) (x y : Var)
  | unit (f : Fn)
  deriving Inhabited

/-- Op in the construction of reify. See `StringNet.Reify.emit`, `StringNet.Reify.clean`. -/
inductive Op
  | id
  | atom (color : Color)
  | seq (a b : InstrId)
  | tensor (a b : InstrId)
  | map (f : Fn) (a : InstrId)
  | structural (rev : Bool) (data : Structural)
  deriving Inhabited

/-- Data for reify with fields `src`, `tgt`. See `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
structure Instr where
  /-- Field of `Instr` with type `Var`. See `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
  src : Var
  /-- Field of `Instr` with type `Var`. See `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
  tgt : Var
  /-- Field of `Instr` with type `Op`. See `StringNet.Reify.clean`. -/
  op : Op
  deriving Inhabited

/-- Data for reify with fields `src`, `tgt`. See `StringNet.Reify.clean`, `StringNet.Reify.reify`. -/
structure Atom where
  /-- Field of `Atom` with type `Var`. See `StringNet.Reify.emitAtom`, `StringNet.Reify.matchProgram`. -/
  src : Var
  /-- Field of `Atom` with type `Var`. See `StringNet.Reify.emitAtom`. -/
  tgt : Var
  /-- Field of `Atom` with type `Expr`. See `StringNet.Reify.clean`, `StringNet.Reify.emitAtom`. -/
  val : Expr
  deriving Inhabited

/-- Data for reify with fields including `plans`, `atoms`. See `StringNet.Reify.move`, `StringNet.Reify.clean`. -/
structure Program where
  /-- Field of `Program` with type `Array Plan`. See `StringNet.Reify.Program.plan`. -/
  plans : Array Plan
  /-- Field of `Program` with type `Array Atom`. See `StringNet.Reify.clean`, `StringNet.Reify.counts`. -/
  atoms : Array Atom
  /-- Field of `Program` with type `Array Instr`. See `StringNet.Reify.clean`, `StringNet.Reify.graph`. -/
  code : Array Instr
  /-- Field of `Program` with type `InstrId`. See `StringNet.Reify.clean`, `StringNet.Reify.prove`. -/
  left : InstrId
  /-- Field of `Program` with type `InstrId`. See `StringNet.Reify.prove`, `StringNet.Reify.matchProgram`. -/
  right : InstrId

/-! Reification state -/

/-- Data for reify with fields `funs`, `transparency`. See `StringNet.Reify.M`, `StringNet.Reify.map`. -/
structure Config where
  /-- Field of `Config` with type `Array Fn`. See `StringNet.Reify.hint?`. -/
  funs : Array Fn
  /-- For matching hints and identifying atoms -/
  transparency : TransparencyMode

/-- Data for reify with fields `parent`. See `StringNet.Reify.find`, `StringNet.Reify.link`. -/
structure Node extends Shape where
  /-- Field of `Node` with type `Var`. See `StringNet.Reify.find`. -/
  parent : Var
  deriving Inhabited

/-- Data for reify with fields `nodes`, `atoms`. See `StringNet.Reify.M`, `StringNet.Reify.map`. -/
structure State where
  /-- Field of `State` with type `Array Node`. See `StringNet.Reify.emit`, `StringNet.Reify.find`. -/
  nodes : Array Node := #[]
  /-- Field of `State` with type `Array Atom`. See `StringNet.Reify.emit`, `StringNet.Reify.link`. -/
  atoms : Array Atom := #[]
  /-- Field of `State` with type `Array Instr`. See `StringNet.Reify.emit`, `StringNet.Reify.link`. -/
  code : Array Instr := #[]

/-- In reify, `M` denotes `ReaderT Config (StateRefT State MetaM)`. See `StringNet.Reify.map`, `StringNet.Reify.one`. -/
abbrev M := ReaderT Config (StateRefT State MetaM)

/-- In reify, `shape` denotes `do return (← get).nodes[v]!.toShape`. See `StringNet.Reify.pair`, `StringNet.Reify.finish`. -/
def shape (v : Var) : M Shape := do return (← get).nodes[v]!.toShape

private def fresh (s : Fn) (x : Expr) (sp : Split) : M Var := do
  let v := (← get).nodes.size
  modify fun st => { st with nodes := st.nodes.push ⟨⟨s, x, sp⟩, v⟩ }
  return v

/-- In reify, `slot` denotes `fresh s x .hole`. See `StringNet.Reify.emitAtom`, `StringNet.Reify.identity`. -/
def slot (s : Fn) (x : Expr) : M Var := fresh s x .hole

/-- In reify, `one` denotes `fresh s s.src.one .one`. See `StringNet.Reify.structuralOrAtom`. -/
def one (s : Fn) : M Var := fresh s s.src.one .one

/-- In reify, `pair` denotes `do let a ← shape x fresh a.scope (a.scope.src.pair a.raw (← shape y).raw) (.pair x y)`. See `StringNet.Reify.tensor`, `StringNet.Reify.structuralOrAtom`. -/
def pair (x y : Var) : M Var := do
  let a ← shape x
  fresh a.scope (a.scope.src.pair a.raw (← shape y).raw) (.pair x y)

/-- In reify, `mapVar` denotes `do fresh s (f.obj (← shape x).raw) (.map f x)`. See `StringNet.Reify.map`, `StringNet.Reify.structuralOrAtom`. -/
def mapVar (s f : Fn) (x : Var) : M Var := do
  fresh s (f.obj (← shape x).raw) (.map f x)

private def link (v w : Var) : M Unit :=
  modify fun st => { st with nodes := st.nodes.modify v ({ · with parent := w }) }

private def find (v : Var) : M Var := do
  let mut x := v
  let mut trail := #[]
  repeat
    let p := (← get).nodes[x]!.parent
    if p == x then break
    trail := trail.push x
    x := p
  for y in trail do link y x
  return x

/-- Merge *before* descending. Thus mutually recursive constraints don't loop;
the occurs check is deferred to the final unfolding pass. -/
partial def unify (x y : Var) : M Unit := withIncRecDepth do
  let x ← find x
  let y ← find y
  if x == y then return
  let a ← shape x
  let b ← shape y
  unless a.scope == b.scope do throwError "internal scope mismatch"
  unless a.raw == b.raw || (← isDefEq a.raw b.raw) do
    throwError "wire objects not definitionally equal:{indentExpr a.raw}\nand{indentExpr b.raw}"
  match a.split, b.split with
  | .hole, _ => link x y
  | _, .hole => link y x
  | .one, .one => link x y
  | .pair i j, .pair k l =>
    link x y
    unify i k
    unify j l
  | .map f i, .map g j =>
    unless f == g do throwError "conflicting functor hints on{indentExpr a.raw}"
    link x y
    unify i j
  | _, _ =>
    throwError "conflicting decompositions of wire object{indentExpr a.raw}"

/-- In reify, `instr` denotes `do return (← get).code[id]!`. See `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
def instr (id : InstrId) : M Instr := do return (← get).code[id]!

/-- Construction for reify used in `StringNet.Reify.map`, `StringNet.Reify.seq`. -/
def emit (src tgt : Var) (op : Op) : M InstrId := do
  let i := (← get).code.size
  modify fun st => { st with code := st.code.push ⟨src, tgt, op⟩ }
  return i

/-- Construction for reify used in `StringNet.Reify.structuralOrAtom`. -/
def emitAtom (s : Fn) (x y g : Expr) : M InstrId := do
  let a ← slot s x
  let b ← slot s y
  let transparency := (← read).transparency
  for i in [: (← get).atoms.size] do
    let t := (← get).atoms[i]!
    if (← shape t.src).scope == s then
      if t.val == g || (← withTransparency transparency <| isDefEq t.val g) then
        unify t.src a
        unify t.tgt b
        return ← emit a b (.atom i)
  let i := (← get).atoms.size
  modify fun st => { st with atoms := st.atoms.push ⟨a, b, g⟩ }
  emit a b (.atom i)

/-- In reify, `head` denotes `e.consumeMData.headBeta.consumeMData`. See `StringNet.Reify.equalityProof`. -/
def head (e : Expr) : Expr := e.consumeMData.headBeta.consumeMData

/-- In reify, `same` denotes `if a == b then pure true else isDefEq a b`. See `StringNet.Reify.hint?`, `StringNet.Reify.category`. -/
def same (a b : Expr) : MetaM Bool :=
  if a == b then pure true else isDefEq a b

/-- Match a functor head (at the chosen projection) and ensure we can use
the hint at the current scope. -/
def hint? (s : Fn) (src raw : Expr) (proj : Fn → Expr) : M (Option Fn) := do
  let cfg ← read
  for f in cfg.funs do
    if ← withTransparency cfg.transparency (same raw (proj f)) then
      if (← same f.src.val src) && (← same f.tgt.val s.src.val) &&
          (← same f.tgt.inst s.src.inst) then
        return some { f with tgt := s.src }
  return none

/-- Fill a syntactically scalar shape. -/
private partial def scalar? (s : Fn) (x : Expr) : M (Option Var) := withIncRecDepth do
  checkSystem "strings"
  let unit? c inst : M (Option Var) := do
    if (← same s.src.val c) && (← same s.src.inst inst) then
      return some (← one s)
    return none
  match_expr head x with
  | tUnit c inst => unit? c inst
  | Tensor.tUnit c inst => unit? c inst
  | SemTensor.tObj c inst a b =>
    if (← same s.src.val c) && (← same s.src.semi inst) then
      let some i ← scalar? s a | return none
      let some j ← scalar? s b | return none
      return some (← pair i j)
    return none
  | AF.obj src tgt g a =>
    if let some f ← hint? s src g Fn.af then
      if ← same tgt s.src.val then
        let some i ← scalar? (s.push f) a | return none
        return some (← mapVar s f i)
    return none
  | _ => return none

private inductive Cache
  | todo
  | visiting
  | done (p : Plan)

private instance : Inhabited Cache := ⟨.todo⟩

private partial def solve (v : Var) : StateT (Array Cache) M Plan := Meta.withIncRecDepth do
  let v ← find v
  let a ← shape v
  match (← get)[v]! with
  | .done p => return p
  | .visiting => throwError "cyclic decomposition of wire object{indentExpr a.raw}"
  | .todo =>
    modify (·.set! v .visiting)
    let c := a.scope.src
    let (raw, size, arity) ← match a.split with
      | .hole => pure (a.raw, 1, 1)
      | .one => pure (c.one, 1, 0)
      | .pair x y =>
        let p ← solve x
        let q ← solve y
        pure (c.pair p.raw q.raw, p.size + q.size + 1, p.arity + q.arity)
      | .map f x =>
        let p ← solve x
        pure (f.obj p.raw, p.size + 1, p.arity)
    if size > 20000 then throwError "wire decomposition too large"
    let p : Plan := ⟨{ a with raw := raw }, size, arity⟩
    modify (·.set! v (.done p))
    return p

/-- Construction for reify used in `StringNet.Reify.reify`. -/
def finish (left right : InstrId) : M Program := do
  let l ← instr left
  let r ← instr right
  unify l.src r.src
  unify l.tgt r.tgt
  for v in [: (← get).nodes.size] do
    if let .hole := (← shape (← find v)).split then
      let a ← shape v
      if let some w ← scalar? a.scope a.raw then unify v w
  let n := (← get).nodes.size
  let plans ← ((Array.range n).mapM solve).run' (.replicate n .todo)
  return ⟨plans, (← get).atoms, (← get).code, left, right⟩

end OAI.NumberTheory.Langlands.StringNet.Reify

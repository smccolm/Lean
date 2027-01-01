-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Shrink.Links
public import OAI.Geometry.Langlands.EF.Shrink.Output
public import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Planning scripts for page-form expressions

Pure mathematics. Compositional way of writing the terminal page contraction sums
in the shrink proof.
-/

@[expose] public noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Planner

open Page Filter

/-- State space with coarse and fine components. -/
structure Bank (s : Scale) where
  /-- Field of `Bank` with type `Type`. See `EF.Shrink.Planner.cheap`, `EF.Shrink.Motion.Poll.pass_iff`. -/
  Γ : Type
  /-- Field of `Bank` with type `Type`. See `EF.Shrink.Planner.cheap`, `EF.Shrink.Planner.Step.Cheap`. -/
  B : Type
  [bits : Bits B]
  /-- Field of `Bank` with type `Γ → B`. See `EF.Shrink.Planner.cheap`, `EF.Shrink.Planner.Step.Cheap`. -/
  enc : Γ → B
  /-- Field of `Bank` with type `Type`. See `EF.Shrink.Motion.Poll.good`, `EF.Shrink.Motion.Poll.pass_iff`. -/
  X : Type
  [fin : Fintype X]

attribute [instance] Bank.bits Bank.fin

/-- Construction for api used in `EF.Shrink.Planner.Pack.get`, `EF.Shrink.Planner.Pack.pin`. -/
def Bank.init (s : Scale) : Bank s where
  Γ := s.Cost
  B := s.Cost
  enc := id
  X := Unit

variable {s : Scale}

/-- In api, `State` denotes `a.Γ × (Cell s → a.X)`. See `EF.Shrink.Motion.Poll.op`, `EF.Shrink.Planner.prepend`. -/
abbrev Bank.State (a : Bank s) := a.Γ × (Cell s → a.X)

/-- In api, `initial` denotes `(j₀, fun _ => ())`. See `EF.Shrink.Planner.Pack.eval`, `EF.Shrink.Planner.Pack.table_eq`. -/
def initial (j₀ : s.Cost) : (Bank.init s).State := (j₀, fun _ => ())

/-- In api, `LinkCode` denotes `Node s → S → BitVec (s.h^2) × (S → Bool) × Row s`. See `EF.Shrink.Planner.cheap`, `EF.Shrink.Planner.merge_tc`. -/
abbrev LinkCode (s : Scale) (S : Type) :=
  Node s → S → BitVec (s.h^2) × (S → Bool) × Row s

/-- In api, `PinCode` denotes `Node s → P → Bool × BitVec (s.h^2) × Row s`. See `EF.Shrink.Planner.cheap`, `EF.Shrink.Planner.Pack.raw_tc`. -/
abbrev PinCode (s : Scale) (P : Type) :=
  Node s → P → Bool × BitVec (s.h^2) × Row s

open scoped Classical in
/-- Construction for api used in `EF.Shrink.Planner.Pack.head_eq`, `EF.Shrink.Planner.merge_encode`. -/
def encodeLinks {S : Type} (l : Links s S) : LinkCode s S :=
  fun v i =>
    let x := l.pull (v, i)
    (.ofNat _ x.1.val, fun j => decide (x.2 = j), l.mask (v, i))

/-- Construction for api used in `EF.Shrink.Planner.Pack.head_eq`, `EF.Shrink.Planner.Pack.raw_field`. -/
def encodePins {p : ℕ} {P : Type} (a : Pins s p P) : PinCode s P :=
  fun v i =>
    let q := a.addr (v, i)
    (q.isSome, .ofNat _ ((q.map Fin.val).getD 0), a.mask (v, i))

/-- Relative functional tensor. The given output is realized on encoded inputs. -/
def Via {Γ U V : Type} [Bits U] [Bits V] (enc : Γ → U) (n : ℕ) (f : Γ → V) : Prop :=
  ∃ t : U → V, TC n t ∧ ∀ a, t (enc a) = f a

/-- Transition. Coarse label updated from common index `D`. Fine labels
and witnesses at cell resolution audited by one rule after coupling. -/
structure Step (a b : Bank s) where
  /-- Field of `Step` with type `Type`. See `EF.Shrink.Planner.Step.pass_iff`, `EF.Shrink.Motion.Poll.pass_iff`. -/
  D : Type
  [coinBits : Bits D]
  [coinFin : Fintype D]
  /-- Field of `Step` with type `Type`. See `EF.Shrink.Planner.Step.cons_tab`, `EF.Shrink.Planner.Step.pass_iff`. -/
  C : Type
  [witnessFin : Fintype C]
  /-- Field of `Step` with type `Type`. See `EF.Shrink.Planner.Step.cons_tab`, `EF.Shrink.Planner.Step.cons`. -/
  S : Type
  [slotFin : Fintype S]
  /-- Field of `Step` with type `Type`. See `EF.Shrink.Planner.Step.cons_tab`, `EF.Shrink.Planner.Step.cons`. -/
  T : Type
  [tagBits : Bits T]
  /-- Field of `Step` with type `a.Γ → D → Bool`. See `EF.Shrink.Planner.Step.pass_iff`, `EF.Shrink.Planner.Step.cons`. -/
  ok : a.Γ → D → Bool
  /-- Field of `Step` with type `a.Γ → D → b.Γ`. See `EF.Shrink.Planner.Step.cons`, `EF.Shrink.Planner.Step.dest`. -/
  next : a.Γ → D → b.Γ
  /-- Field of `Step` with type `a.Γ → D → Node s → T`. See `EF.Shrink.Planner.Step.cons`, `EF.Shrink.Planner.Step.check`. -/
  tag : a.Γ → D → Node s → T
  /-- Field of `Step` with type `a.Γ → D → Links s S`. See `EF.Shrink.Planner.Step.cons`, `EF.Shrink.Planner.Step.check`. -/
  links : a.Γ → D → Links s S
  /-- Field of `Step` with type `T → Row s → (a.X × C × b.X) → (S → a.X × C × b.X) → Prop`. See `EF.Shrink.Planner.Step.cons_tab`, `EF.Shrink.Planner.Step.Valid`. -/
  audit : T → Row s → (a.X × C × b.X) → (S → a.X × C × b.X) → Prop

attribute [instance] Step.coinBits Step.coinFin Step.witnessFin Step.slotFin Step.tagBits

variable {a b : Bank s}

namespace Step

variable (u : Step a b)

/-- In api, `coarse` denotes `(u.ok x.1 x.2, b.enc (u.next x.1 x.2), u.tag x.1 x.2, encodeLinks (u.links x.1 x.2))`. See `EF.Shrink.Planner.Step.Cheap`. -/
def coarse (x : a.Γ × u.D) :
    Bool × b.B × (Node s → u.T) × LinkCode s u.S :=
  (u.ok x.1 x.2, b.enc (u.next x.1 x.2), u.tag x.1 x.2, encodeLinks (u.links x.1 x.2))

/-- In api, `Cheap` denotes `Via (fun x => (a.enc x.1, x.2)) n u.coarse`. See `EF.Shrink.Motion.Poll.good`. -/
def Cheap (n : ℕ) : Prop :=
  Via (fun x => (a.enc x.1, x.2)) n u.coarse

/-- Conditions for api with fields including `coin`, `source`. See `EF.Shrink.Planner.Step.codec`, `EF.Shrink.Planner.cheap`. -/
structure Good : Prop where
  coin : width u.D ≤ s.tiny 80
  source : Fintype.card a.X ≤ 2^(s.b^6)
  target : Fintype.card b.X ≤ 2^(s.b^6)
  witness : Fintype.card u.C ≤ 2^(s.b^6)
  slot : Fintype.card u.S ≤ s.b^6
  tag : width u.T ≤ s.b^6
  cheap : u.Cheap (s.tiny 80)

/-- In api, `Choice` denotes `u.D × (Cell s → u.C) × (Cell s → b.X)`. See `EF.Shrink.Planner.Step.pass_iff`, `EF.Shrink.Planner.Step.row_embed`. -/
abbrev Choice := u.D × (Cell s → u.C) × (Cell s → b.X)

/-- In api, `dest` denotes `(u.next x.1 q.1, q.2.2)`. See `EF.Shrink.Planner.Step.row_embed`, `EF.Shrink.Planner.Step.term_embed`. -/
def dest (x : a.State) (q : u.Choice) : b.State :=
  (u.next x.1 q.1, q.2.2)

/-- Predicate for api used in `EF.Shrink.Planner.Step.pass`. -/
def rawPass (γ : a.Γ) (δ : u.D) (y : Cell s → a.X × u.C × b.X) : Prop :=
  u.ok γ δ ∧ ∀ c : Cell s, u.audit (u.tag γ δ c.1) c.2 (y c)
    (fun i => y ((u.links γ δ).src (c, i)).1)

/-- In api, `pass` denotes `u.rawPass x.1 q.1 (fun c => (x.2 c, q.2.1 c, q.2.2 c))`. See `EF.Shrink.Planner.Step.pass_iff`, `EF.Shrink.Planner.Step.term_embed`. -/
def pass (x : a.State) (q : u.Choice) : Prop :=
  u.rawPass x.1 q.1 (fun c => (x.2 c, q.2.1 c, q.2.2 c))

open scoped Classical in
/-- In api, `op` denotes `∑ q : u.Choice, if u.pass x q then F (u.dest x q) else 0`. See `EF.Shrink.Planner.Step.cons_eval`, `EF.Shrink.Motion.Poll.op`. -/
def op (F : b.State → ℚ) (x : a.State) : ℚ :=
  ∑ q : u.Choice, if u.pass x q then F (u.dest x q) else 0

end Step

/-- In api, `Op` denotes `(b.State → ℚ) → (a.State → ℚ)`. See `EF.Shrink.Planner.prepend`, `EF.Shrink.Planner.normal_form`. -/
abbrev Op (a b : Bank s) := (b.State → ℚ) → (a.State → ℚ)

/-- An expression in transition form. -/
inductive Script : (a b : Bank s) → ℕ → Op a b → Prop where
  | refl (a : Bank s) : Script a a 0 (id : Op a a)
  | step {a b : Bank s} (u : Step a b) (good : u.Good) : Script a b 1 u.op
  | comp {a b c : Bank s} {l m : ℕ} {u : Op a b} {v : Op b c}
      (first : Script a b l u) (second : Script b c m v) : Script a c (l + m) (u ∘ v : Op a c)

/-- End rule at packet pin count `p`. -/
structure Terminal (a : Bank s) (p : ℕ) where
  /-- Field of `Terminal` with type `ℕ`. See `EF.Shrink.Planner.Terminal.total`, `EF.Shrink.Planner.Terminal.coarse`. -/
  d : ℕ
  /-- Field of `Terminal` with type `Type`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.finish`. -/
  P : Type
  [pinFin : Fintype P]
  /-- Field of `Terminal` with type `Type`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.normal`. -/
  T : Type
  [tagBits : Bits T]
  /-- Field of `Terminal` with type `a.Γ → Bool`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.finish`. -/
  ok : a.Γ → Bool
  /-- Field of `Terminal` with type `a.Γ → s.Cost`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.finish`. -/
  j : a.Γ → s.Cost
  /-- Field of `Terminal` with type `a.Γ → Node s → T`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.normal`. -/
  tag : a.Γ → Node s → T
  /-- Field of `Terminal` with type `a.Γ → Links s (Fin d)`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.finish`. -/
  links : a.Γ → Links s (Fin d)
  /-- Field of `Terminal` with type `a.Γ → Pins s p P`. See `EF.Shrink.Planner.Terminal.coarse`, `EF.Shrink.Planner.Terminal.finish`. -/
  pins : a.Γ → Pins s p P
  /-- Field of `Terminal` with type `T → Row s → a.X → Fin d → ℕ`. See `EF.Shrink.Planner.Terminal.normal`, `EF.Shrink.Planner.Terminal.widths`. -/
  w : T → Row s → a.X → Fin d → ℕ
  /-- Field of `Terminal` with type `T → Row s → a.X → (P → Wire) → Table d`. See `EF.Shrink.Planner.Terminal.normal`, `EF.Shrink.Planner.Terminal.tables`. -/
  tab : T → Row s → a.X → (P → Wire) → Table d

attribute [instance] Terminal.pinFin Terminal.tagBits

variable {p : ℕ}

namespace Terminal

variable (t : Terminal a p)

/-- In api, `coarse` denotes `(t.ok γ, t.j γ, t.tag γ, encodeLinks (t.links γ), encodePins (t.pins γ))`. -/
def coarse (γ : a.Γ) :
    Bool × s.Cost × (Node s → t.T) × LinkCode s (Fin t.d) × PinCode s t.P :=
  (t.ok γ, t.j γ, t.tag γ, encodeLinks (t.links γ), encodePins (t.pins γ))

/-- Conditions for api with fields including `slot`, `pin`. See `EF.Shrink.Planner.Terminal.normal_eval`, `EF.Shrink.Planner.Terminal.normal_good`. -/
structure Good (k : ℕ) : Prop where
  slot : t.d ≤ s.b^6
  pin : Fintype.card t.P ≤ s.b^6
  tag : width t.T ≤ s.b^6
  cheap : Via a.enc (s.tiny 80) t.coarse
  support : ∀ γ, t.ok γ → (s.exp (t.j γ)).natAbs ≤ k
  widths : ∀ key r x i, t.w key r x i ≤ s.b^80
  tables : ∀ key r x z o i, |t.tab key r x z o i| ≤ 1

/-- In api, `widths` denotes `t.w (t.tag x.1 v.1.1) v.1.2 (x.2 v.1) v.2`. See `EF.Shrink.Planner.Terminal.total`, `EF.Shrink.Planner.Terminal.finish`. -/
def widths (x : a.State) (v : Cell s × Fin t.d) : ℕ :=
  t.w (t.tag x.1 v.1.1) v.1.2 (x.2 v.1) v.2

/-- In api, `tables` denotes `t.tab (t.tag x.1 c.1) c.2 (x.2 c)`. See `EF.Shrink.Planner.Terminal.finish`. -/
def tables (x : a.State) (c : Cell s) : (t.P → Wire) → Table t.d :=
  t.tab (t.tag x.1 c.1) c.2 (x.2 c)

/-- In api, `total` denotes `∑ v, t.widths x v`. See `EF.Shrink.Planner.Terminal.finish`. -/
def total (x : a.State) : ℕ := ∑ v, t.widths x v

/-- Construction for api used in `EF.Shrink.Planner.Terminal.normal_eval`, `EF.Shrink.Planner.normal_form`. -/
def finish (low : ℕ) (z : Fin p → Packet s) (x : a.State) : ℚ :=
  if t.ok x.1 ∧ t.total x ≤ low then
    2 ^ s.exp (t.j x.1) *
      (terminalTensor (t.links x.1) (t.pins x.1) (t.widths x) (t.tables x) z : ℚ)
  else 0

end Terminal

/-- Conditions for api with fields `output`, `branches`. See `EF.Shrink.Planner.Claim`. -/
structure At (s : Scale) (m : ℕ) : Prop where
  output {p k l : ℕ} {a : Bank s} {u : Op (Bank.init s) a} (t : Terminal a p)
      (script : Script (Bank.init s) a l u) (good : t.Good k)
      (pins : p ≤ s.e) (len : l ≤ s.t) :
    ∃ o : Output s, o.Good p (s.e / 2^m) k ∧ ∀ j₀ z,
      o.eval j₀ z = u (t.finish (s.e / 2^(m+1)) z) (initial j₀)
  branches {a b : Bank s} (u : Step a b) (good : u.Good) :
    Fintype.card u.Choice ≤ 2^(s.e / s.b^4)

/-- In api, `Claim` denotes `∀ L : ℕ, 100 ≤ L → ∀ m : ℕ, ∀ᶠ n in atTop, At ⟨L, n⟩ m`. -/
def Claim : Prop :=
  ∀ L : ℕ, 100 ≤ L → ∀ m : ℕ, ∀ᶠ n in atTop, At ⟨L, n⟩ m

end OAI.Geometry.Langlands.EF.Shrink.Planner

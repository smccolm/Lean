-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Scale
public import OAI.Geometry.Langlands.EF.Word
public import OAI.Geometry.Langlands.EF.Bit
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Page tensor format

External interface from Shrink to Assembly.
Pages share one ternary dictionary indexed by a key, row and short strings (cords).
Pins accessed once, internal edges twice. Edge widths add up **across rows**;
no fixed widths prescribed per row.
-/

@[expose] public section
noncomputable section

namespace OAI.Geometry.Langlands.EF.Page

variable (s : Scale)

/-- In page, `pages` denotes `s.e / (s.P * s.b^20)`. See `EF.Glue.compile_tv`, `EF.Shrink.Planner.cheap`. -/
def pages : ℕ := s.e / (s.P * s.b^20)
/-- In page, `ports` denotes `s.b^12`. See `EF.Glue.compile_tv`, `EF.Assembly.Slot.requests`. -/
def ports : ℕ := s.b^12
/-- In page, `edges` denotes `pages s * ports s`. See `EF.Glue.compile_tv`, `EF.Shrink.Planner.Pack.each_tc`. -/
def edges : ℕ := pages s * ports s

/-- In page, `Node` denotes `Fin (pages s)`. See `EF.Page.matching`, `EF.Glue.compile_tv`. -/
abbrev Node := Fin (pages s)
/-- In page, `Port` denotes `Fin (ports s)`. See `EF.Page.matching`, `EF.Glue.compile_tv`. -/
abbrev Port := Fin (ports s)
/-- In page, `Row` denotes `Face (s.n^4)`. See `EF.Page.rnil_of`, `EF.Glue.compile_tv`. -/
abbrev Row := Face (s.n^4)
/-- In page, `Key` denotes `BitVec (ports s)`. See `EF.Glue.compile_tv`, `EF.Assembly.Slot.requests`. -/
abbrev Key := BitVec (ports s)
/-- In page, `Edge` denotes `Fin (edges s)`. See `EF.Glue.compile_tv`, `EF.Shrink.Planner.Pack.get`. -/
abbrev Edge := Fin (edges s)

/-- A port source, independent of row. -/
inductive Source (s : Scale) (p : ℕ) where
  | empty
  | pin (q : Fin p)
  | tap (e : Edge s) (side : Bool)

/-- Variable-length string. -/
abbrev Cord := Σ n, Fin n → Bool

/-- In page, `RString` denotes `Σ n : Fin (s.b^80 + 1), Fin n.val → Bool`. See `EF.Page.rnil_of`, `EF.Assembly.Bus.contract_eq`. -/
abbrev RString := Σ n : Fin (s.b^80 + 1), Fin n.val → Bool
/-- In page, `Packet` denotes `Row s → Fin s.f → Bool`. See `EF.Page.matching`, `EF.Shrink.Placed.tensor`. -/
abbrev Packet := Row s → Fin s.f → Bool

/-- Descriptor (product Bits encoding). Per port:
`(active, isEdge, index, edgeEnd, xorMask)`. -/
abbrev Desc :=
  (Node s → Key s × (Port s → Bool × Bool × BitVec (s.h^2) × Bool × Row s)) ×
    (Edge s → BitVec (s.h^2))

/-- Data for page with fields `read`, `small`. See `EF.Page.matching`, `EF.Assembly.Slot.Note.small`. -/
structure Dict where
  /-- Field of `Dict` with type `Key s → Row s → (Port s → Cord) → ℤ`. See `EF.Assembly.Bus.part`, `EF.Page.Desc.contract`. -/
  read : Key s → Row s → (Port s → Cord) → ℤ
  small : ∀ k r a, |read k r a| ≤ 1

variable {s : Scale}

/-- In page, `key` denotes `(g.1 v).1`. See `EF.Page.Desc.contract`, `EF.Assembly.Bus.part`. -/
def Desc.key (g : Desc s) (v : Node s) : Key s := (g.1 v).1

/-- In page, `mask` denotes `((g.1 v).2 i).2.2.2.2`. See `EF.Page.Desc.contract`, `EF.Assembly.Bus.part`. -/
def Desc.mask (g : Desc s) (v : Node s) (i : Port s) : Row s :=
  ((g.1 v).2 i).2.2.2.2

/-- In page, `len` denotes `(g.2 e).toNat`. See `EF.Shrink.Planner.Pack.len_tag`, `EF.Shrink.Planner.Pack.each_iff`. -/
def Desc.len (g : Desc s) (e : Edge s) : ℕ := (g.2 e).toNat

/-- Construction for page used in `EF.Shrink.Planner.Pack.pin`, `EF.Shrink.Planner.Pack.tap`. -/
def Desc.src (g : Desc s) (p : ℕ) (v : Node s) (i : Port s) : Source s p :=
  let (active, isEdge, n, side, _) := (g.1 v).2 i
  if !active then .empty
  else if isEdge then
    if h : n.toNat < edges s then .tap ⟨_, h⟩ side else .empty
  else
    if h : n.toNat < p then .pin ⟨_, h⟩ else .empty

/-- At most one use of each packet; exactly twice for positive-length edges. -/
structure Desc.Valid (g : Desc s) (p budget : ℕ) : Prop where
  small (e : Edge s) : g.len e ≤ s.P * s.b^80
  total : ∑ᶠ e, g.len e ≤ budget
  pin (q : Fin p) (x y : Node s × Port s) :
    g.src p x.1 x.2 = .pin q → g.src p y.1 y.2 = .pin q → x = y
  tap (e : Edge s) (side : Bool) (h : 0 < g.len e) :
    ∃! x : Node s × Port s, g.src p x.1 x.2 = .tap e side

/-- Construction for page used in `EF.Assembly.Bus.Rel.port_eq`, `EF.Page.Desc.contract`. -/
def Source.cord {p : ℕ} (z : Fin p → Packet s) (x : Edge s → Row s → RString s)
    (r : Row s) : Source s p → Cord
  | .empty => ⟨0, fun _ => false⟩
  | .pin q => ⟨s.f, z q r⟩
  | .tap e _ => ⟨(x e r).1.val, (x e r).2⟩

/-- In page, `matchLens` denotes `∀ e, ∑ᶠ r, (x e r).1.val = g.len e`. See `EF.Assembly.Bus.exists_bus`, `EF.Assembly.Bus.contract_eq`. -/
def Desc.matchLens (g : Desc s) (x : Edge s → Row s → RString s) : Prop :=
  ∀ e, ∑ᶠ r, (x e r).1.val = g.len e

open scoped Classical in
/-- Construction for page used in `EF.Page.matching`, `EF.Assembly.Bus.part_contract`. -/
def Desc.contract (g : Desc s) (d : Dict s) {p : ℕ} (z : Fin p → Packet s) : ℤ :=
  ∑ᶠ x, if g.matchLens x then
    ∏ᶠ v, ∏ᶠ r, d.read (g.key v) r (fun i => (g.src p v i).cord z x (r + g.mask v i))
  else 0

/-- A common bundling over lanes, and an enumeration of all packets. -/
structure Layout (s : Scale) (α : Type) [Bits α] where
  /-- Field of `Layout` with type `ℕ`. See `EF.Page.Layout.pins`, `EF.Shrink.Seed.pack`. -/
  high : ℕ
  /-- Field of `Layout` with type `ℕ`. See `EF.Glue.assemble`, `EF.Shrink.Seed.packet_read`. -/
  count : ℕ
  /-- Field of `Layout` with type `Fin high × Row s × Fin s.f ≃ s.Lane`. See `EF.Page.Layout.pins`, `EF.Assembly.Outer.Layout.lane`. -/
  lane : Fin high × Row s × Fin s.f ≃ s.Lane
  /-- Field of `Layout` with type `Fin count ≃ pos α × Fin high`. See `EF.Page.Layout.pins`, `EF.Shrink.Seed.pack`. -/
  packet : Fin count ≃ pos α × Fin high

variable {α : Type} [Bits α]

/-- In page, `pins` denotes `fun q r f => bits (z (l.lane ((l.packet q).2, r, f))) (l.packet q).1`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.read_pin`. -/
def Layout.pins (l : Layout s α) (z : s.Lane → α) : Fin l.count → Packet s :=
  fun q r f => bits (z (l.lane ((l.packet q).2, r, f))) (l.packet q).1

/-- In page, `eval` denotes `g.contract d (l.pins z)`. See `EF.Assembly.Kit.good_of_simulation`. -/
def Layout.eval (l : Layout s α) (d : Dict s) (g : Desc s) (z : s.Lane → α) : ℤ :=
  g.contract d (l.pins z)

end OAI.Geometry.Langlands.EF.Page

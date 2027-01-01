-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module
public import OAI.Geometry.Langlands.EF.Assembly.Slot
public import OAI.Geometry.Langlands.EF.Assembly.Outer
public import OAI.Geometry.Langlands.EF.TCGrid.Defs

/-!
# Placement API

A manifest describes all page chunk demands by bin positions.
Ask for packing into worker slots given the bin addressing layout.
-/

@[expose] public section
noncomputable section
namespace OAI.Geometry.Langlands.EF.Assembly

open Page Slot Outer

variable {s : Scale} {m p B : ℕ} {g : TCGrid}

/-- In manifest, `high` denotes `classes s - 1`. See `EF.Assembly.FullAsk`, `EF.Assembly.maxSize`. -/
def high (s : Scale) := classes s - 1
/-- In manifest, `maxSize` denotes `size s (high s)`. See `EF.Assembly.Ticket`, `EF.Assembly.Manifest.read`. -/
def maxSize (s : Scale) := size s (high s)
/-- In manifest, `Ticket` denotes `Node s × Fin (maxSize s)`. See `EF.Assembly.Manifest.bin`, `EF.Assembly.Manifest.col`. -/
abbrev Ticket (s : Scale) := Node s × Fin (maxSize s)
/-- In manifest, `Shelf` denotes `Workers s × Id s`. See `EF.Assembly.Placement`, `EF.Assembly.Packing.ask`. -/
abbrev Shelf (s : Scale) := Workers s × Id s
/-- In manifest, `Cell` denotes `Fin B × Fin (src s)`. See `EF.Assembly.Manifest.bin`, `EF.Assembly.Manifest.col`. -/
abbrev Cell (s : Scale) (B : ℕ) := Fin B × Fin (src s)

/-- Data for manifest with fields `demand`, `header`. See `EF.Assembly.Dispatch`, `EF.Assembly.Placement`. -/
structure Manifest (s : Scale) (B : ℕ) where
  /-- Field of `Manifest` with type `Node s → ℕ`. -/
  demand : Node s → ℕ
  /-- Field of `Manifest` with type `Node s → Meta s`. -/
  header : Node s → Meta s
  /-- Field of `Manifest` with type `Ticket s → Option (Cell s B)`. See `EF.Assembly.Manifest.bin`, `EF.Assembly.Manifest.col`. -/
  ticket : Ticket s → Option (Cell s B)

namespace Manifest

variable (u : Manifest s B)

/-- Conditions for manifest with fields including `fits`, `total`. -/
structure Valid : Prop where
  fits (v : Node s) : size s 0 ≤ u.demand v ∧ u.demand v ≤ maxSize s
  total (v) : (u.header v).total ≤ u.demand v
  modes (v i w) : (u.header v).mode i = .edge w → w ≤ s.P * s.b^80
  active (x) : (u.ticket x).isSome = decide (x.2.val < u.demand x.1)
  unique (x y c) : u.ticket x = some c → u.ticket y = some c → x = y

/-- Construction for manifest in terms of `EF.Scale`, `EF.Assembly.Manifest`. -/
def bin (x : Ticket s) : ℕ :=
  match u.ticket x with
  | some c => c.1.val
  | none => B

/-- Construction for manifest in terms of `EF.Scale`, `EF.Assembly.Manifest`. -/
def col (x : Ticket s) : ℕ :=
  match u.ticket x with
  | some c => c.2.val
  | none => 0

/-- In manifest, `read` denotes `if h : k < maxSize s then u.ticket (v,⟨k,h⟩) else none`. See `EF.Assembly.Manifest.buffer`. -/
def read (v : Node s) (k : ℕ) : Option (Cell s B) :=
  if h : k < maxSize s then u.ticket (v,⟨k,h⟩) else none

end Manifest

variable {γ X : Type} [Bits X]

/-- Conditions for manifest with fields including `valid`, `demand`. See `EF.Assembly.Dispatch`, `EF.Assembly.Placement`. -/
structure Stamped (g : TCGrid) (enc : γ → X) (u : γ → Manifest s B) : Prop where
  valid (a) : (u a).Valid
  demand : g.Col enc 100000000 (fun a => (u a).demand)
  header : g.Has enc 100000000 (fun a => (u a).header)
  bin : g.Col enc 100000000 (fun a => (u a).bin)
  col : g.Col enc 100000000 (fun a => (u a).col)

/-- In manifest, `RowId` denotes `Fin B × Fin (slots s)`. See `EF.Assembly.Drop`, `EF.Assembly.Packing.commands`. -/
abbrev RowId (s : Scale) (B : ℕ) := Fin B × Fin (slots s)
/-- In manifest, `Drop` denotes `Workers s × RowId s B`. See `EF.Assembly.Packing`, `EF.Assembly.Placement`. -/
abbrev Drop (s : Scale) (B : ℕ) := Workers s × RowId s B

/-- In manifest, `Packing` denotes `(Workers s → Requests s) × (Drop s B → BitVec (s.n^12))`. See `EF.Assembly.Placement`, `EF.Assembly.Packing.ask`. -/
abbrev Packing (s : Scale) (B : ℕ) :=
  (Workers s → Requests s) × (Drop s B → BitVec (s.n^12))

/-- In manifest, `ask` denotes `r.1 i.1 i.2`. -/
def Packing.ask (r : Packing s B) (i : Shelf s) : Ask s i.2.1.val :=
  r.1 i.1 i.2

/-- In manifest, `commands` denotes `fun w => (f (r.1 w), fun i j => r.2 (w,i,j))`. -/
def Packing.commands (r : Packing s B) (f : Requests s → Prog s) : Commands s B :=
  fun w => (f (r.1 w), fun i j => r.2 (w,i,j))

/-- Conditions for manifest with fields `valid`, `on`. See `EF.Assembly.Placement`. -/
structure Match (l : Buckets s m p) (u : Manifest s l.bins)
    (r : Packing s l.bins) (place : Node s ↪ Shelf s) : Prop where
  valid (i) : (r.ask i).Valid
  on (i) : (r.ask i).1 = true ↔ i ∈ Set.range place
  header (v) : (r.ask (place v)).spec = u.header v
  buffer (f : Requests s → Prog s) (t : Coord s m p → Chunk s) (v : Node s) (k : ℕ) :
    (r.ask (place v)).buffer (l.file (r.commands f) t (place v).1) k =
      ((u.read v k).map (t ∘ l.map)).getD (fun _ => false)

/-- In manifest, `FullAsk` denotes `Ask s (high s)`. -/
abbrev FullAsk (s : Scale) := Ask s (high s)

/-- Numerical hypotheses for placement. -/
structure Weather (s : Scale) (B : ℕ) (g : TCGrid) : Prop where
  q_pos : 0 < s.Q
  cap_pos : 0 < cap s 0
  cap_dvd : s.Q ∣ cap s 0
  workers : Nat.card (Workers s) = s.T
  room : 2 * (B * slots s) * s.Q ≤ s.n * s.r
  src_fit : src s ≤ 2 ^ (s.n^12)
  rounds : s.n^10 ≤ g.w
  batch : 2 * maxSize s ≤ s.T^5
  error : (s.T^5)^2 * g.w + src s * (2 * maxSize s) ≤ s.T^8 * s.T^5
  cap_fit : 4 * (Nat.card (Ticket s) + 1) + 1 < 2^g.w
  mag : s.T^5 < 2^g.w
  t_fit : s.T < 2^g.w
  bin_fit : B < 2^g.w
  slot_fit : slots s < 2^g.w
  classes_fit : classes s < 2^g.w
  count_fit : s.n * s.r < 2^g.w
  file_fit : G s < 2^g.w
  sizes : maxSize s + 1 ≤ g.N
  pages : pages s ≤ g.N
  tickets : Nat.card (Ticket s) ≤ g.N
  rows : Nat.card (RowId s B) ≤ g.N
  drops : Nat.card (Drop s B) ≤ g.N
  shelves : Nat.card (Shelf s) ≤ g.N
  record : width (FullAsk s) ≤ g.N
  page_bits : Page.pages s * width (FullAsk s) ≤ g.N
  shelf_bits : Nat.card (Shelf s) * width (FullAsk s) ≤ g.N

/-- In manifest, `limit` denotes `1000000000000000000000000 * w`. See `EF.Assembly.Placement`. -/
def limit (w : ℕ) : ℕ := 1000000000000000000000000 * w

set_option synthInstance.maxSize 512 in
/-- Predicate for manifest in terms of `EF.Scale`, `EF.TCGrid`. -/
def Placement : Prop :=
  ∀ {s : Scale} {m p : ℕ} {g : TCGrid} (l : Buckets s m p), Weather s l.bins g →
  ∀ {γ X : Type} [Bits X] {enc : γ → X} {u : γ → Manifest s l.bins}, Stamped g enc u →
    ∃ r : γ → Packing s l.bins, g.Has enc (limit g.w) r ∧
      ∀ a, ∃ place, Match l (u a) (r a) place

end OAI.Geometry.Langlands.EF.Assembly

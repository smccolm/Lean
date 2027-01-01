-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Page
public import OAI.Geometry.Langlands.EF.Shrink.Net

/-!
# EF Shrink: between rows

Pin/arc slots on nodes with row replicas. Shared interface.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink

open Page

/-- In links, `Cell` denotes `Node s × Row s`. See `EF.Shrink.Fills.live`, `EF.Shrink.Placed.tensor`. -/
abbrev Cell (s : Scale) := Node s × Row s

/-- Coarse links, read as incoming ↦ outgoing stub, with row shifts. -/
structure Links (s : Scale) (S : Type) where
  /-- Field of `Links` with type `Equiv.Perm (Node s × S)`. See `EF.Shrink.Links.pull_chain`, `EF.Shrink.Links.pull_addL_inl`. -/
  pull : Equiv.Perm (Node s × S)
  /-- Field of `Links` with type `Node s × S → Row s`. See `EF.Shrink.Links.mask_addL_inl`, `EF.Shrink.Links.mask_addL_inr`. -/
  mask : Node s × S → Row s

/-- Pin slots, possibly empty; packets used at most once. -/
structure Pins (s : Scale) (p : ℕ) (P : Type) where
  /-- Field of `Pins` with type `Node s × P → Option (Fin p)`. See `EF.Shrink.Planner.Pack.pin`, `EF.Shrink.Planner.Pack.pin_origin`. -/
  addr : Node s × P → Option (Fin p)
  /-- Field of `Pins` with type `Node s × P → Row s`. See `EF.Shrink.Pins.read`, `EF.Shrink.Motion.Canvas.pins`. -/
  mask : Node s × P → Row s
  inj (x y) (q) : addr x = some q → addr y = some q → x = y

variable {s : Scale} {S P : Type} {p d : ℕ}

/-- Source of an incoming slot, with row shift. -/
def Links.src (l : Links s S) (a : Cell s × S) : Cell s × S :=
  let x := (a.1.1, a.2)
  (((l.pull x).1, a.1.2 + l.mask x), (l.pull x).2)

/-- Construction for links used in `EF.Shrink.Placed.tensor`, `EF.Shrink.Seed.Setup.read_pin`. -/
def Pins.read (a : Pins s p P) (z : Fin p → Packet s) (v : Cell s) (i : P) : Wire :=
  match a.addr (v.1, i) with
  | none => ⟨0, fun _ => false⟩
  | some q => ⟨s.f, z q (v.2 + a.mask (v.1, i))⟩

/-- Coarsely organized payload tensor, with prescribed widths per row link. -/
def terminalTensor (l : Links s (Fin d)) (a : Pins s p P) (w : Cell s × Fin d → ℕ)
    (t : Cell s → (P → Wire) → Table d) (z : Fin p → Packet s) : ℤ :=
  contract l.src w (fun v => t v (a.read z v))

/-- Construction for links used in `EF.Shrink.Links.flip_src_src`, `EF.Shrink.Links.src_flip_src`. -/
def Links.flip (l : Links s S) : Links s S where
  pull := l.pull.symm
  mask a := -l.mask (l.pull.symm a)

end OAI.Geometry.Langlands.EF.Shrink

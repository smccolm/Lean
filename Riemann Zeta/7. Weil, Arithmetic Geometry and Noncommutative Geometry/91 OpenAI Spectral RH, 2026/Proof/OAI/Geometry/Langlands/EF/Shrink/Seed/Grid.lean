-- Modified for node 91. See CHANGES.md and Verification/Changes.patch.gz.
module

public import OAI.Geometry.Langlands.EF.Shrink.Placed
public import OAI.Geometry.Langlands.EF.XorCore

/-!
# Seed geometry

Split lanes into high/row/low blocks; a node per vertex and high index.
Each directed edge reads via XOR translation of all three. Only the low
offset is realized inside local tables; the links handle high and row.
-/

@[expose] public section

noncomputable section

namespace OAI.Geometry.Langlands.EF.Shrink.Seed

open scoped Classical
open XGraph Page

/-- Data for grid with fields `m`, `k`. See `EF.Shrink.Seed.Setup.fits`, `EF.Shrink.Seed.Setup.fills`. -/
structure Grid (s : Scale) where
  /-- Field of `Grid` with type `ℕ`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.read_pin`. -/
  m : ℕ
  /-- Field of `Grid` with type `ℕ`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.read_pin`. -/
  k : ℕ
  /-- Field of `Grid` with type `Face m × Row s × Face k ≃+ s.Lane`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.read_pin`. -/
  lane : Face m × Row s × Face k ≃+ s.Lane
  /-- Field of `Grid` with type `Face k ≃ Fin s.f`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.read_wire`. -/
  bit : Face k ≃ Fin s.f

variable {s : Scale} (C : Grid s)

/-- In grid, `High` denotes `Face C.m`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.addr_in`. -/
abbrev High := Face C.m
/-- In grid, `Low` denotes `Face C.k`. See `EF.Shrink.Seed.Setup.read_pin`, `EF.Shrink.Seed.Setup.from_wire`. -/
abbrev Low := Face C.k

/-- In grid, `high` denotes `Nat.card (High C)`. See `EF.Shrink.Seed.pack`, `EF.Shrink.Seed.layout`. -/
def high := Nat.card (High C)
/-- In grid, `number` denotes `Finite.equivFin _`. See `EF.Shrink.Seed.pack`, `EF.Shrink.Seed.layout`. -/
def number : High C ≃ Fin (high C) := Finite.equivFin _

/-- Construction for grid used in `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.placed`. -/
def layout (α : Type) [Bits α] : Layout s α where
  high := high C
  count := Nat.card (pos α × Fin (high C))
  lane := (Equiv.prodCongr (number C).symm (Equiv.prodCongr (Equiv.refl _) C.bit.symm)).trans
    C.lane.toEquiv
  packet := (Finite.equivFin _).symm

variable {α : Type} [Bits α] (G : XGraph s.Lane (pos α)) {d u : ℕ}

/-- In grid, `pack` denotes `(Equiv.prodCongr (Equiv.refl _) (number C)).trans (layout C α).packet.symm`. See `EF.Shrink.Seed.packet_read`, `EF.Shrink.Seed.Setup.addr_in`. -/
def pack : pos α × High C ≃ Fin (layout C α).count :=
  (Equiv.prodCongr (Equiv.refl _) (number C)).trans (layout C α).packet.symm

theorem packet_read z i h r b :
    (layout C α).pins z (pack C (i, h)) r (C.bit b) = bits (z (C.lane (h, r, b))) i := by
  have hp : (layout C α).packet (pack C (i, h)) = (i, number C h) :=
    (layout C α).packet.apply_symm_apply _
  rw [Layout.pins, hp]
  change bits (z (C.lane ((number C).symm (number C h), r, C.bit.symm (C.bit b)))) i = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- In grid, `Shell` denotes `G.V × High C`. See `EF.Shrink.Seed.Setup.inc_out`, `EF.Shrink.Seed.Setup.pull_in`. -/
abbrev Shell := G.V × High C
/-- In grid, `Site` denotes `Shell C G × Row s`. See `EF.Shrink.Seed.Setup.fills`, `EF.Shrink.Seed.Setup.placed`. -/
abbrev Site := Shell C G × Row s

/-- Data for grid with fields including `slot`, `fib`. See `EF.Shrink.Seed.Setup.fits`, `EF.Shrink.Seed.Setup.fills`. -/
structure Setup (d u : ℕ) where
  /-- Field of `Setup` with type `Stub ↪ Fin d`. See `EF.Shrink.Seed.Setup.from_wire`, `EF.Shrink.Seed.Setup.bundle_out`. -/
  slot : Stub ↪ Fin d
  /-- Field of `Setup` with type `Fibration s u`. See `EF.Shrink.Seed.Setup.placed`, `EF.Shrink.Seed.Setup.src_twist`. -/
  fib : Fibration s u
  /-- Field of `Setup` with type `Shell C G ↪ Node s`. See `EF.Shrink.Seed.Setup.pull_in`, `EF.Shrink.Seed.Setup.state_node`. -/
  node : Shell C G ↪ Node s
  /-- Field of `Setup` with type `Face u → High C`. See `EF.Shrink.Seed.Setup.turn`. -/
  move : Face u → High C
  shift v h r a : (fib.twist a (node (v, h), r)).1 = node (v, h + move a.1)

/-- In grid, `expand` denotes `p.extendDomain (Equiv.ofInjective e e.injective)`. See `EF.Shrink.Seed.expand_in`, `EF.Shrink.Seed.expand_out`. -/
def expand {A B : Type} (e : A ↪ B) (p : Equiv.Perm A) : Equiv.Perm B :=
  p.extendDomain (Equiv.ofInjective e e.injective)

theorem expand_in {A B : Type} (e : A ↪ B) (p : Equiv.Perm A) (a) :
    expand e p (e a) = e (p a) :=
  p.extendDomain_apply_image (Equiv.ofInjective e e.injective) a

theorem expand_out {A B : Type} (e : A ↪ B) (p : Equiv.Perm A) {b} (h : b ∉ Set.range e) :
    expand e p b = b :=
  p.extendDomain_apply_not_subtype _ h

variable {C G}

namespace Setup

variable (S : Setup C G d u)

/-- In grid, `wire` denotes `(Function.Embedding.refl _).prodMap S.slot`. See `EF.Shrink.Seed.Setup.perm`, `EF.Shrink.Seed.Setup.offset`. -/
def wire : G.V × Stub ↪ G.V × Fin d :=
  (Function.Embedding.refl _).prodMap S.slot

/-- In grid, `perm` denotes `expand S.wire G.perm`. See `EF.Shrink.Seed.Setup.jump`, `EF.Shrink.Seed.Setup.route`. -/
def perm := expand S.wire G.perm

/-- In grid, `offset` denotes `C.lane.symm (Function.extend S.wire G.mask (fun _ => 0) e)`. See `EF.Shrink.Seed.Setup.jump`, `EF.Shrink.Seed.Setup.links`. -/
def offset (e : G.V × Fin d) : High C × Row s × Low C :=
  C.lane.symm (Function.extend S.wire G.mask (fun _ => 0) e)

/-- In grid, `offset4` denotes `(S.offset (v, S.slot j)).2.2`. See `EF.Shrink.Seed.Setup.from_wire`, `EF.Shrink.Seed.Setup.label`. -/
def offset4 (v : G.V) (j : Stub) : Low C :=
  (S.offset (v, S.slot j)).2.2

/-- Construction for grid used in `EF.Shrink.Seed.Setup.pull_in`, `EF.Shrink.Seed.Setup.links`. -/
def jump : Equiv.Perm (Shell C G × Fin d) where
  toFun a :=
    let e := (a.1.1, a.2)
    (((S.perm e).1, a.1.2 + (S.offset e).1), (S.perm e).2)
  invFun a :=
    let e := S.perm.symm (a.1.1, a.2)
    ((e.1, a.1.2 - (S.offset e).1), e.2)
  left_inv a := by simp
  right_inv a := by simp

/-- In grid, `inc` denotes `S.node.prodMap (Function.Embedding.refl (Fin d))`. See `EF.Shrink.Seed.Setup.inc_out`, `EF.Shrink.Seed.Setup.pull_in`. -/
def inc := S.node.prodMap (Function.Embedding.refl (Fin d))

/-- Construction for grid used in `EF.Shrink.Seed.Setup.lives`, `EF.Shrink.Seed.Setup.src_in`. -/
def links : Links s (Fin d) where
  pull := expand S.inc S.jump
  mask := Function.extend S.inc (fun a => (S.offset (a.1.1, a.2)).2.1) (fun _ => 0)

/-- In grid, `loc` denotes `(S.node a.1, a.2)`. See `EF.Shrink.Seed.Setup.fills`, `EF.Shrink.Seed.Setup.placed`. -/
def loc (a : Site C G) : Cell s := (S.node a.1, a.2)

/-- Construction for grid used in `EF.Shrink.Seed.Setup.placed`, `EF.Shrink.Seed.Setup.src_in`. -/
def route (a : Site C G × Fin d) : Site C G × Fin d :=
  let e := (a.1.1.1, a.2)
  ((((S.perm e).1, a.1.1.2 + (S.offset e).1), a.1.2 + (S.offset e).2.1), (S.perm e).2)

/-- In grid, `live` denotes `decide (v ∈ Set.range S.node)`. See `EF.Shrink.Seed.Setup.fills`, `EF.Shrink.Seed.Setup.lives`. -/
def live (v : Node s) : Bool := decide (v ∈ Set.range S.node)

theorem fills : Fills S.live S.loc where
  inj := (S.node.prodMap (Function.Embedding.refl (Row s))).injective
  live_iff v := by simp [live, Set.mem_range, loc, Prod.ext_iff]

theorem pull_in a i :
    S.links.pull (S.node a, i) = S.inc (S.jump (a, i)) :=
  expand_in S.inc S.jump (a, i)

theorem src_in a i :
    S.links.src (S.loc a, i) = (S.loc (S.route (a, i)).1, (S.route (a, i)).2) := by
  have mask : S.links.mask (S.node a.1, i) = (S.offset (a.1.1, i)).2.1 :=
    S.inc.injective.extend_apply (fun a => (S.offset (a.1.1, a.2)).2.1) (fun _ => 0) (a.1, i)
  simp only [Links.src, loc, S.pull_in, mask]
  rfl

theorem inc_out {v} (hv : S.live v ≠ true) i : (v, i) ∉ Set.range S.inc := by
  simp only [live, ne_eq, decide_eq_true_eq] at hv
  rintro ⟨a, ha⟩
  exact hv ⟨a.1, congrArg Prod.fst ha⟩

theorem pull_out {v} (hv : S.live v ≠ true) i : S.links.pull (v, i) = (v, i) :=
  expand_out _ _ (S.inc_out hv i)

theorem src_out {v : Cell s} (hv : S.live v.1 ≠ true) i : S.links.src (v, i) = (v, i) := by
  have mask : S.links.mask (v.1, i) = 0 :=
    Function.extend_apply' (f := S.inc)
      (fun a => (S.offset (a.1.1, a.2)).2.1) (fun _ => 0) _ (S.inc_out hv i)
  simp [Links.src, S.pull_out hv, mask]

theorem lives v i : S.live (S.links.pull (v, i)).1 = S.live v := by
  by_cases hv : S.live v = true
  · rw [hv]
    simp only [live, decide_eq_true_eq] at hv ⊢
    obtain ⟨a, rfl⟩ := hv
    rw [S.pull_in]
    exact ⟨_, rfl⟩
  · rw [S.pull_out hv]

/-- In grid, `turn` denotes `((x.1.1, x.1.2 + S.move h.1), x.2 + h.2)`. See `EF.Shrink.Seed.Setup.twist_loc`. -/
def turn (h : Face u × Row s) (x : Site C G) : Site C G :=
  ((x.1.1, x.1.2 + S.move h.1), x.2 + h.2)

theorem twist_loc h x : S.fib.twist h (S.loc x) = S.loc (S.turn h x) :=
  Prod.ext (S.shift ..) rfl

theorem live_twist (h v) : S.live (S.fib.twist h v).1 = S.live v.1 := by
  have f h v (hv : S.live v.1 = true) : S.live (S.fib.twist h v).1 = true := by
    obtain ⟨a, rfl⟩ := (S.fills.live_iff v).mp hv
    rw [S.twist_loc]
    exact S.fills.live _
  apply Bool.eq_iff_iff.mpr
  refine ⟨fun hv => ?_, f h v⟩
  simpa [Fibration.twist] using f (-h) (S.fib.twist h v) hv

theorem src_twist (h v i) :
    S.links.src (S.fib.twist h v, i) =
      (S.fib.twist h (S.links.src (v, i)).1, (S.links.src (v, i)).2) := by
  by_cases hv : S.live v.1 = true
  · obtain ⟨a, rfl⟩ := (S.fills.live_iff v).mp hv
    simp only [S.src_in, S.twist_loc]
    simp only [route, turn]
    rw [add_right_comm a.1.2, add_right_comm a.2]
  · rw [S.src_out (by rwa [S.live_twist]), S.src_out hv]

/-- In grid, `pin` denotes `(G.pin.prodMap (Function.Embedding.refl _)).trans S.node`. See `EF.Shrink.Seed.Setup.addr_in`, `EF.Shrink.Seed.Setup.addr_out`. -/
def pin : pos α × High C ↪ Node s :=
  (G.pin.prodMap (Function.Embedding.refl _)).trans S.node

/-- In grid, `addr` denotes `Function.extend S.pin (fun x => some (pack C x)) (fun _ => none) n`. See `EF.Shrink.Seed.Setup.addr_in`, `EF.Shrink.Seed.Setup.addr_out`. -/
def addr (n : Node s) : Option (Fin (layout C α).count) :=
  Function.extend S.pin (fun x => some (pack C x)) (fun _ => none) n

theorem addr_in i : S.addr (S.pin i) = some (pack C i) :=
  S.pin.injective.extend_apply (fun x => some (pack C x)) (fun _ => none) _

theorem addr_out {n} (h : n ∉ Set.range S.pin) : S.addr n = none :=
  Function.extend_apply' (fun x => some (pack C x)) (fun _ => none) n h

theorem addr_some {n q} (h : S.addr n = some q) : n = S.pin ((pack C).symm q) := by
  by_cases hn : n ∈ Set.range S.pin
  · obtain ⟨i, rfl⟩ := hn
    rw [S.addr_in] at h
    rw [← Option.some.inj h, Equiv.symm_apply_apply]
  · rw [S.addr_out hn] at h; cases h

/-- Construction for grid used in `EF.Shrink.Seed.Setup.read_pin`, `EF.Shrink.Seed.Setup.rack`. -/
def pins : Pins s (layout C α).count Unit where
  addr x := S.addr x.1
  mask _ := 0
  inj _ _ _ h h' := Prod.ext ((S.addr_some h).trans (S.addr_some h').symm) rfl

/-- Construction for grid used in `EF.Shrink.Seed.Setup.placed`, `EF.Shrink.Seed.Setup.semantics`. -/
def rack : Rack S.fib (layout C α).count d Unit where
  live := S.live
  links := S.links
  pins := S.pins
  lives := S.lives
  live_twist := S.live_twist
  src_twist := S.src_twist

theorem placed : Placed S.rack S.loc S.route := ⟨S.fills, S.src_in⟩

variable (C) in
/-- In grid, `read` denotes `if h : (C.bit b).val < w.1 then w.2 ⟨_, h⟩ else false`. See `EF.Shrink.Seed.Setup.read_pin`, `EF.Shrink.Seed.Setup.from_wire`. -/
def read (w : Wire) (b : Low C) : Bool :=
  if h : (C.bit b).val < w.1 then w.2 ⟨_, h⟩ else false

theorem read_wire (w : Fin s.f → Bool) (b) :
    read C ⟨_, w⟩ b = w (C.bit b) :=
  dite_eq_left (C.bit b).isLt

theorem read_pin (z : s.Lane → α) (v h r b) :
    read C (S.pins.read ((layout C α).pins z) (S.loc ((v, h), r)) ()) b =
      G.atPin (bits (z (C.lane (h, r, b)))) v := by
  simp only [Pins.read, pins, loc, add_zero, atPin]
  by_cases hv : v ∈ Set.range G.pin
  · obtain ⟨i, rfl⟩ := hv
    have ha : S.addr (S.node (G.pin i, h)) = some (pack C (i, h)) := S.addr_in (i, h)
    rw [ha, G.pin.injective.extend_apply]
    exact (read_wire ..).trans (packet_read C z i h r b)
  · have hx : S.node (v, h) ∉ Set.range S.pin := by
      rintro ⟨x, hx⟩
      change S.node (G.pin x.1, x.2) = _ at hx
      exact hv ⟨_, congrArg Prod.fst (S.node.injective hx)⟩
    rw [S.addr_out hx, Function.extend_apply' _ _ _ hv]
    simp [read]

end Setup

end OAI.Geometry.Langlands.EF.Shrink.Seed
